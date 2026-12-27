// Offline poster typesetting. Run with Node.js and Playwright from this source tree.
// Set CHROME_BIN to a local Chromium executable or install the Playwright browser.
const { chromium } = require('playwright');
const { pathToFileURL } = require('node:url');
const path = require('node:path');
const fs = require('node:fs');
const assert = require('node:assert/strict');
const {crc32} = require('node:zlib');
const root = path.join(__dirname,'..');
const draft = process.argv.includes('--preview');
const url = pathToFileURL(path.join(__dirname, 'poster.html')).href;

// Set physical print size on a lossless PNG. The IDAT pixel data stays untouched.
function resolution(png,dpi) {
  const phys = Buffer.alloc(21);
  phys.writeUInt32BE(9);
  phys.write('pHYs',4);
  const ppm = Math.round(dpi/0.0254);
  phys.writeUInt32BE(ppm,8); phys.writeUInt32BE(ppm,12); phys[16]=1;
  phys.writeUInt32BE(crc32(phys.subarray(4,17)),17);
  const buf = [png.subarray(0,8)];
  for(let p=8; p<png.length;){
    const end = p+12+png.readUInt32BE(p);
    const tag = png.toString('ascii',p+4,p+8);
    if(tag!=='pHYs')buf.push(png.subarray(p,end));
    if(tag==='IHDR')buf.push(phys);
    p=end;
  }
  return Buffer.concat(buf);
}

(async()=>{
 const browser = await chromium.launch({headless:true, executablePath:process.env.CHROME_BIN || undefined,
   args:['--disable-background-networking','--force-color-profile=srgb']});
 try{
  for(const lang of ['en','zh']){
    for(const kind of ['feed','story']){
      const height=kind==='story'?1920:1350;
      const dims = {width:1080,height};
      const stem='DeepSleep-'+lang.toUpperCase()+'-'+kind;
      const base=path.join(root,stem);
      const page=await browser.newPage({viewport:dims,deviceScaleFactor:1,offline:true,locale:lang==='zh'?'zh-CN':'en-AU'});
      const errors=[];
      page.on('pageerror',e=>errors.push(e.message));
      await page.goto(url+'#'+lang+'-'+kind);
      await page.evaluate(async()=>{await document.fonts.ready;await document.images[0].decode()});
      const audit=await page.evaluate(()=>{
        const rect=(q)=>{
          const e=document.querySelector(q);
          const r=document.createRange();r.selectNodeContents(e);
          const {x,y,width,height}=r.getBoundingClientRect();
          if(q==='.number'){
            const s = getComputedStyle(e);
            const ctx = document.createElement('canvas').getContext('2d');
            ctx.font = s.fontWeight+' '+s.fontSize+' '+s.fontFamily;
            const m = ctx.measureText('63.21');
            const pos=document.createElement('i');
            pos.style.cssText='display:inline-block;width:0;height:0;vertical-align:baseline';
            e.append(pos);
            const baseline=pos.getBoundingClientRect().top;
            pos.remove();
            return [x,baseline-m.actualBoundingBoxAscent,x+width,baseline+m.actualBoundingBoxDescent].map(v=>Math.round(v));
          }
          return [x,y,x+width,y+height].map(v=>Math.round(v));
        };
        const parts=['h1','.question','.atleast','.number','.hyp','.equation','.range','.author','.proof'];
        return {text:document.querySelector('main').innerText,boxes:Object.fromEntries(parts.map(p=>[p,rect(p)]))};
      });
      assert.deepEqual(errors,[]);
      assert(audit.text.includes('63.21%') && audit.text.includes('Rongjun Huang') && audit.text.includes('2026'));
      assert.equal(audit.text.includes('64.39%'),kind==='story');
      assert.equal(audit.text.includes('35.61%'),kind==='story');
      console.log(stem,JSON.stringify(audit.boxes));
      if (!draft) {
        for (const [tag,[l,t,r,b]] of Object.entries(audit.boxes)) {
          assert(l>=36&&r<=1044&&t>=0&&b<=height,stem+' '+tag+' outside text margins');
        }
        const box=audit.boxes;
        for(const [a,b] of [['h1','.question'],['.question','.number'],['.hyp','.equation'],['.equation','.author']])
          assert(box[a][3]<box[b][1],a+' intersects '+b);
      }
      await page.screenshot({path:base+'.png',type:'png',animations:'disabled'});
      if(!draft && kind==='feed'){
        const dir=path.join(root,'print');
        fs.mkdirSync(dir,{recursive:true});
        const name=path.join(dir,'DeepSleep-'+lang.toUpperCase());
        await page.pdf({path:name+'.pdf',width:'1080px',height:'1350px',printBackground:true,tagged:true,margin:{top:0,right:0,bottom:0,left:0}});
        const big=await browser.newPage({viewport:dims,deviceScaleFactor:3,offline:true});
        await big.goto(url+'#'+lang+'-feed');
        await big.evaluate(async()=>{await document.fonts.ready;await document.images[0].decode()});
        const png=await big.screenshot({type:'png',animations:'disabled'});
        fs.writeFileSync(name+'-600dpi.png',resolution(png,600));
        await big.close();
      }
      await page.close();
    }
  }
 } finally {await browser.close();}
})().catch(e=>{console.error(e);process.exitCode=1});
