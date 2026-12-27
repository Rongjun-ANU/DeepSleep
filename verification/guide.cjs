// Optional headless, offline integration test. Requires Playwright and Chromium.
const {chromium} = require('playwright');
const path = require('node:path');
const {pathToFileURL} = require('node:url');
const assert = require('node:assert/strict');
const model = require('../web/model.js');
assert.equal(model.share(4,1,0),0.25);
assert.equal(model.training(4,0,0.25).time,0);
assert.equal(model.training(4,0,0.5).time,1);
assert.equal((100*model.learning(4,1,1,.5,.2)).toFixed(2),'17.98');
const canonicalFloor = 1 - Math.exp(-1);
for (let x=2; x<=12; x++) {
  assert.ok(model.share(x,1,1)>canonicalFloor);
  assert.ok(model.share(x,1,1)<model.share(x-1,1,1));
}
for (const s of [-2, -.5, -1e-9, 0, 1e-9, 1, 2]) {
  for (const x of [2,4,12]) {
    assert.equal(model.share(x,x,s),1);
    for (const g of [0, .01, .5, 1.5]) {
      const {time,gain,value} = model.training(x,s,g);
      assert.ok(time>=0 && time<x && gain>=1);
      for(let i=0;i<=500;i++) assert.ok(gain >= value(i*x/500)-1e-12);
    }
  }
}
// Independent quadrature of the time profiles, including growth at every
// rolling start and exact equality at the zero-net-growth training threshold.
const near = (x,y,tol=1e-10) => assert.ok(Math.abs(x-y)<tol, x+' vs '+y);
function integrate(f, begin, end) {
  const n = 2048, step = (end-begin)/n;
  let sum = f(begin)+f(end);
  for(let i=1;i<n;i++) sum += (i%2 ? 4 : 2)*f(begin+i*step);
  return step*sum/3;
}
for (const x of [2,4,5,12]) {
  for (let i=0; i<4*x; i++) {
    for (const factor of [1,2,5]) {
      const upgrade = model.upgrade(x,i/4,factor);
      for (let j=0; j<=8*(x-1); j++)
        assert.ok(upgrade.rate(1+j/8)/upgrade.rate(j/8)>=Math.E-1e-12);
      const annual = Array.from({length:x}, (_,t)=>integrate(upgrade.rate,t,t+1));
      near(upgrade.share,annual.at(-1)/annual.reduce((a,b)=>a+b));
      assert.ok(upgrade.share>canonicalFloor);
    }
  }
}
for (const x of [2,4,12,40]) for (const g of [.05,.5,1,1.5]) {
  const skill = model.skills(x,g);
  const B = (length, fn) => integrate(t=>Math.exp(t-length)*fn(t),0,length);
  const bounded = t=>2-Math.exp(-g*t), linear = t=>1+g*t;
  near(skill.bounded,B(1,bounded)/B(x,bounded),1e-9);
  near(skill.limit,B(1,bounded)/2);
  near(skill.linear,B(1,linear)/B(x,linear),1e-9);
  assert.ok(skill.bounded>=skill.limit-1e-13);
}
for (const [b,tau,gain] of [[0,2.327178301,1.790236800],[.25,1.839169784,1.161924685],
    [.48,.045916059,1.000012577],[.49,0,1],[.5,0,1]]) {
  const result = model.training(4,1,.5,b);
  near(result.time,tau,1e-9);
  near(result.gain,gain,1e-9);
}
assert.equal(model.training(4,0,.55,.30).time,0);
for (const s of [-2.45,-.5,-1e-9,0,1e-9,1,2]) for (const x of [2,4,12]) {
  for (const [a,b] of [[0,0],[.5,0],[.5,.25],[.5,.5],[.25,.5],[1.5,.35]]) {
    const best = model.training(x,s,a,b);
    near(best.value(0),1);
    near(model.schedule(x,s,a,b,[0,0,0,0]),1);
    near(model.schedule(x,s,a,b,[1,1,0,0]),best.value(x/2));
    const pure = integrate(t=>Math.exp(s*t)*(1+b*t),0,x);
    const value = integrate(t=>Math.exp(s*t)*(1+a*best.time+b*(t-best.time)),best.time,x);
    near(best.gain,value/pure,1e-8);
    for(let n=0;n<81;n++) {
      const parts = [1,3,9,27].map(scale=>Math.floor(n/scale)%3/2);
      assert.ok(model.schedule(x,s,a,b,parts)<=best.gain+1e-10);
    }
  }
}
console.log('Rolling upgrades, skill criteria, two learning slopes and fractional schedules passed.');

async function checkTheme(page) {
  const picker = page.locator('#theme-picker');
  const choose = value => picker.locator('label:has(input[name=theme][value="'+value+'"])').click();
  const expectTheme = async (choice, effective) => {
    await page.locator('html[data-theme="'+effective+'"]').waitFor({timeout:3000});
    assert.equal(await picker.locator('input[name=theme]:checked').inputValue(),choice);
    assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth <= window.innerWidth));
    return page.evaluate(()=>getComputedStyle(document.body).getPropertyValue('--paper').trim());
  };
  const light = await expectTheme('system','light');
  await page.emulateMedia({colorScheme:'dark'});
  const dark = await expectTheme('system','dark');
  assert.ok(light && dark && light !== dark, 'Page background must adapt to the theme');

  // A saved manual selection must override a conflicting OS setting on reload.
  await choose('light');
  assert.equal(await expectTheme('light','light'),light);
  await page.reload();
  assert.equal(await expectTheme('light','light'),light);
  await page.emulateMedia({colorScheme:'light'});
  await choose('dark');
  assert.equal(await expectTheme('dark','dark'),dark);
  await page.reload();
  assert.equal(await expectTheme('dark','dark'),dark);
  const animation = page.locator('#animation');
  await animation.evaluate(img=>img.decode());
  assert.equal(await animation.getAttribute('src'),'web/poster-dark.png');
  await page.locator('#play').click();
  await animation.evaluate(img=>img.decode());
  assert.equal(await animation.getAttribute('src'),'web/horizon-dark.gif');

  await choose('system');
  assert.equal(await expectTheme('system','light'),light);
  await animation.evaluate(img=>img.decode());
  assert.equal(await animation.getAttribute('src'),'web/horizon.gif');
  await page.locator('#play').click();
  await page.emulateMedia({colorScheme:'dark'});
  assert.equal(await expectTheme('system','dark'),dark);
  await page.emulateMedia({colorScheme:'light'});
  assert.equal(await expectTheme('system','light'),light);
}

(async () => {
  const browser = await chromium.launch({executablePath:process.env.CHROME_BIN, headless:true});
  try {
    for (const file of ['index.html','index_CN.html']) for (const width of [375,1280]) {
      const page = await browser.newPage({viewport:{width,height:900},offline:true,colorScheme:'light'});
      const errors = [];
      page.on('pageerror',e=>errors.push(String(e)));
      page.on('requestfailed',r=>errors.push(r.url()));
      await page.goto(pathToFileURL(path.resolve(__dirname,'..',file)).href);
      await checkTheme(page);
      const read = id => page.locator('#'+id).innerText();
      const click = id => page.locator('#'+id).click();
      assert.equal(await read('percent'),'64.39%');
      assert.equal(await read('limit'),'63.21%');
      assert.match(await read('shareLabel'),/𝒮\(4\)/u);
      assert.match(await read('insight'),/63\.21%/);
      assert.match(await read('compare'),/1\.790.*2\.537/);
      assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth <= window.innerWidth));
      if(process.env.CAPTURE_DIR) await page.screenshot({fullPage:true,path:path.join(process.env.CAPTURE_DIR,file+width+'.png')});
      assert.match(await read('upgradeRead'),/77\.65%.*64\.39%/);
      await page.locator('#boost').press('Home');
      assert.match(await read('upgradeRead'),/64\.39%.*64\.39%/);
      await page.locator('#boost').press('End');
      await page.locator('#upgrade').press('Home');
      await click('late');
      assert.equal(await page.locator('#upgrade').inputValue(),'3');
      assert.equal(await read('linearShare'),'32.76%');
      assert.equal(await read('boundedShare'),'45.51%');
      assert.equal(await read('boundedLimit'),'39.35%');
      await click('long');
      assert.equal(await read('linearShare'),'3.98%');
      assert.equal(await read('boundedShare'),'39.35%');
      await page.locator('#skill').press('End');
      assert.equal(await read('boundedLimit'),'48.74%');
      await click('half');
      assert.match(await read('allocation'),/1\.839/);
      assert.match(await read('compare'),/1\.162.*16\.19%/);
      assert.equal(await read('bestValue'),'1.162×');
      for (const [id,score] of [['first','1.159×'],['even','0.609×'],['alternate','0.953×'],['pure','1.000×']]) {
        await click(id);
        assert.equal(await read('yourValue'),score);
      }
      await page.locator('#part2').press('ArrowRight');
      await page.locator('#theme-picker input[value=dark]').check();
      await page.locator('.lang').click();
      assert.equal(await page.locator('html').getAttribute('data-theme'),'dark');
      assert.equal(await page.locator('#part2').inputValue(),'1');
      assert.equal(await read('boundedLimit'),'48.74%');
      assert.match(await read('allocation'),/1\.839/);
      await page.locator('.lang').click();
      await click('equal');
      assert.match(await read('allocation'),/immediately|第一天/);
      assert.equal(await read('bestValue'),'1.000×');
      await click('fixed');
      assert.match(await read('compare'),/79\.02%/);
      await click('reset');
      assert.equal(await page.locator('html').getAttribute('data-theme'),'dark');
      await page.locator('#theme-picker input[value=system]').check();
      assert.equal(await read('linearShare'),'32.76%');
      assert.equal(await page.locator('#part2').inputValue(),'0');
      assert.equal(await page.locator('#boost').inputValue(),'2');
      await click('five');
      assert.match(await read('shareLabel'),/𝒮\(5\)/u);
      assert.equal(await read('percent'),'63.64%');
      assert.equal(await read('limit'),'63.21%');
      await page.locator('#sprint').press('ArrowRight');
      assert.doesNotMatch(await read('shareLabel'),/𝒮\(/u);
      assert.doesNotMatch(await read('insight'),/63\.21%/);
      await click('reset');
      await click('balance');
      assert.equal(await read('percent'),'25.00%');
      assert.equal(await read('limit'),'0%');
      assert.doesNotMatch(await read('limitLabel'),/𝒮\(/u);
      await click('early');
      assert.equal(await read('percent'),'10.15%');
      await page.locator('.lang').click();
      assert.equal(await read('percent'),'10.15%');
      await page.locator('.lang').click();
      await click('fast');
      assert.match(await read('allocation'),/0\.629/);
      await click('slow');
      assert.match(await read('allocation'),/immediately|第一天/);
      await click('play');
      await page.locator('#animation').evaluate(img=>img.decode());
      assert.ok((await page.locator('#animation').getAttribute('src')).endsWith('.gif'));
      await click('play');
      await page.locator('#animation').evaluate(img=>img.decode());
      await click('reset');
      await page.locator('#sprint').press('End');
      assert.equal(await read('percent'),'100.00%');
      await page.locator('#years').press('Home');
      assert.equal(await page.locator('#sprint').inputValue(),'2');
      for(const id of ['learn','growth','discount']) await page.locator('#'+id).press('End');
      assert.doesNotMatch(await page.locator('main').innerText(),/Infinity|NaN|undefined/);
      const original = pathToFileURL(path.resolve(__dirname,'..',file)).href;
      await page.goto(original+'?years=2&growth=1&discount=1.85&learn=1.04');
      assert.match(await read('critical'),/1\.03999/);
      assert.match(await read('allocation'),/(<|小于 )0\.001/);
      assert.match(await read('compare'),/>1×|>1 倍/);
      await page.goto(original+'?years=12&sprint=11&growth=2&discount=0');
      assert.equal(await read('tie'),'>1×');
      await page.locator('#sprint').press('End');
      assert.equal(await read('tie'),'1×');
      await page.goto(original+'?years=12&sprint=0.25&growth=0.05&discount=2.5');
      assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth <= window.innerWidth));
      await page.goto(original+'?years=4&growth=1&discount=1&learn=.55&work=.3');
      assert.match(await read('allocation'),/immediately|第一天/);
      assert.equal(await read('difference'),await read('critical'));
      assert.deepEqual(errors,[]);
      await page.close();
      console.log(file,width,'passed offline');
    }
  } finally { await browser.close(); }
})().catch(error=>{console.error(error);process.exitCode=1;});
