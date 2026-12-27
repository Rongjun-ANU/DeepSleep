'use strict';
// Open formatted Markdown on GitHub. Local copies still link to the bundled files.
if (location.hostname === 'rongjun-anu.github.io') {
  for (const link of document.querySelectorAll('a[href$=".md"]')) {
    link.href = 'https://github.com/Rongjun-ANU/DeepSleep/blob/main/' + link.getAttribute('href');
  }
}
const byId = id => document.getElementById(id);
const say = (en, zh) => document.documentElement.lang === 'en' ? en : zh;
const set = (id, value) => { byId(id).textContent = value; };
function setLabel(id, text) {
  const [before, after] = text.split('𝒮');
  if (after === undefined) return set(id, text);
  const symbol = document.createElement('span');
  symbol.className = 'script-s';
  symbol.textContent = '𝒮';
  byId(id).replaceChildren(before, symbol, after);
}
const percent = p => p === 0 ? '0%' : p < 0.0001 ? '<0.01%' :
  p > 0.9999 && p < 1 ? '>99.99%' : (p * 100).toFixed(2) + '%';
function rate(n, compareWith) {
  let digits = 4;
  while (digits < 12 && n !== compareWith && +n.toFixed(digits) === compareWith) digits++;
  return (n !== 0 && Math.abs(n) < 0.0001 ? n.toExponential(2) :
    Number(n.toFixed(digits)).toString()) + say(' yr⁻¹', ' 年⁻¹');
}
const duration = n => n + say(n === 1 ? ' year' : ' years', ' 年');
function path(a, b, coord) {
  return Array.from({length: 201}, (_, i) => coord(a + (b-a) * i/200)).join(' L');
}
function drawShare(id, x, k, normalized) {
  // Normalize the highest instantaneous rate to one. Filled area gives relative work.
  const px = t => 15 + 530 * t / x;
  const coord = t => [px(t), 187 - 166 * normalized(t)];
  const area = (a,b,c) => '<path d="M'+px(a)+' 187 L'+path(a,b,coord)+' L'+px(b)+' 187 Z" fill="'+c+'"/>';
  let svg = area(0, x-k, '#6aaea7') + area(x-k, x, '#eeb883');
  for (let t=0; t<=x; t++) {
    svg += '<path d="M'+px(t)+' 12 V187" stroke="white" opacity=".21"/>'+
      '<text x="'+px(t)+'" y="211" text-anchor="middle">'+t+'</text>';
  }
  svg += '<path d="M15 187 H545" stroke="#ccddd8"/>' +
    '<path d="M'+path(0,x,coord)+'" stroke="#fff6dc" stroke-width="2.2" fill="none"/>'+
    '<path d="M'+px(x-k)+' 12 V187" stroke="#fdedcf" stroke-dasharray="4 5"/>'+
    '<circle cx="'+px(x-k)+'" cy="'+coord(x-k)[1]+'" r="5" fill="#f9f5e4" stroke="#142e32"/>';
  byId(id).innerHTML = svg;
}
function drawSwitch(x, optimum) {
  const px = t => 52 + 382 * t / x;
  const py = v => 177 - 148 * v / optimum.gain;
  const coord = t => [px(t), py(optimum.value(t))];
  let svg = '';
  for (const n of [0,1,2,3,4]) {
    svg += '<text x="'+px(n*x/4)+'" y="200" text-anchor="middle">'+n*x/4+'</text>';
  }
  for (const v of [0, optimum.gain/2, optimum.gain]) {
    svg += '<path d="M52 '+py(v)+' H434" stroke="var(--grid)"/>'+
      '<text x="44" y="'+(py(v)+5)+'" text-anchor="end">'+v.toFixed(2)+'</text>';
  }
  svg += '<path d="M'+path(0,x,coord)+'" stroke="var(--pine)" stroke-width="3" fill="none"/>'+
    '<path d="M'+px(optimum.time)+' 29 V177" stroke="var(--clay)" stroke-dasharray="4 4"/>'+
    '<circle cx="'+px(optimum.time)+'" cy="29" r="6" fill="var(--clay)"/>';
  byId('curve').innerHTML = svg;
}
function drawSkills(x, g) {
  const px = t => 54 + 378 * (t-2) / 38;
  const py = v => 168 - 146 * v / .8;
  let svg = '';
  for (const t of [2, 10, 20, 30, 40]) {
    svg += '<text x="'+px(t)+'" y="192" text-anchor="middle">'+t+'</text>';
  }
  for (const y of [0, .4, .8]) {
    svg += '<path d="M54 '+py(y)+' H432" stroke="var(--grid)"/>'+
      '<text x="46" y="'+(py(y)+5)+'" text-anchor="end">'+(y*100)+'%</text>';
  }
  svg += '<path d="M'+px(x)+' 19 V168" stroke="var(--cursor)" stroke-dasharray="3 4"/>';
  for (const [id,color] of [['bounded','var(--pine)'], ['linear','var(--linear)']]) {
    const coord = t => [px(t),py(DeepSleep.skills(t,g)[id])];
    svg += '<path d="M'+path(2,40,coord)+'" stroke="'+color+'" stroke-width="3" fill="none"'+
      (id === 'linear' ? ' stroke-dasharray="8 4"' : '')+'/>'+
      '<circle cx="'+px(x)+'" cy="'+coord(x)[1]+'" r="5" fill="'+color+'" stroke="var(--panel)"/>';
  }
  byId('skills').innerHTML = svg;
  const skill = DeepSleep.skills(x,g);
  set('skillYear',duration(x));
  set('boundedShare',percent(skill.bounded));
  set('boundedLimit',percent(skill.limit));
  set('linearShare',percent(skill.linear));
}
function showPlan(x, s, a, b, optimum) {
  const fractions = [1,2,3,4].map(i => {
    set('span'+i,say('Years ','第 ')+((i-1)*x/4)+' – '+(i*x/4)+say('',' 年'));
    return +byId('part'+i).value/100;
  });
  const score = DeepSleep.schedule(x,s,a,b,fractions);
  const total = fractions.reduce((sum,h) => sum+h,0)*x/4;
  const relative = Math.min(1,score/optimum.gain);
  const multiple = n => (n > 0 && n < .001 ? '<0.001' : n.toFixed(3))+'×';
  set('scheduleContext',duration(x)+'   ·   s = '+s+'   ·   a = '+a+'   ·   b = '+b+say(' (rates per year)','（速率均以年为单位）'));
  set('yourValue',multiple(score));
  set('bestValue',multiple(optimum.gain));
  byId('yourBar').style.width = 100*relative+'%';
  const fraction = relative > 1-1e-13 ? say('≈ 100%','约 100%') : percent(relative);
  set('planResult',say('You spend '+duration(+total.toFixed(4))+' training and earn '+fraction+' of the optimum.',
    '训练共 '+(+total.toFixed(4))+' 年，总价值为最优方案的 '+fraction+'。'));
}
function render() {
  const x = +byId('years').value;
  byId('sprint').max = x;
  byId('upgrade').max = x-.25;
  const k = +byId('sprint').value, r = +byId('growth').value, lambda = +byId('discount').value;
  const s = Math.round((r-lambda)*100)/100, a = +byId('learn').value, b = +byId('work').value;
  const start = +byId('upgrade').value, factor = +byId('boost').value;
  const horizon = +byId('horizon').value, slope = +byId('skill').value;
  const share = DeepSleep.share(x,k,s);
  const canonical = k === 1 && r === 1 && lambda === 0;
  const result = DeepSleep.training(x,s,a,b);
  const outputs = {years:duration(x),sprint:duration(k),growth:rate(r),discount:rate(lambda),learn:rate(a),work:rate(b),
    upgrade:duration(start),boost:factor+'×',horizon:duration(horizon),skill:rate(slope)};
  for (const i of [1,2,3,4]) outputs['part'+i] = byId('part'+i).value+'%';
  for (const [id,value] of Object.entries(outputs)) {
    set(id+'Out',value);
    byId(id).setAttribute('aria-valuetext',value);
  }
  const params = new URLSearchParams();
  for (const id of Object.keys(outputs)) params.set(id, byId(id).value);
  document.querySelector('.lang').search = params.toString();
  setLabel('shareLabel', canonical ? '𝒮('+x+') · '+say('Final year · equal skill','最后一年 · 能力相同') :
    say('Final sprint · equal skill','最后冲刺 · 能力相同'));
  set('percent',percent(share));
  set('caption',say('Value per year · final '+duration(k)+' in gold',
    '单位时间价值 · 金色标出最后 '+k+' 年'));
  set('net',rate(s));
  setLabel('limitLabel',canonical ? say('Lower bound for 𝒮(x)','𝒮(x) 的下界') :
    say('Long-run share at fixed sprint length','冲刺时长固定时的极限占比'));
  set('limit',percent(DeepSleep.floor(k,s)));
  const tie = Number((1/share).toPrecision(5));
  set('tie', k < x && tie === 1 ? '>1×' : tie >= 1e6 ? tie.toExponential(4)+'×' :
    tie.toLocaleString('en',{maximumFractionDigits:5})+'×');
  drawShare('plot',x,k,t => Math.exp(s*t - Math.max(0,s*x)));
  const ramp = DeepSleep.upgrade(x,start,factor);
  drawShare('uneven',x,1,t => ramp.rate(t)/ramp.rate(x));
  const original = percent(DeepSleep.share(x,1,1));
  set('upgradeRead',say('For '+duration(x)+', the final year accounts for '+percent(ramp.share)+
    ' of output with this upgrade and '+original+' without it.',
    '学制 '+x+' 年时，升级后末年产出占比为 '+percent(ramp.share)+'，无额外升级时为 '+original+'。'));
  drawSkills(horizon,slope);
  set('insight',canonical ? say('The gold area shows the last year’s work. Under the original assumptions, it always accounts for at least 63.21% of the total. Change the growth rate, discount or sprint length to see how that bound changes.',
    '金色面积表示最后一年的产出。在原始假设下，它至少占总产出的 63.21%。调整增长率、折现率或冲刺时长，看看下界如何变化。') :
    s === 0 ? say('Red Queen balance. Each year has equal weight because competition offsets tool improvement. The share equals the fraction of time worked.',
    '红皇后临界点。竞争恰好抵消工具的进步，每年的权重相同，产出占比等于工作时间占比。') :
    s > 0 ? say('Later work carries more weight. The curve shows value per unit time. The gold area divided by the whole area stays positive even as the program grows arbitrarily long.',
    '越晚工作，单位时间的价值越高。曲线表示单位时间价值。即使学制无限延长，金色面积与总面积之比仍有正的下界。') :
    say('Early work carries more weight. The frontier discount exceeds tool growth, so the share of a fixed final sprint shrinks exponentially as the program gets longer.',
    '越早工作，单位时间的价值越高。前沿折现率超过工具增长率，随着学制延长，固定冲刺期的占比按指数衰减。'));
  set('difference',rate(result.gap));
  set('critical',rate(result.threshold,result.gap));
  drawSwitch(x,result);
  const train = result.time.toFixed(3), produce = (x-result.time).toFixed(3);
  set('allocation',result.time === 0 ? say('Start producing immediately.','从第一天起就开始产出。') :
    result.time < 0.001 ? say('Train for <0.001 years, then produce for the remaining time.',
    '训练时长小于 0.001 年，余下时间用于产出。') :
    say('Train for '+train+' years, then produce for '+produce+' years.',
    '训练 '+train+' 年，随后产出 '+produce+' 年。'));
  byId('trainbar').style.width = result.time / x * 100 + '%';
  const gain = result.time > 0 && result.gain < 1.0005 ? '>1' : result.gain.toFixed(3);
  const percentGain = (result.gain-1)*100;
  const delta = result.time === 0 ? '0%' : percentGain < .01 ? '<0.01%' : percentGain.toFixed(2)+'%';
  let comparison = say('Over '+duration(x)+' at net growth '+rate(s)+', the optimum yields '+gain+
    '× the value of working immediately at the same learning rate b. The gain is '+delta+'.',
    '学制 '+x+' 年，净增长率为 '+rate(s)+'。以同一速率 b 边做边学、立即工作为基准，最优方案的价值为基准的 '+gain+' 倍，增幅为 '+delta+'。');
  if (b === 0 && a > 0) {
    const both = (1+a*DeepSleep.meanTime(x,s)).toFixed(3);
    comparison += say(' If you change b to match a, continuous work yields '+both+'× the original fixed-skill baseline.',
      ' 如果改为 b = a，全程工作的价值为原固定能力基准的 '+both+' 倍。');
  }
  set('compare',comparison);
  showPlan(x,s,a,b,result);
}
function preset(discount,learning,years=4,work=0) {
  byId('years').value = years;
  byId('sprint').value = 1;
  byId('growth').value = 1;
  byId('discount').value = discount;
  byId('learn').value = learning;
  byId('work').value = work;
  render();
}
const sliders = document.querySelectorAll('input[type=range]');
for (const slider of sliders) slider.addEventListener('input',render);
byId('reset').onclick = () => {
  byId('upgrade').max = 3.75;
  for (const input of sliders) input.value = input.defaultValue;
  render();
};
byId('late').onclick = () => {
  byId('upgrade').value = +byId('years').value-1;
  render();
};
byId('long').onclick = () => {byId('horizon').value = 40; render();};
byId('fixed').onclick = () => preset(0,.5);
byId('half').onclick = () => preset(0,.5,4,.25);
byId('equal').onclick = () => preset(0,.5,4,.5);
for (const [id, pattern] of Object.entries({
  first:[100,100,0,0], even:[50,50,50,50], alternate:[100,0,100,0], pure:[0,0,0,0]
})) {
  byId(id).onclick = () => {
    pattern.forEach((v,i) => {byId('part'+(i+1)).value = v;});
    render();
  };
}
byId('five').onclick = () => preset(0,0.5,5);
byId('balance').onclick = () => {byId('discount').value = byId('growth').value; render();};
byId('early').onclick = () => {byId('discount').value = +byId('growth').value + 0.5; render();};
byId('fast').onclick = () => preset(1.5,1);
byId('slow').onclick = () => preset(0,0.01);
function showAnimation() {
  const suffix = document.documentElement.dataset.theme === 'dark' ? '-dark' : '';
  const play = byId('play').getAttribute('aria-pressed') === 'true';
  const src = play ? 'web/horizon'+suffix+'.gif' : 'web/poster'+suffix+'.png';
  if (byId('animation').getAttribute('src') !== src) byId('animation').src = src;
}
window.addEventListener('deepsleepthemechange', showAnimation);
showAnimation();
byId('play').onclick = () => {
  const play = byId('play').getAttribute('aria-pressed') !== 'true';
  byId('play').setAttribute('aria-pressed',String(play));
  showAnimation();
  set('play',play ? say('Stop □','停止 □') : say('Play ▷','播放 ▷'));
};
const params = new URLSearchParams(location.search);
for (const input of sliders) {
  if (input.id === 'upgrade') input.max = +byId('years').value-.25;
  if (input.id === 'sprint') input.max = byId('years').value;
  if (params.has(input.id) && Number.isFinite(Number(params.get(input.id)))) {
    input.value = params.get(input.id);
  }
}
render();
