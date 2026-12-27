// Exact integrals for the displayed model. Time in years, rates in inverse years.
const DeepSleep = (() => {
  const integral = (rate, length) => rate === 0 ? length : Math.expm1(rate * length) / rate;
  const share = (x, k, net) => integral(-net, k) / integral(-net, x);
  const floor = (k, net) => net > 0 ? -Math.expm1(-net * k) : 0;
  function training(x, net, a, b = 0) {
    // The sliders specify hundredths. Subtract the integer counts first to preserve
    // equality at the threshold (e.g. 0.55 - 0.30 = 0.25 at x=4 and net=0).
    const hundredths = v => Math.round(v * 100);
    const gap = [a,b].every(v => hundredths(v) / 100 === v)
      ? (hundredths(a) - hundredths(b)) / 100 : a - b;
    const threshold = 1 / integral(net, x);
    let lo = 0, hi = x;
    // Solve gap * integral(net, x-time) = 1 + a*time on the strict interior.
    if (net === 0 && gap > threshold) lo = (gap*x - 1) / (a + gap);
    else if (gap > threshold) {
      for (let n = 0; n < 60; n++) {
        const mid = (lo + hi) / 2;
        if (gap * integral(net, x - mid) > 1 + a * mid) lo = mid;
        else hi = mid;
      }
    }
    // Both policies learn while working at b, including the immediate-work baseline.
    const baseline = 1 + b * meanTime(x, net);
    const value = t => share(x, x-t, net) * (1 + a*t + b*meanTime(x-t,net)) / baseline;
    return {threshold, gap, time: lo, gain: value(lo), value};
  }
  // Exact normalized value of a schedule with equal-length blocks and constant
  // training fraction within each block. Intermediate skill carries across blocks.
  function schedule(x, net, a, b, fractions) {
    const width = x / fractions.length;
    let skill = 1, total = 0;
    for (const [i,h] of fractions.entries()) {
      const slope = h*a + (1-h)*b;
      total += (1-h) * Math.exp(net*i*width) * (skill + slope*meanTime(width,net));
      skill += slope*width;
    }
    return total * integral(net,width) / integral(net,x) / (1 + b*meanTime(x,net));
  }
  function meanTime(x, net) {
    const z = net * x;
    if (Math.abs(z) < 0.001) return x * (0.5 + z / 12 - z ** 3 / 720);
    return x / -Math.expm1(-z) - 1 / net;
  }
  const learning = (x, k, rate, g, rust) => Math.exp(-rust * (x - k)) * share(x, k, rate)
      * (1 + g * meanTime(k, rate)) / (1 + g * meanTime(x, rate));
  // A single shared upgrade ramps up over a quarter year. Its nondecreasing
  // multiplier guarantees P(t+1) >= e P(t), even while progress is uneven.
  function upgrade(x, start, factor) {
    const multiplier = t => 1 + (factor-1) * Math.min(1,Math.max(0,4*(t-start)));
    const rate = t => Math.exp(t)*multiplier(t);
    function total(t) {
      const d = Math.min(.25,Math.max(0,t-start));
      return integral(1,Math.min(t,start))
        + Math.exp(start) * integral(1,d) * (1 + 4*(factor-1)*meanTime(d,1))
        + Math.exp(start+.25) * factor * integral(1,Math.max(0,t-start-.25));
    }
    return {rate, share:1 - total(x-1)/total(x)};
  }
  // No discount or decay, r=k=1. Skill 2-exp(-g*t) starts at 1 with slope g.
  // Normalize work to the frontier at the deadline, so total(L) tends to 2.
  function skills(x, g) {
    const total = L => 2 * integral(-1,L) - Math.exp(-L) * integral(1-g,L);
    return {bounded:total(1)/total(x), limit:total(1)/2, linear:learning(x,1,1,g,0)};
  }
  return {integral, share, floor, training, schedule, meanTime, learning, upgrade, skills};
})();
if (typeof module !== 'undefined') module.exports = DeepSleep;
