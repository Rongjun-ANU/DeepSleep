"""Reproduce the numerical examples and check the plotting functions.

Run python3 verification/check.py with NumPy, SciPy and Matplotlib installed.
These finite comparisons test the implementation and the printed benchmarks.
"""

import re
import sys
from itertools import product
from math import exp, expm1, floor, inf, log, log1p, pi, sin
from pathlib import Path

import numpy as np
from numpy.testing import assert_allclose, assert_array_equal
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import lambertw

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "paper"))
import plot_phd_deep_sleep_law as plots


def check(actual, expected, tolerance=1e-12):
    assert_allclose(actual, expected, rtol=0, atol=tolerance, equal_nan=False)


def output(start, end, rate=1, skill=lambda age: 1):
    """Integrate directly, measuring skill age from the start of active work."""
    return quad(lambda t: exp(rate * t) * skill(t - start), start, end)[0]


def check_editions(shares, training_rows):
    paper = Path(__file__).resolve().parents[1] / "paper"
    texts = [(paper / name).read_text(encoding="utf-8")
             for name in ("DeepSleep.md", "DeepSleep_CN.md")]
    displays = [re.findall(r"\$\$(.*?)\$\$", s, re.S) for s in texts]
    if displays[0] != displays[1] or len(displays[0]) < 40:
        raise AssertionError("English and Chinese display equations differ")
    numbers = re.findall(r"\\tag\{(\d+)\}", "".join(displays[0]))
    assert_array_equal(list(map(int, numbers)), np.arange(1, 23))
    notation = [re.findall(r"^\| (\$.+?\$) \| [^|]+ \| ([\d–]+) \|$", s, re.M)
                for s in texts]
    if notation[0] != notation[1] or len(notation[0]) < 37:
        raise AssertionError("Check the symbols and sections of Table 4")
    for text in texts:
        # Read the primary output percentages in Tables 1 and 2 and the
        # three numerical columns of Table 3 directly from both editions.
        percentages = re.findall(r"^\| [^|\n]+ \| (?:[^|\n]+ \| )?([\d.]+)% \|", text, re.M)
        check(np.asarray(percentages, dtype=float), np.round(100 * shares, 2))
        data = re.findall(r"^\| ([\d.]+) \| ([\d.]+) \| ([\d.]+) \|$", text, re.M)
        check(np.asarray(data, dtype=float), np.round(training_rows, 6))
    sources = (paper.parent / "REFERENCES.md").read_text(encoding="utf-8")
    refs = [re.findall(r"^(\d+)\. .+?\]\((https://[^)]+)\)", s, re.M)
            for s in [*texts, sources]]
    if refs[0] != refs[1] or refs[0] != refs[2] or len({url for _, url in refs[0]}) != 17:
        raise AssertionError("Check the ordered list of sources")
    assert_array_equal([int(n) for n, _ in refs[0]], np.arange(1, 18))
    print(f"Bilingual checks passed for {len(displays[0])} displays, Tables 1–3, "
          f"{len(notation[0])} notation rows and {len(refs[0])} reference links.")


def check_rolling_growth():
    # The oscillation repeats every k units. The optional trend makes the
    # shifted growth inequality strict, even if productivity sometimes falls.
    for x, k, r in [(1, 1, 1), (4, 1, 1), (5, 1, 1), (4.25, 0.75, 0.3)]:
        for trend in (0, 0.15):
            def productivity(t):
                return exp(r * t) * (1 + 0.5 * sin(2 * pi * t / k)) * (1 + trend * t)

            total = quad(productivity, 0, x)[0]
            head = quad(productivity, 0, k)[0] / total
            share = quad(productivity, x - k, x)[0] / total
            bound = -expm1(-r * k)
            gap = share - bound - exp(-r * k) * head
            if share <= bound:
                raise AssertionError("Positive head term must give a strict lower bound")
            if trend == 0 or x == k:
                check(gap, 0)
            elif gap <= 0:
                raise AssertionError("Expected strict improvement from the trend")

    # At integer horizons annual jumps and continuous growth yield the same 𝒮.
    years = np.arange(2, 6)
    work = np.array([quad(lambda t: exp(floor(t)), j, j + 1)[0] for j in range(5)])
    check(work[1:] / np.cumsum(work)[1:], plots.S(years))

    # One observed e-fold over the last year alone is insufficient.
    def late_rise(t):
        return 1 + expm1(1) * max(0, t - 3)**3

    check(late_rise(4) / late_rise(3), exp(1))
    share = quad(late_rise, 3, 4)[0] / quad(late_rise, 0, 4)[0]
    check(share, (1 + expm1(1) / 4) / (4 + expm1(1) / 4))
    check(round(100 * share, 2), 32.27)
    print("Rolling growth passed for eight uneven paths, annual jumps and the 32.27% example.")


def check_skill_windows():
    # Sample the bounded and unbounded cases. Finite samples cannot prove a limit.
    r, k = 1.3, 0.75
    for skill, ceiling in [(lambda t: 1.0, 1), (lambda t: 3 - 2 * exp(-0.7 * t), 3),
                           (lambda t: 1 + 0.5 * t, inf), (lambda t: 1 + log1p(t), inf)]:
        def window(length):
            return quad(lambda v: exp(-r * v) * skill(length - v), 0, length)[0]

        sprint = window(k)
        previous = 1.0
        for x in (2, 4, 8, 16, 64):
            denominator = window(x)
            low = skill(x / 2) * output(0, x / 2, -r)
            high = skill(x) * output(0, x, -r)
            if not low - 1e-12 <= denominator <= high + 1e-12:
                raise AssertionError("Weighted skill violates the monotone window bounds")
            ratio = sprint / denominator
            check(ratio, output(x - k, x, r, skill) / output(0, x, r, skill))
            if not 0 < ratio <= previous + 1e-12:
                raise AssertionError("Expected a positive nonincreasing share")
            previous = ratio
        if ceiling < inf:
            check(ratio, r * sprint / ceiling)
    print("Skill windows passed for constant, saturating, linear and logarithmic learning.")


def check_tables():
    years = np.array([2, 3, 4, 5, inf])
    share = plots.f_general(years, log(2))
    threshold = np.array([plots.crit_ability_ratio(log(2), x) for x in years])
    sprint = -np.log1p(-0.5 * (1 - np.exp(-years)))
    assert_array_equal([x for x, _, _ in plots.DURATIONS], years)
    check(plots.S(years), share)
    # 𝒮 is defined for x > 0. Only integer x >= 2 represents the baseline.
    check(plots.S(1), 1)
    floor = 1 - exp(-1)
    values = plots.S(np.arange(2, 33))
    if not (np.all(np.diff(values) < 0) and floor < values[-1] < values[0] < 1):
        raise AssertionError("Expected 1 - exp(-1) < 𝒮(x) < 1 and strict decrease")
    check(values - floor, floor / np.expm1(np.arange(2, 33)))
    check(plots.S(1000), floor)
    print("DeepSleep bound and figure durations 2, 3, 4, 5 and the limit passed.")
    check(share * threshold, 1)
    check(2 * plots.f_general(years, log(2), sprint), 1)
    check(np.round(100 * share, 2), [73.11, 66.52, 64.39, 63.64, 63.21])
    check(np.round(threshold, 3), [1.368, 1.503, 1.553, 1.571, 1.582])
    check(np.round(sprint, 3), [0.566, 0.645, 0.675, 0.686, 0.693])
    check(np.round(12 * sprint, 1), [6.8, 7.7, 8.1, 8.2, 8.3])
    for epoch in (-3, 0, 7):
        for x, ratio in zip(years[:-1], share[:-1]):
            check(output(epoch + x - 1, epoch + x) / output(epoch, epoch + x), ratio)
    for rate in (1e-9, 0.3, 1.4):
        measured = output(2.5, 4, rate) / output(0, 4, rate)
        check(plots.f_general(4, log(2) / rate, 1.5), measured)
        check(plots.crit_ability_ratio(log(2) / rate, 4, 1.5), 1 / measured)

    rows = []
    for g, rust in [(0, 0), (0.25, 0), (0.5, 0), (0.5, 0.2)]:
        def linear(age):
            return 1 + g * age

        ratio = plots.f_dynamic_linear(4, g, rust)
        check(ratio, exp(-3 * rust) * output(3, 4, skill=linear) / output(0, 4, skill=linear))
        rows.append(ratio)
    rows.append(plots.f_dynamic_saturating(4))
    check(np.round(100 * np.array(rows), 2), [64.39, 41.70, 32.76, 17.98, 38.07])
    for learning_rate in (0.4, 1 - 1e-9, 1, 1 + 1e-9, 1.2):
        def bounded(age):
            return 1 + 2 * (1 - exp(-learning_rate * age))

        check(plots.f_dynamic_saturating(4, lam_L=learning_rate),
              output(3, 4, skill=bounded) / output(0, 4, skill=bounded))
        plateau = output(-1, 0, skill=bounded) / 3
        check(plots.f_dynamic_saturating(100, lam_L=learning_rate), plateau)
        if learning_rate == 0.4:
            check(round(100 * plateau, 2), 29.61)
        if learning_rate == 1:
            check(plateau, 1 - exp(-1) - 2 * exp(-1) / 3)
    print("Tables 1 and 2 passed, including epoch shifts, rust and equal growth rates.")
    return np.concatenate((share, rows))


def check_frontier():
    inflation = np.array([0, 1, 1.5, 2, 1 - 1e-9, 1 + 1e-9])
    ratios = plots.f_inflation(4, inflation)
    check(ratios, [output(3, 4, r) / output(0, 4, r) for r in 1 - inflation])
    for value, ratio in zip(inflation, ratios):
        check(plots.f_inflation(4, float(value)), ratio)
    check(np.round(100 * ratios[:4], 1), [64.4, 25, 10.2, 3.2])
    check(plots.f_inflation(inf, inflation[:4]), [1 - exp(-1), 0, 0, 0])
    print("Red Queen examples and long-horizon values passed.")


def check_training():
    # Solve the derivative condition by quadrature, including the C = 1011 case.
    for x, rate, g in [(4, 1, 0.5), (4, -0.5, 1), (4, 1, 0.01), (4, 1, 0.02),
                       (4, 0, 0.25), (4, 0, 0.5), (4, -1e-9, 0.5),
                       (4, 1e-9, 0.5), (10, 1, 0.001)]:
        def derivative_sign(t):
            return g * output(0, x - t, rate) - (1 + g * t)

        expected = brentq(derivative_sign, 0, x, xtol=1e-14) if derivative_sign(0) > 0 else 0
        check(plots.optimal_stealth_tau(x, rate, g), expected)
    for rate, printed in [(-0.5, 0.5783), (1, 0.0187)]:
        threshold = rate / np.expm1(4 * rate)
        check(round(threshold, 4), printed)
        check(plots.optimal_stealth_tau(4, rate, threshold), 0)
    switch = plots.optimal_stealth_tau(4, -0.5, 1)
    value = (1 + switch) * output(switch, 4, -0.5) / output(0, 4, -0.5)
    check([round(switch, 3), round(100 * (value - 1), 1)], [0.629, 12.1])
    tau = plots.optimal_stealth_tau(4, 1, 0.5)
    static = output(0, 4)
    training = (1 + 0.5 * tau) * output(tau, 4) / static
    learning = output(0, 4, skill=lambda t: 1 + 0.5 * t) / static
    check([tau, training, learning], [2.327178301, 1.790236800, 2.537314721], 5e-10)
    if not learning > training > 1:
        raise AssertionError("Expected continuous learning > optimal switch > static output")
    print(f"Training passed. Switch at {tau:.6f} years. Relative to static output, "
          f"training gives {training:.6f} and continuous learning gives {learning:.6f}.")


def check_allocation():
    """Compare each two-rate optimum to the same researcher's immediate work."""
    x = 4
    schedules = np.array(list(product((0, 0.5, 1), repeat=6)))
    edges = np.linspace(0, x, schedules.shape[1] + 1)
    step = np.diff(edges)
    # Cumulative training at the beginning of each interval.
    history = np.cumsum(step * schedules, axis=1) - step * schedules
    table = []
    batches = 0
    for s in (-1, -0.5, 0, 0.25, 1):
        def window(length):
            return expm1(s * length) / s if s else length

        # Integrate the three basis functions once per interval. The skill is
        # affine on each piece, even for schedules that switch repeatedly.
        mass, age, future = np.array([
            (output(left, right, s), output(left, right, s, lambda v: v),
             quad(lambda t: exp(s * t) * window(x - t), left, right)[0])
            for left, right in zip(edges, edges[1:])
        ]).T
        critical = 1 / window(x)
        check(critical * output(0, x, s), 1)
        slopes = [(1.5, 0.3), (0.25, 0.5), (critical, 0)]
        work_slopes = [0, 0.25, 0.5]
        if s == 1:
            check(0.5 - critical, 0.4813426396, 5e-11)
            work_slopes = [0, 0.25, 0.48, 0.49, 0.5]
        slopes.extend((0.5, b) for b in work_slopes)
        for a, b in slopes:
            batches += 1
            delta = a - b

            def marginal(t):
                return delta * output(0, x - t, s) - 1 - a * t

            tau = 0
            if delta > critical:
                tau = brentq(marginal, 0, x, xtol=1e-14)
                if s == 0:
                    closed = (delta * x - 1) / (2 * a - b)
                else:
                    q = delta / a
                    C = q + s * (x + 1 / a)
                    closed = (lambertw(q * exp(C)).real - q) / s - 1 / a
                check(tau, closed)
            elif marginal(0) > 1e-12:
                raise AssertionError("Immediate work has a positive training margin")
            if b == 0:
                check(tau, plots.optimal_stealth_tau(x, s, a))

            baseline = output(0, x, s, lambda t: 1 + b * t)
            best = output(tau, x, s, lambda v: 1 + a * tau + b * v)
            upper = quad(lambda t: exp(s * t) * (delta * window(x - t) - 1 - a * t),
                         0, tau)[0]
            check(best - baseline, upper)
            if s == 1 and a == 0.5:
                table.append([b, tau, best / baseline])

            # Direct output and the Fubini expression for the gain relative
            # to pure work. Compare both against the attained global bound.
            start_skill = 1 + b * edges[:-1] + delta * history
            integrated = start_skill * mass + (b + delta * schedules) * age
            direct = np.sum((1 - schedules) * integrated, axis=1)
            gain = np.sum(schedules * (delta * future - integrated), axis=1)
            check(direct - baseline, gain)
            # Also test a continuously varying share h(t) = t/x, H(t) = t²/(2x).
            def skill(t):
                return 1 + b * t + delta * t**2 / (2 * x)

            ramp = output(0, x, s, lambda t: (1 - t / x) * skill(t))
            ramp_gain = output(0, x, s, lambda t: t / x * (delta * window(x - t) - skill(t)))
            check(ramp - baseline, ramp_gain)
            if max(np.max(gain), ramp_gain) > upper + 1e-12:
                raise AssertionError("A fractional schedule violates the upper bound")

    check(np.array(table)[:, 1:], [
        [2.327178301, 1.790236800], [1.839169784, 1.161924685],
        [0.045916059, 1.000012577], [0, 1], [0, 1],
    ], 5e-10)
    print(f"Two-rate checks passed for {batches} parameter sets, each with "
          f"{len(schedules)} piecewise schedules and one continuous ramp.")
    return table


def check_grid():
    # Figure 3c. Bisection uses the derivative directly, without Lambert W.
    rate_axis, slope_axis = plots.training_grid()
    assert_array_equal(rate_axis, np.linspace(-0.75, 1.75, 320))
    assert_array_equal(slope_axis[20:], np.linspace(0.02, 1.5, 320))
    assert_array_equal(slope_axis[:20], np.arange(20) / 1000)
    rates, slopes = np.meshgrid(rate_axis, slope_axis)
    actual = np.vectorize(plots.optimal_stealth_tau)(4, rates, slopes)
    left = np.zeros_like(rates)
    right = np.full_like(rates, 4)
    for _ in range(60):
        mid = (left + right) / 2
        increasing = slopes * np.expm1(rates * (4 - mid)) / rates > 1 + slopes * mid
        left = np.where(increasing, mid, left)
        right = np.where(increasing, right, mid)
    check(actual, left)
    assert_array_equal(actual == 0, left == 0)
    print(f"Figure 3c passed for {actual.size:,} cells, {np.sum(actual == 0):,} at zero. "
          f"Maximum absolute switch error {np.max(np.abs(actual - left)):.3e} years.")


if __name__ == "__main__":
    shares = check_tables()
    training_rows = check_allocation()
    check_editions(shares, training_rows)
    check_rolling_growth()
    check_skill_windows()
    check_frontier()
    check_training()
    check_grid()
