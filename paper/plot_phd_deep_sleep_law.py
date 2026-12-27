#!/usr/bin/env python3
"""
Generate the vector PDF and 600 dpi PNG figures for The DeepSleep Theorem.

Usage:
    python plot_phd_deep_sleep_law.py

Outputs (written to ./figures/):
    - fig0_deepsleep_S_x.{pdf,png}
    - fig1_deep_sleep_and_phase.{pdf,png}
    - fig2_extensions_phase_and_control.{pdf,png}
"""

import os
import numpy as np
import matplotlib.pyplot as plt
from scipy.special import lambertw, wrightomega

OUT_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "figures")
os.makedirs(OUT_DIR, exist_ok=True)

INK = "#142e32"
TEAL = "#00685e"
RED = "#bd452b"
BLUE = "#42668f"
GOLD = "#996412"
GREY = "#607674"

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "mathtext.fontset": "dejavusans",
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.size": 11,
    "text.color": INK,
    "axes.labelcolor": INK,
    "axes.edgecolor": INK,
    "axes.linewidth": 0.75,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "xtick.color": INK,
    "ytick.color": INK,
    "xtick.labelsize": 10,
    "ytick.labelsize": 10,
    "lines.linewidth": 1.65,
    "legend.frameon": False,
})


def save_fig(fig, stem, dpi=600):
    """Write a vector PDF and a 600-DPI PNG at the same physical size."""
    pdf_path = os.path.join(OUT_DIR, f"{stem}.pdf")
    png_path = os.path.join(OUT_DIR, f"{stem}.png")
    fig.savefig(pdf_path, metadata={"CreationDate": None})
    fig.savefig(png_path, dpi=dpi)
    plt.close(fig)
    print(f"Saved: {pdf_path} and {png_path}")


# =============================================================================
# Helper analytical functions
# =============================================================================
def S(x):
    """DeepSleep function on x > 0. The canonical model uses integers x >= 2."""
    return np.expm1(-1.0) / np.expm1(-np.asarray(x, dtype=float))


def f_general(x, T2, k=1.0):
    """Generalized output ratio f(x; T2, k) with beta/alpha = 1."""
    r = np.log(2.0) / T2
    return np.expm1(-r * k) / np.expm1(-r * x)


def crit_ability_ratio(T2, x, k=1.0):
    """Overtaking threshold (beta/alpha)_crit for W_b = W_a."""
    return 1.0 / f_general(x, T2, k)


def f_inflation(x_val, lam_over_r, r_val=1.0, k_val=1.0):
    """Frontier-adjusted output ratio V_b / V_a under inflation rate lambda."""
    re = r_val * (1.0 - np.asarray(lam_over_r))
    if np.isinf(x_val):
        return -np.expm1(-np.maximum(re, 0.0) * k_val)
    out = np.empty_like(re, dtype=float)
    small = re == 0.0
    out[small] = k_val / x_val
    nz = ~small
    out[nz] = np.expm1(-re[nz] * k_val) / np.expm1(-re[nz] * x_val)
    return out


def f_dynamic_linear(x_arr, g_val, delta_val=0.0, r_val=1.0, k_val=1.0):
    """Output ratio under linear human learning (slope g) and sleep rust (delta)."""
    Wa = (1.0 + g_val * x_arr - g_val / r_val) * np.exp(r_val * x_arr) - (1.0 - g_val / r_val)
    Wb = np.exp(-delta_val * (x_arr - k_val)) * (
        (1.0 + g_val * k_val - g_val / r_val) * np.exp(r_val * x_arr)
        - (1.0 - g_val / r_val) * np.exp(r_val * (x_arr - k_val))
    )
    return Wb / Wa


def f_dynamic_saturating(x_arr, M=2.0, lam_L=0.4, r_val=1.0, k_val=1.0):
    """Output ratio under bounded saturating skill u(s) = 1 + M*(1 - exp(-lam_L*s))."""
    def I_u(L):
        t1 = (1.0 + M) * np.expm1(r_val * L) / r_val
        if r_val == lam_L:
            t2 = M * L
        else:
            t2 = M * np.expm1((r_val - lam_L) * L) / (r_val - lam_L)
        return t1 - t2

    return np.exp(r_val * (x_arr - k_val)) * I_u(k_val) / I_u(x_arr)


def optimal_stealth_tau(x_val, r_eff, g_val):
    """Exact Lambert-W solution for optimal stealth training duration tau*."""
    if g_val == 0:
        return 0.0
    if r_eff == 0.0:
        return max(0.0, 0.5 * (x_val - 1.0 / g_val))
    g_crit = r_eff / np.expm1(r_eff * x_val)
    if g_val <= g_crit:
        return 0.0
    if abs(r_eff * x_val) < 1e-5:
        # The W expression subtracts nearly equal quantities in this limit.
        lo, hi = 0.0, x_val
        for _ in range(60):
            mid = (lo + hi) / 2
            if g_val * np.expm1(r_eff * (x_val - mid)) / r_eff > 1 + g_val * mid:
                lo = mid
            else:
                hi = mid
        return (lo + hi) / 2
    C = 1.0 + r_eff * (x_val + 1.0 / g_val)
    w = np.real(lambertw(np.exp(C))) if C < 500.0 else wrightomega(C)
    k_star = (C - w) / r_eff
    return max(0.0, x_val - k_star)


# The same duration always has the same colour and dash pattern.
DURATIONS = [
    (2, GOLD, (0, (4, 2))),
    (3, BLUE, (0, (5, 1.5, 1.5, 1.5))),
    (4, TEAL, "-"),
    (5, "#704899", (0, (2, 1.4))),
    (np.inf, RED, "-"),
]


def panel(ax, letter, quantity):
    """Place the response variable above the axes to leave room for data."""
    ax.set_title(rf"$\mathbf{{({letter})}}$  {quantity}", loc="left", pad=8, fontsize=12)


def percent_axis(ax, upper=1):
    ticks = np.arange(0, upper + 0.01, 0.25)
    ax.set_yticks(ticks, [f"{v:.0%}" for v in ticks])


def make_fig0():
    fig, ax = plt.subplots(figsize=(6.6, 3.35))
    fig.subplots_adjust(left=0.15, right=0.97, bottom=0.18, top=0.97)
    floor = 1 - np.exp(-1)
    extension = np.linspace(0.01, 2, 500)
    duration = np.linspace(2, 7, 1000)
    ax.plot(extension, S(extension), color=GREY, lw=1.4, ls="--")
    ax.axvline(2, color="#b6c3c6", lw=1, ls=":", zorder=0)
    ax.text(2.12, 1.054, r"$x\geq 2$", va="center", color=TEAL)
    ax.axhline(floor, color=RED, lw=1.4, ls=(0, (4, 3)), zorder=1)
    ax.text(6.94, floor - 0.018, r"$1-e^{-1}\ \approx\ \mathbf{63.21\%}$",
            color=RED, ha="right", va="top", fontsize=12)
    ax.plot(duration, S(duration), color=TEAL, lw=2.1)
    for x, _, _ in DURATIONS[:-1]:
        y = S(x)
        ax.scatter(x, y, color=TEAL, s=34, edgecolor="white", lw=0.8, zorder=4)
        ax.annotate(f"{y:.2%}", (x, y), xytext=(23 if x == 2 else 0, 10), textcoords="offset points",
                    ha="center", va="bottom", fontsize=10, color=INK)
    ticks = [0.6, 0.7, 0.8, 0.9, 1.0, 1.1]
    ax.set(xlim=(0, 7), ylim=(0.55, 1.11), xticks=np.arange(1, 8),
           xlabel=r"$x$ (yr)", ylabel=r"$\mathcal{S}(x)$")
    ax.yaxis.label.set_math_fontfamily("cm")
    ax.set_yticks(ticks, [f"{v:.0%}" for v in ticks])
    save_fig(fig, "fig0_deepsleep_S_x")


def make_fig1():
    fig, (left, right) = plt.subplots(1, 2, figsize=(8.4, 3.35))
    fig.subplots_adjust(left=0.08, right=0.93, wspace=0.35, bottom=0.21, top=0.85)
    panel(left, "a", r"$W_b/W_a$")
    x = np.linspace(1, 8, 500)
    left.text(1.03, 0.95, r"$T_2$ (yr)", transform=left.transAxes, fontsize=10)
    for doubling, label, color, style in [
        (0.5, r"$0.5$", BLUE, "--"),
        (np.log(2), r"$\ln 2$", TEAL, "-"),
        (1, r"$1$", GOLD, "-."),
        (2, r"$2$", RED, "-"),
        (np.inf, r"$\infty$", GREY, ":"),
    ]:
        ratio = 1 / x if np.isinf(doubling) else f_general(x, doubling)
        left.plot(x, ratio, color=color, ls=style)
        left.text(8.2, ratio[-1], label, color=color, va="center")
    left.set(xlim=(1, 8), ylim=(0, 1.02), xticks=np.arange(1, 9), xlabel=r"$x$ (yr)")
    percent_axis(left)

    panel(right, "b", r"$(\beta/\alpha)_{\mathrm{crit}}$")
    doubling = np.linspace(0.20, 2.25, 500)
    right.text(1.03, 1.04, r"$x$ (yr)", transform=right.transAxes, fontsize=10)
    for duration, color, style in DURATIONS:
        threshold = crit_ability_ratio(doubling, duration)
        right.plot(doubling, threshold, color=color, ls=style)
        label = r"$\infty$" if np.isinf(duration) else f"${duration}$"
        right.text(2.31, threshold[-1], label, color=color, va="center")
    right.set(xlim=(0.20, 2.25), ylim=(1, 4), yticks=[1, 2, 3, 4],
              xticks=[0.5, 1, 1.5, 2], xlabel=r"$T_2$ (yr)")
    save_fig(fig, "fig1_deep_sleep_and_phase")


def training_grid():
    # Keep all original grid points and resolve the boundary below g = 0.02.
    rates = np.linspace(-0.75, 1.75, 320)
    slopes = np.r_[np.arange(20) / 1000, np.linspace(0.02, 1.50, 320)]
    return rates, slopes


def make_fig2():
    fig, (frontier, learning, training) = plt.subplots(1, 3, figsize=(10.5, 3.25))
    fig.subplots_adjust(left=0.07, right=0.985, wspace=0.4, bottom=0.22, top=0.84)

    panel(frontier, "a", r"$V_b/V_a$")
    inflation = np.linspace(0, 2, 601)
    frontier.axvline(1, color=GREY, ls=":", lw=1)
    for duration, color, style in DURATIONS:
        label = r"$x\to\infty$" if np.isinf(duration) else rf"$x={duration}$"
        frontier.plot(inflation, f_inflation(duration, inflation), color=color, ls=style, label=label)
    frontier.scatter([1, 1], [0.25, 0], s=30, c=[TEAL, RED], edgecolor="white", lw=0.8, zorder=4)
    frontier.set(xlim=(0, 2), ylim=(-0.04, 0.79), xticks=[0, 0.5, 1, 1.5, 2], xlabel=r"$\lambda/r$")
    percent_axis(frontier, 0.75)
    frontier.legend(loc="upper right", fontsize=9, handlelength=1.55,
                    borderaxespad=0, handletextpad=0.45, labelspacing=0.25)

    panel(learning, "b", r"$W_b/W_a$")
    x = np.linspace(1, 10, 500)
    # Direct labels use the parameter values in Table 2.
    for ratio, color, style, label, height in [
        (f_dynamic_linear(x, 0), TEAL, "-", r"$g=0$", 0.69),
        (f_dynamic_saturating(x), BLUE, "--", r"$M=2$", 0.36),
        (f_dynamic_linear(x, 0.25), GOLD, "-.", r"$g=0.25$", 0.26),
        (f_dynamic_linear(x, 0.50), INK, "-", r"$g=0.5$", 0.13),
        (f_dynamic_linear(x, 0.50, 0.20), RED, ":", r"$\delta=0.2$", 0.035),
    ]:
        learning.plot(x, ratio, color=color, ls=style)
        learning.text(10.24, height, label, color=color, va="center", fontsize=10)
    learning.set(xlim=(1, 10), ylim=(0, 1.02), xticks=[1, 2, 3, 4, 5, 7, 10], xlabel=r"$x$ (yr)")
    percent_axis(learning)
    learning.set_position(learning.get_position().shrunk(0.84, 1))

    panel(training, "c", r"$\tau^*/x$")
    rates, slopes = training_grid()
    rate, slope = np.meshgrid(rates, slopes)
    shares = 100 * np.vectorize(optimal_stealth_tau)(4, rate, slope) / 4
    levels = [15, 30, 45, 60, 70]
    contours = training.contour(rate, slope, shares, levels, colors=TEAL, linewidths=1.25)
    training.clabel(contours, fmt="%d%%", fontsize=10, inline_spacing=4,
                    manual=[(-0.4, 0.8), (-0.22, 1.1), (0.28, 0.8), (0.82, 1.1), (1.63, 1.1)])
    # Zero is absent from this fixed 320-point rate grid.
    training.plot(rates, rates / np.expm1(4 * rates), lw=2, color=RED)
    training.text(-0.68, 0.23, r"$g_{\mathrm{crit}}$", color=RED)
    training.set(xlim=(-0.75, 1.75), ylim=(0, 1.50), xticks=[-0.5, 0, 0.5, 1, 1.5],
                 yticks=[0, 0.5, 1, 1.5], xlabel=r"$r_{\mathrm{eff}}$ (yr$^{-1}$)", ylabel=r"$g$ (yr$^{-1}$)")
    save_fig(fig, "fig2_extensions_phase_and_control")


if __name__ == "__main__":
    make_fig0()
    make_fig1()
    make_fig2()
    print("All figures generated successfully.")
