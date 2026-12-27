# DeepSleep in Lean 4 and Mathlib · 大睡觉定理的形式化证明

**Lean proof completed on 27 December 2026** · **Lean 形式化证明于 2026 年 12 月 27 日完成**

**A final year of work guarantees at least 63.21%** of a full-time peer's cumulative output under the assumptions of Theorem 1.1. [Headline.lean](DeepSleep/Headline.lean) starts with the integrals of $e^t$ on the two calendar intervals. The students have equal fixed skill, share every upgrade and finish together. For every integer duration $m\ge2$,

$$
\frac{6321}{10000}<1-e^{-1}
<\frac{\int_{n+m-1}^{n+m}e^t\,dt}{\int_n^{n+m}e^t\,dt}
=\mathcal{S}(m)=\frac{1-e^{-1}}{1-e^{-m}}<1.
$$

**只工作最后一年，仍能保证至少 63.21% 的累计产出。** 定理 1.1 假定两人能力相同且固定，共享每次技术升级，并在同一时刻毕业。`final_year_share` 直接从两个时间区间上的产出积分证明上式，适用于所有整数年限 $m\ge2$。

[Output.lean](DeepSleep/Output.lean) allows any common positive ability and scale. `deepsleep_isGLB` proves that $1-e^{-1}$ is the greatest lower bound even on integer durations. No finite duration attains it. The exact rational upper bound $1-e^{-1}<12643/20000$ certifies the rounding. `table_shares` proves that the four points in Figure 1 round to 73.11%, 66.52%, 64.39% and 63.64%.

`deepsleep_isGLB` 证明即便只取整数年限，$1-e^{-1}$ 仍是最大下界，任何有限年限都达不到它。精确上界 $12643/20000$ 与上式共同验证 63.21% 的舍入。`table_shares` 还验证了图 1 中四个标记点的百分比。

## From the paper to the proofs · 论文与证明对照

Import [DeepSleep](DeepSleep.lean). The real statements live in `DeepSleep.RealModel`. In Lean, `𝒮` denotes the real DeepSleep function `E.S`. 论文中的 $\mathcal{S}(x)$ 在 Lean 中写作 `𝒮 x`。 The table gives entry points into the [English](../paper/DeepSleep.md) and [Chinese](../paper/DeepSleep_CN.md) results.

| Paper | Lean entry points | What the proof derives · 证明内容 |
| --- | --- | --- |
| 1.1–1.2 | [`final_year_share`, `S_strictAnti`, `S_tendsto`](DeepSleep/Headline.lean), [`deepsleep_theorem`, `deepsleep_isGLB`](DeepSleep/Output.lean) | Actual outputs, strict decrease, limit and sharpness. 实际产出积分、严格递减性、极限及最优下界。 |
| 1.2 | [`S_gap`, `S_coth`, `S_pole`, `S_derivative`, `S_primitive`, `S_inverse`](DeepSleep/Static.lean) | Exact gap, hyperbolic form, behaviour near zero, calculus and inverse on $x>0$. 精确差值、双曲函数形式、零点附近的渐近行为、微积分与反函数。 |
| Theorem 1.2 | [`rolling_shift`, `rolling_guarantee`, `rolling_isGLB`, `staircase_guarantee`, `endpoint_counterexample`](DeepSleep/Rolling.lean) | Translate a positive locally integrable path, retain the finite correction and prove sharpness. The endpoint counterexample rounds to 32.27%. 对正的局部可积生产率作平移，推出有限期修正项并证明下界最优。只检查最后一对日期时，反例的占比为 32.27%。 |
| 2 | [`output_eq`, `output_ratio`, `output_overtaking`, `output_limit`](DeepSleep/Output.lean), [`doubling_formula`, `break_even_minimum`, `canonical_at_threshold`, `effort_limit`](DeepSleep/Static.lean) | Integrate with arbitrary start time, ability and signed rate. Derive the feasible sprint and threshold, including the limiting tie. 对任意入学时间、能力及正负增长率积分，推导最短可行冲刺、追平条件与单位时间产出极限。 |
| 3 | [`discounted_output`](DeepSleep/Output.lean), [`finite_share_analytic`, `redQueen_limit`, `redQueen_not_differentiable`, `early_bird_decay`](DeepSleep/Static.lean) | Discounting changes the rate to $r-\lambda$. Finite ratios are analytic at zero growth. The limiting curve has distinct one-sided derivatives. 折现得到净增长率，有限期比值在零增长处解析，极限曲线的左右导数不同。 |
| Proposition 4.1 | [`linear_work_full`, `linear_work_sprint`, `linear_output_ratio_tendsto_one`, `saturating_share_limit`, `saturationKernel_removable`](DeepSleep/Examples.lean) | Equations (14)–(19), the linear asymptotic coefficient, both saturation formulas and strict loss at positive learning amplitude. 线性学习渐近系数、饱和学习的两种公式、等率极限及严格损失。 |
| Theorem 4.2 | [`skill_ratio_eq`, `B_estimates`, `bounded_skill_criterion`, `positive_share_iff_finite_skill_limit`, `skill_ratio_decay`](DeepSleep/Skill.lean) | Integrability, change of variables, bounded and unbounded limits, the equivalence and positive decay. 可积性、换元、有界和无界两种极限、充要条件与正衰退率的影响。 |
| Theorem 5.1 | [`W_spec`, `W_unique`, `trainingValue_deriv`, `training_shape`, `training_optimal`, `learner_dominates`](DeepSleep/Training.lean) | Construct the needed Lambert branch, differentiate the objective, solve the switch and compare with continuous learning. 构造所需的 Lambert 分支，对目标函数求导，求解最优切换，并与全程边做边学比较。 |
| Theorem 5.2 | [`Admissible`, `H`, `J`](DeepSleep/ControlDefs.lean), [`H_bounds`, `H_block`](DeepSleep/Paths.lean), [`training_triangle`, `gain_eq`, `level_eq`](DeepSleep/ControlIntegrals.lean) | Admissibility, absolute continuity, integration by parts, gain identity and substitution along cumulative training. 可行性、绝对连续性、分部积分、收益恒等式及沿累计训练量换元。 |
| Theorem 5.2 | [`gain_certificate`, `block_optimal`, `allocation_theorem`](DeepSleep/Allocation.lean), [`policy_optimal`, `unrestricted_training`](DeepSleep/Policy.lean) | Optimality, uniqueness up to null sets, the explicit date and recovery of 5.1 when $b=0$ and $a>0$. 最优性、几乎处处唯一性、显式切换时间及 $b=0$ 且 $a>0$ 时对定理 5.1 的还原。 |
| 3, 5.2–5.3 | [`ruin_recurrence`, `marginal_strictAnti`, `policy_root_iff`, `plant_correspondence`, `signed_rescaling`](DeepSleep/Connections.lean) | Solve the boundary recurrence, compare marginal gains, prove root uniqueness and verify the state and objective substitutions. 求解边界递推，比较边际收益，证明根的唯一性，验证状态与目标函数变换。 |

## What the hypotheses mean · 前提与适用范围

**Uneven progress.** For $0<k\le x$, $G>1$, assume $P(t+k)\ge G P(t)$ for every $t\in[0,x-k]$. The proof derives $G I(x-k)\le I(x)-I(k)$ by integration. The path $G^{t/k}$ attains equality in the finite bound and proves sharpness of $1-1/G$.

**不均匀增长。** 增长条件必须在每个滚动区间上成立。积分不等式由 Lean 推出。路径 $G^{t/k}$ 使有限期不等式取等号，并说明统一下界 $1-1/G$ 无法提高。

**Learning.** With $r,k,\alpha,\beta,A_0>0$, the common skill profile is positive and nondecreasing on $[0,\infty)$. It may have jumps. Keeping the final $h$ years gives $(1-e^{-rh})u(t)\le rB(L)\le u(L)$ for $L\ge t+h$. This proves the limit using the real supremum or unbounded growth. At zero decay a positive limiting share is equivalent to bounded skill. Any positive multiplicative decay rate sends the share to zero.

**学习。** 共同能力曲线在非负半轴上为正且单调不减，可以有跳跃。只计最后 $h$ 年可得上述夹逼估计。零衰退时，极限占比为正当且仅当能力有界。若睡眠期间的乘性衰退率为正，占比趋于零。

**Allocation.** For $x,u_0>0$, $a,b\ge0$ and any real net rate $s$, `Admissible` requires a function with values in $[0,1]$ on $[0,x]$ and a measurable representative there up to null sets. The code calls $s$ `r`. The normalized objective `J` is the paper's $J[h]/u_0$. `policyValue` places $u_0$ back inside the integral. The proof works in clock time, including intervals with no training. Equality of total rewards forces equality of the controls almost everywhere for Lebesgue measure on $[0,x]$. The switch is positive exactly when $a-b>1/\int_0^x e^{sv}\,dv$.

**时间分配。** 在 $x,u_0>0$、$a,b\ge0$ 和任意实数净增长率下，允许可测的训练比例，也允许在零测集上改变其取值，区间内始终要求取值在 $[0,1]$。代码以 `r` 表示净增长率，以 `J` 表示归一化目标。`policyValue` 把 $u_0$ 放回积分。证明允许累计训练量出现平坦区间，并在原时间轴上推出最优策略几乎处处唯一。阈值处立即工作。

[Core.lean](DeepSleep/Core.lean) isolates algebra over an ordered field. [Base.lean](DeepSleep/Base.lean) verifies the exponential laws for `Real.exp`. [Training.lean](DeepSleep/Training.lean) constructs $W$ on $[0,\infty)$ by the intermediate value theorem and proves uniqueness. Only positive arguments enter the switch formulas. The older abstract integral comparison in `Exponential.allocation_optimal` is independent of the direct proof of `RealModel.allocation_theorem`.

代数引理与实分析证明分层组织。实数模型证明了指数函数所需的全部性质，也证明了切换公式所用的 Lambert 函数存在且唯一。定理 5.2 直接比较可测策略，无需假设抽象积分比较原则。

The literature comparisons use the stated boundary recurrence and model equations. The cited papers, their priority and empirical applicability are outside the formal claims. The numerical checks cover the remaining rounded examples and the figures.

文献比较验证了给定递推关系及模型方程之间的数学联系。文献原文、首创性与实证适用性属于文献和经验研究。其余示例的舍入与绘图由数值程序复核。

## Reproduction · 复核

The [toolchain](lean-toolchain) pins Lean 4.37.1. The [manifest](lake-manifest.json) locks Mathlib v4.37.1 at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and its dependencies. Install Elan and Python 3.10 or later. From the repository root, run

```sh
python3 verification/lean.py --cache --fresh
```

[The check](../verification/lean.py) requests cached dependencies for the imported Mathlib modules. It builds the library, runs [Audit.lean](Audit.lean), checks the public theorem inventory and replays each project module with Lean's kernel. The axiom allowlist is `propext`, `Classical.choice` and `Quot.sound`. The extra `--fresh` pass rechecks the combined library and its transitive imports in an empty environment using the same kernel. It can take several minutes. Omit `--cache` when the pinned packages and their compiled dependencies are present.

使用固定版本的 Lean 与 Mathlib。在项目根目录执行上述命令，按需获取依赖缓存、编译、核对公开定理清单和公理依赖，并逐模块重放证明。`--fresh` 还会在空环境中用同一内核重放整个库和全部传递依赖，耗时较长。已有匹配的依赖及编译缓存时可省略 `--cache`。
