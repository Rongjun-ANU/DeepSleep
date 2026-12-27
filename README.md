# The DeepSleep Theorem · 大睡觉定理

Research Productivity, Human Learning and Optimal Time Allocation under Exponential Technological Progress<br>
指数技术进步下的科研产出、人类学习与最优时间分配

**Rongjun Huang** · Revised working draft · 修订工作稿<br>
Lean proof completed on 27 December 2026 · Lean 形式化证明于 2026 年 12 月 27 日完成

Two students enter the same PhD program. One works from the first day. The other sleeps until the last year. Both have access to every new AI tool. How much of the first student's output can the late starter reproduce?

两名博士生同时入学，一人从第一天开始做研究，另一人睡到最后一年才开工。两人都能随时用上最新的 AI 工具。只做最后一年，能完成全程投入者多少工作？

| | English | 简体中文 |
|---|---|---|
| Interactive guide · 互动演示 | [Try the experiment](https://rongjun-anu.github.io/DeepSleep/) | [在线互动演示](https://rongjun-anu.github.io/DeepSleep/index_CN.html) |
| Paper · 论文 | [English PDF](paper/phd_deep_sleep_law.pdf) | [中文 PDF](paper/DeepSleep_CN.pdf) |
| Reading edition · 阅读版 | [Markdown](paper/DeepSleep.md) | [中文 Markdown](paper/DeepSleep_CN.md) |
| Theorem 1.1 · 定理 1.1 | [Poster](posters/DeepSleep-EN-feed.png) · [Story](posters/DeepSleep-EN-story.png) · [Caption](posters/caption-EN.txt) | [海报](posters/DeepSleep-ZH-feed.png) · [竖版](posters/DeepSleep-ZH-story.png) · [文案](posters/caption-ZH.txt) |
| Print · 打印版 | [Posters and sources](posters/README.md) | [海报与源文件](posters/README.md) |
| Proofs · 证明 | [Lean coverage](lean/README.md) | [形式化范围](lean/README.md) |
| Sources · 文献 | [References](REFERENCES.md) | [文献与假设](REFERENCES.md) |

**[Download the working draft · 下载完整工作稿](https://rongjun-anu.github.io/DeepSleep/downloads/DeepSleep-working-draft.zip)** ([SHA-256](https://rongjun-anu.github.io/DeepSleep/downloads/DeepSleep-working-draft.zip.sha256)) · [Social posters and captions · 海报与文案](https://rongjun-anu.github.io/DeepSleep/downloads/DeepSleep-social.zip) ([SHA-256](https://rongjun-anu.github.io/DeepSleep/downloads/DeepSleep-social.zip.sha256))

To explore offline, extract the working draft and open [index.html](index.html) or [index_CN.html](index_CN.html) in a browser with JavaScript enabled.

下载并解压完整工作稿，用浏览器打开 `index.html` 或 `index_CN.html` 并启用 JavaScript，即可离线操作图表、播放动画。

## The 63.21% guarantee · 至少完成 63.21% 的工作

**Working only in the final year guarantees at least 63.21% of a full-time peer's total output** in the original thought experiment. Take any integer duration $x\ge2$ years, equal fixed skill and shared productivity $e^t$. The **DeepSleep function** gives the output ratio.

$$
\mathcal{S}(x)=
\frac{\displaystyle\int_{n+x-1}^{n+x} e^t\,dt}
     {\displaystyle\int_n^{n+x} e^t\,dt}
=\frac{1-e^{-1}}{1-e^{-x}}.
$$

For each finite duration, $1-e^{-1}<\mathcal{S}(x)<1$. The fraction decreases to $1-e^{-1}$, so no larger lower bound works for every duration. It is **64.39%** for four years and **63.64%** for five. The start date cancels.

**在原始思想实验中，无论学制多长，只在最后一年工作仍能完成全程投入者至少 63.21% 的工作。** 设学制 $x$ 为不小于 2 的整数，两人能力相同且恒定，生产率均按 $e^t$ 增长。大睡觉函数 $\mathcal{S}(x)$ 与入学年份无关。四年制下产出比为 **64.39%**，五年制下为 **63.64%**。每个有限学制的产出比都严格高于 $1-e^{-1}$，随学制延长逐渐趋近这一下界。

![DeepSleep function and its sharp bound for integer durations from two years · 大睡觉函数及其最优下界](paper/figures/fig0_deepsleep_S_x.png)

## When does the guarantee survive? · 何时仍有保证？

**Uneven progress (Theorem 1.2).** If $P(t+k)\ge G P(t)$ for every pair of dates $k$ years apart, for some $G>1$, the final $k$ years account for more than $1-1/G$ under equal fixed ability. Annual jumps by a factor of $e$ preserve the headline bound. A single jump late in the last year need not suffice.

**不均匀的技术进步（定理 1.2）。** 若两人能力相同且恒定，且任意相隔 $k$ 年的两个时点都满足 $P(t+k)\ge G P(t)$，其中 $G>1$，则最后 $k$ 年的产出占比严格大于 $1-1/G$。每年跳升至原来的 $e$ 倍仍能保证 63.21%。仅在最后一年末升级一次则未必能做到。

**Human learning (Theorem 4.2).** With exponential tool growth, a fixed sprint, no skill decay and the same positive nondecreasing skill curve, the limiting share is positive exactly when skill is bounded. Even logarithmic learning eventually drives the ratio to zero. Separately, with fixed skill and a frontier discount $\lambda$, a positive limiting value share requires $r>\lambda$.

**人的学习（定理 4.2）。** 若工具按正指数增长、冲刺期固定、技能不退化，且双方遵循同一条正的非递减学习曲线，则长期占比为正当且仅当能力有上界。即便能力只按对数增长，占比最终也会趋于零。另在能力固定、研究前沿以速率 $\lambda$ 折减价值的模型中，长期价值占比为正要求 $r>\lambda$。

## Should you train first? · 何时值得先训练？

**Theorem 5.2** allows any measurable allocation of time between dedicated training and productive research. Both activities build skill linearly. With no forgetting or terminal skill reward, the optimal policy trains full time first and then works full time. The training block has positive length exactly when

$$
a-b>\left(\int_0^x e^{(r-\lambda)t}\,dt\right)^{-1}.
$$

**定理 5.2** 允许研究者随时调整训练与产出的时间比例。若两种活动都能使技能线性增长，技能不退化且期末技能本身没有额外报酬，最优策略是先全时训练，再全时产出。训练时长为正当且仅当专门训练速率 $a$ 与边做边学速率 $b$ 之差超过上式右侧的阈值。

| Work learning rate $b$ · 边做边学速率 | Training years · 训练年数 | Gain over immediate work · 相对直接工作的增益 |
|---:|---:|---:|
| 0 | 2.327 | 79.02% |
| 0.25 | 1.839 | 16.19% |
| 0.50 | 0 | 0% |

Take $x=4$, $r-\lambda=1$ and $a=0.5$ per year. Each row compares with working from the first day at the **same** rate $b$. These are illustrative calculations. The [source notes](REFERENCES.md) trace the recent-window formula to Egghe (2010) and connect the training question to von Weizsäcker (1967), especially §7(b).

算例取 $x=4$ 年，净增长率每年 1，专门训练速率每年 0.5。每行均与从第一天起就以**相同速率** $b$ 边做边学的研究者比较。数值来自假设参数。[文献说明](REFERENCES.md)介绍了 Egghe（2010）的近期占比公式及 von Weizsäcker（1967）第 7 节 (b) 提出的工作经验问题。

## Verification and use · 复核与使用

- [Reproduction instructions](verification/README.md) cover the integrity check, numerical tests, paper and figure builds, offline guide and Lean replay. [复核说明](verification/README.md)涵盖文件校验、数值检查、论文与插图生成、离线演示及 Lean 重放。
- [Lean 4 and Mathlib](lean/README.md) verify the **63.21%** guarantee from the two work integrals, the sharp bound under rolling growth, the bounded skill criterion and the unique optimal allocation among measurable schedules, up to changes on null sets. [Lean 4 与 Mathlib 证明](lean/README.md)从产出积分出发，验证 **63.21%** 的保证、滚动增长下的最优下界、能力有界判据，以及可测策略中几乎处处唯一的最优时间分配。
- [CITATION.cff](CITATION.cff) · [BibTeX](CITATION.bib)

## Contributions · 工作分工

Rongjun Huang proposed the Deep Sleep thought experiment, the original function and the individual ability multipliers. Gemini helped develop the extensions and prepare the initial manuscript and figures. Codex reviewed the mathematics and literature, helped develop the generalizations and the allocation theorem, prepared the bilingual editions and interactive guides, simplified the figures and developed the numerical checks and Lean proofs.

Rongjun Huang 提出了大睡觉思想实验、原始函数和个人能力乘数。Gemini 协助拓展模型并制作初稿和插图。Codex 复核推导与文献，协助推导推广结果与时间分配定理，制作双语版本与互动演示，精简插图，并编写数值检验和 Lean 证明。
