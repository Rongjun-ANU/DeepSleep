# Sources and assumptions · 文献与假设

The numbering follows both editions. **The 63.21% guarantee** applies the recent-window fraction in [10] to the final year of a PhD with shared productivity $e^t$ throughout. Both researchers have equal, fixed skill. Theorem 1.2 gives a sufficient condition for uneven progress over every rolling interval. Theorem 4.2 examines whether a positive limit survives when skill grows. Section 5 first optimizes a single switch, then allows any measurable allocation of time between training and production.

文献编号与中英文正文一致。将文献 [10] 的近期占比公式用于博士生的最后一年，便得到**至少完成 63.21% 的工作**这一结论。这里假设两人的能力相同且恒定，整个学制内共享的生产率均按 $e^t$ 增长。定理 1.2 说明，增长即便不均匀，只要每个滚动区间内的增长倍数都达标，仍能保证相应的下界。定理 4.2 讨论能力增长时长期占比何时仍为正。第 5 节先求一次切换的最优时刻，再允许按任意可测比例分配训练和产出时间。

The comparisons below give the parameter substitutions used in DeepSleep. Different mechanisms can produce identical formulas. The numerical rates are model inputs. We make no claim of mathematical priority.

下文列出本文比较不同模型所用的变量替换。不同领域的模型即使公式相同，背后的机制也可以不同。算例中的速率均为假设值。本文不主张这些数学结果的首创权。

1. A. Kennedy (2006). [Interstellar travel: The wait calculation and the incentive trap of progress](https://gwern.net/doc/statistics/decision/2006-kennedy.pdf). *Journal of the British Interplanetary Society* **59**, 239–246. The wait calculation motivates the late-start question. An earlier ship is launched with earlier propulsion technology. Both researchers in §1 can adopt every upgrade. The [NASA SciX record](https://scixplorer.org/abs/2006JBIS...59..239K/abstract?ads_compat=1&fromADS=true) supplies the final page range for the manuscript linked above.

   “等待计算”启发了晚出发能否追赶的问题。飞船出发时使用当时的技术，本文的两名学生则随时可以使用新工具。期刊页码见 NASA SciX。

2. R. Heller (2017). [Relativistic generalization of the incentive trap of interstellar travel with application to Breakthrough Starshot](https://doi.org/10.1093/mnras/stx1493). *Monthly Notices of the Royal Astronomical Society* **470**, 3664–3671. Heller minimizes waiting time plus travel time. DeepSleep fixes the deadline and compares cumulative output. [Open manuscript, version 2](https://arxiv.org/abs/1705.01481v2).

   Heller 求等待与航行总时长的最小值。本文给定共同的截止日期，比较双方的累积产出。

3. C. Gottbrath, J. Bailin, C. Meakin, T. Thompson and J. J. Charfman (1999). [The effects of Moore’s law and slacking on large computations](https://arxiv.org/abs/astro-ph/9912202). Preprint, arXiv:astro-ph/9912202. The [calculation on pp. 2–4](https://arxiv.org/pdf/astro-ph/9912202#page=2) holds the task size fixed and considers when to buy a computer. Both students in §1 can upgrade even after beginning work.

   原文第 2 至 4 页固定计算任务的规模，讨论何时购买计算机。本文假定两人开始工作后仍能使用最新工具。

4. L. Van Valen (1973). [A new evolutionary law](https://www.mn.uio.no/ibv/english/research/sections/ebe/van-valen/evolutionary-theory/volume-1/vol-1-no-1-pages-1-30-l-van-valen-a-new-evolutionary-law.pdf). *Evolutionary Theory* **1**, 1–30. “The Red Queen’s Hypothesis” supplies the evolutionary metaphor in §3. The kink in Eq. (12) follows from the fixed-sprint limit taken here. [Journal archive](https://www.mn.uio.no/cees/english/services/van-valen/evolutionary-theory/volume-1/).

   “红皇后”是借用演化生物学中的比喻。式（12）的折点源于固定冲刺时长、令学制趋于无穷的极限过程。

5. NIST. [Lambert $W$-function](https://dlmf.nist.gov/4.13). *Digital Library of Mathematical Functions*, §4.13, Eq. 4.13.1. The [defining equation](https://dlmf.nist.gov/4.13#E1) and real branch convention give a unique real solution of $W(y)e^{W(y)}=y$ for $y>0$. Both interior switching formulas in §5 have positive arguments when the net rate is nonzero. [Training.lean](lean/DeepSleep/Training.lean) proves existence by the intermediate value theorem and uniqueness by strict monotonicity on the nonnegative half-line.

   当 $y>0$ 时实数解唯一。净增长率非零且最优时刻位于内部时，第 5 节两个切换公式的自变量均为正，取主支。Lean 用介值定理证明解的存在性，再由非负半轴上的严格单调性证明唯一性。

6. Y. Ben-Porath (1967). [The production of human capital and the life cycle of earnings](https://doi.org/10.1086/259291). *Journal of Political Economy* **75**, 352–365. [Printed p. 361, part B](https://www.ntaccounts.org/doc/repository/Ben-Porath_paper.pdf#page=11) gives a constant-returns case where full-time investment in human capital, if undertaken, precedes full-time market work.

   见原文第 361 页 B 部分。在规模报酬不变的特例下，若进行全时人力资本投资，则该阶段先于全时工作。

7. C. C. von Weizsäcker (1967). [Training policies under conditions of technical progress: A theoretical treatment](https://files.eric.ed.gov/fulltext/ED024138.pdf#page=242). In [*Mathematical Models in Educational Planning*](https://eric.ed.gov/?id=ED024138), OECD, Paris, pp. 245–257.

   **Model and scope.** On [pp. 248–251](https://files.eric.ed.gov/fulltext/ED024138.pdf#page=245), write $d$ for knowledge depreciation and $s$ for technical progress less discounting. The training share $z$ determines the skill stock through $m'=z-dm$. The analysis assumes $d>0$ and $d-s>0$. [Section 6, pp. 252–253](https://files.eric.ed.gov/fulltext/ED024138.pdf#page=249), permits immediate work, training followed by work, or an intermediate phase mixing the two to maintain skill. Setting $d=0$ in the model, taking [the affine example on p. 254](https://files.eric.ed.gov/fulltext/ED024138.pdf#page=251) and imposing one switch gives DeepSleep Eq. (20). This boundary case lies outside the original theorem's hypotheses.

   **模型与适用范围。** 原文第 248 至 251 页的模型中，记知识折旧率为 $d$，技术进步率与贴现率之差为 $s$。训练时间占比 $z$ 通过 $m'=z-dm$ 决定技能存量。原文分析假设 $d>0$ 且 $d-s>0$。第 6 节（第 252 至 253 页）允许立即工作、先训练再工作，以及中间边训练边工作以维持技能水平这三种情形。在模型中取 $d=0$，采用第 254 页的仿射效率函数并限定一次切换，即得本文式（20）。这一边界情形超出原定理的假设范围。

   **Work experience.** [Section 7(b), p. 256](https://files.eric.ed.gov/fulltext/ED024138.pdf#page=253), proposes letting work experience raise skill. [Page 257](https://files.eric.ed.gov/fulltext/ED024138.pdf#page=254) reports preliminary research. Theorem 5.2 treats a specific version with two constant learning rates and no depreciation. The chapter leaves the solution of that version open.

   **工作经验。** 原文第 7 节第 (b) 项（第 256 页）提出把工作积累的经验计入技能，第 257 页提到已开展初步研究。本文定理 5.2 处理两种学习速率均恒定、技能不折旧的特例。该章未给出这一特例的解。

8. M. R. Killingsworth (1982). [“Learning by doing” and “investment in training”: A synthesis of two “rival” models of the life cycle](https://doi.org/10.2307/2297274). *The Review of Economic Studies* **49**, 263–271. The [publisher’s abstract](https://academic.oup.com/restud/article-abstract/49/2/263/1684907) describes a model that combines training with learning by doing. We cite it only for this joint treatment.

   据出版方摘要，该模型同时考虑专门训练与边做边学。本文仅引用这一点。

9. A. J. Novák and G. Feichtinger (2022). [Accumulation and obsolescence of research knowledge](https://doi.org/10.1007/s10100-021-00755-4). *Central European Journal of Operations Research* **30**, 1151–1166. [Section 2, pp. 1154–1155](https://link.springer.com/content/pdf/10.1007/s10100-021-00755-4.pdf#page=4), Eqs. (1)–(5), models time allocation by a scientist and depreciation of knowledge. The paper appeared online in 2021 and in volume 30 in 2022.

   第 2 节（第 1154 至 1155 页）的式（1）至（5）刻画科研人员的时间分配与知识折旧。论文于 2021 年在线发表，2022 年刊于第 30 卷。

10. L. Egghe (2010). [A model showing the increase in time of the average and median reference age and the decrease in time of the Price Index](https://doi.org/10.1007/s11192-009-0057-3). *Scientometrics* **82**, 243–248. In the [author manuscript](https://documentserver.uhasselt.be/handle/1942/9283), §II.4, pp. 6–7, Eqs. (5)–(8), the Price Index measures the fraction of references from a recent interval. With growth factor $e^r$ per year, interval length $k$ and total duration $x$, the same calculation gives $(1-e^{-rk})/(1-e^{-rx})$, its exact correction to the limit and the limit itself. Taking $r=k=1$ in year units gives $\mathcal{S}(x)$. The PhD comparison and the emphasis on 63.21% are the interpretation in this paper.

    文献 [10] 作者稿第 II.4 节（第 6 至 7 页）的式（5）至（8）计算近期文献在全部参考文献中的占比。将年增长因子取为 $e^r$，近期窗口取为 $k$ 年，总时长取为 $x$ 年，即得到本文等能力时的产出比、它与极限的精确差值及其极限。以年为单位取 $r=k=1$，便得到 $\mathcal{S}(x)$。本文将这一结果用于博士生的产出比较，突出 63.21% 这一下界。

11. C. Groth and J. Growiec (2017). [Do Mincerian wage equations inform how schooling influences productivity?](https://eusp.org/sites/default/files/archive/ec_dep/wp/Ec-2017_04.pdf) European University at St. Petersburg, Department of Economics, Working Paper 2017/04. In [Eqs. (8)–(9)](https://eusp.org/sites/default/files/archive/ec_dep/wp/Ec-2017_04.pdf#page=9), fix survival at one up to the horizon, use an affine schooling multiplier and drop the common cohort factor. The individual's objective and interior condition reduce to those in Theorem 5.1. The comparison concerns the individual decision only.

    在原文式（8）至（9）中，设期限内的生存概率为一、教育带来的工资乘数为仿射函数，约去同一代人共有的因子，即得到定理 5.1 的目标函数与内点条件。这里仅比较个人的受教育时长决策。

12. M. Lindh, J. Johansson, K. Bolmgren, N. L. P. Lundström, Å. Brännström and N. Jonzén (2016). [Constrained growth flips the direction of optimal phenological responses among annual plants](https://doi.org/10.1111/nph.13706). *New Phytologist* **209**, 1591–1599. [Methods S1, pp. 3–5](https://pure.iiasa.ac.at/id/eprint/11278/1/nph13706-sup-0001-SupInfo.pdf#page=3), Theorem 1 and Eqs. (S1.4), (S1.5) and (S1.10), allow measurable allocations between growth and reproduction. For $b=0$, $a>0$, $s\le0$, take mortality $m=-s$, growth fraction $h(t)$, plant mass $V=(1+aH)^2/(2a)$ and growth function $F(V)=\sqrt{2aV}$. The normalized objective, threshold and switching condition then coincide with this subcase of Theorem 5.2. Their theorem assumes an optimizer exists and uses nonnegative mortality.

    补充材料 Methods S1 第 3 至 5 页的定理 1 允许在生长与繁殖间按可测比例分配资源。对 $b=0$、$a>0$、$s\le0$ 的情形，取死亡率 $m=-s$，生长占比为 $h(t)$，按上式变换植株质量和生长函数，即得到定理 5.2 这一特例的归一化目标函数、阈值和切换条件。原定理假设最优解存在，且死亡率非负。

13. Y. Weiss (1986). [The determination of life cycle earnings: A survey](https://doi.org/10.1016/S1573-4463%2886%2901014-3). In O. Ashenfelter and R. Layard (eds.), *Handbook of Labor Economics*, vol. 1, ch. 11, pp. 603–640. [Section 3, Eqs. (2)–(4)](https://public.econ.duke.edu/~vjh3/e262p/readings/Weiss_1.pdf#page=4), gives a general human-capital control problem. Normalize available hours, initial capital and the wage scale to one. Taking the training share to be $h(t)$ and the skill production function to be $b+(a-b)h(t)$ gives the dynamics in Theorem 5.2. Positive $s$ corresponds to wage growth exceeding the discount rate. This specialization is made here.

    原文第 3 节式（2）至（4）给出一般的人力资本最优控制框架。将可用工时、初始人力资本与工资尺度都归一化为一，令训练时间占比为 $h(t)$，技能积累速率为 $b+(a-b)h(t)$，便得到定理 5.2 的技能演化方程。$s>0$ 对应工资增长率高于贴现率。这些具体设定由本文给出。

14. M. Bils and P. J. Klenow (2000). [Does schooling cause growth?](https://doi.org/10.1257/aer.90.5.1160) *American Economic Review* **90**, 1160–1183. Pages 1162–1164, especially Eqs. (8)–(11), account for experience forgone while in school. They specify an initial period of schooling. In Theorem 5.2 the initial block follows from optimization over measurable schedules.

    原文第 1162 至 1164 页，尤其是式（8）至（11），将上学期间放弃的工作经验计入教育成本。原模型设定先上学再工作。定理 5.2 在所有可测时间分配方案中求最优解，由此推出若需训练，应集中在起始阶段。

15. K. Sigman (2009). [Gambler’s ruin problem](https://www.columbia.edu/~ks20/stochastic-I/stochastic-I-GRP.pdf). Columbia University, Propositions 1.1–1.2. For integer $0<k<x$, take initial capital $k$, target $x$ and loss-to-win odds $q/p=e^{-s}$ with $s=r-\lambda$. The probability of reaching the target before ruin equals the equal-ability share in Eq. (11), including $k/x$ at $s=0$. Its limit as $x$ increases gives Eq. (12). The algebraic correspondence does not assign a probability of being scooped.

    见原文命题 1.1 至 1.2。对整数 $0<k<x$，令初始资本为 $k$，目标资本为 $x$，每局输赢的概率比为 $q/p=e^{-s}$，其中 $s=r-\lambda$。破产之前达到目标的概率与式（11）中等能力时的占比相同，包括 $s=0$ 时的 $k/x$。令 $x$ 趋于无穷即可得到式（12）。这一代数对应关系并未给出研究成果被抢先发表的概率。

16. A. Sanchez Garcia and R. Strandberg (2021). [Analytical modeling of the maximum power point with series resistance](https://doi.org/10.3390/app112210952). *Applied Sciences* **11**, 10952. For Eq. (20) with $s>0$, set $v=s(\tau+1/g)$ and $M=x+1/g$. Up to a positive factor the objective is $v(e^{sM}-e^v)$. This is the ideal diode power curve in [§2, Eqs. (1)–(3)](https://www.mdpi.com/2076-3417/11/22/10952), with $V/V_t=v$ and $i_G/i_0=e^{sM}$. The interior solution is $v=W_0(e^{1+sM})-1$. DeepSleep also requires $v\ge s/g$.

    式（20）中若 $s>0$，按上式换元并约去正常数因子，即得原文第 2 节式（1）至（3）中理想二极管的功率函数。两者的内点解相同。本文还需满足 $v\ge s/g$，即训练时长非负。

17. J. Correa, D. Pizarro and G. J. Vulcano (2024). [The value of observing the buyers’ arrival time in dynamic pricing](https://doi.org/10.1287/mnsc.2023.4794). *Management Science* **70**, 2107–2121. For Eq. (20) with $s<0$, set $c=-s$, $v=c(\tau+1/g)$ and $M=x+1/g$. The objective is proportional to $v(e^{-v}-e^{-cM})$. This is the fixed-price revenue for a truncated exponential valuation in [§6.1, p. 2118](https://dii.uchile.cl/~jcorrea/papers/Journals/2024CPV.pdf#page=12). The interior solution is $v=1-W_0(e^{1-cM})$, with the additional bound $v\ge c/g$ in DeepSleep.

    式（20）中若 $s<0$，按上式换元后，目标函数与原文第 6.1 节（第 2118 页）中买方估值服从截断指数分布时的固定价格收益函数成正比。两者的内点解相同。本文还需满足 $v\ge c/g$。

[English paper](paper/DeepSleep.md) · [中文论文](paper/DeepSleep_CN.md) · [Lean proof scope / 形式化范围](lean/README.md)
