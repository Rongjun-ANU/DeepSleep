# 大睡觉定理

**指数技术进步下的科研产出、人类学习与最优时间分配**

Rongjun Huang<br>
Lean 形式化证明于 2026 年 12 月 27 日完成

[English](DeepSleep.md) · [参考文献](../REFERENCES.md) · 简体中文工作稿

## 摘要

**无论学制多长，睡到最后一年才开工，仍能完成全程投入者至少 63.21% 的工作。** 设两名博士生能力相同且恒定，共享最新的 AI 工具，生产率按 $e^t$ 增长，时间以年计。大睡觉函数 $\mathcal{S}(x)$ 表示这一比例。四年制下为 64.39%，五年制下为 63.64%，随学制延长递减至最优下界 $1-e^{-1}$。即便技术进步时快时慢，只要任意连续 12 个月内生产率都至少增至原来的 $e$ 倍，这一下界依然成立。

若价值折减率达到或超过生产率增长率，固定冲刺期的长期价值占比就会降至零。在指数增长且技能不退化时，若两人遵循同一条非递减学习曲线，则能力有上界是长期产出占比为正的充要条件。若专门训练和科研工作都使能力线性增长，最优策略至多切换一次。是否值得先训练取决于专门训练比边做边学快多少。

## 1. 大睡觉定理

读博前 $x-1$ 年都在睡大觉，只做最后一年，能否完成全程投入者一半以上的工作？推进技术的发展可能使晚出发的飞船先抵达目的地 [1, 2]。等一段时间再买更快的计算机，也可能更早算完 [3]。两名学生都能随时用上最新工具。我们比较他们毕业时各自的总产出。

### 1.1. 大睡觉函数与 63.21% 的保证

两名能力相同且恒定的学生在时刻 $n$ 入学，在 $n+x$ 毕业，学制 $x$ 为不小于 2 的整数。学生 $a$ 全程工作，学生 $b$ 睡过最初的 $x-1$ 年，只在最后一年工作。设生产率 $A(t)=e^t$，每隔 $\ln 2$ 年（约 8.32 个月）翻一倍。分别对两人的工作时段积分，定义**大睡觉函数（DeepSleep function）**。

$$
\begin{aligned}
\mathcal{S}(x)=\frac{W_b}{W_a}
&=\frac{\int_{n+x-1}^{n+x}e^t\,dt}{\int_n^{n+x}e^t\,dt}\\
&=\frac{e^x-e^{x-1}}{e^x-1}
=\frac{1-e^{-1}}{1-e^{-x}}.
\end{aligned}
\tag{1}
$$

共同因子 $e^n$ 被约去，所以入学年份不影响产出比。学生 $b$ 的总产出恰好等于 $a$ 最后一年的产出，因而 $\mathcal{S}(x)$ 也是最后一年在 $a$ 总产出中的占比。

**定理 1.1（大睡觉定理）。** 任取整数 $x\ge2$，只做最后一年仍能完成全程投入者**至少 63.21%** 的工作。

$$
\boxed{1-e^{-1}<\mathcal{S}(x)<1,\qquad \lim_{x\to\infty}\mathcal{S}(x)=1-e^{-1}\approx63.21\%.}
\tag{2}
$$

$1-e^{-1}$ 是对所有学制都成立的最大下界。

**证明。** 当 $x>1$ 时，$1-e^{-1}<1-e^{-x}<1$。代入式（1）即得两个严格不等式。分母随 $x$ 增大而递增至 1，故 $\mathcal{S}(x)$ 递减至上述下界。证毕。

Lean 和 Mathlib 从产出积分出发证明了最优下界，并验证了 $6321/10000<1-e^{-1}<12643/20000$，因此将极限写成百分数并四舍五入到小数点后两位，得到 **63.21%**。

Egghe 研究普赖斯指数时，已算出指数增长下近期文献的占比 [10，第 II.4 节，式（5）至（8）]。取年增长倍数 $e$ 和一年窗口，即得式（1）、式（3）及相应极限。

### 1.2. 最后一年的产出占比以多快的速度趋近下界？

四年制下，最后一年占总产出的 64.39%，前三年合计占 35.61%。若学制延长至五年，最后一年仍占 63.64%，仅比下界高出约 0.43 个百分点。占比与下界之差为

$$
\mathcal{S}(x)-(1-e^{-1})=\frac{1-e^{-1}}{e^x-1}.
\tag{3}
$$

![大睡觉函数从上方趋近 63.21%，标出二至五年制的产出比](figures/fig0_deepsleep_S_x.png)

**图 1。** 正半轴上的大睡觉函数。基准模型从 $x=2$ 开始，圆点表示 $x=2,3,4,5$ 的取值。水平虚线表示最优下界，灰色虚线表示函数在 $0<x<2$ 上的延拓。

图 1 将函数延拓至实数 $x>0$，便于观察曲线形状。原始思想实验仅适用于**整数 $x\ge2$**。当 $0<x<1$ 时，一整年的冲刺必须在入学前开始，因此公式给出 $\mathcal{S}(x)>1$。当 $x=1$ 时，两人都全程工作。

在正半轴上，$\mathcal{S}(x)=\tfrac{1-e^{-1}}{2}(1+\coth(x/2))$。函数在零点有一阶极点，且

$$
\begin{aligned}
\mathcal{S}'(x)&=-\frac{(1-e^{-1})e^x}{(e^x-1)^2}<0,\\
\int \mathcal{S}(x)\,dx&=(1-e^{-1})\ln(e^x-1)+C_0.
\end{aligned}
\tag{4}
$$

当 $y>1-e^{-1}$ 时，反函数为

$$
x=\ln\left(\frac{y}{y-(1-e^{-1})}\right).
$$

文末表 4 汇总全文符号。

### 1.3. 技术进步时快时慢，下界还成立吗？

AI 工具可能在新版本发布时突然升级。可直接比较相隔一个冲刺期的两个时点上的生产率。

**定理 1.2（每个等长时段的增长保证）。** 从入学时算起，设学制 $x$ 与冲刺时长 $k$ 为实数，$x\ge k>0$。两人能力相同且恒定，共享处处为正、局部可积的生产率函数 $P(t)$。记 $I(t)=\int_0^t P(v)\,dv$。若存在常数 $G>1$，使得

$$
P(t+k)\ge G P(t)\qquad (0\le t\le x-k).
$$

则最后 $k$ 年的产出占比满足

$$
\frac{I(x)-I(x-k)}{I(x)}
\ge 1-\frac1G+\frac{I(k)}{G I(x)}>1-\frac1G.
$$

*证明。* 在 $[0,x-k]$ 上对增长条件积分，再将积分变量平移 $k$，得到

$$
G I(x-k)\le\int_k^x P(v)\,dv=I(x)-I(k).
$$

两边同除以 $GI(x)>0$，再用 $I(k)>0$ 即得所求。取 $P(t)=G^{t/k}$，第一个不等式取等号，且当 $x\to\infty$ 时，$I(k)/I(x)\to0$。故对所有学制而言，$1-1/G$ 是最优下界。证毕。

取 $k=1$、$G=e$。即使工具每年只升级一次，生产率呈阶梯状增长，$P(t)=e^{\lfloor t\rfloor}$，只做最后一年仍能完成**至少 63.21%** 的工作。增长条件要对任意相隔一年的两个时点成立。仅检查最后一年可能产生误判。例如，四年内若 $P(t)=1+(e-1)\max(t-3,0)^3$，则虽有 $P(4)/P(3)=e$，最后一年的产出却只占 32.27%。

## 2. 一般指数增长与个人能力

### 2.1. 翻倍时间与冲刺时长

设 $A(t)=A_0e^{rt}$，其中 $A_0>0$、$T_2>0$，且 $r=\frac{\ln 2}{T_2}$。现允许学制 $x>0$ 取实数，最后的冲刺时长满足 $0<k\le x$。学生 $a$ 和 $b$ 的个人能力系数分别恒为 $\alpha>0$ 和 $\beta>0$。在各自的工作时段内，两人的生产率为

$$
P_a(t)=\alpha A_0e^{rt},\qquad P_b(t)=\beta A_0e^{rt}.
\tag{5}
$$

分别在 $[n,n+x]$ 和 $[n+x-k,n+x]$ 上积分，约去公共因子，得到

$$
\begin{aligned}
f(x;r,k,\alpha,\beta)=\frac{W_b}{W_a}
&=\frac{\beta}{\alpha}\frac{1-e^{-rk}}{1-e^{-rx}}\\
&=\frac{\beta}{\alpha}\frac{1-2^{-k/T_2}}{1-2^{-x/T_2}}.
\end{aligned}
\tag{6}
$$

当两人能力不同时，产出比可以超过 1。固定能力比和冲刺时长后，冲刺期间经历的翻倍次数决定了产出比的极限，

$$
\lim_{x\to\infty}f(x;r,k,\alpha,\beta)
=\frac{\beta}{\alpha}\left(1-2^{-k/T_2}\right).
\tag{7}
$$

固定 $x,k$，当 $T_2\to\infty$ 时 $r\to0^+$。由 $1-e^{-rL}\sim rL$（$L=k,x$）可知，产出比趋于 $\frac{\beta}{\alpha}\frac{k}{x}$。

### 2.2. 追平条件、最短冲刺时长与单位工作时间的产出

**推论 2.1（反超阈值与追平所需的最晚起床时间）。** 沉睡者的产出达到或超过全程投入者，即 $W_b\ge W_a$，当且仅当

$$
\frac{\beta}{\alpha}\ge
\left(\frac{\beta}{\alpha}\right)_{\mathrm{crit}}
=\frac{1-e^{-rx}}{1-e^{-rk}}
=\frac{1-2^{-x/T_2}}{1-2^{-k/T_2}}.
\tag{8}
$$

当 $\beta\ge\alpha$ 时，追平 $W_a$ 所需的最短冲刺时长为

$$
k^*=-\frac{1}{r}\ln\left[1-\frac{\alpha}{\beta}(1-e^{-rx})\right].
\tag{9}
$$

*推导。* 式（6）中的两个指数差均为正，移项便得式（8）。产出比随 $k$ 严格递增，解出等号成立时的 $k$ 即得式（9）。两人能力相同时，$k^*=x$。若 $\beta<\alpha$，即使 $k=x$，$b$ 也无法追平。

当 $r=1$、$k=1$ 时，任意有限学制对应的阈值都严格小于 $\frac{e}{e-1}\approx1.582$。若能力比恰好等于这一极限值，对每个有限的 $x\ge1$，$b$ 都能胜出，且当 $x\to\infty$ 时，产出比趋于 1。

**表 1。** 基准算例取 $r=1$ 年⁻¹，翻倍时间 $T_2=\ln 2$ 年。产出比和能力阈值按冲刺一年计算。最后一列将能力比固定为 2，反求冲刺时长。

| 学制 $x$ | 示例 | 同等能力下的 $\mathcal{S}(x)$ | 临界能力比 $\beta/\alpha$ | $\beta/\alpha=2$ 时的 $k^*$ |
|---:|:---|---:|---:|---:|
| 2 年 | 硕士 | 73.11% | 1.368 | 0.566 年（6.8 个月） |
| 3 年 | 澳大利亚或英国博士 | 66.52% | 1.503 | 0.645 年（7.7 个月） |
| 4 年 | 四年制博士 | 64.39% | 1.553 | 0.675 年（8.1 个月） |
| 5 年 | 北美博士 | 63.64% | 1.571 | 0.686 年（8.2 个月） |
| $\infty$ | 极限 | 63.21% | $\frac{e}{e-1}\approx1.582$ | $\ln 2\approx0.693$ 年（8.3 个月） |

**注 2.2（投入回报与临近截止日期的极限）。** 两人能力相同时，将各自的总产出除以实际工作时间，所得平均生产率之比为

$$
\begin{aligned}
\eta(k)&=\frac{W_b(k)/k}{W_a/x}
=\frac{x}{k}\frac{1-e^{-rk}}{1-e^{-rx}},\\
\lim_{k\to0^+}\eta(k)&=\frac{rx}{1-e^{-rx}}.
\end{aligned}
\tag{10}
$$

取 $x=4$、$r=1$，冲刺一年时 $\eta(1)\approx2.58$。随着冲刺时长趋于零，相对平均生产率趋于 4.07，沉睡者的总产出却趋于零。

![不同学制下的产出比与不同翻倍时间下的能力阈值](figures/fig1_deep_sleep_and_phase.png)

**图 2。**（a）两人能力相同、$k=1$ 时，不同翻倍时间对应的产出比趋于不同的正极限。生产率恒定时的基准为 $1/x$。（b）图中给出 $x=2,3,4,5$ 及无限期极限下的追平曲线。对至少两年的学制，极限曲线上方为沉睡者必胜区，两年曲线下方为全程投入者必胜区，中间区域的结果取决于学制。

## 3. 问题难度上升、抢先发表与红皇后相变

随着工具普及，其他研究者可能抢先解决较容易的问题，发表成果所需达到的标准也可能提高。为刻画这种变化，设时刻 $t$ 完成的每单位工作具有价值 $e^{-\lambda t}$，其中 $\lambda\ge0$。该权重描述研究前沿的推进，具体成果被抢先发表的概率尚未纳入模型。

调整后的单位时间产出价值正比于 $e^{(r-\lambda)t}$。令 $r_{\mathrm{eff}}=r-\lambda$，得到累计价值比

$$
f_{\mathrm{infl}}(x;r_{\mathrm{eff}},k)=\frac{V_b}{V_a}
=\begin{cases}
\dfrac{\beta}{\alpha}
\dfrac{1-e^{-r_{\mathrm{eff}}k}}{1-e^{-r_{\mathrm{eff}}x}},
& r_{\mathrm{eff}}\ne0,\\[6pt]
\dfrac{\beta}{\alpha}\dfrac{k}{x},&r_{\mathrm{eff}}=0.
\end{cases}
\tag{11}
$$

当 $\alpha=\beta$ 时，定义控制参数 $\mu=\lambda/r$。固定 $r>0$ 和 $k>0$，以长期价值占比为序参量，

$$
\Phi(\mu)=\lim_{x\to\infty}\frac{V_b}{V_a}
=\begin{cases}
1-e^{-rk(1-\mu)},&\mu<1,\\
0,&\mu\ge1.
\end{cases}
\tag{12}
$$

在**红皇后临界点** $\mu=1$ 处，$\Phi$ 连续，左导数为 $-rk$，右导数为零。这个折点出现在无限期极限中。若 $x$ 有限，积分之比在 $r_{\mathrm{eff}}=0$ 处仍然光滑。

- **大睡觉相**（$\lambda<r$）。AI 增长快于价值折减，长期价值占比为 $1-e^{-(r-\lambda)k}$。
- **红皇后临界点**（$\lambda=r$）。借用 Van Valen 的演化比喻 [4]，全部增长恰好用于跟上前沿。每个工作年的贡献相等，价值占比为 $k/x$。
- **早鸟相**（$\lambda>r$）。记 $\gamma=\lambda-r>0$。对一般的能力比，式（11）可写成

$$
f_{\mathrm{infl}}
=\frac{\beta}{\alpha}e^{-\gamma(x-k)}
\frac{1-e^{-\gamma k}}{1-e^{-\gamma x}}.
\tag{13}
$$

将同样长的一段冲刺推迟一年，其价值就变为原来的 $e^{-\gamma}$ 倍。固定 $k$ 时，式（13）的比值随 $x$ 增大而指数衰减。若 $x=4$、$r=1$、$k=1$ 且两人能力相同，$\mu=0,1,1.5,2$ 时的价值占比分别为 64.4%、25.0%、10.2% 和 3.2%。

**与赌徒破产问题的联系。** 当 $k,x$ 都是整数且 $0<k<x$ 时，令赌徒的初始资本为 $k$、目标资本为 $x$，每局赢或输一个单位，输与赢的概率之比为 $e^{-r_{\mathrm{eff}}}$。在破产之前到达目标的概率 [15，命题 1.1 和 1.2]，恰好等于两人能力相同时式（11）的比值。两种模型的零增长情形和长期极限具有相同的数学形式。本文还允许学制和冲刺时长取实数。

## 4. 人的学习与沉睡期间的技能退化

研究实践可以提升判断力、技术水平和运用 AI 工具的能力。本节回到 $r>0$ 时的原始产出 $W$。以 $\tau=t-n$ 表示入学后经过的时间。工作期间，技能相对于起始水平以斜率 $g\ge0$ 线性增长。睡眠期间，技能以速率 $\delta\ge0$ 衰减。于是

$$
u_a(\tau)=\alpha(1+g\tau),\quad 0\le\tau\le x,
\tag{14}
$$

$$
u_b(\tau)=\beta e^{-\delta(x-k)}
\left[1+g\big(\tau-(x-k)\big)\right],\quad x-k\le\tau\le x.
\tag{15}
$$

分别在两人的工作时段内对 $u(\tau)A_0e^{r(n+\tau)}$ 作分部积分，得到

$$
W_a=\frac{\alpha A_0e^{rn}}{r}
\left[\left(1+gx-\frac{g}{r}\right)e^{rx}
-\left(1-\frac{g}{r}\right)\right],
\tag{16}
$$

$$
\begin{aligned}
W_b={}&\frac{\beta A_0e^{rn}}{r}e^{-\delta(x-k)}\\
&{}\times\left[\left(1+gk-\frac{g}{r}\right)e^{rx}
-\left(1-\frac{g}{r}\right)e^{r(x-k)}\right].
\end{aligned}
\tag{17}
$$

**命题 4.1（正极限的消失与恢复）。** 固定冲刺时长 $k>0$，令 $x\to\infty$。

**（一）无界线性学习。** 取 $g>0$、$\delta=0$，则

$$
f_{\mathrm{dyn}}(x)=\frac{W_b}{W_a}
\sim\frac{\beta}{\alpha}
\frac{1+gk-\frac{g}{r}-\left(1-\frac{g}{r}\right)e^{-rk}}{gx}
\longrightarrow0.
\tag{18}
$$

将式（16）和（17）的方括号同时除以 $e^{rx}$，沉睡者对应的项变成常数，全程投入者对应的项则按 $gx$ 增长。早期工作的直接产出即使占比很小，积累的技能也能让 $a$ 在截止时以 $1+gx$ 的能力倍数使用最好的工具。若 $\delta>0$，产出比还要乘上 $e^{-\delta(x-k)}$。

**（二）技能饱和。** 设 $\delta=0$，两人各自工作 $s$ 年后的能力倍数为 $u(s)=1+M(1-e^{-\lambda_Ls})$，其中 $M\ge0$、$\lambda_L>0$。当 $r\ne\lambda_L$ 时，产出比趋于正值，

$$
\begin{aligned}
\lim_{x\to\infty} f_{\mathrm{sat}}(x)
=\frac{\beta}{\alpha}\Bigg[
&1-e^{-rk}\\
&-\frac{Mr\left(e^{-\lambda_Lk}-e^{-rk}\right)}
{(1+M)(r-\lambda_L)}
\Bigg].
\end{aligned}
\tag{19}
$$

将每人的产出除以其初始能力系数和截止时的 AI 放大倍数 $A_0e^{r(n+x)}$。连续工作 $L$ 年时，距截止日期还剩 $h=L-s$ 年，故有

$$
\begin{aligned}
\int_0^L u(s)e^{-r(L-s)}\,ds
={}&\frac{1+M}{r}(1-e^{-rL})\\
&-M\frac{e^{-\lambda_LL}-e^{-rL}}{r-\lambda_L}.
\end{aligned}
$$

当 $L=k$ 时，积分严格为正。若 $M>0$，对任意有限的 $s$ 都有 $u(s)<1+M$，故 $L=k$ 时该积分严格小于 $(1+M)(1-e^{-rk})/r$。当 $L=x$ 时，积分趋于 $(1+M)/r$。两者相除并恢复能力系数即得式（19）。若 $M>0$，这一极限严格低于能力恒定时的极限。

**两率相等的情形。** 当 $\lambda_L=r$ 时，上式末项中的分式连续延拓为 $Le^{-rL}$。因此，式（19）可延拓为

$$
\lim_{x\to\infty} f_{\mathrm{sat}}(x)
=\frac{\beta}{\alpha}
\left[1-e^{-rk}-\frac{Mrk}{1+M}e^{-rk}\right].
$$

**表 2。** 四年制博士算例，取 $r=1$ 年⁻¹、$k=1$ 年、$\beta/\alpha=1$。各速率均以年为时间单位。

| 技能模型 | $x=4$ 时的 $W_b/W_a$ | $x\to\infty$ 时的表现 |
|:---|---:|:---|
| 恒定，$g=0$，$\delta=0$ | 64.39% | 趋于 63.21% |
| 线性，$g=0.25$，$\delta=0$ | 41.70% | 按 $1/x$ 的量级趋于零 |
| 线性，$g=0.50$，$\delta=0$ | 32.76% | 按 $1/x$ 的量级趋于零 |
| 线性学习与技能退化，$g=0.50$，$\delta=0.20$ | 17.98% | 指数衰减因子乘以 $1/x$ 的量级 |
| 饱和，$M=2$，$\lambda_L=0.4$，$\delta=0$ | 38.07% | 趋于 29.61% |

### 4.1. 长期产出占比何时为正？

**定理 4.2（能力有界判据）。** 固定 $r>0$、$k>0$ 和 $\alpha,\beta>0$。设两人实际工作 $\ell\ge0$ 年后的能力乘数均为 $u(\ell)$，其中 $u$ 恒正且非递减。记 $U=\lim_{\ell\to\infty}u(\ell)$，允许 $U$ 为正无穷。若睡眠期间技能不退化，则

$$
\lim_{x\to\infty}\frac{W_b}{W_a}>0
\quad\Longleftrightarrow\quad U<\infty.
$$

*证明。* 以 $v$ 表示距截止日期还剩的时间，约去截止时两人共享的生产率因子。计入式（15）中的技能退化因子后，有

$$
B(L)=\int_0^L e^{-rv}u(L-v)\,dv,\qquad
\frac{W_b}{W_a}=\frac{\beta}{\alpha}e^{-\delta(x-k)}\frac{B(k)}{B(x)}.
$$

取 $t\ge0$、$h>0$ 和 $L\ge t+h$。只计最后 $h$ 年的贡献可得下界，故 $(1-e^{-rh})u(t)\le rB(L)\le u(L)$。依次取充分大的 $t$ 和 $h$，便有 $B(L)\to U/r$，即使 $U=\infty$ 也成立。另有 $0<B(k)<\infty$。因此，当 $\delta=0$ 时，

$$
\lim_{x\to\infty}\frac{W_b}{W_a}
=\begin{cases}
(\beta/\alpha)\,r B(k)/U,&U<\infty,\\
0,&U=\infty .
\end{cases}
$$

若 $\delta>0$，则由于 $B(x)\ge B(k)$，技能退化因子 $e^{-\delta(x-k)}$ 使两种情形下的产出比都趋于零。证毕。

即使能力仅按对数增长，例如以年计时取 $u(\ell)=1+\log(1+\ell)$，长期产出占比也会降至零。若能力有上界且技能不退化，长期占比仍为正。表 2 显示，这个正极限可能远低于 63.21%。

## 5. 如何分配训练和科研时间？

### 5.1. 先训练、后以固定能力产出的特例

为提高后期效率，值得放弃多少早期产出？本节用 $\tau$ 表示**切换时刻**。模型将训练和产出分开，只允许切换一次。

1. **专门训练（潜伏修仙）**，时段为 $[0,\tau]$。研究者专心锻炼判断力、钻研技术、学习如何运用 AI，期间没有产出。能力从 $u_0>0$ 提高到 $u_0(1+g\tau)$。
2. **冲刺产出**，时段为 $[\tau,x]$。研究者持续产出，能力保持在切换时的水平。

取 $r_{\mathrm{eff}}=r-\lambda$，调整后的总价值为

$$
\begin{aligned}
V_c(\tau)
&=u_0(1+g\tau)\int_\tau^x e^{r_{\mathrm{eff}}t}\,dt\\
&=\frac{u_0(1+g\tau)}{r_{\mathrm{eff}}}
\left(e^{r_{\mathrm{eff}}x}-e^{r_{\mathrm{eff}}\tau}\right)
\quad (r_{\mathrm{eff}}\ne0).
\end{aligned}
\tag{20}
$$

当 $r_{\mathrm{eff}}=0$ 时，得到 $V_c(\tau)=u_0(1+g\tau)(x-\tau)$。

**定理 5.1（训练阈值与 Lambert $W$ 精确解）。** 设 $x>0$、$u_0>0$、$g>0$、$r_{\mathrm{eff}}\in\mathbb R$。目标函数（20）在 $[0,x]$ 上有唯一最大值点 $\tau^*\in[0,x)$。定义

$$
g_{\mathrm{crit}}(r_{\mathrm{eff}},x)
=\begin{cases}
\dfrac{r_{\mathrm{eff}}}{e^{r_{\mathrm{eff}}x}-1},&r_{\mathrm{eff}}\ne0,\\[6pt]
\dfrac{1}{x},&r_{\mathrm{eff}}=0.
\end{cases}
\tag{21}
$$

若 $g\le g_{\mathrm{crit}}$，立即开始产出最优，即 $\tau^*=0$。若 $g>g_{\mathrm{crit}}$，最优训练时长为正。记 $C=1+r_{\mathrm{eff}}\left(x+\frac{1}{g}\right)$，以 $W_0$ 表示 Lambert $W$ 函数的主支，则

$$
\tau^*=\begin{cases}
\dfrac{W_0(e^C)-1}{r_{\mathrm{eff}}}-\dfrac{1}{g},&r_{\mathrm{eff}}\ne0,\\[6pt]
\dfrac12\left(x-\dfrac1g\right),&r_{\mathrm{eff}}=0.
\end{cases}
\tag{22}
$$

*证明。* 当 $r_{\mathrm{eff}}\ne0$ 时，对式（20）求导得到

$$
\frac{1}{u_0}\frac{dV_c}{d\tau}
=e^{r_{\mathrm{eff}}\tau}\left[
g\frac{e^{r_{\mathrm{eff}}(x-\tau)}-1}{r_{\mathrm{eff}}}
-(1+g\tau)\right].
$$

方括号内的表达式对 $\tau$ 的导数为 $-g(e^{r_{\mathrm{eff}}(x-\tau)}+1)<0$，在 $\tau=x$ 处取值 $-(1+gx)<0$。括号外的因子均为正。若括号内的初值非正，目标函数从零时刻起严格递减，初值为零时也如此。若初值为正，括号内的表达式恰好过零一次，目标函数先增后减。无论非零净增长率取何符号，均有 $\frac{e^{r_{\mathrm{eff}}x}-1}{r_{\mathrm{eff}}}>0$，所以第二种情况等价于 $g>g_{\mathrm{crit}}$。

在内部最大值点，令 $z=r_{\mathrm{eff}}(x-\tau^*)$。由驻点方程得 $e^z+z=C$，故 $C-z=e^z>0$。将这一等式两边乘以 $e^{C-z}$，得到

$$
(C-z)e^{C-z}=e^C.
$$

因此 $C-z=W_0(e^C)$ [5]，代回即得式（22）第一行。当净增长率为零时，$\frac{1}{u_0}\frac{dV_c}{d\tau}=gx-1-2g\tau$。由其符号可得阈值 $1/x$ 和式（22）第二行。证毕。

**四年制算例。** 固定正的 $r_{\mathrm{eff}}$，随着 $x$ 增大，阈值呈指数下降。当 $x=4$、$r_{\mathrm{eff}}=1$ 时，$g_{\mathrm{crit}}\approx0.0187$ 年⁻¹。每年线性增加初始能力的 2% 就已越过阈值。取 $g=0.5$ 年⁻¹，最优安排为训练 2.33 年（58%），随后冲刺 1.67 年。此时 $V_c(\tau^*)/V_c(0)\approx1.7902$，比**从一开始就产出且能力始终保持初始水平**的策略高出约 79%。

**如果边做边学呢？** 假设研究者可以一边产出一边学习，学习斜率与专门训练时相同，均为 $g>0$。取相同的 $u_0$ 和 $r_{\mathrm{eff}}$，边做边学相对任意两阶段策略多获得的价值为

$$
\begin{aligned}
&u_0\int_0^x(1+gt)e^{r_{\mathrm{eff}}t}\,dt - V_c(\tau)\\
&\quad=u_0\int_0^\tau(1+gt)e^{r_{\mathrm{eff}}t}\,dt\\
&\qquad+u_0g\int_\tau^x(t-\tau)e^{r_{\mathrm{eff}}t}\,dt>0.
\end{aligned}
$$

这两项均非负，且至少一项严格为正，两个端点也满足这一结论。全程边做边学的人在训练时段就有产出，在切换时刻之后能力仍在提高。上面的四年制算例中，这一策略的总价值为固定能力基准的 2.54 倍。

### 5.2. 边做边学时，最优策略还只需切换一次吗？

设 $x>0$。专门训练和科研工作都可提升能力。研究者可以每天在两者之间分配时间，也可以反复改变安排。设 $h:[0,x]\to[0,1]$ 是任意可测函数，$h(t)$ 表示时刻 $t$ 用于训练的时间比例。用 $a=g_{\mathrm{train}}\ge0$ 和 $b=g_{\mathrm{work}}\ge0$ 分别表示专门训练和边做边学时每年的能力增量，均以初始能力为单位。这里的 $a,b$ 表示速率，与前文区分两名学生的下标含义不同。记 $\Delta=a-b$、$s=r_{\mathrm{eff}}\in\mathbb R$、$w(t)=e^{st}$、$A_s(L)=\int_0^L w(v)\,dv$。给定初始能力 $u_0>0$，累计训练时长、能力和总价值分别为

$$
\begin{aligned}
H(t)&=\int_0^t h(v)\,dv,\qquad u(t)=u_0[1+bt+\Delta H(t)],\\
J[h]&=\int_0^x w(t)(1-h(t))u(t)\,dt .
\end{aligned}
$$

训练期间无直接产出。技能线性积累，不会遗忘。截止时剩余的技能不另计报酬。专门训练的机会成本包括放弃的工作经验 [14]。

**定理 5.2（边做边学时的最优时间分配）。** 忽略零测集上的差异，唯一的最优策略为先全时训练至 $\tau^*$，再全时工作。值得先训练，即 $\tau^*>0$，当且仅当

$$
\Delta>\frac{1}{A_s(x)}=g_{\mathrm{crit}}(s,x).
$$

否则 $\tau^*=0$，取等号时也如此。若最优解位于区间内部，最优切换时刻为下式的唯一解，

$$
\Delta A_s(x-\tau^*)=1+a\tau^*.
$$

训练带来的额外收益取决于它比边做边学快多少。方程左边取两种学习速率之差，右边取完整的训练速率 $a$，因为切换前的时间都用于训练。若 $b=0$ 且 $a>0$，即使允许任意分配时间，定理 5.1 给出的安排仍然最优。

*证明。* 当 $\Delta\le0$ 时，从一开始就工作所能达到的能力在每个时刻都不低于其他策略。凡在正测度的时间集合上进行训练，还会损失严格为正的产出。以下设 $\Delta>0$。记 $Q(t)=\int_t^x w(v)\,dv$。由于 $H$ 和 $Q$ 绝对连续，且 $H(0)=Q(x)=0$，分部积分得 $\int_0^x wH\,dt=\int_0^x hQ\,dt$。减去全程工作的总价值 $J[0]$，得到

$$
\begin{aligned}
\frac{J[h]-J[0]}{u_0}&=\int_0^x h(t)F(t,H(t))\,dt,\\
F(t,y)&=\Delta Q(t)-w(t)(1+bt+\Delta y).
\end{aligned}
$$

累计训练 $y$ 年最早要到时刻 $y$。固定 $y$，比较此时与稍后继续训练的边际收益。对 $y\le t<x$，

$$
\frac{F(t,y)}{Q(t)}
=\Delta-\frac{1+bt+\Delta y}{A_s(x-t)}.
$$

无论 $s$ 取何符号，上式均随 $t$ 严格递减。又因 $Q$ 在 $[0,x)$ 上为正且严格递减，若 $y<t$ 且 $F(t,y)\ge0$，则 $F(t,y)<F(y,y)$。若 $F(t,y)<0$，取右边的正部即可得到严格上界。端点 $t=x$ 也属后一情形。记 $[z]_+=\max(z,0)$，可得

$$
F(t,y)<[F(y,y)]_+\quad(0\le y<t\le x),\qquad
\frac{F(y,y)}{w(y)}=\Delta A_s(x-y)-1-ay.
$$

右式的初值为 $\Delta A_s(x)-1$，随 $y$ 严格递减至 $-1-ax$。它为正的区间恰为 $[0,\tau^*)$，对应上述阈值和切换方程。因 $H(t)\le t$，在左式中令 $y=H(t)$，所得非严格不等式始终成立。将 $[F(y,y)]_+$ 的原函数与绝对连续函数 $H$ 复合，利用链式法则即得

$$
\frac{J[h]-J[0]}{u_0}
\le\int_0^{H(x)}[F(y,y)]_+\,dy
\le\int_0^x[F(y,y)]_+\,dy.
$$

在 $[0,\tau^*)$ 上全时训练、此后全时工作的策略 $h^*$ 可同时达到两个上界，因为训练期间 $H(t)=t$ 且 $H(x)=\tau^*$。要使第一个不等式取等号，在 $h(t)>0$ 的集合上必须几乎处处有 $H(t)=t$ 且 $F(t,t)\ge0$，因此在 $\tau^*$ 之后几乎处处有 $h(t)=0$。切换前被积函数严格为正，故第二个不等式取等号要求 $H(x)\ge\tau^*$。又因 $h\le1$，切换前几乎处处必须全时训练。唯一性得证。

Lean 证明直接处理可测的时间分配策略，验证了收益恒等式、沿累计训练量 $H$ 的积分换元，以及在原时间变量下取等号的条件。

**切换时刻的闭式解。** 对内点解，记 $q=\Delta/a$、$C_q=q+s(x+1/a)$。当 $s\ne0$ 时，令 $z=s(x-\tau^*)$，切换方程给出 $q e^z+z=C_q$，故 $(C_q-z)e^{C_q-z}=q e^{C_q}>0$。当 $s=0$ 时，切换方程为线性方程。两者合并得到

$$
\tau^*=\begin{cases}
\dfrac{W_0(qe^{C_q})-q}{s}-\dfrac1a,&s\ne0,\\[6pt]
\dfrac{\Delta x-1}{2a-b},&s=0 .
\end{cases}
$$

**表 3。** 四年制算例取 $x=4$、$s=1$ 年⁻¹、$a=0.5$ 年⁻¹。每一行都将最优策略与从一开始就工作的策略比较，两种策略采用**相同的边做边学速率** $b$。

| $b$（年⁻¹） | $\tau^*$（年） | $J[h^*]/J[0]$ |
|---:|---:|---:|
| 0 | 2.327178 | 1.790237 |
| 0.25 | 1.839170 | 1.161925 |
| 0.48 | 0.045916 | 1.000013 |
| 0.49 | 0 | 1 |
| 0.50 | 0 | 1 |

当边做边学的速率从零提高到专门训练的一半时，先训练带来的增益从 79.02% 降至 16.19%。当 $b\ge0.5-1/(e^4-1)\approx0.48134$ 年⁻¹ 时，立即工作最优。

![前沿折减、技能变化与最优时间分配](figures/fig2_extensions_phase_and_control.png)

**图 3。**（a）当 $x=2,3,4,5$ 时曲线光滑。只有无限期极限曲线在 $\lambda/r=1$ 处有折点。（b）表 2 中的五种情形。红线取 $g=0.5$、$\delta=0.2$，其余各线均取 $\delta=0$。饱和模型取 $M=2$、$\lambda_L=0.4$。前两幅图均设 $r=1$、$k=1$，两人能力相同。（c）学制为四年，工作期间技能保持不变（$b=0$）。红色临界线上方宜先训练。等值线表示最优训练时长占比 $\tau^*/x$。

### 5.3. 与早期时间分配模型的关系

**技术进步与教育。** Ben-Porath [6] 和 von Weizsäcker [7，第 249–254 页] 都研究了何时宜先接受教育再工作。von Weizsäcker 允许在两项活动之间自由分配时间，并考虑了仿射的生产率函数。在他的模型中，技能存量以速率 $d>0$ 折旧，技术进步率减去经济贴现率得到净增长率 $s$。其分类要求 $d-s>0$，最优安排可以包含一段边工作边训练以维持技能的时期。若把折旧率设为零，令生产率为技能存量的仿射函数，再限定只切换一次，就得到式（20）。本文的 $d=0$、$s=1$ 算例超出了其分类的适用范围。

**边做边学。** von Weizsäcker 在第 7(b) 节建议将工作经验对技能的贡献纳入模型，并提及已开展的初步研究 [7，第 256–257 页]。定理 5.2 讨论这一问题的线性情形。相关研究同时考虑专门训练和边做边学 [8, 14]，也考察了知识折旧下科研人员如何分配学习与产出时间 [9]。在 Weiss 的模型 [13，第 3 节] 中，将可用工时和工资尺度都归一化为 1，令能力增长率为 $b+\Delta h$，就得到本文的能力演化方程。Groth 和 Growiec [11，式（8）和（9）] 的个人教育决策模型在期限内生存概率为 1、工资为受教育时间的仿射函数时，也给出式（20）的优化问题。

**与植物生长模型的联系。** 当 $b=0$、$a>0$、$s\le0$ 时，在 Lindh 等的植物生长与繁殖模型 [12，补充方法 S1，定理 1] 中，取死亡率为 $-s$，状态为 $(1+aH)^2/(2a)$，生长函数为 $v\mapsto\sqrt{2av}$。沿这条路径，状态的变化率为 $h(1+aH)$，单位初始能力的产出价值密度为 $w(1-h)(1+aH)$。在上述范围内，该模型的切换阈值与定理 5.2 一致。该文假定最优策略存在且死亡率非负。本文对两种学习速率和任意实数净增长率直接证明了最优策略的存在性与唯一性。

**Lambert 函数的其他应用。** 式（22）中的求逆也出现在太阳能电池的功率优化 [16，第 2 节] 和定价问题 [17，第 6.1 节] 中。当 $s\ne0$ 时，记 $v=|s|(\tau+1/g)$、$m=|s|(x+1/g)$。略去正的常数因子后，式（20）在 $s>0$ 时化为 $v(e^m-e^v)$，在 $s<0$ 时化为 $v(e^{-v}-e^{-m})$。本文的可行区间为 $|s|/g\le v\le m$。

## 6. 实际约束与结论

定理 1.1 保证，在基准模型中，只做最后一年仍能完成**至少 63.21%** 的工作。若研究前沿不断推进，$r-\lambda$ 决定晚做的工作有多大价值。定理 5.1 中，先训练优于立即以固定能力开始产出的充要条件是 $g>g_{\mathrm{crit}}$。以下两个四年制算例都取 $b=0$，各速率均以年为时间单位。

- 当 $r_{\mathrm{eff}}=-0.5$、$g=1$ 时，阈值约为 0.5783。后期工作的权重较低，但先训练 0.629 年，仍能比能力固定、立即产出的策略多获得约 12.1% 的总价值。
- 当 $r_{\mathrm{eff}}=1$、$g=0.01$ 时，阈值约为 0.0187。后期工作的权重较高，但立即开始产出最优。

**实际约束。** 同行评审、望远镜或实验室排期、加工制造和资格考试都需要时间。若把工作集中到最后，假说被否定或数据处理流程出错时，补救的机会就会减少。实际应用还需估计这些环节的耗时、工具进步和前沿折减的速率，以及边做边学的速度。

**哪些条件能保住下界？** 即使工具升级的节奏不均匀，只要满足定理 1.2 的增长条件，最后一年仍能保住 63.21% 这一最优下界。在指数增长且技能不退化的条件下，定理 4.2 给出了长期产出占比为正的充要条件。若研究者能边做边学，决定是否值得先训练的是训练相对于实践多带来的能力增量。比较两种策略时，必须让双方拥有同样的学习机会。这些结论以共享技术进步和固定截止日期为前提，算例中的速率均为假设值。

**工作分工。** Rongjun Huang 提出大睡觉思想实验、原始函数和个人能力系数。Gemini 协助建立初始模型并撰写初稿。Codex 协助核查文献，推导两个推广结果、时间分配定理及其证明，制作双语版本和互动演示，并编写数值检验与 Lean 证明。

**复现插图。** [绘图脚本](plot_phd_deep_sleep_law.py) 生成矢量 PDF 和 600 dpi PNG。

## 参考文献

1. A. Kennedy (2006). [Interstellar travel: The wait calculation and the incentive trap of progress](https://gwern.net/doc/statistics/decision/2006-kennedy.pdf). *Journal of the British Interplanetary Society* **59**, 239–246.
2. R. Heller (2017). [Relativistic generalization of the incentive trap of interstellar travel with application to Breakthrough Starshot](https://doi.org/10.1093/mnras/stx1493). *Monthly Notices of the Royal Astronomical Society* **470**, 3664–3671.
3. C. Gottbrath, J. Bailin, C. Meakin, T. Thompson and J. J. Charfman (1999). [The effects of Moore’s law and slacking on large computations](https://arxiv.org/abs/astro-ph/9912202). Preprint, arXiv:astro-ph/9912202.
4. L. Van Valen (1973). [A new evolutionary law](https://www.mn.uio.no/ibv/english/research/sections/ebe/van-valen/evolutionary-theory/volume-1/vol-1-no-1-pages-1-30-l-van-valen-a-new-evolutionary-law.pdf). *Evolutionary Theory* **1**, 1–30.
5. NIST. [Lambert $W$-function](https://dlmf.nist.gov/4.13). *Digital Library of Mathematical Functions*, §4.13, Eq. 4.13.1.
6. Y. Ben-Porath (1967). [The production of human capital and the life cycle of earnings](https://doi.org/10.1086/259291). *Journal of Political Economy* **75**, 352–365.
7. C. C. von Weizsäcker (1967). [Training policies under conditions of technical progress: A theoretical treatment](https://files.eric.ed.gov/fulltext/ED024138.pdf#page=242). In *Mathematical Models in Educational Planning*, OECD, Paris, pp. 245–257.
8. M. R. Killingsworth (1982). [“Learning by doing” and “investment in training”: A synthesis of two “rival” models of the life cycle](https://doi.org/10.2307/2297274). *The Review of Economic Studies* **49**, 263–271.
9. A. J. Novák and G. Feichtinger (2022). [Accumulation and obsolescence of research knowledge](https://doi.org/10.1007/s10100-021-00755-4). *Central European Journal of Operations Research* **30**, 1151–1166.

10. L. Egghe (2010). [A model showing the increase in time of the average and median reference age and the decrease in time of the Price Index](https://doi.org/10.1007/s11192-009-0057-3). *Scientometrics* **82**, 243–248.
11. C. Groth and J. Growiec (2017). [Do Mincerian wage equations inform how schooling influences productivity?](https://eusp.org/sites/default/files/archive/ec_dep/wp/Ec-2017_04.pdf) European University at St. Petersburg, Department of Economics, Working Paper 2017/04.
12. M. Lindh, J. Johansson, K. Bolmgren, N. L. P. Lundström, Å. Brännström and N. Jonzén (2016). [Constrained growth flips the direction of optimal phenological responses among annual plants](https://doi.org/10.1111/nph.13706). *New Phytologist* **209**, 1591–1599. Methods S1, Theorem 1.
13. Y. Weiss (1986). [The determination of life cycle earnings: A survey](https://doi.org/10.1016/S1573-4463%2886%2901014-3). In *Handbook of Labor Economics*, vol. 1, 603–640.
14. M. Bils and P. J. Klenow (2000). [Does schooling cause growth?](https://doi.org/10.1257/aer.90.5.1160) *American Economic Review* **90**, 1160–1183.
15. K. Sigman (2009). [Gambler's ruin problem](https://www.columbia.edu/~ks20/stochastic-I/stochastic-I-GRP.pdf). Columbia University, Propositions 1.1–1.2.
16. A. Sanchez Garcia and R. Strandberg (2021). [Analytical modeling of the maximum power point with series resistance](https://doi.org/10.3390/app112210952). *Applied Sciences* **11**, 10952.
17. J. Correa, D. Pizarro and G. J. Vulcano (2024). [The value of observing the buyers’ arrival time in dynamic pricing](https://doi.org/10.1287/mnsc.2023.4794). *Management Science* **70**, 2107–2121.

## 符号表

时间以年计，速率以年⁻¹ 计。令 $x\to\infty$ 时，冲刺时长 $k$ 和其余模型参数均保持不变。第 4 节中的 $\tau$ 表示已过去的时间，第 5 节则用 $\tau$ 表示切换时刻，用 $a,b$ 表示两种学习速率。

**表 4。** 全文符号及含义，按章节排列。

| 符号 | 含义 | 节 |
|:---|:---|---:|
| $a,\ b$ | 全程投入者与沉睡者 | 1 |
| $t,\ n$ | 日历时间与共同入学时刻。第 5 节从零开始计时。 | 1 |
| $x$ | 学制。基准模型取整数 $x\ge2$，从定理 1.2 起可取实数 $x>0$。 | 1 |
| $A(t),\ A_0$ | 单位能力的生产率及其在 $t=0$ 时的初值 $A_0>0$ | 1–2 |
| $W_a,\ W_b$ | 两人的累积产出 | 1 |
| $\mathcal{S}(x)$ | 大睡觉函数。$r=1$、能力相同且恒定时最后一年的产出占比 | 1 |
| $e,\ \ln,\ \coth$ | 自然对数的底、自然对数与双曲余切 | 1 |
| $y,\ C_0$ | 反函数中的函数值 $y=\mathcal{S}(x)$ 与积分常数 | 1 |
| $P(t),\ I(t),\ G$ | 共同生产率、累计产出及任意长度为 $k$ 的时段内生产率增长倍数的下界 | 1 |
| $r,\ T_2$ | 生产率增长率与翻倍时间，$r=\ln 2/T_2>0$ | 2 |
| $k,\ k^*$ | 末期冲刺时长 $0<k\le x$ 与追平所需的最短时长 | 2 |
| $\alpha,\ \beta$ | 两人的初始能力系数，均为正 | 2 |
| $P_a(t),\ P_b(t)$ | 两人在工作时的瞬时生产率 | 2 |
| $f,\ (\beta/\alpha)_{\mathrm{crit}}$ | 一般模型的产出比 $W_b/W_a$ 与追平所需的能力比 | 2 |
| $\eta(k)$ | 两人单位工作时间的平均产出之比 | 2 |
| $\lambda,\ r_{\mathrm{eff}}$ | 前沿折减率 $\lambda\ge0$ 与净增长率 $r-\lambda$ | 3 |
| $V_a,\ V_b,\ f_{\mathrm{infl}}$ | 前沿折减后的累积价值及其比值 $V_b/V_a$ | 3 |
| $\mu,\ \Phi(\mu)$ | 折减率与增长率之比 $\lambda/r$ 及同等能力下的极限占比 | 3 |
| $\gamma$ | 当 $\lambda>r$ 时，折减率超过增长率的部分 $\lambda-r$ | 3 |
| $\tau=t-n$ | 技能模型中自入学起经过的时间 | 4 |
| $u_a,\ u_b$ | 两人在工作期间的能力系数 | 4 |
| $g,\ \delta$ | 相对初始能力的线性学习斜率与睡眠期间的技能衰退率 | 4 |
| $s,\ L,\ h$ | 已工作时长、工作区间长度与距截止日期的剩余时间 | 4 |
| $u(s),\ M,\ \lambda_L$ | 饱和模型的能力乘数、最大额外增幅与趋于饱和的速率 | 4 |
| $f_{\mathrm{dyn}},\ f_{\mathrm{sat}}$ | 线性学习与饱和学习下的产出比 | 4 |
| $\ell,\ U,\ B(L),\ v$ | 实际工作时长、能力乘数的极限、加权能力积分与距截止日期的时间 | 4 |
| $u_0,\ g$ | 训练开始时的能力与专门训练时相对初始能力的学习斜率 | 5 |
| $\tau,\ \tau^*$ | 由训练转为产出的时刻与最优切换时刻 | 5 |
| $V_c(\tau)$ | 在 $\tau$ 时刻切换一次所获的累积价值 | 5 |
| $g_{\mathrm{crit}}$ | 学习斜率的临界值，高于此值时先训练有利 | 5 |
| $z,\ C$ | 换元量 $z=r_{\mathrm{eff}}(x-\tau^*)$ 和 $C=1+r_{\mathrm{eff}}(x+1/g)$ | 5 |
| $W_0$ | Lambert $W$ 函数的实数主支 | 5 |
| $s,\ A_s(L),\ w(t)$ | 净增长率 $r_{\mathrm{eff}}$、指数函数积分与价值权重 | 5 |
| $a,\ b,\ \Delta$ | 专门训练与边做边学时每年的能力增量及其差 $a-b$ | 5 |
| $h(t),\ H(t),\ J[h]$ | 训练时间占比、累计训练时长与总价值 | 5 |
| $Q(t),\ F(t,y),\ y$ | 剩余时段的权重积分、边际收益与累计训练时长的取值 | 5 |
| $[z]_+,\ q,\ C_q$ | 正部、相对学习优势 $\Delta/a$ 和 Lambert 函数换元量 | 5 |
