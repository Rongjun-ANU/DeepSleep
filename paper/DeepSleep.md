# The DeepSleep Theorem

**Research Productivity, Human Learning and Optimal Time Allocation under Exponential Technological Progress**

Rongjun Huang<br>
Lean proof completed on 27 December 2026

[简体中文](DeepSleep_CN.md) · [References](../REFERENCES.md) · English working edition

## Abstract

A student who sleeps until the final year can still produce **at least 63.21%** of a full-time peer's cumulative output, however long the program lasts. This guarantee assumes equal, fixed ability, shared access to artificial intelligence (AI) and productivity $e^t$ with time in years. The DeepSleep function $\mathcal{S}(x)$ gives the fraction for a program of $x$ years. It falls from 64.39% at four years to 63.64% at five and approaches the sharp lower bound $1-e^{-1}$ from above.

The guarantee also holds under uneven progress if productivity rises at least $e$-fold over every rolling year. A frontier discount as large as tool growth drives the limiting value share to zero. With exponential tool growth, no skill decay and a common nondecreasing learning curve, the final sprint retains a positive limiting share exactly when skill stays bounded. Finally, we allow researchers to divide time between training and productive work. When both activities build skill linearly, the difference between their learning rates determines whether any dedicated training pays. If it does, the unique optimum starts with full-time training.

## 1. The DeepSleep guarantee

Can someone who sleeps through the first $x-1$ years of a PhD still do most of the work in the final year? A later spacecraft can arrive first if propulsion improves fast enough [1, 2]. For a large computation, waiting to buy a faster computer can shorten the time to completion [3]. Here both students can adopt every new tool immediately. They share a deadline, so we compare how much they produce by that date.

### 1.1. The DeepSleep function and the 63.21% guarantee

Two equally skilled students enter at time $n$ and graduate at $n+x$, where $x\ge2$ is an integer. Their skill stays fixed. Student $a$ works throughout. Student $b$ sleeps for $x-1$ years and works only in the final year. Assume productivity $A(t)=e^t$, a doubling every $\ln 2$ years (8.32 months). Integrating over each student's working time gives the **DeepSleep function**.

$$
\begin{aligned}
\mathcal{S}(x)=\frac{W_b}{W_a}
&=\frac{\int_{n+x-1}^{n+x}e^t\,dt}{\int_n^{n+x}e^t\,dt}\\
&=\frac{e^x-e^{x-1}}{e^x-1}
=\frac{1-e^{-1}}{1-e^{-x}}.
\end{aligned}
\tag{1}
$$

The common factor $e^n$ cancels. The sleeper produces exactly as much as $a$ does in the final year, so $\mathcal{S}(x)$ is also the final year's share of $a$'s total output.

**Theorem 1.1 (DeepSleep guarantee).** In this model, working only in the final year guarantees **at least 63.21%** of the full-time student's output for every integer $x\ge2$. More precisely,

$$
\boxed{1-e^{-1}<\mathcal{S}(x)<1,\qquad \lim_{x\to\infty}\mathcal{S}(x)=1-e^{-1}\approx63.21\%.}
\tag{2}
$$

No larger constant than $1-e^{-1}$ works for all durations.

*Proof.* Since $1-e^{-1}<1-e^{-x}<1$ for $x>1$, Eq. (1) gives both strict inequalities. The denominator increases to one, so $\mathcal{S}(x)$ decreases to the stated bound.

Starting from the work integrals, Lean and Mathlib establish the sharp bound and enclose it strictly between $6321/10000$ and $12643/20000$, certifying the rounding to 63.21%.

This ratio also appears in bibliometrics. Egghe [10, §II.4, Eqs. (5)–(8)] computes the fraction of references from a recent interval under exponential growth. A one-year interval and annual growth factor $e$ give (1), its limit and the difference in (3). Here shared access to every upgrade turns that fraction into a comparison between two researchers.

### 1.2. How quickly does the share approach the bound?

For a four-year PhD, the final year accounts for 64.39% of all output and the first three years together account for 35.61%. A fifth year brings the final year's share to 63.64%, just 0.43 percentage points above the bound. The exact excess is

$$
\mathcal{S}(x)-(1-e^{-1})=\frac{1-e^{-1}}{e^x-1}.
\tag{3}
$$

![DeepSleep function approaching 63.21% from above, with markers for years 2 through 5](figures/fig0_deepsleep_S_x.png)

**Figure 1.** The DeepSleep function for $x>0$. The model starts at integer $x=2$. Dots mark $x=2,3,4,5$, and the horizontal dashed line marks the sharp lower bound. The grey dashed segment shows the extension below two years.

Figure 1 extends $\mathcal{S}$ to real $x>0$ to show the shape of the curve. Only integers $x\ge2$ describe the original experiment. For $0<x<1$ the formula gives $\mathcal{S}(x)>1$ because a one-year sprint would start before enrolment. At $x=1$ both students work for the entire program.

On the positive half-line $\mathcal{S}(x)=\tfrac{1-e^{-1}}{2}(1+\coth(x/2))$. It has a simple pole at zero and

$$
\begin{aligned}
\mathcal{S}'(x)&=-\frac{(1-e^{-1})e^x}{(e^x-1)^2}<0,\\
\int \mathcal{S}(x)\,dx&=(1-e^{-1})\ln(e^x-1)+C_0.
\end{aligned}
\tag{4}
$$

For $y>1-e^{-1}$ the inverse is

$$
x=\ln\left(\frac{y}{y-(1-e^{-1})}\right).
$$

Table 4 lists the notation used throughout the paper.

### 1.3. A guarantee for uneven progress

Does the guarantee require a smooth exponential path? Imagine tools that improve in bursts. What matters for a lower bound is how today's productivity compares with productivity one sprint earlier.

**Theorem 1.2 (growth over every rolling interval).** Let $x\ge k>0$ be real durations, with time measured from entry. Both students have equal fixed skill and use the same positive, locally integrable productivity $P(t)$. Write $I(t)=\int_0^t P(v)\,dv$. Suppose that for a fixed $G>1$,

$$
P(t+k)\ge G P(t)\qquad (0\le t\le x-k).
$$

Then the final $k$ years account for a share satisfying

$$
\frac{I(x)-I(x-k)}{I(x)}
\ge 1-\frac1G+\frac{I(k)}{G I(x)}>1-\frac1G.
$$

*Proof.* Integrate the growth condition over $[0,x-k]$ and shift the variable by $k$. This gives

$$
G I(x-k)\le\int_k^x P(v)\,dv=I(x)-I(k).
$$

Divide by $G I(x)>0$ and use $I(k)>0$. The path $P(t)=G^{t/k}$ attains equality in the first bound. As $x$ increases, $I(k)/I(x)$ tends to zero on this path, proving sharpness over all horizons.

For $k=1$ and $G=e$, even a staircase of annual upgrades $P(t)=e^{\lfloor t\rfloor}$ preserves **at least 63.21%**. The condition compares every pair of dates one year apart. Checking only the last pair can mislead. Over four years $P(t)=1+(e-1)\max(t-3,0)^3$ has $P(4)/P(3)=e$, yet the final year accounts for only 32.27% of total output.

## 2. General exponential growth and intrinsic ability

### 2.1. Doubling time and sprint duration

Let $A(t)=A_0e^{rt}$ with $A_0>0$, $T_2>0$ and $r=\frac{\ln 2}{T_2}$. Allow any real duration $x>0$ and a final sprint of length $0<k\le x$. Students $a$ and $b$ have fixed ability multipliers $\alpha>0$ and $\beta>0$. During their respective active intervals, their production rates are

$$
P_a(t)=\alpha A_0e^{rt},\qquad P_b(t)=\beta A_0e^{rt}.
\tag{5}
$$

Integrating over $[n,n+x]$ and $[n+x-k,n+x]$ and cancelling the common factors gives

$$
\begin{aligned}
f(x;r,k,\alpha,\beta)=\frac{W_b}{W_a}
&=\frac{\beta}{\alpha}\frac{1-e^{-rk}}{1-e^{-rx}}\\
&=\frac{\beta}{\alpha}\frac{1-2^{-k/T_2}}{1-2^{-x/T_2}}.
\end{aligned}
\tag{6}
$$

With unequal abilities this is a ratio of two outputs and can exceed one. For a fixed ability ratio and a fixed sprint, the number of doublings during that sprint determines the limit,

$$
\lim_{x\to\infty}f(x;r,k,\alpha,\beta)
=\frac{\beta}{\alpha}\left(1-2^{-k/T_2}\right).
\tag{7}
$$

At fixed $x$ and $k$, as $T_2\to\infty$ we have $r\to0^+$. To first order, $1-e^{-rk}\sim rk$ and $1-e^{-rx}\sim rx$, so the ratio tends to $\frac{\beta}{\alpha}\frac{k}{x}$.

### 2.2. Catching up, breaking even and output per unit of active time

**Corollary 2.1 (overtaking threshold and break-even wake-up time).** The sleeper matches or exceeds the full-time student's output, $W_b\ge W_a$, exactly when

$$
\frac{\beta}{\alpha}\ge
\left(\frac{\beta}{\alpha}\right)_{\mathrm{crit}}
=\frac{1-e^{-rx}}{1-e^{-rk}}
=\frac{1-2^{-x/T_2}}{1-2^{-k/T_2}}.
\tag{8}
$$

For $\beta\ge\alpha$ the minimum sprint length to match $W_a$ is

$$
k^*=-\frac{1}{r}\ln\left[1-\frac{\alpha}{\beta}(1-e^{-rx})\right].
\tag{9}
$$

*Derivation.* Both exponential differences in (6) are positive. Rearranging gives (8). The ratio increases strictly in $k$, so solving the equality gives (9). With equal abilities $k^*=x$. With $\beta<\alpha$ even $k=x$ leaves $b$ behind.

At $r=1$ and $k=1$, the finite-duration threshold is strictly less than $\frac{e}{e-1}\approx1.582$. At that exact ability ratio, $b$ wins for every finite $x\ge1$, and the ratio of outputs approaches one as $x\to\infty$.

**Table 1.** Canonical examples with $r=1$ per year and $T_2=\ln 2$ years. The output ratio and ability threshold assume a one-year sprint. The last column solves for the sprint length at twice the ability.

| Duration $x$ | Example | $\mathcal{S}(x)$ at equal ability | Critical $\beta/\alpha$ | $k^*$ for $\beta/\alpha=2$ |
|---:|:---|---:|---:|---:|
| 2 years | Master's | 73.11% | 1.368 | 0.566 years (6.8 months) |
| 3 years | Australian or UK PhD | 66.52% | 1.503 | 0.645 years (7.7 months) |
| 4 years | Four-year PhD | 64.39% | 1.553 | 0.675 years (8.1 months) |
| 5 years | North American PhD | 63.64% | 1.571 | 0.686 years (8.2 months) |
| $\infty$ | Limit | 63.21% | $\frac{e}{e-1}\approx1.582$ | $\ln 2\approx0.693$ years (8.3 months) |

**Remark 2.2 (return on effort and the deadline limit).** For equal abilities, divide each student's total by their time spent working. The ratio of these averages is

$$
\begin{aligned}
\eta(k)&=\frac{W_b(k)/k}{W_a/x}
=\frac{x}{k}\frac{1-e^{-rk}}{1-e^{-rx}},\\
\lim_{k\to0^+}\eta(k)&=\frac{rx}{1-e^{-rx}}.
\end{aligned}
\tag{10}
$$

With $x=4$ and $r=1$, a one-year sprint gives $\eta(1)\approx2.58$. As the sprint shrinks to zero, this relative productivity approaches 4.07 while the sleeper's total output tends to zero.

![Output ratios by duration and ability thresholds by doubling time](figures/fig1_deep_sleep_and_phase.png)

**Figure 2.** (a) For equal abilities and $k=1$, curves for several doubling times approach positive limits. The constant-productivity benchmark is $1/x$. (b) The break-even curves for $x=2,3,4,5$ and the limiting curve separate three regions for durations of at least two years. Above the limiting curve the sleeper always wins. Below the two-year curve the full-time student always wins. Between them the outcome depends on duration.

## 3. Problem inflation, scooping and the Red Queen transition

As tools spread, other researchers can solve easier problems first and raise the standard for a publishable result. Model this change by assigning each unit of work completed at time $t$ a value $e^{-\lambda t}$, where $\lambda\ge0$. The weight describes a moving research frontier. It does not specify the probability that a particular result will be scooped.

The adjusted production rate is proportional to $e^{(r-\lambda)t}$. With $r_{\mathrm{eff}}=r-\lambda$, the cumulative value ratio becomes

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

For $\alpha=\beta$ define the control parameter $\mu=\lambda/r$. At fixed $r>0$ and $k>0$, the limiting share serves as an order parameter,

$$
\Phi(\mu)=\lim_{x\to\infty}\frac{V_b}{V_a}
=\begin{cases}
1-e^{-rk(1-\mu)},&\mu<1,\\
0,&\mu\ge1.
\end{cases}
\tag{12}
$$

At the **Red Queen point** $\mu=1$, $\Phi$ is continuous. Its left derivative is $-rk$ and its right derivative is zero. The kink appears in the infinite-duration limit. For finite $x$, the integral ratio varies smoothly through $r_{\mathrm{eff}}=0$.

- **Deep Sleep phase** ($\lambda<r$). AI growth outpaces the discount. The limiting share is $1-e^{-(r-\lambda)k}$.
- **Red Queen point** ($\lambda=r$). In Van Valen's evolutionary metaphor [4], keeping up takes all the gains. Each active year contributes equal value and the share is $k/x$.
- **Early-bird phase** ($\lambda>r$). Write $\gamma=\lambda-r>0$. For general abilities (11) becomes

$$
f_{\mathrm{infl}}
=\frac{\beta}{\alpha}e^{-\gamma(x-k)}
\frac{1-e^{-\gamma k}}{1-e^{-\gamma x}}.
\tag{13}
$$

Shifting a fixed sprint one year later multiplies its value by $e^{-\gamma}$. At fixed $k$, the ratio in (13) decays exponentially as $x$ grows. For $x=4$, $r=1$, $k=1$ and equal abilities, the shares at $\mu=0,1,1.5,2$ are 64.4%, 25.0%, 10.2% and 3.2%, respectively.

The same ratio occurs in the classical gambler's ruin problem [15, Propositions 1.1–1.2]. For integer $0<k<x$ take initial capital $k$, target $x$ and loss-to-win odds $e^{-r_{\mathrm{eff}}}$. The probability of reaching the target before zero equals (11) at equal skill. The research model also admits real durations.

## 4. Human learning and skill decay during sleep

Active research can build judgement, technical skill and the ability to direct AI tools. Return to raw output $W$ with $r>0$. Let $\tau=t-n$ denote elapsed time. Skill grows linearly during active work at slope $g\ge0$ relative to the starting level. During sleep it decays at rate $\delta\ge0$. Thus

$$
u_a(\tau)=\alpha(1+g\tau),\quad 0\le\tau\le x,
\tag{14}
$$

$$
u_b(\tau)=\beta e^{-\delta(x-k)}
\left[1+g\big(\tau-(x-k)\big)\right],\quad x-k\le\tau\le x.
\tag{15}
$$

Integrating $u(\tau)A_0e^{r(n+\tau)}$ by parts on each active interval gives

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

**Proposition 4.1 (loss and recovery of the positive limit).** Fix the sprint length $k>0$ as $x\to\infty$.

**(i) Unbounded linear learning.** For $g>0$ and $\delta=0$,

$$
f_{\mathrm{dyn}}(x)=\frac{W_b}{W_a}
\sim\frac{\beta}{\alpha}
\frac{1+gk-\frac{g}{r}-\left(1-\frac{g}{r}\right)e^{-rk}}{gx}
\longrightarrow0.
\tag{18}
$$

Divide both square brackets in (16) and (17) by $e^{rx}$. The sleeper's bracket becomes constant and the full-time student's grows as $gx$. Earlier work has value even if its direct output carries little weight. It lets $a$ use the best tools with a skill multiplier of $1+gx$ at the deadline. Positive $\delta$ multiplies the ratio by a further $e^{-\delta(x-k)}$.

**(ii) Saturating skill.** Suppose $\delta=0$ and each student's skill multiplier after $s$ active years is $u(s)=1+M(1-e^{-\lambda_Ls})$, where $M\ge0$ and $\lambda_L>0$. For $r\ne\lambda_L$ the limiting ratio is positive,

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

To see this, divide each output by its initial ability and by the final AI factor $A_0e^{r(n+x)}$. For an active interval of length $L$, write $h=L-s$ for the time remaining until the deadline. This gives

$$
\begin{aligned}
\int_0^L u(s)e^{-r(L-s)}\,ds
={}&\frac{1+M}{r}(1-e^{-rL})\\
&-M\frac{e^{-\lambda_LL}-e^{-rL}}{r-\lambda_L}.
\end{aligned}
$$

The integral is strictly positive at $L=k$. For $M>0$, $u(s)<1+M$ at every finite $s$, so this integral at $L=k$ is strictly below $(1+M)(1-e^{-rk})/r$. At $L=x$ it approaches $(1+M)/r$. Taking the ratio and restoring the ability factors gives (19), strictly below the static limit for $M>0$.

**Equal rates.** At $\lambda_L=r$ the quotient in the last term becomes $Le^{-rL}$ by continuity. Thus (19) extends to

$$
\lim_{x\to\infty} f_{\mathrm{sat}}(x)
=\frac{\beta}{\alpha}
\left[1-e^{-rk}-\frac{Mrk}{1+M}e^{-rk}\right].
$$

**Table 2.** Four-year PhD with $r=1$ per year, $k=1$ year and $\beta/\alpha=1$. Rates use years as the unit of time.

| Skill model | $W_b/W_a$ at $x=4$ | Behaviour as $x\to\infty$ |
|:---|---:|:---|
| Constant, $g=0$, $\delta=0$ | 64.39% | Approaches 63.21% |
| Linear, $g=0.25$, $\delta=0$ | 41.70% | Decays as a constant times $1/x$ |
| Linear, $g=0.50$, $\delta=0$ | 32.76% | Decays as a constant times $1/x$ |
| Linear with decay, $g=0.50$, $\delta=0.20$ | 17.98% | Exponential decay times $1/x$ |
| Saturating, $M=2$, $\lambda_L=0.4$, $\delta=0$ | 38.07% | Approaches 29.61% |

### 4.1. Exactly when does a positive share survive?

**Theorem 4.2 (bounded skill criterion).** Fix $r>0$, $k>0$ and $\alpha,\beta>0$. Suppose that both researchers share a positive, nondecreasing skill multiplier $u(\ell)$ as a function of active time $\ell\ge0$. Let $U=\lim_{\ell\to\infty}u(\ell)$, possibly infinite. With no skill decay during sleep,

$$
\lim_{x\to\infty}\frac{W_b}{W_a}>0
\quad\Longleftrightarrow\quad U<\infty.
$$

*Proof.* Measure time $v$ backwards from the deadline and cancel the common final productivity. Including the multiplicative sleep penalty of (15) gives

$$
B(L)=\int_0^L e^{-rv}u(L-v)\,dv,\qquad
\frac{W_b}{W_a}=\frac{\beta}{\alpha}e^{-\delta(x-k)}\frac{B(k)}{B(x)}.
$$

For $t\ge0$, $h>0$ and $L\ge t+h$, keeping just the last $h$ years gives $(1-e^{-rh})u(t)\le rB(L)\le u(L)$. Taking $t$ and then $h$ large gives $B(L)\to U/r$, even for $U=\infty$. Also $0<B(k)<\infty$. Thus at $\delta=0$,

$$
\lim_{x\to\infty}\frac{W_b}{W_a}
=\begin{cases}
(\beta/\alpha)\,r B(k)/U,&U<\infty,\\
0,&U=\infty .
\end{cases}
$$

For $\delta>0$, $B(x)\ge B(k)$ and the sleep penalty forces the limit to zero in both cases. This completes the proof.

Even logarithmic learning, $u(\ell)=1+\log(1+\ell)$ in year units, eventually removes the positive floor. Bounded learning preserves a positive share at zero decay, but Table 2 shows that the share can be far below 63.21%.

## 5. Optimal control and the Stealth Training Theorem

### 5.1. Training followed by production at fixed skill

How much early production is worth giving up to become more effective later? In this section $\tau$ denotes the **switch time**. The first model permits a single switch and separates training from production.

1. **Stealth training** on $[0,\tau]$. The researcher produces nothing while developing judgement, technical depth and skill in directing AI. Starting from $u_0>0$, ability reaches $u_0(1+g\tau)$.
2. **Production sprint** on $[\tau,x]$. The researcher produces continuously with ability fixed at the level attained at the switch.

With $r_{\mathrm{eff}}=r-\lambda$, adjusted value is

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

At $r_{\mathrm{eff}}=0$ this becomes $V_c(\tau)=u_0(1+g\tau)(x-\tau)$.

**Theorem 5.1 (training threshold and exact Lambert $W$ solution).** Let $x>0$, $u_0>0$, $g>0$ and $r_{\mathrm{eff}}\in\mathbb R$. The objective (20) on $[0,x]$ has a unique maximizer $\tau^*\in[0,x)$. Define

$$
g_{\mathrm{crit}}(r_{\mathrm{eff}},x)
=\begin{cases}
\dfrac{r_{\mathrm{eff}}}{e^{r_{\mathrm{eff}}x}-1},&r_{\mathrm{eff}}\ne0,\\[6pt]
\dfrac{1}{x},&r_{\mathrm{eff}}=0.
\end{cases}
\tag{21}
$$

If $g\le g_{\mathrm{crit}}$, immediate production is optimal, so $\tau^*=0$. If $g>g_{\mathrm{crit}}$, the optimal training time is positive. With $C=1+r_{\mathrm{eff}}\left(x+\frac{1}{g}\right)$ and $W_0$ the principal Lambert $W$ branch,

$$
\tau^*=\begin{cases}
\dfrac{W_0(e^C)-1}{r_{\mathrm{eff}}}-\dfrac{1}{g},&r_{\mathrm{eff}}\ne0,\\[6pt]
\dfrac12\left(x-\dfrac1g\right),&r_{\mathrm{eff}}=0.
\end{cases}
\tag{22}
$$

*Proof.* For $r_{\mathrm{eff}}\ne0$, differentiating (20) gives

$$
\frac{1}{u_0}\frac{dV_c}{d\tau}
=e^{r_{\mathrm{eff}}\tau}\left[
g\frac{e^{r_{\mathrm{eff}}(x-\tau)}-1}{r_{\mathrm{eff}}}
-(1+g\tau)\right].
$$

The bracket has derivative $-g(e^{r_{\mathrm{eff}}(x-\tau)}+1)<0$ and value $-(1+gx)<0$ at $\tau=x$. All factors outside it are positive. If the bracket starts nonpositive, the objective decreases strictly after zero, including the threshold case. If it starts positive, it crosses zero exactly once. The objective increases before that crossing and decreases afterwards. Since $\frac{e^{r_{\mathrm{eff}}x}-1}{r_{\mathrm{eff}}}>0$ for either sign of the rate, the second case occurs exactly when $g>g_{\mathrm{crit}}$.

At the interior maximum put $z=r_{\mathrm{eff}}(x-\tau^*)$. The stationary equation gives $e^z+z=C$. Thus $C-z=e^z>0$. Multiplying this equality by $e^{C-z}$ gives

$$
(C-z)e^{C-z}=e^C.
$$

Hence $C-z=W_0(e^C)$ [5]. Substituting back gives the first line of (22). At zero net growth, $\frac{1}{u_0}\frac{dV_c}{d\tau}=gx-1-2g\tau$. Its sign gives the threshold $1/x$ and the second line of (22). This proves the theorem.

**Four-year example.** For fixed positive $r_{\mathrm{eff}}$, the threshold decreases exponentially as $x$ grows. At $x=4$ and $r_{\mathrm{eff}}=1$, $g_{\mathrm{crit}}\approx0.0187$ per year. A linear gain of 2% of initial skill per year already exceeds it. At $g=0.5$ per year, the optimum allocates 2.33 years (58%) to training and 1.67 years to production. Then $V_c(\tau^*)/V_c(0)\approx1.7902$, a 79% gain over immediate production **with skill fixed at its initial level**.

**What if production also builds skill?** Suppose the researcher can learn while producing at the same slope $g>0$ as in dedicated training. At the same $u_0$ and $r_{\mathrm{eff}}$, the advantage over any two-phase schedule is

$$
\begin{aligned}
&u_0\int_0^x(1+gt)e^{r_{\mathrm{eff}}t}\,dt - V_c(\tau)\\
&\quad=u_0\int_0^\tau(1+gt)e^{r_{\mathrm{eff}}t}\,dt\\
&\qquad+u_0g\int_\tau^x(t-\tau)e^{r_{\mathrm{eff}}t}\,dt>0.
\end{aligned}
$$

Both terms are nonnegative and at least one is positive, including at either endpoint. The full-time learner earns value during the training period and keeps improving after the switch. In the four-year example this gives 2.54 times the static baseline.

### 5.2. Does a single switch remain optimal when work builds skill?

Both activities can build skill. For $x>0$, let $h:[0,x]\to[0,1]$ be any measurable training fraction. The researcher may divide each day between activities or change plans repeatedly. The slopes $a=g_{\mathrm{train}}\ge0$ and $b=g_{\mathrm{work}}\ge0$ measure skill gains per year in units of initial skill. Here $a,b$ denote rates, distinct from the student subscripts. Set $\Delta=a-b$, $s=r_{\mathrm{eff}}\in\mathbb R$, $w(t)=e^{st}$ and $A_s(L)=\int_0^L w(v)\,dv$. With $u_0>0$,

$$
\begin{aligned}
H(t)&=\int_0^t h(v)\,dv,\qquad u(t)=u_0[1+bt+\Delta H(t)],\\
J[h]&=\int_0^x w(t)(1-h(t))u(t)\,dt .
\end{aligned}
$$

Training earns no direct output. Skill accumulates linearly without forgetting and has no terminal reward. The opportunity cost of training includes lost experience at work [14].

**Theorem 5.2 (optimal allocation with learning at work).** Up to changes on a set of measure zero, the unique maximizer trains full time until $\tau^*$ and then works full time. The initial training block has positive length precisely when

$$
\Delta>\frac{1}{A_s(x)}=g_{\mathrm{crit}}(s,x).
$$

Otherwise $\tau^*=0$, including equality. In the interior the unique switch solves

$$
\Delta A_s(x-\tau^*)=1+a\tau^*.
$$

Training must improve skill faster than the work it displaces. The left side uses this difference in rates. The right side uses the entire training rate, since all time up to the switch goes to training. For $b=0$ and $a>0$, Theorem 5.1 also solves the unrestricted problem.

*Proof.* When $\Delta\le0$, immediate work attains at least as much skill everywhere. Any training on a set of positive measure also costs strictly positive output. Suppose $\Delta>0$. Put $Q(t)=\int_t^x w(v)\,dv$. Both $H$ and $Q$ are absolutely continuous, with $H(0)=Q(x)=0$. Integration by parts gives $\int_0^x wH\,dt=\int_0^x hQ\,dt$. Subtracting the value of working throughout yields

$$
\begin{aligned}
\frac{J[h]-J[0]}{u_0}&=\int_0^x h(t)F(t,H(t))\,dt,\\
F(t,y)&=\Delta Q(t)-w(t)(1+bt+\Delta y).
\end{aligned}
$$

For a fixed amount of training $y$, compare its marginal value at $t$ with its value at the earliest feasible date $y$. For $t<x$,

$$
\frac{F(t,y)}{Q(t)}
=\Delta-\frac{1+bt+\Delta y}{A_s(x-t)}.
$$

This decreases strictly in $t$ for every sign of $s$. Since $Q$ is positive and decreasing before $x$, whenever $y<t$ and $F(t,y)\ge0$ we obtain $F(t,y)<F(y,y)$. Negative values and $t=x$ give the same strict upper bound after taking the positive part on the right. Thus, with $[z]_+=\max(z,0)$,

$$
F(t,y)<[F(y,y)]_+\quad(0\le y<t\le x),\qquad
\frac{F(y,y)}{w(y)}=\Delta A_s(x-y)-1-ay.
$$

The last expression decreases strictly to $-1-ax$. Its positive set is exactly $[0,\tau^*)$, with the threshold and root stated above. As $H(t)\le t$, the comparison holds weakly at $y=H(t)$. Apply the chain rule to the primitive of $[F(y,y)]_+$ along the absolutely continuous path $H$.

$$
\frac{J[h]-J[0]}{u_0}
\le\int_0^{H(x)}[F(y,y)]_+\,dy
\le\int_0^x[F(y,y)]_+\,dy.
$$

Training throughout $[0,\tau^*)$ and working thereafter attains both bounds. Equality in the first requires $H(t)=t$ and $F(t,t)\ge0$ almost everywhere that $h(t)>0$. Hence there is no training after $\tau^*$ up to a null set. Equality in the second requires $H(x)\ge\tau^*$ by positivity before the switch. As $h\le1$, this forces full training almost everywhere before $\tau^*$ and proves uniqueness.

The Lean proof works directly with measurable schedules. It verifies the gain identity, the substitution along $H$ and the equality conditions in the original time variable.

**Explicit date.** For an interior solution let $q=\Delta/a$ and $C_q=q+s(x+1/a)$. At $s\ne0$ the switch equation gives $q e^z+z=C_q$ with $z=s(x-\tau^*)$. Thus $(C_q-z)e^{C_q-z}=q e^{C_q}>0$. At $s=0$ the equation is linear. Together these give

$$
\tau^*=\begin{cases}
\dfrac{W_0(qe^{C_q})-q}{s}-\dfrac1a,&s\ne0,\\[6pt]
\dfrac{\Delta x-1}{2a-b},&s=0 .
\end{cases}
$$

**Table 3.** For $x=4$, $s=1$ and $a=0.5$ per year, compare each optimum with immediate production at the **same** rate of learning on the job $b$.

| $b$ per year | $\tau^*$ in years | $J[h^*]/J[0]$ |
|---:|---:|---:|
| 0 | 2.327178 | 1.790237 |
| 0.25 | 1.839170 | 1.161925 |
| 0.48 | 0.045916 | 1.000013 |
| 0.49 | 0 | 1 |
| 0.50 | 0 | 1 |

The gain falls from 79.02% to 16.19% when work builds skill half as fast as dedicated training. At $b\ge0.5-1/(e^4-1)\approx0.48134$ per year, immediate production is optimal.

![Frontier discount, skill dynamics and optimal time allocation](figures/fig2_extensions_phase_and_control.png)

**Figure 3.** (a) The curves for $x=2,3,4,5$ are smooth. Only the limiting curve has a kink at $\lambda/r=1$. (b) The five cases in Table 2 have $\delta=0$ except the red curve ($g=0.5$, $\delta=0.2$). Bounded skill uses $M=2$, $\lambda_L=0.4$. Both panels use $r=1$, $k=1$ and equal ability. (c) At $x=4$ with $b=0$, training is optimal above the red threshold. Contours show the optimal training share $\tau^*/x$.

### 5.3. Relation to earlier allocation models

Ben-Porath [6] and von Weizsäcker [7, pp. 249–254] study when education precedes work. Von Weizsäcker allows fractional allocation and an affine productivity function. His stock of training depreciates at rate $d>0$ and his classification assumes $d-s>0$ in our notation. It includes a mixed phase in which training maintains skill. Setting $d=0$, choosing affine productivity and imposing one switch recovers (20) at the boundary of his model. His assumptions exclude our example $d=0$, $s=1$.

Von Weizsäcker [7, §7(b), pp. 256–257] explicitly proposes including experience acquired at work. Theorem 5.2 examines a linear case of that question. Related models combine both sources of learning [8, 14] and allow scientists to allocate time while knowledge depreciates [9]. In Weiss's framework [13, §3], normalizing hours and the wage scale to one and choosing skill growth $b+\Delta h$ gives our dynamics. Groth and Growiec [11, Eqs. (8)–(9)] give the schooling objective underlying (20) for unit survival and an affine wage.

An exact correspondence also holds for $b=0$, $a>0$, $s\le0$. In the growth and reproduction model of Lindh et al. [12, Methods S1, Theorem 1], take mortality $-s$, state $(1+aH)^2/(2a)$ and growth function $v\mapsto\sqrt{2av}$. The growth rate along this path is $h(1+aH)$ and the reward density is $w(1-h)(1+aH)$. Their switching threshold agrees with ours in this range. The proof above treats both learning rates and all signs of net growth directly.

The scalar Lambert inversion in (22) has counterparts in solar-cell power [16, §2] and pricing [17, §6.1]. For $s\ne0$ set $v=|s|(\tau+1/g)$ and $m=|s|(x+1/g)$. Up to a positive constant, (20) becomes $v(e^m-e^v)$ for $s>0$ and $v(e^{-v}-e^{-m})$ for $s<0$. The feasible interval here is $|s|/g\le v\le m$.

## 6. Practical constraints and conclusions

The final year guarantees at least **63.21%** under the assumptions of Theorem 1.1. With a moving frontier, $r-\lambda$ sets the weight of late work. In Theorem 5.1, training first improves on immediate production at fixed skill exactly when $g>g_{\mathrm{crit}}$. Consider two four-year examples with rates per year.

- At $r_{\mathrm{eff}}=-0.5$ and $g=1$, the threshold is approximately 0.5783. Later work has lower weight, yet training for 0.629 years first increases total value by about 12.1% relative to immediate production at fixed skill.
- At $r_{\mathrm{eff}}=1$ and $g=0.01$, the threshold is approximately 0.0187. Later work has higher weight, yet immediate production is optimal.

**What a real project requires.** Peer review, telescope or laboratory access, fabrication and degree milestones such as qualifying exams all take time. A short sprint leaves fewer opportunities to recover from a failed hypothesis or a broken data pipeline. Applying the model requires estimating these delays, the rates of tool improvement and frontier discounting, and how quickly researchers can learn while producing.

**What remains of the guarantee?** The sharp 63.21% floor extends to irregular upgrades under Theorem 1.2. With exponential progress and no decay, Theorem 4.2 shows exactly when a positive limiting share survives. If work itself teaches the researcher, the threshold applies to the extra skill gained through training. The comparison must use the same learning opportunities on both sides. These conclusions describe a model with shared upgrades and a fixed deadline. The examples use hypothetical rates.

**Contributions.** Rongjun Huang proposed the thought experiment, the original function and the ability multipliers. Gemini helped develop the initial models and draft. Codex assisted with the literature review, the two generalizations, the allocation result and its proof, both editions, the interactive guide and the numerical checks and the Lean proofs.

**Reproducing the figures.** Run the [plotting script](plot_phd_deep_sleep_law.py) to generate Figures 1–3 in vector PDF and 600 dpi PNG formats.

## References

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

## Notation

Time is measured in years and rates in inverse years. The limits as $x\to\infty$ hold $k$ and the other model parameters fixed. In §4, $\tau$ measures elapsed time. In §5, it denotes the chosen switching time.

**Table 4.** Symbols and their meanings, grouped by section.

| Symbol | Meaning | Section |
|:---|:---|---:|
| $a,\ b$ | Full-time student and sleeper, respectively | 1 |
| $t,\ n$ | Calendar time and common start date. Time in §5 starts at zero. | 1 |
| $x$ | Program length. Integer $x\ge2$ in Theorem 1.1, real $x>0$ from Theorem 1.2. | 1 |
| $A(t),\ A_0$ | Productivity at unit skill and its initial scale $A_0>0$ at $t=0$ | 1–2 |
| $W_a,\ W_b$ | Cumulative output of each student | 1 |
| $\mathcal{S}(x)$ | DeepSleep function, the final year's share at $r=1$ and equal fixed skill | 1 |
| $e,\ \ln,\ \coth$ | Base of natural logarithms, natural logarithm and hyperbolic cotangent | 1 |
| $y,\ C_0$ | Value $y=\mathcal{S}(x)$ in the inverse formula and constant of integration | 1 |
| $P(t),\ I(t),\ G$ | Shared productivity, cumulative work and minimum growth factor over each interval of length $k$ | 1 |
| $r,\ T_2$ | Productivity growth rate and doubling time, $r=\ln 2/T_2>0$ | 2 |
| $k,\ k^*$ | Final sprint length $0<k\le x$ and minimum length to break even | 2 |
| $\alpha,\ \beta$ | Positive initial ability multipliers for $a$ and $b$ | 2 |
| $P_a(t),\ P_b(t)$ | Production rates during active work | 2 |
| $f,\ (\beta/\alpha)_{\mathrm{crit}}$ | Output ratio $W_b/W_a$ and ability ratio required to tie | 2 |
| $\eta(k)$ | Ratio of average outputs per unit of active time | 2 |
| $\lambda,\ r_{\mathrm{eff}}$ | Frontier discount rate $\lambda\ge0$ and net growth $r-\lambda$ | 3 |
| $V_a,\ V_b,\ f_{\mathrm{infl}}$ | Frontier-adjusted values and their ratio $V_b/V_a$ | 3 |
| $\mu,\ \Phi(\mu)$ | Discount relative to growth $\lambda/r$ and limiting equal-skill share | 3 |
| $\gamma$ | Excess discount $\lambda-r$ when $\lambda>r$ | 3 |
| $\tau=t-n$ | Elapsed time since enrolment in the skill model | 4 |
| $u_a,\ u_b$ | Skill of each student during active work | 4 |
| $g,\ \delta$ | Linear skill gain per unit of starting skill and rate of skill decay | 4 |
| $s,\ L,\ h$ | Active time, active interval length and time remaining to the deadline | 4 |
| $u(s),\ M,\ \lambda_L$ | Saturating skill factor, maximum extra gain and saturation rate | 4 |
| $f_{\mathrm{dyn}},\ f_{\mathrm{sat}}$ | Output ratios under linear and saturating learning | 4 |
| $\ell,\ U,\ B(L),\ v$ | Active time, limiting skill multiplier, weighted skill integral and time before the deadline | 4 |
| $u_0,\ g$ | Initial skill and linear gain per unit of initial skill during training | 5 |
| $\tau,\ \tau^*$ | Time of the switch from training to production and its optimum | 5 |
| $V_c(\tau)$ | Total adjusted value for a single switch at $\tau$ | 5 |
| $g_{\mathrm{crit}}$ | Learning threshold above which training first pays | 5 |
| $z,\ C$ | Substitutions $z=r_{\mathrm{eff}}(x-\tau^*)$ and $C=1+r_{\mathrm{eff}}(x+1/g)$ | 5 |
| $W_0$ | Principal real branch of the Lambert $W$ function | 5 |
| $s,\ A_s(L),\ w(t)$ | Net rate $r_{\mathrm{eff}}$, exponential integral and value weight | 5 |
| $a,\ b,\ \Delta$ | Skill gains per year in training and production, and their difference $a-b$ | 5 |
| $h(t),\ H(t),\ J[h]$ | Fraction training, accumulated training and total value | 5 |
| $Q(t),\ F(t,y),\ y$ | Remaining weight, marginal gain and a level of accumulated training | 5 |
| $[z]_+,\ q,\ C_q$ | Positive part, relative advantage $\Delta/a$ and Lambert substitution | 5 |
