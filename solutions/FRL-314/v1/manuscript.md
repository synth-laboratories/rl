# Two batches beat equal allocation on every Bernoulli bandit with at least three arms

The same experiment can have a strictly better error exponent on **each** instance without gaining a fixed percentage on **all** instances. We give an explicit rule, prove both statements, and determine when this form of improvement is possible in a common natural exponential family. A separate comparison evaluates the worst-case cost of competing with an oracle that optimizes its sampling proportions for the instance.

## 1. Results

We use the setting of [FRL-314](../../../questions/FRL-314/v1/) and [Wang, Ariu and Proutiere, Open problem 1](https://raw.githubusercontent.com/mlresearch/v235/main/assets/wang24c/wang24c.pdf#page=2). There are $K$ independent streams. A policy at integer budget $T\ge K$ takes $T$ observations in total and outputs one arm. Randomization independent of the streams is allowed. All policies used for a simultaneous guarantee are specified independently of the unknown means. On a unique-best instance $\mu$ let
$$
\Gamma_A(\mu)=\liminf_{T\to\infty}T^{-1}\log(1/p_A(T,\mu)),
$$
where $p_A$ is the probability of recommending any wrong arm, including learner randomness. Logs are natural and a zero probability gives $+\infty$. Write $U$ for equal sampling up to rounding, returning a largest empirical mean. Use a fixed order for ties. Throughout, a policy is a sequence of budget-dependent rules.

**Theorem 1 (strict improvement with one allocation update).** For every fixed $K\ge3$ the answer is **yes**, with strict inequality at every Bernoulli instance in $(0,1)^K$ having a unique best arm. Here is one such algorithm.

1. Set $n=\lfloor T/(2K)\rfloor$. If $n=0$ use $U$. Otherwise collect $n$ observations per arm. Write $S_i$ for the resulting success counts and choose an arm $h$ with a smallest count.
2. Let $W$ be the second largest of the $K$ counts, with multiplicity. Set
$$
s=\left\lfloor\frac{W}{4(K-1)}\right\rfloor,\qquad
N_h=2n-(K-1)s,\qquad N_i=2n+s\quad(i\ne h).
\tag{1}
$$
3. Bring each arm to its indicated total count. Return a largest ordinary empirical mean using all those data. Take any unused pulls from a fixed label in the second batch, and ignore them. All padding in the count-menu variants uses the same convention.

The total in (1) is $2Kn$ and every count is at least $7n/4$. The arm with the lowest pilot count is still eligible to win. Section 3 gives a finite-sample inequality and an explicit strictly positive exponent gain. On $[\delta,1-\delta]^K$ with $0<\delta<1/2$, the guaranteed relative gain is at least $\delta/[8(K-1)]$, **including arbitrarily small positive gaps**. Section 3.4 shows that this coefficient is sharp for our exponential bound.

**Theorem 2 (allocation complexity).** In the same model, a single nonadaptive allocation, even if randomized and followed by an arbitrary decision, cannot weakly dominate $U$ everywhere and improve anywhere. Two batches therefore suffice and are necessary. With unrestricted adaptation times, strict improvement everywhere is possible subject to a cap of $M_T\ge1$ different possible terminal count vectors at budget $T$ if and only if $M_T\to\infty$. A fixed finite menu suffices for weak domination with strict improvement somewhere. More precisely, if the menu size stays bounded on a subsequence, every policy dominating $U$ has **exactly** its exponent on a full region where all means are sufficiently small.

**Theorem 3 (price of learning the allocation).** For a common regular one-parameter natural exponential family write $G$ for the best static exponent with empirical selection, optimized at the true instance as in §2. For Bernoulli rewards and every $K\ge2$,
$$
\sup_A\inf_\mu\frac{\Gamma_A(\mu)}{\Gamma_U(\mu)}=1,\qquad
P_K:=\inf_{A\ {\rm consistent}}\sup_\mu\frac{G(\mu)}{\Gamma_A(\mu)}=K .
\tag{2}
$$
These equalities also hold for maximizing means in the Poisson, fixed-shape negative binomial, gamma and fixed-dispersion Tweedie families with variance powers $1<p<2$. Consistency means $p_A(T,\mu)\to0$ at every instance. The lower bound for $P_K$ works without assuming it. The order in (2) takes the limit in the definition of each exponent **before** the comparison across instances. A uniform multiplicative gain is impossible even though Theorem 1 improves every Bernoulli exponent. For Bernoulli rewards and $K\ge3$, the strictly improving rule (1) attains both minimax values in (2).

**Theorem 4 (criterion for admissibility).** Fix $K\ge3$ and a common nondegenerate regular one-parameter natural exponential family, maximizing the mean. Fix any interior reference mean $m_0$. Let $d$ be the divergence in (3) and $J$ the equal-weight pair cost in (4) below. Consider the following condition on pairs of means $a>b$ in the family,
$$
J(a,b)\longrightarrow\infty,\qquad
\frac{d(m_0,a)}{J(a,b)}\longrightarrow1,\qquad
\frac{d(m_0,b)}{J(a,b)}\longrightarrow0
\tag{A}
$$
along some sequence. The condition is independent of the reference.

* If (A) holds, every policy with $\Gamma_A\ge\Gamma_U$ everywhere satisfies $\Gamma_A=\Gamma_U$ everywhere.
* Otherwise one two-batch policy has $\Gamma_A>\Gamma_U$ at every instance.

In particular equal sampling is admissible in the four unbounded examples of Theorem 3 and in the hyperbolic-secant family. Bernoulli rewards fall on the other side. This is a criterion for the comparison with $U$. Condition (A) alone will not be used to infer an exact static-oracle price.

### Prior work and scope

[Wang, Ariu and Proutiere, Theorem 2.2](https://raw.githubusercontent.com/mlresearch/v235/main/assets/wang24c/wang24c.pdf#page=3) prove the two-arm Bernoulli impossibility. Their Theorems 5.1 and 5.2 analyze Successive Rejects and show it can lose even with three arms. [Imbens, Qin and Wager, Theorem 5 and Example 1](https://arxiv.org/pdf/2506.05329v1#page=8) obtain strict improvement in particular for common-variance Gaussian rewards. [Li and Wan, Theorem 6](https://arxiv.org/pdf/2611.41669v2#page=29) obtain strict improvements by adding a sufficiently small tracking fraction, with an instance-dependent range.

[Peng and Wu, Theorem 7.3](https://raw.githubusercontent.com/zxcipo753/fixed-budget-bai-universal-prices-nef/v1.0.0/main.pdf#page=43) exclude improvement on Bernoulli rewards by nonuniform fixed-weight permanent elimination. Equation (1) changes the allocation with the data and uses every arm in the final comparison. Their [Table 1](https://raw.githubusercontent.com/zxcipo753/fixed-budget-bai-universal-prices-nef/v1.0.0/main.pdf#page=2) gives $K-2/3\le P_K\le K$ for the families in Theorem 3. Their [Theorems 5.1–5.3](https://raw.githubusercontent.com/zxcipo753/fixed-budget-bai-universal-prices-nef/v1.0.0/main.pdf#page=28) include a limitation of using one stationary baseline in a change of measure. The switch in §4 takes place at a count chosen by the policy path. Sections 4 and 6 address questions 2 and 5 in their [list of open problems](https://raw.githubusercontent.com/zxcipo753/fixed-budget-bai-universal-prices-nef/v1.0.0/main.pdf#page=49). Gaussian variance ratios and optimal prices in the sublinear power regime are separate problems.

[Peng and Wu, Theorem 5.5](https://raw.githubusercontent.com/zxcipo753/fixed-budget-bai-universal-prices-nef/v1.0.0/main.pdf#page=33) already give the exact hyperbolic-secant price. Their [Proposition 7.5](https://raw.githubusercontent.com/zxcipo753/fixed-budget-bai-universal-prices-nef/v1.0.0/main.pdf#page=45) proves two-arm admissibility for that family and for Gaussian observations with unrestricted variances. They also [describe Yonezu's earlier three-arm Gaussian policy](https://raw.githubusercontent.com/zxcipo753/fixed-budget-bai-universal-prices-nef/v1.0.0/main.pdf#page=48) retaining a temporarily frozen arm as a possible recommendation. [Degenne](https://proceedings.mlr.press/v195/degenne23a.html) develops fixed-budget comparisons by reverse change of measure. [Goldberger](https://arxiv.org/abs/2607.11635) lower-bounds the static price logarithmically across common one-parameter natural exponential families.

## 2. Pair costs and probability conventions

In a common natural exponential family the observations have law
$$
dP_\theta(x)=\exp\{\theta x-A(\theta)\}\,d\xi(x)
$$
on an open interval of natural parameters, with $A''>0$. The mean $m=A'(\theta)$ ranges over an open interval $I$ with inverse $\eta(m)$. The variance is $V(m)=A''(\eta(m))$. In mean coordinates let
$$
d(v,w)=\operatorname{KL}(P_{\eta(v)}\Vert P_{\eta(w)})
=A(\eta(w))-A(\eta(v))-v(\eta(w)-\eta(v)).
\tag{3}
$$
For $a>b$, set $\alpha=\eta(a)$, $\beta=\eta(b)$ and
$$
u(a,b)=A'((\alpha+\beta)/2),\qquad
J(a,b)=A(\alpha)+A(\beta)-2A((\alpha+\beta)/2).
\tag{4}
$$
Then $d(x,a)+d(x,b)=J(a,b)+2d(x,u(a,b))$. For positive weights $w_i,w_j$, the corresponding weighted infimum over $x\in I$ is
$$
L(w_i,w_j;a,b)=
w_i A(\alpha)+w_j A(\beta)
-(w_i+w_j)A\left(\frac{w_i\alpha+w_j\beta}{w_i+w_j}\right).
\tag{5}
$$
For the static oracle optimize empirical selection over positive proportions with their sum fixed at one. Extend the pair cost continuously by zero if either weight vanishes. Only the choice of proportions uses knowledge of the means. If $i$ is the winner, $a=\mu_i$ and $b=\max_{j\ne i}\mu_j$, then
$$
\Gamma_U(\mu)=J(a,b)/K,\qquad
G(\mu)=\max_{w\in\Delta_{K-1}}\min_{j\ne i}L(w_i,w_j;a,\mu_j)
\ \le\ J(a,b).
\tag{6}
$$
Here $\Delta_{K-1}$ consists of nonnegative weights summing to one. The inequality uses the pair with gap $a-b$ and evaluates its objective at $u(a,b)$.

These are the static formulas of [Peng and Wu, Proposition 2.1](https://raw.githubusercontent.com/zxcipo753/fixed-budget-bai-universal-prices-nef/v1.0.0/main.pdf#page=5). To see them directly, order the two empirical means incorrectly. Exponential Markov applied to the difference with multiplier $(\alpha-\beta)n_i n_j/(n_i+n_j)$ gives the bound with (5) at counts $n_i,n_j$. The minimizing comparison has both means at the common natural-parameter average in (5). Tilt the streams to a strict reversal arbitrarily close to that value. The reversal then has probability tending to one and the log likelihood per pull converges in probability to the corresponding weighted divergence. This proves the matching exponent for any tie convention. Use a finite union over pairs. At equal weights $J(a,b)$ decreases as $b$ increases to $a$, by differentiating in $\beta$. The formula also agrees with the information oracle defined by an infimum over instances with a different unique best arm. In the closed wrong-order region for each pair, moving the two means toward their originals gives a common boundary point at a minimizer. The other coordinates may stay fixed. Strict alternatives approximate the minimum, breaking any other ties by small perturbations.

### A change of measure for a random prefix

We will use the following elementary fact also for adaptive policies. Under an auxiliary experiment $Q$ run fixed streams with means $x$ until a stopping time $\tau\le T$, then fresh streams with means $z$ thereafter. Write $N_h^0,N_h^1$ for the numbers of observations from $h$ in the two segments. Under $Q$, for every fixed stationary instance $y$,
$$
\log\frac{dQ}{dP_y}
=\sum_h[N_h^0d(x_h,y_h)+N_h^1d(z_h,y_h)]+o_{P_Q}(T).
\tag{7}
$$
Indeed, include the random seed in the transcript. In each segment the log likelihood is the sum of the observed log density ratios, with the action and switching decisions made from the prefix. Prepare independent tapes for each arm and segment. On each tape, the maximum absolute centered partial sum through $T$, divided by $T$, tends to zero in probability by the strong law. This gives (7) uniformly over choices of the counts. The same argument allows a finite list of possible laws after the switch.

If an event of probability bounded away from zero along a subsequence under $Q$ entails an error at $y$ and the right hand cost in (7) is at most $(r+o(1))T$ there, then $\Gamma_A(y)\le r$. Intersect with the typical likelihood bound at $r+\epsilon$, integrate back and send $\epsilon\downarrow0$. In particular finitely many stationary comparisons can cover the auxiliary paths. One of their events has probability bounded away from zero on an infinite subsequence. The alternative for this argument must then be **fixed** along it. Ties at the auxiliary law are harmless.

## 3. The explicit two-batch rule

Use Bernoulli rewards. Let $a,b$ be as in (6), put $J=J(a,b)$, $u=u(a,b)$ and
$$
\lambda=\tfrac12\log\frac{a(1-b)}{b(1-a)},\quad
r=\frac b{1-b},\quad x=e^{\lambda/2},\quad
M_p(t)=1-p+p e^t .
$$
Thus $x>1$, the odds of $a$ are $rx^4$, the odds of $u$ are $rx^2$ and
$$
\rho=M_a(-\lambda)M_b(\lambda)=e^{-J}
=(\sqrt{ab}+\sqrt{(1-a)(1-b)})^2=\frac{(1+rx^2)^2}{(1+r)(1+rx^4)}.
\tag{8}
$$

### 3.1. A three-arm inequality

Define
$$
F(t)=\frac{(1+rx)(1+rxe^t)}{(1+r)(1+rx^2)} .
$$
We claim
$$
F(J/4)<1.
\tag{9}
$$
Write $D=(x-1)^2/[x(1+rx)]$ and $E=r(x^2-1)^2/(1+rx^2)^2$. The desired inequality is $e^{J/4}<1+D$, and $e^J=1+E$. In fact $4D+D^2>E$. To verify it, multiply $4D+D^2-E$ by $x^2(1+rx)^2(1+rx^2)^2/(x-1)^2$. With $v=x-1$ the resulting polynomial is
$$
\begin{aligned}
&(v+2)^2+r(v^4+6v^3+17v^2+20v+8)\\
&+r^2(v^6+6v^5+20v^4+38v^3+39v^2+20v+4)\\
&+r^3(3v^6+16v^5+34v^4+36v^3+19v^2+4v).
\end{aligned}
$$
All terms are nonnegative and the constant is positive. This proves (9). The coefficient $1/4$ is sharp **for (9)**. As $x\downarrow1$ at fixed $r$, $\log(1+D)/J$ tends to $(1+r)/(4r)$, whose infimum is $1/4$. This comparison does not assert optimality of the rule among two-batch procedures.

Set
$$
R=\max\left\{F(J/4),\ 1-u+u\exp\left(-\frac{J}{4(K-1)}\right)\right\}<1.
\tag{10}
$$
We show that for $n\ge1$,
$$
p_A(T,\mu)\le
4K^3(n+1)e^J \rho^{2n}R^n,\qquad
\Gamma_A(\mu)\ge\frac{J}{K}+\frac{-\log R}{2K}.
\tag{11}
$$

### 3.2. If the pilot shortened one of the compared streams

Fix the winner $i$ and a competitor $j$. We need only cover the event that the final mean of $j$ is at least that of $i$. Union over the possible value of $s$ and label $h$ in (1). In each term work with **fixed prefixes** of the independent tapes at the indicated counts. We never treat the data conditional on a selected allocation as fresh.

Suppose $h\in\{i,j\}$ and let $m=N_h$. Some $\ell\notin\{i,j\}$ has $S_\ell\ge W$ because $h$ is a minimum and $K\ge3$. Indeed at least two labels attain or exceed $W$. If $S_h=W$, then all do. Also $S_\ell\ge S_h$. Let $Y_k$ be the total number of successes on the indicated fixed prefix of label $k$ and $t=J/4$. On this event,
$$
Z=\lambda m(Y_j/N_j-Y_i/N_i)
+\tfrac\lambda2(S_\ell-S_h)+t S_\ell
\ \ge\ J(K-1)s.
\tag{12}
$$
We bound $\mathbb E e^Z$ without imposing the event. The coefficient of each observation of $j$ or $\ell$ is nonnegative, including when $h=j$. We can increase their means to $b$. The longer arm in the comparison has count $N\ge m$, and for either sign
$$
M_p(\pm\lambda m/N)^N\le M_p(\pm\lambda)^m
$$
by convexity of $\log M_p$. The shorter arm is at the full multiplier. Thus the first term of (12) costs at most $\rho^m$ in the exponential moment. Under its tilt the shorter arm has success probability $u$, whether it is $i$ or $j$. The extra factor on the pilot is
$$
[M_u(-\lambda/2)M_b(\lambda/2+t)]^n=F(t)^n .
$$
Markov's inequality now gives $\rho^m e^{-J(K-1)s} F(t)^n=\rho^{2n}F(t)^n$ for each such witness. The decrease in the number of observations is paid for by independent evidence from the third arm.

### 3.3. If neither stream was shortened

Now $m=N_i=N_j=2n+s$. At least one $k\in\{i,j\}$ has $S_k\le W<4(K-1)(s+1)$. Use
$$
Z=\lambda(Y_j-Y_i)-\frac{J S_k}{4(K-1)}\ge-J(s+1).
$$
The coefficients on $j$ are nonnegative since $J\le\lambda$, which follows from $M_a(-\lambda)M_b(\lambda)\ge e^{-\lambda}$. We may again raise its mean to $b$. The moment is then exactly
$$
\rho^m\left(1-u+u e^{-J/(4(K-1))}\right)^n .
$$
Multiplication by $e^{J(s+1)}$ proves the bound $e^J\rho^{2n}R^n$ for this witness. There are at most $K$ choices each for the competitor, the shortened label and the extra witness, and at most $n+1$ for $s$. Taking the union proves (11), with room in the numerical factor. The rule is independent of all analysis parameters in (8)–(12).

### 3.4. A sharp guarantee from the certificate on a compact interval

The finite bound yields a quantitative improvement with no small-gap exclusion. More precisely,
$$
\frac{-\log R}{J}\ \ge\
\frac14\min\left\{1-a,\frac b{K-1}\right\}.
\tag{12a}
$$
To prove this for the first term of (10), put $y=rx^2$ and
$$
H=\frac{(x+1)^2}{4x^2(1+y)},\qquad
D'=\frac{(x-1)^2}{x+y}(1-H)=D(1-H)>0.
$$
Here $0<H<1$. Replacing $D$ by $D'$ in the polynomial argument of §3.1 is possible because
$$
4D'+(D')^2-E=\frac{(x-1)^3 P}{16x^4(x+y)^2(1+y)^2},
$$
where
$$
\begin{aligned}
P={}&(x+1)^3(3x-1)(3x+1)\\
 &+8yx^2(x^3+3x^2+9x+3)\\
 &+16y^2x^2(x^3+x^2+5x+1)+16y^3x^2(3x+1).
\end{aligned}
$$
Thus $e^{J/4}<1+D'$. This gives
$$
1-F(J/4)
=\frac{rx(1+rx)}{(1+r)(1+rx^2)}(1+D-e^{J/4})
>\frac{E}{4(x^2+y)}
\ge \frac J4\min\{b,1-a\}.
$$
Indeed $E=e^J-1\ge J$. If $y\le1$ then $b=y/(x^2+y)\le 1/(x^2+y)$, and if $y\ge1$ then $1-a=1/(1+yx^2)\le1/(x^2+y)$.

For the second term of (10) let $s_0=J/[4(K-1)]$. Equation (8) implies
$$
u=\frac{b e^\lambda}{M_b(\lambda)}
=b e^J e^\lambda M_a(-\lambda)\ge b e^{s_0}.
$$
Consequently $u(1-e^{-s_0})\ge b(e^{s_0}-1)\ge bs_0$. Applying $-\log R\ge1-R$ proves (12a).

For $0<\delta<1/2$ the infimum of the certified relative improvement $(-\log R)/(2J)$ over unique-best instances in $[\delta,1-\delta]^K$ is therefore **exactly** $\delta/[8(K-1)]$. For the reverse inequality hold every inferior mean at $b=\delta$ and send $a\downarrow b$. Then $u\to\delta$, $J\to0$ and
$$
\frac{-\log(1-u+u e^{-s_0})}{2J}\ \longrightarrow\ \frac{\delta}{8(K-1)} .
$$
This is sharpness of the bound from (10)–(11), without a claim that any particular instance attains that exact exponent for the rule. This completes Theorem 1.

## 4. The exact static-oracle price in the linear regime

### 4.1. A switch at the first equal share

Write $G_K(b;a)$ for $G$ with one mean $b$ and all others $a<b$. Suppose we can take triples $a<b<c$ in the family such that
$$
\frac{G_K(b;a)}{d(a,b)}\ \longrightarrow1,\qquad
\frac{G_K(c;b)}{d(a,c)}\ \longrightarrow1,\qquad
\frac{d(a,b)}{d(a,c)}\ \longrightarrow0.
\tag{13}
$$
There is no requirement that a cost diverge. We take the budget limit separately at each fixed triple.

Let $q=1/K$. For the auxiliary law $Q$ start all arms at $a$. When one arm $i$ is first to reach $\lceil qT\rceil$ observations, switch just that arm to $b$ for the remaining pulls. There is such a first arm even when the budget is divisible by $K$. Two kinds of paths suffice.

* If the report is different from $i$, compare to the stationary instance $y^i$ with $b$ on $i$ and $a$ elsewhere. The cost in (7) is $\lceil qT\rceil d(a,b)$.
* If the report is $i$, some $j\ne i$ has count at most $qT$. Compare to the stationary instance $y^{ij}$ with $b$ on $i$, $c$ on $j$ and $a$ elsewhere. The cost is at most $\lceil qT\rceil d(a,b)+qT d(a,c)$. Its oracle is at least $G_K(c;b)$ by moving the inferior arms toward the winner in (5).

There are at most $K^2$ fixed instances here. Hence (7) gives for **every** policy
$$
\inf_\mu\frac{\Gamma_A(\mu)}{G(\mu)}
\ \le\ q\max\left\{
\frac{d(a,b)}{G_K(b;a)},\ \frac{d(a,b)+d(a,c)}{G_K(c;b)}
\right\}.
\tag{14}
$$
Taking (13) gives at most $q$, matching $U$ by (6). The same instances give $\inf_\mu \Gamma_A(\mu)/\Gamma_U(\mu)\le1$, since $G\le K\Gamma_U$. This proves (2) under (13). A stationary comparison which exempts the label the policy recommends from every count constraint can leave an entire arm unaccounted for. Switching the first label to reach its share makes that label a possible true winner on the paths that reject it.

### 4.2. Checking the boundary

For clarity, a sufficient test for $G_K(w;v)/d(v,w)\to1$ along $v<w$ is the existence of $v<m<w$ such that
$$
\frac{d(m,w)}{d(v,w)}\to1,\qquad
\frac{d(m,v)}{d(v,w)}\to\infty.
\tag{15}
$$
This is the sufficient direction of [Peng and Wu, Theorem 5.3](https://raw.githubusercontent.com/zxcipo753/fixed-budget-bai-universal-prices-nef/v1.0.0/main.pdf#page=31). Give each challenger share $d(v,w)/d(m,v)$ and the winner the remainder. A common meeting point above $m$ costs at least $d(v,w)$ on the challenger, and one below costs at least the winner share times $d(m,w)$. Testing at $v$ gives the upper bound. We check that two such comparisons can be nested as required in (13).

For Bernoulli arms, Poisson arms, fixed-shape negative binomial arms, and fixed-dispersion Tweedie arms with $1<p<2$, the variance is respectively $u(1-u)$, $u$, $u+u^2/r$ for shape $r>0$, and $\phi u^p$ for $\phi>0$. In each case, at fixed $w>0$ in the mean interval,
$$
d(v,w)=\int_v^w\frac{u-v}{V(u)}\,du\longrightarrow
L(w)=\int_0^w\frac{u}{V(u)}\,du\in(0,\infty)
\quad(v\downarrow0).
$$
Here $L(w)\to0$ as $w\downarrow0$. For fixed $m\in(0,w)$,
$d(m,v)=\int_v^m(m-u)/V(u)\,du\to\infty$.
Thus for each fixed $w$, first take $m$ small, then take $v$ sufficiently small, to obtain (15) by a diagonal choice. Equivalently $G_K(w;v)\to L(w)$ as $v\downarrow0$. Fix $c$ interior, send $b\downarrow0$ and for each $b$ take $a$ sufficiently small that $G_K(b;a)$ and $d(a,b)$ are within vanishing relative error of $L(b)$ and $d(a,c)$ is within vanishing relative error of $L(c)$. This gives (13).

For gamma with $V(u)=\phi u^2$, one has
$\phi d(v,w)=v/w-1-\log(v/w)$.
When $R=w/v\to\infty$ take $m=v(\log R)^2$. This gives (15) since the two respective costs times $\phi$ are asymptotic to $\log R$ and $(\log R)^2$. Now take $a=1$, $b=e^z$, $c=e^{z^2}$ with $z\to\infty$. This proves (13) and completes Theorem 3.

The switch argument has a particularly simple nonasymptotic version for Bernoulli rewards. At a draw from $v$ compared with a larger $w$, the density ratio is at most $(1-v)/(1-w)$. In the same covering of the paths at least one of the $K^2$ cells has $Q$-mass at least $1/K^2$. With $B(v,w)=\log((1-v)/(1-w))$, for some $i$ or some $i\ne j$ respectively,
$$
p_A(T,y^i)\ge K^{-2}e^{-\lceil qT\rceil B(a,b)}
\quad\text{or}\quad
p_A(T,y^{ij})\ge K^{-2}e^{-\lceil qT\rceil B(a,b)-qT B(a,c)} .
\tag{16}
$$
Here $B(a,w)$ and $d(a,w)$ have the same limit $L(w)=-\log(1-w)$ as $a\downarrow0$. This gives a second proof in the Bernoulli case.

## 5. How much adaptation is necessary?

Continue with Bernoulli rewards. A count menu at budget $T$ is a deterministic finite set containing the terminal count vector almost surely. A policy may reach its counts in any order. We first give a restriction imposed by domination.

### 5.1. An arm with a large count deficit must be selected

Suppose $\Gamma_A\ge\Gamma_U$ everywhere. Fix $\delta>0$ with $\delta<q=1/K$. There is $\varepsilon>0$ such that for **every** fixed auxiliary experiment of the form (7) using means in $(0,\varepsilon]$,
$$
Q\{\exists h\ne\widehat i:\ N_h/T\le q-\delta\}\ \longrightarrow0 .
\tag{17}
$$
Here $\widehat i$ is the report. Indeed if a fixed $h$ witnessed failure along a subsequence, use the stationary instance with mean $c=1/2$ on $h$ and $\varepsilon<c$ everywhere else. For observation laws of means at most $\varepsilon$, the divergence at $h$ is at most $\log 2$, and elsewhere it is at most $-\log(1-\varepsilon)$ by monotonicity. The cost per pull is at most $(q-\delta)\log 2-\log(1-\varepsilon)$, strictly smaller than $qJ(c,\varepsilon)$ for all sufficiently small $\varepsilon$. This contradicts (7). We can use the same $\varepsilon$ for any subsequence of budgets.

### 5.2. A bounded menu cannot give strict improvement everywhere

Pass to a subsequence with bounded menu size. List the vectors divided by $T$, padding by repetition to a common length. Pass to a further subsequence so that every entry has a limit. If there are nonuniform limits, choose $0<\delta<q$ so small that every one of them has a coordinate below $q-2\delta$. If all limits are uniform, any such $\delta$ with $2\delta<q$ suffices. Choose $\varepsilon$ as in (17). There are numbers $\xi_T\downarrow0$ along this subsequence, with $\xi_T\ge1/T$, such that every vector whose limit is uniform has all coordinates at most $q+\xi_T$ after division by $T$. For all sufficiently large budgets in the subsequence, a vector exceeding $q+\xi_T$ somewhere must therefore have a coordinate at most $q-\delta$.

Fix any unique-best instance $y$ with all means at most $\varepsilon$. Take the winner $i$, a second-best label $j$, and $u=u(y_i,y_j)$. Under the stationary auxiliary law $x$, change just $i,j$ to $u,u+\zeta$, with $\zeta>0$ small enough that these means are still at most $\varepsilon$. The policy must report $j$ with probability tending to one by consistency. By (17), $j$ cannot have count exceeding $(q+\xi_T)T$ with nonvanishing probability. Such a count would force a deficit on a different, unreported label.

Under $Q$, start at $x$ and switch to $y$ immediately after either $i$ or $j$ first exceeds $(q+\xi_T)T$ observations. If neither crosses, run $x$ throughout. The probability that $j$ crosses first tends to zero since the prefix up to that decision has the same law as under $x$. If $i$ crosses first, it cannot be reported except with vanishing probability, by (17) now applied to $Q$. Without a crossing, reporting $i$ has probability at most its probability under $x$. In each use of the menu under a switched experiment, its almost sure support is preserved by equivalence of the finite transcript laws. Thus $Q$ gives an error at $y$ with probability tending to one. Both pre-switch counts are at most $(q+\xi_T)T+1$. Equation (7) gives
$$
\Gamma_A(y)\le q[d(u,y_i)+d(u+\zeta,y_j)].
$$
Taking $\zeta\downarrow0$ gives equality with $\Gamma_U(y)$. In particular no policy with a fixed number of possible terminal allocations, however large, can give strict improvement everywhere.

### 5.3. Matching sufficiency and one-batch impossibility

In (1) round $s$ **down** to a multiple of an integer $d_T\ge1$. The bound in (12) still holds. In §3.3 the new inequality is $S_k<4(K-1)(s+d_T)$, replacing $e^J$ by $e^{Jd_T}$ in (11). Hence every $d_T=o(T)$ retains the strict gain. The number of vectors is at most $1+K\lfloor n/[4(K-1)d_T]\rfloor$. For any prescribed $M_T\to\infty$ use
$$
d_T=\left\lceil\frac{n}{4(K-1)\lfloor(M_T-1)/K\rfloor}\right\rceil
$$
once $n$ and the denominator are positive, and use a single allocation earlier. This proves the exact menu criterion.

Even with a fixed menu one can improve somewhere. Use either $s=0$ or $s=\lfloor n/[16(K-1)]\rfloor$, the latter when $W\ge n/4$. For the positive choice the shortened-pair bound remains strict, and a pair of lengthened arms has exponent strictly above $J/K$ by the fixed-count Markov bound. For the zero choice the fixed-count bound always gives at least $J/K$. If $u>1/4$, under the equalizing tilt the event $W<n/4$ forces a downward deviation on at least one compared pilot. More explicitly take any sufficiently small $v>0$ with $v<\lambda$. For that label, subtract $v S_k$ in §3.3. This gives the factor $[e^{v/4}(1-u+ue^{-v})]^n$, exponentially small by differentiation at zero. Thus a menu of at most $K+1$ vectors gives strict improvement, for example when $a=3/4$, $b=1/4$.

Finally suppose the counts are chosen independently of observations. For each fixed $\delta\in(0,q)$ apply (17) under small stationary instances with different unique winners. For every label choose such an instance where it is not the winner. Consistency implies its probability of a count fraction below $q-\delta$ tends to zero. This distribution is the same on all instances. Hence every count fraction converges to $q$ in probability. For an arbitrary target $y$ use $x$ from §5.2 with no small-mean restriction, taking $\zeta$ sufficiently small. With probability tending to one the report is $j$ and both comparison counts are at most $(q+o(1))T$. The same upper bound from (7) applies, proving Theorem 2.

## 6. Which exponential families admit an improvement?

We now prove Theorem 4. All comparisons are still pointwise in the instance. This part allows unbounded observations and arbitrary open natural parameter intervals. Whenever we apply a divergence to a pilot average we first check that the average belongs to the mean interval.

### 6.1. Escaping pairs force equal performance

Write $B(\theta)=d(m_0,A'(\theta))$. By (3) this is the cumulant with its tangent at $\eta(m_0)$ subtracted. Uniformly for $v$ in any compact subinterval $C\subset I$,
$$
|\theta|\le c_C[1+d(v,A'(\theta))],\qquad
B(\theta)\le c_C[1+d(v,A'(\theta))].
\tag{18}
$$
Indeed, support the cumulant at two fixed parameters with derivatives strictly below and above the interval. Subtract the tangent corresponding to $v$. This bounds the divergence below by a positive multiple of $|\theta|$ minus a constant. Its difference from $B$ is affine in $\theta$ with bounded coefficients.

On a sequence (A), let $\alpha=\eta(a)$, $\beta=\eta(b)$ and $t=(\alpha+\beta)/2$. The identity
$$
2B(t)=B(\alpha)+B(\beta)-J(a,b)
$$
shows that $B(t)=o(J)$ and $B(\beta)=o(J)$. By (18) both $t,\beta$ are $o(J)$, hence so is $\alpha$. Changing the reference in (A) changes each divergence by $o(J)$, locally uniformly in the reference.

Under (A) a policy dominating $U$ must satisfy for every fixed auxiliary experiment (7) and every $\delta>0$,
$$
Q\{\exists h\ne\widehat i:\ N_h/T\le q-\delta\}\to0.
\tag{19}
$$
If this fails for a fixed $h$, compare with $a$ on $h$ and $b$ elsewhere. Choose a **fixed** pair from (A) so far out that the cost in (7) on this event is strictly below $TqJ$ by a positive multiple of $T$. This is possible because the finitely many auxiliary means have divergence $(1+o(1))J$ to $a$ and $o(J)$ to $b$ along (A). It contradicts domination. Thus with probability tending to one, every unreported label gets at least $q-\delta$ of the budget. In particular, a reported label cannot exceed $q+(K-1)\delta$ with nonvanishing probability.

Fix any target $y$. Use the same two perturbed means $u,u+\zeta$ in $x$ as in §5.2. Take a fixed $\delta>0$ and switch to $y$ at the first of the two labels to cross $(q+K\delta)T$. Before the switch the policy has the same law as at $x$, where it recommends $j$ with probability tending to one. Thus by (19) $j$ crosses first with vanishing probability. If $i$ crosses first it cannot be reported except with vanishing probability by (19) for the switched experiment. Without a crossing the probability of reporting $i$ also tends to zero. Apply (7), then take $\delta$ and $\zeta$ to zero. This gives $\Gamma_A(y)\le\Gamma_U(y)$ at the arbitrary target $y$.

### 6.2. A pilot bound in the absence of (A)

Write $i$ for the winner, $a=\mu_i$, $b=\max_{k\ne i}\mu_k$ and $J=J(a,b)$. For a particular competing label $j$ put $J_j=J(a,\mu_j)$ and $u_j=u(a,\mu_j)$. Define the tilted vector $\nu$ by replacing $\mu_i,\mu_j$ by $u_j,u_j$. For every compact subinterval $C\subset I$ and $e>0$ there exists a constant $\kappa(C,e)>0$ such that
$$
J_j-J+\sum_{k=1}^K d(z_k,\nu_k)\ \ge\ \kappa(C,e)J
\tag{20}
$$
whenever $z\in C^K$ has range at least $e$ and a minimum at one of $i,j$.

To prove this, take a hypothetical violating sequence along which the left side divided by $J$ tends to zero. Keep the labels fixed on a subsequence. All summands are nonnegative. Suppose first that $J$ is bounded on a subsequence. Take limits of the $z_k$ in $C$. Then $\nu_k-z_k\to0$ for every $k$. For example this follows by monotonicity of (3) in the second coordinate on either side of its minimum, uniformly on the compact interval. Consequently the two compared pilot coordinates coalesce, and there is an outside label $\ell$ with $\mu_\ell\ge u_j+e/2$ eventually, passing to a subsequence. Hence $b\ge u_j+e/2$. In this case
$$
J_j-J\ge d(u_j,a)-d(b,a)\ge d(u_j,b)
$$
since $u_j<b<a$, $J\le d(b,a)$ and the extra term in the three-point identity is $(b-u_j)(\eta(a)-\eta(b))\ge0$. The right side is bounded away from zero, a contradiction.

We can therefore take $J\to\infty$. By (18) and the tilted coordinates, $d(m_0,u_j)=o(J)$. There is at least one outside label $\ell$, also with $d(m_0,\mu_\ell)=o(J)$. Put $B_a=d(m_0,a)$ and $B_b=d(m_0,b)$. Then
$$
B_a\le J_j+2d(m_0,u_j)=J+o(J).
$$
If $b\le m_0$, monotonicity gives $B_b\le d(m_0,\mu_\ell)=o(J)$. If $b>m_0$ then $d(m_0,u(a,b))\ge B_b$, so $J\le B_a-B_b$ and again $B_b=o(J)$. Finally $J\le B_a+B_b$. We have constructed (A), the excluded case. This proves (20). One may take $\kappa$ to be one or the infimum of the ratio over this domain, whichever is smaller, with empty infimum $+\infty$.

### 6.3. Allocating the second batch

Choose increasing compact intervals $C_l$ exhausting $I$ in their interiors, $l\ge1$. Use the same pilot of $n=\lfloor T/(2K)\rfloor$ pulls per arm. For its vector of averages $z$, let $l$ be the first index for which $z\in C_l^K$ and $\max z-\min z\ge1/l$. Put
$$
v(z)=\min\{1/4,\kappa(C_l,1/l)/(8K)\}
$$
if such an index exists and zero otherwise. This is a Borel rule using countably many constants fixed by the model family. It is an existence construction. No evaluation of these infima is needed for the Bernoulli rule (1). Let $h$ be a pilot minimum, set $s=\lfloor n v(z)/(K-1)\rfloor$ and take the totals of (1) with this new $s$.

We give the probability details since changing the count after looking at the pilot can change an error exponent. For any fixed $h,s$ set $m=\min(N_i,N_j)$ and let $E$ include both this choice and a final wrong-order comparison $Y_j/N_j\ge Y_i/N_i$ on the indicated tapes, where $Y$ denotes the prefix sum. Then
$$
\mathbb P_\mu(E)\le e^{-mJ_j}\ \mathbb P_\nu(\text{pilot restriction})^{1/2}
\tag{21}
$$
for any restriction on the pilot implied by $E$. In fact let $L_k$ be the likelihood ratio for the entire indicated stream $k$ under $\mu$ relative to $\nu$, $k=i,j$. The product $L_i^{m/N_i}L_j^{m/N_j}$ on the event is at most $e^{-mJ_j}$ by the ordering and the midpoint tilt. The remaining product has second moment at most one by independence and Jensen's inequality, since $N_i,N_j\le2m$. Cauchy–Schwarz proves (21).

For any one pilot with mean parameter $w$, Chernoff's bound gives
$$
\Pr\{\bar X_n\in I,\ d(\bar X_n,w)\ge t\}\le2e^{-nt}.
\tag{22}
$$
Separate the two sides of the mean and use the interior tilt at the endpoint of each tail, or take the infimum of interior tail bounds. We use this only when the coordinate is interior.

Fix the instance and the pair $i,j$. The vector $\nu$ is interior, has a strictly positive range if $j$ is a strongest rival, and in that case its minimum is outside the pair. If $J_j>J$, arbitrary decreases in $m$ still have to be paid for. To treat both cases, first suppose $s>0$ and $h$ belongs to the pair. By (20),
$$
J_j-J+\sum_k d(z_k,\nu_k)
\ \ge\ 8K v(z)J\ \ge\ 8K (K-1)sJ/n .
$$
Since $m\ge n$, either $m(J_j-J)\ge2(K-1)sJ$, or the divergence sum is at least $6K(K-1)sJ/n$. In the latter case use (22) on a coordinate at least as large as the average and use (21). In either case
$$
\mathbb P_\mu(E)\le\sqrt{2K}\exp\{-2nJ-(K-1)sJ\}.
\tag{23}
$$
If $s>0$ and $h$ is outside the pair, (21) gives $e^{-(2n+s)J}$. Consequently any $s$ larger than a fixed positive multiple of $n$ gives a strict improvement.

It remains to handle small $s$, including zero. If $J_j>J$ choose the multiple small enough that $(2n-(K-1)s)J_j$ still exceeds $2nJ$ by a fixed positive multiple of $n$. If $J_j=J$, there is an open neighborhood of $\nu$ on which $v$ is bounded below by a positive constant. Indeed one fixed index works throughout that neighborhood and only finitely many earlier indices can supersede it. Thus for all small enough multiples and large $n$, small $s$ forces the pilot out of that neighborhood. By exponential concentration at $\nu$ this has probability at most $C'e^{-c'n}$ with $c'>0$ under $\nu$. This follows from a two-sided Chernoff bound at fixed interior deviations, including for averages beyond $I$. Take the multiple smaller again so that the gain $c'n/2$ in (21) exceeds the allocation loss $(K-1)sJ$ by a fixed positive multiple of $n$. The finite set of rivals and the polynomial number of $s,h$ choices preserve strictness. This proves the positive direction of Theorem 4.

### 6.4. Examples and limits of the criterion

In the Bernoulli model (A) is impossible. The interval for the mean is bounded and the natural parameter goes over the real line. The cumulant $\log(1+e^\theta)$ grows at most linearly. Since (A) would imply $\alpha,\beta=o(J)$ by §6.1, it would imply $J=o(J)$. The same argument works for any bounded support. In a Gaussian family with a common known variance the centered cumulant is quadratic. If $B(\beta)=o(B(\alpha))$ at diverging $B(\alpha)$, one has $J/B(\alpha)\to1/2$, so here too (A) is impossible.

For the maximizing Poisson model take a fixed second mean $b=m_0$ and $a\to\infty$. Then $J=(\sqrt a-\sqrt b)^2\sim a\sim d(b,a)$. For fixed-shape negative binomial, gamma, Tweedie $1<p<2$ and hyperbolic-secant, the upper natural endpoint is finite with $A\to\infty$. This suffices for (A) with $b=m_0$ fixed, since the midpoint parameter stays in the interior. For the first three models the endpoint assertion follows by integrating $1/V(m)$ and $m/V(m)$ respectively toward infinity using §4.2. For the hyperbolic-secant family one can use $A(\theta)=-\log\cos\theta$ on $(-\pi/2,\pi/2)$. The criterion also applies after reversing the sign of the observations to study minimization.

Thus there are two different reasons an improvement can fail. For the unbounded examples just listed, crossing the equal share by a fixed amount prevents the policy from reporting that label on typical bounded-parameter experiments if it dominates uniform sampling. For Bernoulli observations only a scale-dependent version of this restriction survives. The integer $s$ in (1) can grow proportionally to the budget while its permitted fraction shrinks at sparse instances. This is why a single allocation update with increasingly many possible sizes can give strict improvement yet cannot improve the worst-case ratio.
