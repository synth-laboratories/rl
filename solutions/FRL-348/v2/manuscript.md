# The price of learning every sign

Knowing which signs to favor helps even a learner that must be consistent everywhere. This makes the pointwise optimum for Gaussian thresholding strictly larger than the static sampling benchmark. We compute both prices of adaptation. We also give a sample-budget comparison for the entire error curve and use it to quantify what changes when the worst instance may depend on the budget.

## 1. Results and conventions

We study [FRL-348](../../../questions/FRL-348/v1/) and the thresholding question in [Degenne, §6](https://proceedings.mlr.press/v195/degenne23a/degenne23a.pdf#page=13). There are $K\ge2$ independent Gaussian arms of unit variance. Means are nonzero, the threshold is zero, and every one of the $K$ signs must be reported. One mistake suffices for an error. The rule may use internal randomness and knows the integer budget $T\ge K$. A family consists of one rule at each budget, independent of the means. Use natural logs, with $\log(1/0)=+\infty$. Write
$$
d_i=|\mu_i|,\qquad d=\min_i d_i,\qquad H=\sum_i d_i^{-2},\qquad
\Gamma_A(\mu)=\liminf_{T\to\infty}\frac1T\log\frac1{p_{A,T}(\mu)}
$$
for error probability $p_{A,T}$. Let $\mathcal C$ contain all and only the families for which this probability tends to zero at every fixed instance. For exponents of expected numbers of sign errors one obtains exactly the same results at fixed $K$, by comparison within a factor $K$. The finite error curve below uses the probability of at least one error.

**Theorem 1 (pointwise optimum and simultaneous price).** With $\gamma_K=4K/(K+1)^2$,
$$
\sup_{A\in\mathcal C}\Gamma_A(\mu)=\frac{d^2}{2},\qquad
\max_{A\in\mathcal C}\inf_\mu\frac{2\Gamma_A(\mu)}{d^2}=\gamma_K.
\tag{1}
$$
Thus the answer is **no** at every $K\ge2$. The difficulty ratio of the best simultaneous guarantee relative to the consistent class is $(K+1)^2/(4K)$. Already the $K+1$ fixed instances with magnitudes one and at most one minus sign force the price. For instance the two-arm fraction is $8/9$.

One attaining policy samples a label having the **smallest absolute cumulative reward** and outputs the signs of the sums. It does not need the horizon. The exact exponent of this policy on each individual instance is given in §3.

**Theorem 2 (static comparison).** Against the best static allocation with empirical signs, the optimal worst-case fraction is one,
$$
\max_{A\in\mathcal C}\inf_\mu 2H\Gamma_A(\mu)=1.
\tag{2}
$$
In fact a single rule strictly improves on $1/(2H)$ on every fixed instance. At current count $n_i$ and sum $S_i$, pull a minimizer of
$$
\frac{|S_i|}{\sqrt{n_i(1-n_i/T)}} ,
\tag{3}
$$
with zero index and first priority for unobserved arms. At the end return the signs of the sums. Resolve remaining ties deterministically. One has
$$
2\Gamma_{(3)}(\mu)\ \ge\
\min_i\min_{0\le v\le1}
\left\{v d_i^2+\frac{(1-v)^2}{H-d_i^{-2}}\right\}>\frac1H .
\tag{4}
$$
For the absolute-sum rule in Theorem 1, the guarantee $\Gamma\ge 1/(2H)$ on every instance holds precisely for $K\le17$.

More finely, the exact pointwise exponent of the absolute-sum rule will be matched by a second, randomized rule. The latter gives finite bounds without a power of $T$ multiplying their leading exponential on equal-magnitude instances.

**Theorem 3 (risk at all signal strengths).** Let $\sigma$ be the first time a standard Brownian motion starting at zero hits either $-1$ or $1$. With independent copies set
$$
G=(\sigma_1+\cdots+\sigma_{K+1})^{-1/2},
\qquad
r_K(x)=\frac{K}{2^K}\int_x^\infty e^{-z^2/2}
   \mathbb E\!\left[G e^{(K-1)zG}\right]\,dz
\quad(x\ge0).
\tag{5}
$$
For every policy, even if it knows the common magnitude $b>0$ in the following experiment,
$$
2^{-K}\sum_{\epsilon\in\{-1,1\}^K}
 p_{A,T}(b\epsilon) \ \ge\ r_K(b\sqrt T).
\tag{6}
$$
There is a single family $B$ independent of all magnitudes such that
$$
p_{B,T}(\mu)\le r_K(d\sqrt{T-K+1}).
\tag{7}
$$
The rule is specified in §7. Thus (5) bounds the minimax error over $d\ge b$ from both sides with a difference of at most $K-1$ observations in the arguments. It gives the exact limiting risk at $b=x/\sqrt T$. For fixed $K$ one has
$$
r_K(0)=1-2^{-K},\qquad
r_K(x)<(K-1)e^{-\gamma_K x^2/2},\qquad
r_K(x)\sim(K-1)e^{-\gamma_K x^2/2}\quad(x\to\infty).
\tag{8}
$$
In particular the minimax error at fixed $b$ has order $\exp(-\gamma_K b^2 T/2)$, up to positive constants depending only on $K,b$. The asymptotic equivalent in (8) concerns the curve. The comparison leaves room for a bounded factor for integer observations at fixed $b$.

**Theorem 4 (uniform price).** Allow a new worst instance at every budget, still dividing by the optimum at that instance. Then
$$
\begin{aligned}
U_K&=\sup_{A\in\mathcal C}\liminf_{T\to\infty}
   \inf_{\mu}\frac{2}{T d^2}\log\frac1{p_{A,T}(\mu)}
 = \inf_{x>0}\frac{2}{x^2}\log\frac1{r_K(x)},\\
U_2&=\gamma_2,\qquad 0<U_K<\gamma_K\quad(K\ge3),\\
U_K&\sim \frac{e^2}2 K\,2^{-K}\quad(K\to\infty).
\end{aligned}
\tag{9}
$$
For $K\ge3$ the scalar infimum is attained and every minimizer satisfies $x\sqrt K\to2$ as $K$ increases. Rule $B$ attains the uniform price. The price answers the analogue for thresholding of the order-of-limits question in [Komiyama, Tsuchiya and Honda, §5](https://arxiv.org/pdf/2206.04646v1#page=10). Best-arm selection with inverse-squared winner gaps poses a different problem.

### Relation to earlier work

For the benchmark definitions see [Degenne, pp. 4–6](https://proceedings.mlr.press/v195/degenne23a/degenne23a.pdf#page=5). [His Theorem 7](https://proceedings.mlr.press/v195/degenne23a/degenne23a.pdf#page=11) lower-bounds the supremum of the asymptotic difficulty ratio to the static oracle by one. Theorem 2 attains that bound despite strict improvement at every fixed instance. The supremum need never be reached. For example, in the class consisting of all positive-proportion static empirical-sign families and rule (3), the latter is optimal everywhere and beats the static oracle everywhere. Thus the stronger inference in the discussion of Theorem 7 and in the question’s first progress note needs qualification. For the full consistent class, the two parts of Theorem 1 together rule out a simultaneous optimum. Requiring all signs is essential. Degenne's [Theorem 6](https://proceedings.mlr.press/v195/degenne23a/degenne23a.pdf#page=10) asks a single positivity question. [Goldberger](https://arxiv.org/pdf/2607.11635v1#page=12) studies a single best label.

The APT index of [Locatelli, Gutzeit and Carpentier](https://proceedings.mlr.press/v48/locatelli16.html) in the zero-tolerance setting is $|S_i|/\sqrt{n_i}$. [Ouhamma et al.](https://arxiv.org/pdf/2110.09133v1#page=7) improve sign-error bounds and study the advantage of adaptive sampling. Formula (3) includes the remaining fraction $1-n_i/T$. The proof uses this factor to charge a negative contribution from all correct labels against a single witness on an incorrect label. [Qin and You, Theorem 6](https://arxiv.org/pdf/2310.19319v3#page=23) analyze thresholding allocation and optimality in fixed confidence. Here the allocation on rare errors is crucial to the fixed-budget exponent.

## 2. A rule for each orthant

For a consistent family fix $i$ and replace just $\mu_i$ by a number of opposite sign and magnitude $\varepsilon>0$. Under the changed law the event of returning its correct vector has probability tending to one, and under the original law at most $p_{A,T}(\mu)$. The KL divergence from the changed law to the original law is at most $T(d_i+\varepsilon)^2/2$ by the chain rule applied to observations given the chosen arms. The rule and seed have identical kernels in the two experiments. By binary data processing, if the event has changed probability $q$, then
$$
q\log(1/p_{A,T}(\mu))-\log 2\le T(d_i+\varepsilon)^2/2.
$$
This also bounds the upper limit of the exponent. Minimize over $i$ and let $\varepsilon\downarrow0$.

For the other direction fix in advance any proposed vector of signs. First sample every arm $m=\lfloor\sqrt T\rfloor$ times, using an arbitrary rule at small budgets with $Km>T$. Save the pilot signs. In label order, keep taking new samples from the current arm until its cumulative sum has the proposed strict sign, then move on. A label already passing the test uses no further observations. Return the proposed vector if all tests finish by $T$, ignoring any padding observations. Otherwise return the pilot signs.

This family is consistent on the entire domain. If any proposed sign is wrong, the chance that its sum ever has that sign from $m$ onward tends to zero by the strong law, and the pilot is consistent. If all proposals are right, failure to finish implies there are counts with sum at least $T-Km-K$ at which the corresponding sums have not yet passed, as follows. On each tape use the count just before its first passage at or after $m$, or zero for an immediate pass at $m$. For a test unfinished at exhaustion use the count then available, and use zero for any remaining label. An immediate pass and an unvisited test each discard at most $m$ pilot samples. The last observation of a completed test accounts for at most one further sample per label. Every positive retained count has a sum of the wrong weak sign. Their total satisfies the claimed inequality. At a fixed tuple of counts $v_i$ the probability is at most $\prod_i \exp(-v_i d_i^2/2)$ by independence and the Gaussian tail, with zero entries contributing one. Summing over at most $(T+1)^K$ possibilities proves the matching exponent. One of the $2^K$ rules therefore attains the supremum at each instance.

The same conclusion holds if we always return the empirical signs at the end of testing, with padding ignored. At any instance each count is at least $m$, so the strong law ensures simultaneous consistency. On the favored orthant an error still requires a failure to finish. The proof also works with any pilot sizes $m\to\infty$, $m=o(T)$ and any choice among labels failing the test, since a label that passes is never sampled again. Each padding step can use a discarded observation and fresh learner noise in its place.

## 3. The exponent of balancing absolute sums

Let $x_i=\operatorname{sign}(\mu_i) S_i$ be the oriented sums. In this proof every drift is positive. The learner only needs absolute values and the signs at the end. Put
$$
v_j(r)=\sqrt{d_j^2-r},\qquad
D_i(r)=2v_i(r)-\sum_{j\ne i}(d_j-v_j(r)),\qquad 0\le r\le d^2.
$$
Take $i$ with $d_i=d$. Then $D_i$ is continuous, strictly decreasing, strictly positive at zero and strictly negative at $d^2$. Let $r_*$ be its unique zero. For any $j$, $D_j-D_i=d_j+v_j-d_i-v_i\ge0$.

**Proposition 5.** For the absolute-sum rule and for rule $B$ below, the limit defining the error exponent exists and equals $r_*/2$.

### 3.1. Two ways to record progress

For the absolute-sum rule the progress of a label is $|S_i|$. For $B$ we measure progress by the largest absolute cumulative reward so far, including the path between successive pulls on the label. To obtain such a path, sample an independent standard Brownian bridge on every observed unit interval and add the linear interpolation of the two endpoints. This uses only observations and learner randomness. The conditional law of a unit Brownian segment with constant drift given both endpoints is exactly this bridge construction, independently of the drift. Thus in both analyses we can start with independent tapes
$$
X_j(u)=d_j u+W_j(u),\qquad u\ge0,
$$
with $W_j$ standard Brownian motions. Rule $B$ takes a label of smallest recorded maximum. Both policies return empirical signs after $T$ pulls. Fix label order at ties and sample each arm once initially, consistent almost surely with either rule.

For either policy take $m$ to be the largest, over the $T$ pre-pull states, of the minimum progress among all arms. Write $n_j$ for terminal counts. Then

* Every tape has reached absolute height at least $m$ by its terminal count.
* For each $j$ one has $|X_j(n_j-1)|\le m$, from the last pull of that arm.

These statements also hold if progress is the maximum of absolute sums at integer counts. The first statement uses the pre-pull state realizing $m$. The second applies separately to the selected label at each pull. An unusually large last observation creates no problem.

### 3.2. A pathwise energy proof for absolute sums

It is useful to first give an argument using only finitely many tape entries. Write $r=r_*$ and $v_j=v_j(r)>0$. For any block of length $l>0$ on label $j$, with oriented increment $x$, charge the squared deviation of the block sum divided by its length. One has
$$
\frac{(x-d_j l)^2}{l}\ \ge\ r l+2v_j |x|-2d_j x
\tag{10}
$$
by completing the square. Zero lengths with zero increment have charge zero.

On an error on $i$, use the tape prefix through $n_j-1$ for each $j\ne i$. Its charge is at least $r(n_j-1)-2(d_j-v_j)m$. For label $i$, split its observations at a time when $|X_i|\ge m$. For the ordinary rule the split time can be taken integral. If the terminal oriented sum is $-w\le0$, the total absolute motion in the two increments is at least $2m-w$. Their combined charge is at least $rn_i+4v_i m+2(d_i-v_i)w$. Summing gives at least
$$
r(T-K+1)+2mD_i(r)\ge r(T-K+1).
\tag{11}
$$
At fixed counts, label and split, the total charge has a chi-squared law with at most $K+1$ degrees of freedom. This evaluation uses the original independent tapes. There are at most $K(T+1)^{K+1}$ choices. For fixed $0<\varepsilon<1$ the chi-squared moment generating function bounds the probability by
$$
K(T+1)^{K+1}\varepsilon^{-(K+1)/2}
 e^{-(1-\varepsilon)r(T-K+1)/2}.
\tag{12}
$$
Letting $\varepsilon\downarrow0$ after taking the large-budget exponent proves one direction for the ordinary rule.

### 3.3. A continuous witness

Here is a direct alternative that includes $B$. For drift $b>0$ write $\tau_z$ for the first hitting time of $z\ge0$ and $L_z$ for the last such time. Almost surely these times are finite, and
$$
\mathbb E e^{r\tau_z/2}=e^{(b-\sqrt{b^2-r})z},\qquad
L_z\ \stackrel{\rm law}=\ \tau_z+L'_0,\qquad
\mathbb E e^{r L'_0/2}=(1-r/b^2)^{-1/2}
\tag{13}
$$
for $0<r<b^2$, where the summands are independent. For clarity, reflection at a positive level for driftless Brownian motion gives the first-passage density $z e^{-z^2/(2t)}/\sqrt{2\pi t^3}$ for $z>0$. Multiplying by $e^{bz-b^2t/2}$ for drift $b$ and comparing with drift $\sqrt{b^2-r}$ gives the first formula. At level $-z$ the deficient hitting law has mass $e^{-2bz}$ and conditional hitting time distributed as $\tau_z$, by the same change of drift. The last exit decomposition follows by the strong Markov property. Conditional on the position $x$ at time $t$, a future zero has probability one for $x\le0$ and $e^{-2bx}$ otherwise. Integration against $N(bt,t)$ gives $2\bar\Phi(b\sqrt t)$, the survival function of a squared standard normal divided by $b^2$.

On a wrong sign on $i$ one has $L_0^{(i)}\ge n_i$. For $l=\lfloor m\rfloor$, tape $i$ has reached $l$ or $-l$ before that last zero. For either choice the event has probability $e^{-2d_i l}$, and conditional on the event the last zero has law
$$
\tau_{2l}^{(i)}+(L'_0)^{(i)}
$$
with independent summands. Indeed one of the two journeys to the level and back costs the deficient mass just computed, and the two first-passage durations add in law by the strong Markov property. At $l=0$ the statement simply uses $L_0$. All other tapes satisfy $n_j-1\le L_{l+1}^{(j)}$ since they eventually exceed $l+1$. Dropping every other constraint, the sum of these last times including label $i$ must be at least $T-K+1$.

For fixed $0<r<r_*$ apply exponential Markov at $r/2$ on each such event and use independence between tapes. The contribution of level $l$ and a specified wrong label is at most
$$
C_{\mu,r}\,e^{-r(T-K+1)/2}\exp\left\{
 l\left[-2d_i+2(d_i-v_i(r))+\sum_{j\ne i}(d_j-v_j(r))\right]\right\}.
$$
The bracket is $-D_i(r)<0$. Sum over levels and labels and let $r\uparrow r_*$. This proves the required exponent lower bound also for $B$.

### 3.4. Paths attaining the exponent

Fix a label $i$ of minimum magnitude and use $r=r_*$ and $v_j=v_j(r)$. Define
$$
a_0=\left(\frac{2}{v_i}+\sum_{j\ne i}\frac1{v_j}\right)^{-1}.
$$
Take $a>a_0$ sufficiently close to $a_0$ that $a\sum_j1/v_j<1$. Under a comparison law change the oriented drifts on tape $j\ne i$ to $v_j$ and that on tape $i$ to $-v_i$ for the first $\lfloor aT/v_i\rfloor$ observations and $+v_i$ thereafter. This is a device for bounding probabilities. The rule remains unchanged.

Uniformly through time $T$ on each tape the noise divided by $T$ converges in probability to zero by Brownian scaling. This applies also to the interpolated paths. Work on events where these suprema in unscaled units are at most $T^{2/3}$. Up to the switch on $i$, both notions of progress equal $v_j n_j+O(T^{2/3})$ at each current count. The switch count is reached by the horizon. Otherwise, each other label at its last pre-pull count would have progress at most $aT+O(T^{2/3})$, giving total count at most $aT\sum_j1/v_j+O(T^{2/3})<T$. At the last pull taking $i$ to the switch count all other labels must have reached $aT-O(T^{2/3})$ in progress. Their counts are then at least $aT/v_j-O(T^{2/3})$ each.

Consequently the terminal count on $i$ is at most $(1-a\sum_{j\ne i}1/v_j)T+O(T^{2/3})$, strictly below $2aT/v_i$ by a linear amount. Its terminal oriented sum is negative, and its progress at all times is at most $aT+O(T^{2/3})$. The last pre-pull argument now gives the matching upper bound for every other count. Thus
$$
n_j/T\to a/v_j\quad(j\ne i),\qquad
n_i/T\to 1-a\sum_{j\ne i}1/v_j
$$
in probability under the comparison.

The observed log likelihood of this law relative to the truth is half the sum of squared drift changes at sampled times, plus a centered term that divided by $T$ tends to zero in probability. This follows directly by grouping the tape noise sums into constant-drift blocks. The bridges have identical conditional kernels. Therefore, as $T\to\infty$ and then $a\downarrow a_0$, the log likelihood divided by $T$ has limiting value
$$
\frac{a_0}{2}
\left[
\sum_{j\ne i}\frac{(d_j-v_j)^2}{v_j}
+\frac{(d_i+v_i)^2+(d_i-v_i)^2}{v_i}
\right]=\frac r2 .
$$
For the equality use $d_j^2-v_j^2=r$ and $D_i(r)=0$. For each fixed $a$ the comparison probability of error together with a log likelihood at most its limiting rate plus an arbitrarily small slack, times $T$, tends to one. Changing measure back proves the exponent upper bound. This completes Proposition 5.

### 3.5. Two consequences

For fixed $r$, the function $b-\sqrt{b^2-r}$ decreases in $b$ on $b\ge\sqrt r$. The equal-magnitude instance is therefore worst at fixed $d$, with root given by
$$
2\sqrt{d^2-r}=(K-1)(d-\sqrt{d^2-r}).
$$
This gives $\gamma_K d^2$ and proves attainability in (1).

For the static comparison take $r=1/H$ and $p_j=r/d_j^2$, so $\sum p_j=1$. For a smallest-magnitude label $i$, the condition $D_i(r)\ge0$ is
$$
2\sqrt{(1-p_i)/p_i}\ \ge\
\sum_{j\ne i}\frac{\sqrt{p_j}}{1+\sqrt{1-p_j}} .
$$
The right side is at most $\sqrt{(K-1)(1-p_i)}/(1+\sqrt{p_i})$ by Cauchy–Schwarz and $1-p_j\ge p_i$. This suffices when $K-1\le16$. For $K-1>16$ take $p_i\uparrow1$ and split the remainder equally. After division by $\sqrt{1-p_i}$ the two sides tend to $2$ and $\sqrt{K-1}/2$, respectively. Every such probability vector with positive entries comes from an admissible instance. Hence the cutoff is exact.

## 4. Why adaptation has a price even with two arms

Here is a converse to (1) with just $K+1$ fixed alternatives. It applies to arbitrary recommendations and budget-dependent randomization. Set
$$
\lambda=\frac{K-1}{K+1},\qquad t=\lfloor KT/(K+1)\rfloor .
$$
Under one reference law $Q$ start with common drift $+\lambda$. At time $t$ choose an arm $I$ of smallest count, breaking ties in label order. Continue with the same drift on all other arms and switch to $-\lambda$ on $I$. Under the $K+1$ original stationary alternatives $P_j$, all means are $+1$ except for a possible $-1$ on label $j$, with $j=0$ denoting no exception.

At the end the answer is wrong for $P_0$ or $P_I$. On either comparison, write the log likelihood of $Q$ relative to the fixed alternative as half the sum of squared conditional mean differences plus a martingale. Its increments are the predictable mean differences times the fresh standard noise. For each fixed $j$ the martingale has variance at most $4T$, so all $K+1$ martingales have absolute value at most $T^{2/3}$ with $Q$-probability tending to one. This simultaneous bound permits using $I$ afterwards.

For $P_0$ the larger difference $1+\lambda$ occurs at most $T-t$ times. For $P_I$ it occurs at most $t/K$ times, before the switch. Both counts are at most $T/(K+1)+1$. The remaining differences have magnitude $1-\lambda$. Thus for either alternative the predictable squared cost is at most
$$
T\left[(1-\lambda)^2+\frac{4\lambda}{K+1}\right]+4\lambda
=\gamma_K T+4\lambda .
$$
Integrate the two error indicators under the reference law on the simultaneous event, changing measure separately to each fixed alternative. It follows that
$$
\sum_{j=0}^K p_{A,T}(P_j)
\ \ge\ (1-o(1))\exp(-\gamma_K T/2-2\lambda-T^{2/3}).
\tag{14}
$$
Here the argument of $p$ denotes the mean vector of the indicated law. One of the finitely many fixed instances must have exponent at most $\gamma_K/2$. This proves (1). A single stationary comparison loses the opportunity to reverse the drift on a label that only becomes known after observing the first part of the budget.

## 5. A rule that improves on the static oracle

The static oracle with proportions $w$ has exponent $\min_j w_j d_j^2/2$, by the normal tail at each fixed count. The union and maximum of the marginal risks differ by at most a factor $K$. Equalizing the rates gives $w_j=d_j^{-2}/H$.

For (3), let $m$ be the largest minimum index at a pre-pull state and let $i$ be a wrong label. There is a count $s\le n_i$ on $i$ at a state realizing $m$, with
$$
|X_i(s)|\ge m\sqrt{s(1-s/T)} .
$$
Here $X$ again denotes the cumulative reward oriented by the true sign. When $s=0$ we have $m=0$. For each $j\ne i$ take the count $u_j=n_j-1$. At the last pre-pull state,
$$
|X_j(u_j)|\le m\sqrt{u_j(1-u_j/T)} .
$$
Use the squared-deviation charges of §3.2. On the wrong tape split at $s$. The terminal sum is nonpositive. The total charge on this tape is at least
$$
n_i d_i^2+m^2(1-s/T)\ \ge\ n_i d_i^2+m^2(1-n_i/T).
\tag{15}
$$
Indeed the sum of the centered squares equals the uncentered block charge plus $n_i d_i^2-2d_i X_i(n_i)$. The first block alone supplies the displayed uncentered term. The convention for $s=0$ is valid since $m=0$ then.

For a positive $u=u_j$ and $x=X_j(u)$ use
$$
\frac{(x-u d_j)^2}{u}
\ \ge\ \frac{u^2 d_j^2}{T}-\frac{x^2}{T-u}
\ \ge\ \frac{u^2 d_j^2}{T}-m^2\frac{u}{T}.
\tag{16}
$$
The first difference is a square, namely $T(x-u(1-u/T)d_j)^2/(u(T-u))$. The final bound remains valid with zero charge at zero. Because $\sum_{j\ne i} u_j\le T-n_i$, (15) pays all subtractions in (16). By Cauchy–Schwarz the total charge is at least
$$
n_i d_i^2 + \frac{(T-n_i-K+1)^2}{T(H-d_i^{-2})}.
\tag{17}
$$
At most $K+1$ blocks and the same polynomial number of choices as in (12) suffice. Dividing by $T$ and taking the lower limit gives the weak inequality of (4), since the finite-$T$ quadratic divided by $T$ converges uniformly on $0\le n_i/T\le1$ to the stated expression.

For $0<v<1$, replacing $v$ by $v^2$ only in the first term of (4) strictly decreases the expression, and the result is at least $1/H$ by Cauchy–Schwarz. The endpoints are both strictly larger than $1/H$. Continuity on the compact interval and finiteness of the labels prove strict improvement. The upper bound of one for the worst-case fraction in (2) follows from §2 by keeping $d_1=1$ and taking all other magnitudes to infinity.

The strict gain over the Gaussian static benchmark also holds for independent, unit-sub-Gaussian reward streams with the same means. In this extension initialize each label once and use the index rules thereafter. Indeed for each standardized centered block sum $Z$ and an auxiliary independent standard normal $G_0$,
$$
\mathbb E e^{(1-\varepsilon) Z^2/2}
=\mathbb E e^{\sqrt{1-\varepsilon}\,G_0 Z}
\le\mathbb E e^{(1-\varepsilon)G_0^2/2}=\varepsilon^{-1/2}.
$$
The block argument and the absolute-sum guarantee (11) therefore extend unchanged. This extension uses the Gaussian formulas as benchmarks. It makes no converse claim for a fixed non-Gaussian noise law.

## 6. A discrete experiment with an exact optimal action

We next prove the finite-budget comparison. Introduce a lattice spacing $h>0$. On label $i$ with unknown sign $\epsilon_i\in\{-1,1\}$ and magnitude $b_i>0$, take independent increments $h\xi$, with
$$
\Pr(\xi=e\mid \epsilon_i)=\frac{\exp(e\epsilon_i b_i h)}{2\cosh(b_i h)}
\qquad(e=\pm1).
\tag{18}
$$
The prior signs are independent and fair. The learner makes a fixed number of moves. It suffices to observe the signs of the increments. Use the integer height $k_i=|\sum \xi|$ on label $i$. For a given magnitude the posterior probability of the more likely sign is
$$
f_{b_i}(k_i)=\frac{1}{1+e^{-2 b_i h k_i}}.
$$
This follows by likelihood ratios, and the posteriors stay independent given the observed history, including any independent seed. The sampling choices add no likelihood factors. At zero a fair guess suffices. The posterior probability of all correct under the optimal terminal answer is $\prod_i f_{b_i}(k_i)$.

On sampling at height $k\ge1$, the predictive probability of increasing that height by one is
$$
P_b(k,k+1)=\frac{\cosh((k+1)b h)}{2\cosh(k b h)\cosh(b h)}
=\frac{1+\tanh(k b h)\tanh(b h)}2 .
\tag{19}
$$
Otherwise it decreases by one. At zero it increases surely. Formula (19) follows by mixing (18) using the posterior sign odds. For fixed current height these kernels increase stochastically with $b$.

**Lemma 6 (lattice optimality).** When all magnitudes are $b$, the policy that advances a smallest height is Bayes optimal at every finite horizon and every height vector. With arbitrary magnitudes $b_i\ge b$, the same policy has average success at least the optimal equal-$b$ value at the corresponding heights. The means need not be inputs to the policy.

For the proof let $P_i$ act on functions of the height vector by one step of the equal-$b$ kernel on coordinate $i$. Let $V_n$ be the maximal posterior success with $n$ moves to go. Then $V_0=\prod f_b$ and $V_n=\max_i P_i V_{n-1}$. All value functions are symmetric in the labels. A single application of $P_i$ to $V_0$ leaves the value unchanged at positive height and increases it at zero. For example at $k\ge1$ the posterior leader's sign cannot be reversed in one move and the posterior probability of that fixed sign is a martingale. This proves the assertion for one move.

Suppose the assertion holds with $n-1\ge1$ remaining moves. Fix a smallest coordinate $j$ and compare an action $i$ with strictly larger height. After a move on $i$, coordinate $j$ still has minimum height on every outcome. Since the kernels of different labels commute,
$$
P_i V_{n-1}=P_iP_j V_{n-2}
=P_jP_i V_{n-2}\le P_j V_{n-1}
\tag{20}
$$
at the initial vector. Equal-height actions have equal value by symmetry, completing the induction.

Each $V_n$ is nondecreasing in every height. Indeed consider the more general decision value at a product prior with specified sign probabilities. With the other coordinates fixed this is a supremum of affine functions of a single prior probability, over all decision trees. It is convex and invariant under reflection about $1/2$, since one can interchange the signs and observations of that arm. It is therefore nondecreasing on $[1/2,1]$. Evaluation at the posterior sign probabilities after orienting the current leaders gives the claim. By (19) the unequal-magnitude transition of the greedy action gives at least as large an expectation of $V_{n-1}$. Induction starting with $\prod f_{b_i}\ge\prod f_b$ proves the second assertion. The argument only needs monotonicity of the continuation value. It imposes no ordering of the realized walks.

### 6.1. A transform for the value

First set the common magnitude to one. Write $S_h(n)$ for the optimal prior success from zero. Under the reference law of fair increments and the greedy policy, let $k(n)$ denote the heights after $n$ moves. The likelihood of a most likely sign vector relative to this law is $e^{h\sum k_i(n)}/(\cosh h)^n$. Thus
$$
S_h(n)=2^{-K}(\cosh h)^{-n}\,\mathbb E_0 e^{h\sum_i k_i(n)} .
$$
On a move from positive height the conditional multiplicative mean of the exponential is $\cosh h$, and from zero it is $e^h$. Therefore
$$
S_h(n+1)-S_h(n)=2^{-K}\tanh h\ (\cosh h)^{-n}
\,\mathbb E_0\!\left[e^{h\sum_i k_i(n)}{\bf1}_{\min k_i(n)=0}\right].
\tag{21}
$$

Put mass $S_h(n+1)-S_h(n)$ at $nh^2$ for each $n\ge0$ and denote the resulting measure by $\nu_h$. It is positive with total mass at most $1-2^{-K}$. For $s\ge0$ choose $\theta>0$ with
$$
q=e^{-s h^2}/\cosh h=1/\cosh\theta .
$$
Consider a fair reflected walk on the nonnegative integers, increasing surely from zero. Its time to reach $l$ from $k\le l$ has transform $\mathbb E q^\tau=\cosh(k\theta)/\cosh(l\theta)$. Starting at $m$, its expected discounted number of visits to zero **before** reaching $m+1$, counting the initial state, is $\cosh\theta/\cosh((m+1)\theta)$. Both identities follow from the recurrence $u_k=q(u_{k-1}+u_{k+1})/2$ in the interior. The first has $u_l=1,u_0=q u_1$. The second has $u_{m+1}=0,u_0=1+q u_1$ and solution
$$
u_k=\frac{\sinh((m+1-k)\theta)}
{\tanh\theta\ \cosh((m+1)\theta)}.
$$
The bounded recurrence solution is unique since $q<1$.

Use fixed label order. A layer starts when all arms are at $m$. Advance one label until it reaches $m+1$, then the next, and so on. This implements a minimum-height policy because the moving label stays at or below $m$ before passage. Each passage is finite almost surely, for example by consecutive upward moves. When $j$ labels have advanced in the current layer, the discount accumulated on reaching this stage has mean
$$
\cosh(m\theta)^{-(K-j)}\cosh((m+1)\theta)^{-j}.
$$
Indeed every label has made the moves to its first hit of the indicated height, independently on its own tape. The other $K-1$ heights total $(K-1)m+j$ while the active label moves. By (21), nonnegative summation and the visit formula,
$$
\int e^{-st}\nu_h(dt)=
2^{-K}\tanh h\,\cosh\theta
\sum_{m=0}^\infty\sum_{j=0}^{K-1}
\frac{e^{h((K-1)m+j)}}
{\cosh(m\theta)^{K-j}\cosh((m+1)\theta)^{j+1}} .
\tag{22}
$$

As $h\downarrow0$, $\theta/h\to\sqrt{1+2s}$, $\theta\ge h$ and $\tanh h/h\to1$. The sum times $h$ is a Riemann sum with an integrable bound $C_K e^{-2mh}$ on the summands for small $h$, by $\cosh y\ge e^y/2$. Hence the limiting transform is
$$
\frac{K}{2^K}\int_0^\infty
\frac{e^{(K-1)a}}{\cosh(\sqrt{1+2s}\,a)^{K+1}}\,da .
\tag{23}
$$
At zero, substitution $v=e^{-2a}$ gives $K\int_0^1(1+v)^{-K-1}dv=1-2^{-K}$.

The Laplace transform of $\sigma$ from (5) is $1/\cosh(\sqrt{2s})$. For instance stop the two sign choices of the exponential Brownian martingale at exit and average. Up to the exit the stopped exponentials are bounded for real tilt, and $\sigma$ is finite almost surely. Thus (23) is the Laplace transform of the measure
$$
\frac{K}{2^K}\int_0^\infty e^{(K-1)a}
\,\mathbb E\!\left[e^{-a^2/(2G^2)} {\bf1}_{a^2/G^2\in dt}\right] da .
$$
The notation indicates integration of the weighted point mass at $a^2/G^2$. Substitution $a=zG$ shows its mass above $x^2$ equals (5) and it has no atoms. Convergence of Laplace transforms, including the total mass, gives weak convergence. Equivalently, on mapping $t$ to $e^{-t}$ one has convergence against polynomials on $[0,1]$, hence against continuous functions there, with zero limiting mass at the added endpoint. Since $S_h(0)=2^{-K}$, the lattice prior error with $n h^2\to t>0$ converges to $r_K(\sqrt t)$. For any common magnitude $b>0$ the same reasoning replaces $h$ by $bh$ throughout, giving $r_K(b\sqrt t)$.

### 6.2. A positive series with a truncation bound

A second description gives a numerical calculation using only positive terms. In (23) set $u=\sqrt{1+2s}\,a$ and expand the exponential in its power series. Each term contains $(1+2s)^{-(n+1)/2}$, the Laplace transform of a chi-squared variable. Consequently
$$
r_K(x)=\sum_{n=0}^{\infty} w_n\Pr(\chi^2_{n+1}>x^2),\qquad
w_n=\frac{K}{2^K}\int_0^\infty
   \frac{((K-1)u)^n}{n!\cosh(u)^{K+1}}\,du .
$$
The series sums to $1-2^{-K}$ at zero. Using $\cosh(u)\ge e^u/2$, one has
$w_n\le 2K(K-1)^n/(K+1)^{n+1}$. Truncation just before $n=N$ has absolute error at most $K((K-1)/(K+1))^N$ uniformly in $x$. Alternatively, integrate over $0<v<1$ with mass $K(1+v)^{-K-1}dv$. At a fixed $v$ average the chi-squared survival probability with $n$ distributed as a Poisson variable of mean $-(K-1)\log(v)/2$. The substitution $v=e^{-2u}$ gives the same weights.

## 7. Moving between the experiments

### 7.1. A lower bound at every integer budget

Fix $T,b$. Use blocks of $m$ lattice moves on the requested arm for each desired Gaussian observation, with spacing $h=1/\sqrt m$. Sum each block and add independent $N(0,\varepsilon^2)$ noise for fixed $\varepsilon>0$. Under either sign, the sum before smoothing converges weakly to $N(\pm b,1)$ by the bounded-increment triangular-array central limit theorem. Indeed the means are $\pm\sqrt m\tanh(b/\sqrt m)$ and the variances are $1/\cosh^2(b/\sqrt m)$. Convolution with the fixed normal gives pointwise convergence of the densities and therefore total variation convergence by unit mass. At fixed $T$ the history discrepancy is bounded by $T$ times the maximal one-observation discrepancy by sequential coupling. Now let $\varepsilon\downarrow0$ to recover unit-variance observations. This handles arbitrary measurable randomized rules.

Every simulated learner has average error at least the optimal lattice error for $Tm$ moves. The limit from §6.1 gives (6). No common magnitude is used by the limiting greedy policy.

### 7.2. An upper bound by recording running maxima

The following explicit randomized algorithm uses exactly $T$ Gaussian observations. Rule $B$ of §3 keeps the maximum absolute height $H_j(n)$ of each raw cumulative reward path on the first $n$ unit intervals, interpolated by fresh independent Brownian bridges. It samples an arm with smallest $H_j(n_j)$, breaking ties in label order. One may just draw the maximum on each segment from its conditional distribution and keep the larger of it and the old maximum. The rule reports the signs of the endpoint sums. Neither a gap estimate nor any diffusion limit is an input to the algorithm.

Fix any positive magnitudes $b_i\ge b>0$ and give them independent fair signs. Under this prior the endpoint decision is optimal given all the observed segments, by the likelihood calculation for Gaussian increments. Conditional bridges contribute no further sign likelihood. The risk is the same at every sign vector by reflection of individual tapes, including the bridges. Endpoint sums at positive integer counts are nonzero almost surely.

On complete Brownian tapes embed (18) as successive displacements of size $h$ in either direction. Start a new segment at each exit. For fixed drift the exit sign has the law (18) by the exponential change of drift from a fair exit, or the two-boundary hitting formula. Indeed the density factor for sign $e$ at duration $t$ is $\exp(e\epsilon_i b_i h-b_i^2t/2)$, and under zero drift sign and duration are independent by reflection. Durations on a tape have law $h^2\sigma$ tilted by $\cosh(b_i h)e^{-b_i^2 h^2\sigma/2}$. Their means are $h^2(1+o(1))$, and their second moments are $O(h^4)$ since $\sigma$ has a geometric tail on integer times by independent unit increments. The strong Markov property gives independent segments.

Use the greedy lattice policy, ignoring durations, with a fixed number of moves $n=\lfloor (T-K+1-\eta)/h^2\rfloor$ for $0<\eta<T-K+1$. Total Brownian time used converges in probability to $T-K+1-\eta$. For example apply the maximal inequality to the first $n$ centered durations on each of the finitely many tapes. Their maximal partial sums are $O_{\mathbb P}(\sqrt n\,h^2)$, irrespective of the random terminal counts. Hence with probability tending to one the total time is at most $T-K+1$.

We now show why the integer strategy has observed the paths needed for this simulation. Let $n_j$ be its terminal counts, let $M=\min_j H_j(n_j)$, and let $i$ attain this minimum. Almost surely $M>0$, it has a unique minimizing arm and
$$
H_j(n_j-1)<M<H_j(n_j)\quad(j\ne i).
\tag{24}
$$
Indeed the running minimum of the recorded maxima is nondecreasing. The pre-pull maximum on any arm at its last pull is therefore at most $M$. Positive-time absolute maxima on different independent tapes at fixed integer endpoints are almost surely different, also after a union over count choices. They have continuous distributions, for example by reflection for one-sided maxima under zero drift, a union bound on atoms for the absolute maximum, and absolute continuity under change of drift. Exact ties at the initial zero level are harmless.

Put $m=\lfloor M/h\rfloor$. For every sufficiently small $h$ on a path satisfying (24),
$$
H_j(n_j-1)<mh\le M<(m+1)h<H_j(n_j)\qquad(j\ne i).
\tag{25}
$$
Consider the first lattice segment that would require going beyond any observed path, if there is one. Its starting height in lattice units is at most $m$, since $i$ has not gone beyond its observed path and the moving height is minimal. A segment cannot require unobserved data on $j\ne i$. The lattice path on that tape, including the current segment up to its first exit, has stayed within absolute height $(m+1)h$ up to that point, contradicting (25) if it passes $n_j$. Here all previously chosen heights were also at most $m$.

On tape $i$, a segment starting below $m$ could only have been preceded on that tape by segments starting below $m$, or by moves from $m$ that fell back. If it ever started at $m$ on this tape, all other tapes at that instant had already reached $mh$ and hence used more than $n_j-1$ time each by (25). The same applies to a current segment starting at $m$. If this has never happened, the path stays within $mh$ on $i$ through the proposed segment. In this case it cannot run past $n_i$ when $mh<M$. To avoid any equality issue take a deterministic sequence of spacings tending to zero. Almost surely $M$ is never a lattice level on this sequence by the same no-atoms property. Thus exceeding $n_i$ requires total time exceeding
$$
n_i+\sum_{j\ne i}(n_j-1)=T-K+1.
$$

Consequently with probability tending to one the entire lattice record can be reconstructed from the observed bridges and endpoints. A decision using that simulation, with any fallback on failure, is measurable from the integer record. The endpoint decision of $B$ is Bayes optimal from that record and so has no greater prior error. Lemma 6 bounds the simulated risk by the optimal common-$b$ lattice error, up to the probability of reconstruction failure. First send $h$ to zero and then $\eta$ to zero. Continuity of (5) and reflection symmetry give (7) for the specified individual means. The bound is universal because the algorithm $B$ is the same for all choices of $b$ and the $b_i$. There is no uniform passage through a weak convergence estimate over unbounded drifts.

## 8. The Gaussian tail of the risk curve

Write $m=K+1$, $\lambda=(K-1)/m$ and $\phi$ for the standard normal density, so $1-\lambda^2=\gamma_K$. A useful one-sided bound on the density of $G$ in (5) is
$$
0\le f_G(g)\le 2^{m+1}m\phi(mg)\quad(g>0),
\qquad
\frac{f_G(g)}{2^{m+1}m\phi(mg)}\longrightarrow1\quad(g\to\infty).
\tag{26}
$$
We detail both the constant and a strict comparison that will matter at $K=2$.

For $a>0$ write $h_a(t)=a\phi(a/\sqrt t)/t^{3/2}$ for the driftless hitting density at $a$. They satisfy $h_a*h_b=h_{a+b}$ by the strong Markov property. The density $f$ of $\sigma$ is at most $2h_1$: the part that first exits at each sign is bounded by the unconditional corresponding hitting law. For the exit at $+1$, the discarded paths first hit $-1$ and then travel two units to $+1$. Their law is bounded by the convolution $h_1*h_2=h_3$. The same holds under reflection. Thus $0\le2h_1-f\le2h_3$. Telescoping the $m$-fold convolutions of these positive measures,
$$
0\le 2^m h_m-f^{*m}\le m\,2^m h_{m+2}.
\tag{27}
$$
Changing variables $t=g^{-2}$ proves (26), with a relative deficit at most $(m+2)e^{-2(m+1)g^2}$. Density statements may be taken almost everywhere. In particular all positive exponential moments of $G$ exist.

Put $a=(K-1)x$ and define the full-line integral
$$
J(x)=\int_{\mathbb R} g e^{ag}2^{m+1}m\phi(mg)\,dg
=2^{m+1}\frac{\lambda x}{m}e^{\lambda^2 x^2/2}.
$$
For $x\to\infty$, $\mathbb E[G e^{aG}]\sim J(x)$. Indeed the negative part of the full integral is bounded, the contribution from any fixed bounded positive interval is at most exponential in $x$, and on the remaining positive half-line the relative deficit in (26) can be made arbitrarily small. Differentiating the integral in (5) therefore gives
$$
-r_K'(x)\sim\frac{K}{2^K}e^{-x^2/2}J(x)
=(K-1)\gamma_K x e^{-\gamma_K x^2/2}.
$$
Integrating from $x$ to infinity proves the equivalent in (8).

For the strict bound consider
$$
\begin{aligned}
\mathbb E[G e^{aG}]-J(x)
={}&\int_{g<0} |g| e^{ag}2^{m+1}m\phi(mg)\,dg\\
 &-\int_{g>0} g e^{ag}\big[2^{m+1}m\phi(mg)-f_G(g)\big]\,dg .
\end{aligned}
$$
This is strictly decreasing in $x\ge0$ from a positive value to a negative value. The first integral decreases to zero. The second has positive mass on some interval bounded away from zero, since the majorant on the positive axis has mass $2^m$ while $f_G$ has mass one. Thus the difference $r_K(x)-(K-1)e^{-\gamma_K x^2/2}$ first decreases and then increases. It starts strictly negative and has limit zero. This proves (8), including $K=2$.

## 9. When the magnitude may vary with the budget

By (6) for any fixed $x>0$ and $b=x/\sqrt T$, some sign vector has risk at least $r_K(x)$. By (7), $B$ guarantees at least $(T-K+1)/T$ times the scalar infimum in (9) at every budget. This proves the formula and its attainment. The objective is positive and continuous, diverges at zero and tends to $\gamma_K$ at infinity. By (8) it is above $\gamma_2$ at every finite positive $x$ for $K=2$. For $K\ge3$ it is strictly below $\gamma_K$ at all sufficiently large finite $x$ by the prefactor $K-1$. This proves the first comparisons and existence assertions.

For the large-$K$ statement write $c=x\sqrt K$, $D_K=\sqrt K G$ and $s_K=1-r_K$. The following identity uses (5) and its total integral,
$$
2^K s_K(c/\sqrt K)=
1+\int_0^c e^{-u^2/(2K)}\,
\mathbb E[D_K e^{(1-1/K)uD_K}]\,du .
\tag{28}
$$
One has $D_K\to1$ in probability by the law of large numbers and $\mathbb E\sigma=1$ from its transform. All fixed exponential moments are uniformly bounded. Indeed for $y>0$ and $v>0$, exponential Markov and the transform give
$$
\Pr(D_K>y)\le
 e^{v^2 K/(2y^2)}\cosh(v)^{-(K+1)}
 \le\exp((K+1)\log2 - (K+1)v + v^2 K/(2y^2)).
$$
Take $v=y^2$ for a uniform Gaussian bound at large $y$. Thus (28) converges to $e^c$ locally uniformly on $[0,\infty)$. For example the integrands converge pointwise with a uniform integrable bound on every compact interval. On compact subintervals of $c>0$,
$$
\frac{2^K}{K}\frac{-2\log r_K(c/\sqrt K)}{(c/\sqrt K)^2}
\ \longrightarrow\ \frac{2e^c}{c^2}
\tag{29}
$$
uniformly. Here $-\log(1-s)=s+O(s^2)$ at small $s$.

It remains to localize the minimum. Near zero the left side of (29) is at least $2/c^2$. For all sufficiently large $K$, $\Pr(D_K\ge3/4)\ge1/2$. On $0\le u\le K/2$ the integrand of (28) is then at least $(3/8)e^{u/4}$. Consequently the left side of (29) tends to infinity along any $c\to\infty$ with $c\le K/2$. For $K/2\le c\le K\log K$ use the same lower bound integrated only to $K/2$, and divide by at most $(K\log K)^2$ in (29). Finally for $c\ge K\log K$, (8) gives the unscaled objective at least
$$
\gamma_K-2K\log(K-1)/c^2\ge\gamma_K/2
$$
for large $K$, again enough. All minimizers therefore stay in a common compact subinterval of $c>0$. The right side of (29) has unique minimum $e^2/2$ at $c=2$. This proves the final two assertions.

The hardest magnitudes for this uniform criterion shrink with the budget. They require improving a success probability initially close to the chance of guessing a complete sign vector. At fixed magnitudes the last stage of a rare sign reversal instead determines the exponential cost.
