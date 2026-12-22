# The value of a second well-sampled arm

How much do ties at the optimum help an offline learner? Even with just three arms, two logging distributions with the same smallest probability can give different answers. Suppose exactly two arms are optimal. If two expected counts grow without bound, comparing those arms suffices for consistency. If two expected counts stay at one while the third grows, every recommendation rule can incur a loss bounded away from zero.

This paper gives a rate for the [fixed-logger problem](../../../questions/FRL-202/v1/). Ji and coauthors [asked how their uniform-logging result changes with the sampling distribution](https://arxiv.org/pdf/2605.02141v2#page=17). We take the exact number of inferior arms and the logging probabilities as known. We allow the number of samples to be smaller than the number of arms. The log contains no extra information about arms that went unobserved.

## 1. A rate from the logging probabilities

Consider $A\ge2$ arms. Exactly $K$ have a mean strictly below the maximum, with $1\le K<A$. Each mean lies in $[0,1]$. The learner observes an ordered log of $n\ge1$ independent pairs $(I_j,Y_j)$, where

$$
 I_j\sim p,\qquad Y_j=\mu_{I_j}+\xi_j.
$$

The logging distribution $p$ has full support. The noises are independent of the actions and are independent draws from a common unknown centered law with $\mathbb E\exp(\lambda\xi_j)\le\exp(\lambda^2/2)$ for every real $\lambda$. The learner knows $n,p,K$. Its recommendation $\widehat a$ may also use an independent random seed. For the class $\mathcal P_{A,K}$ of such reward models, the risk in question is

$$
 R_{n,K}(p)=\inf_{\widehat a}\sup_{\nu\in\mathcal P_{A,K}}
 \mathbb E_{\nu,p}[\max_i\mu_i-\mu_{\widehat a}].
$$

The infimum is over measurable rules. We give two tests on the expected counts alone. They determine an explicit scale $s\in(0,1]$.

**Theorem.** With $L=\log(100A(n+1))$ and the scale $s$ defined below, every such problem satisfies

$$
 \frac{s}{4\cdot10^{11} L^3}
 \ \le\ R_{n,K}(p)\ \le\
 161\sqrt L\,s .
$$

The gap between the bounds is logarithmic in $A,n$ up to numerical constants. These constants leave considerable room for improvement. The result predicts changes of order and which parts of the sampling distribution matter. It gives no precise numerical forecast at a finite budget.

### Partitioning arms by expected count

Put $z_i=np_i$. Pool all arms with $z_i<1/A$ into a rare group if this set is nonempty. Give this group scale zero. For each integer $j$, form the group of all other arms satisfying $2^j\le z_i<2^{j+1}$, omitting empty groups and giving the group scale $2^j$. Denote the collection of nonempty groups by $\mathcal G$. For $g\in\mathcal G$, let $M_g=|g|$ be its size, let $z_g$ be its scale and put

$$
w_g=\max\{1,\sqrt{z_g}\}.
$$

The rare group thus has weight one. Its total effective count is less than one. In every group, including the rare group, $z_g\le np_i$ for all $i\in g$. It follows that

$$
M_g z_g\le\sum_{i\in g}np_i\le n.
$$

In particular $z_g\le n$ and $M_g\le A$. There are at most $A$ nonempty groups. Every regular group has a dyadic index between $-\lceil\log_2 A\rceil$ and $\lfloor\log_2 n\rfloor$, so their number, including the possible rare group, is also at most $2+\lceil\log_2(An)\rceil$.

For $0<t\le1$, define the fractional demand $d_g(t)$, aggregate demand $P(t)$ and maximum demand $D(t)$ by

$$
\begin{aligned}
d_g(t)&=\min\{1,tw_g\},\\
P(t)&=\sum_{g\in\mathcal O(t)}M_gd_g(t),\\
D(t)&=\max_{g\in\mathcal G}M_gd_g(t),
\end{aligned}
$$

where the set of groups with sufficient aggregate exposure at scale $t$ is

$$
\mathcal O(t)=\{g\in\mathcal G:M_gz_gt^2\ge1\}.
$$

Define the rate scale by

$$
s=\sup\{0<t\le1:P(t)\le K,\ D(t)\le K\}.
$$

The first test counts the total budget needed to defeat all groups in $\mathcal O(t)$. The second counts the budget needed to defeat the largest individual demand. Both functions are nondecreasing, since individual demands increase with $t$ and the sets $\mathcal O(t)$ grow. The definition gives a positive scale. Indeed, put

$$
t_*=\frac{1}{4A(1+\sqrt n)}.
$$

At this scale $M_gz_gt_*^2\le nt_*^2<1$ for every group, and $M_gd_g(t_*)\le A(1+\sqrt n)t_*=1/4\le K$. Hence $t_*\le s\le1$.

The scale is computable from public quantities without optimizing over reward means or empirical counts. The constraint $D(t)\le K$ simply imposes an upper endpoint $t_D$, the minimum of one and all numbers $K/(M_gw_g)$ for which $M_g>K$. If there are no such groups, $t_D=1$. On $(0,t_D]$, sort the activation thresholds $1/\sqrt{M_gz_g}$ for $z_g>0$ and saturation thresholds $1/w_g$ that fall in the interval. Between consecutive thresholds, $P(t)$ is affine with nonnegative slope. Its value at an activation threshold includes the newly activated terms, and can jump. Taking the supremum of the feasible portions of the affine pieces and checking each threshold separately computes $s$. This requires a finite number of arithmetic operations and comparisons. It also covers the case where the supremum itself is infeasible. We will only use the fact that if $s<1/4$ then $t=2s$ lies in $(0,1)$ and at least one test strictly exceeds $K$.

### Why two tests?

In a group with many near ties the learner can recommend uniformly among plausible winners. A small number of hidden bad arms then costs relatively little. At scale $t$, the individual test asks whether any one group is sufficiently large and well sampled to make that strategy work by itself. If the test fails in the sense $D(t)>K$, the learner can use that group.

The second possibility is more subtle. Suppose no single group has that advantage. For a group with enough total samples one can estimate how good the **average** surviving arm is using fresh data. Even if the learner cannot tell which members are best, it can compare recommendations from different groups. If $P(t)>K$, the adversary cannot spoil all these options at once. The lower bound explains why groups with too few samples in total can be left out of that sum.

### Uniform sampling

There is one group, of size $A$. Write its dyadic scale as $z$. The individual test is decisive, since the sum can never exceed the individual demand. As $K<A$,

$$
 s=\frac{K}{A\max(1,\sqrt z)}
 \asymp\frac{K}{\max(A,\sqrt{An})}.
$$

Thus the large-log rate recovers the dependence $K/\sqrt{An}$ found by Ji and coauthors. When $n\le A$, the order is $K/A$ up to logarithms. In that regime simply recommending a uniformly random arm costs at most $K/A$ in expectation.

### The same minimum logging probability can give different rates

Set $A=3$, $K=1$ and $n=2m^2+1$ with $m$ a power of two at least two. Consider the two vectors of expected counts

$$
 np=(1,m^2,m^2),\qquad nq=(1,1,2m^2-1).
$$

Under $p$, the two larger arms form a group of weight $m$. The individual constraint gives $s\le1/(2m)$. Equality is feasible, since the singleton is inactive at that scale. Under $q$ the pair has weight one, so $s\le1/2$. The pair is inactive at $1/2$ and a singleton contributes at most one to the sum. Hence $s=1/2$.

We can verify this contrast without any logarithmic loss. For these choices,

$$
 \frac{1}{18m}\le R_{n,1}(p)\le\frac{2\sqrt 2}{m},
 \qquad
 \frac{(1-2/n)^n}{6}\le R_{n,1}(q)\le\frac13.
$$

For the first upper bound compare only the two heavily sampled arms. At least one is optimal. Take their clipped sample means, using zero if an arm is missing, and recommend the larger estimate. Given the action log, an arm with count $N>0$ has mean squared error at most $1/N$ by the variance bound and clipping. For every $N\ge0$ the error in mean square is at most $2/(N+1)$. If $N$ has the binomial law of an arm sampled with probability $p_i$, integrating its generating function from zero to one gives

$$
 \mathbb E\frac{1}{N+1}
 =\frac{1-(1-p_i)^{n+1}}{(n+1)p_i}
 \le\frac{1}{m^2}
$$

for either of the two arms. The regret is bounded by the sum of their absolute estimation errors, giving the stated bound by Cauchy–Schwarz.

For the matching lower bound, start with an auxiliary law with every mean $1/2$ and independent unit Gaussian noise. Some arm is recommended with probability at least $1/3$. Lower just its mean by $1/(3m)$. This new instance has exactly one inferior arm. The relative entropy from the auxiliary law to the new log law is the arm’s expected count times $1/(18m^2)$, at most $1/18$. An independent seed adds no information. By Pinsker’s inequality the probability of recommending this arm decreases by at most $1/6$. The loss is therefore at least $1/(18m)$ in expectation.

For $q$, use three equally probable mean vectors,

$$
 (0,1/2,1/2),\qquad(1/2,0,1/2),\qquad(1,1,1/2).
$$

Each has a different inferior arm with gap $1/2$. Take the same Gaussian noise in all three worlds. On the event that every draw selects arm three, the conditional log law is identical across the three worlds. Whatever the rule returns, its conditional loss averaged over the worlds is $1/6$. This proves the lower bound. A uniform recommendation gives the upper bound. In particular, the lower bound tends to $e^{-2}/6$ as $m$ grows.

These examples are written consequences and direct calculations. The [Lean certificate](lean/Solution.lean) proves the general two-sided theorem. The [scope note](review/scope.md) maps the proof to the verified declarations, and the [prior-work review](review/literature.md) discusses the earlier uniform and Gaussian results.

## 2. The upper bound

Write $\theta=\max_i\mu_i$. The strategy uses the two tests to find a good group directly or to compare several groups on an independent part of the log.

### Recommendation rule

For a real number $x$, write $[x]_0^1=\min\{1,\max\{0,x\}\}$ for clipping to $[0,1]$. Fix an arbitrary fallback arm and a deterministic ordering of the groups and arm labels for all choices below.

Set $t=2s$. If $s\ge1/4$ or $t\sqrt L\ge1/16$, return the fallback arm. Otherwise deterministically split the ordered log at position $n_1=\lfloor n/2\rfloor$, leaving $n_2=n-n_1$ observations for the second part. The two parts are independent. For each arm $i$, let $\widehat\mu_i$ be its first-part empirical mean, clipped to $[0,1]$, and use zero if the arm was not observed. Give each group radius

$$
u_g=\min\{1,12\sqrt L/w_g\}.
$$

Write $\widehat m_g=\max_{j\in g}\widehat\mu_j$ and form the survivor set

$$
S_g=\{i\in g:\widehat\mu_i\ge\widehat m_g-2u_g\},
\qquad x_g=|S_g|.
$$

Each set contains an empirical maximizer, so $x_g\ge1$ on every log. If $D(t)>K$, select the first group with $M_gd_g(t)>K$ and recommend uniformly from its survivor set.

In the remaining case $D(t)\le K$, form the candidate collection

$$
\mathcal V=\{g\in\mathcal O(t):x_gz_gt^2\ge1/4\}.
$$

If $\mathcal V$ is empty, return the fallback arm. Otherwise draw independent uniform coins on $[0,1]$, one per second-part observation. For each observation with arm $i\in S_g$ for a candidate group $g$, accept its reward for that group with probability $z_g/(np_i)$, using the corresponding coin. All other observations are ignored. No observation is assigned to two groups. The acceptance probability is valid since $0<z_g\le np_i$ on every candidate. For each $g\in\mathcal V$, let $\widehat v_g$ be the clipped mean of its accepted rewards, with default zero if none was accepted. Choose the first group maximizing $\widehat v_g$ over $\mathcal V$, and recommend uniformly from its survivors. The final uniform draw uses independent randomness. This is the full recommendation rule.

For fixed $n,A,p,K$, every operation on the log and random coins in this construction is measurable. An empirical mean, with a separate value on the zero-count event, is a Borel function of finitely many action and reward coordinates. Clipping and finite maxima preserve measurability. Each possible survivor set occurs on a measurable event given by the stated inequalities and their complements. There are only finitely many survivor configurations. For each fixed configuration, the candidate tests, acceptance indicators, accepted counts and clipped validation means are measurable. Thus they remain measurable when evaluated on the actual first-part-dependent configuration. Selection using the fixed ordering resolves every tie by finitely many measurable comparisons. The final uniform recommendation can be implemented by an additional independent uniform coin and cumulative probabilities over the ordered surviving arms, with a fixed convention at the coin endpoint one. This yields a measurable randomized rule on all data, including failure events and ties. No estimator or decision uses the true means, optimum value, or noise law.

### Confidence for within-group screening

Write $Q=100A(n+1)$ and $\delta=Q^{-3}$. Both $L>1$ and $\delta\le t_*\le s$ hold, since $1+\sqrt n\le n+1$ and $Q^3\ge Q\ge4A(1+\sqrt n)$. In either trivial branch of the rule, the desired risk bound follows from the loss bound one. Indeed, in the first branch $1\le4s$, and in the second $1\le16t\sqrt L=32\sqrt L\,s$. In the rest of the proof we have $0<t<1/2$ and $t\sqrt L<1/16$.

Let $E_1$ be the event that $|\widehat\mu_i-\mu_i|\le u_g$ simultaneously for every $g\in\mathcal G$ and $i\in g$. We show that $\Pr(E_1^c)\le\delta/2$. We use the multiplicative binomial Chernoff bound $\Pr(N<q/2)\le e^{-q/8}$ for a binomial count with mean $q$. For completeness, Markov’s inequality applied to $2^{-N}$ gives

$$
\Pr(N<q/2)\le2^{q/2}\mathbb E[2^{-N}]
\le e^{-q/8}.
$$

The second inequality follows from the binomial formula $\mathbb E[2^{-N}]\le e^{-q/2}$ and $\log2\le3/4$. We also use the two-sided sub-Gaussian bound

$$
\Pr(|\overline X-\mathbb E X_1|>a)
\le2\exp\bigl(-ma^2/(2\sigma^2)\bigr)
$$

for the average of $m\ge1$ independent draws with common mean and centered moment-generating-function bound $e^{\lambda^2\sigma^2/2}$. The latter follows by multiplying the moment-generating-function bounds and applying Markov's inequality with the optimizing positive and negative exponential parameters. Both bounds apply for real thresholds.

For an arm in a group with $u_g=1$, clipping makes the screening bound automatic. Otherwise $w_g^2=z_g>144L$, so $n\ge2$ by $z_g\le n$. Since $n_1\ge n/3$ for $n\ge2$, its first-part count $N_i$ is binomial with mean at least $z_g/3$. Consequently

$$
\Pr(N_i<z_g/6)\le e^{-z_g/24}<Q^{-6}.
$$

Conditional on the complete first-part action sequence, the observed noises for the arm remain independent and centered 1-sub-Gaussian. On action sequences with $N_i\ge z_g/6$, the conditional error probability is at most

$$
\begin{aligned}
&2\exp\left(-\frac{z_g}{12}
\Bigl(\frac{12\sqrt L}{w_g}\Bigr)^2\right)\\
&=2Q^{-12}.
\end{aligned}
$$

This uses $w_g^2=z_g$ and the fact that clipping cannot increase the distance to a true mean in $[0,1]$. Integrating over the action sequence and adding the low-count probability gives at most $3Q^{-6}$ for any arm. A union bound over the $A$ arms now gives

$$
\Pr(E_1^c)\le 3A Q^{-6}\le \delta/2.
$$

The numerical inequality uses $Q\ge6A$ and $Q\ge1$. When $n=1$, $z_g\le1$ makes all screening radii one, so this argument also covers the empty first part.

### A group with a good uniform recommendation

For each group, let $b_g$ be the number of its arms with mean strictly less than $\theta$. These counts refer to the entire original groups, and satisfy $\sum_g b_g=K$. They are used only in the proof. On $E_1$, every true group maximizer survives. Indeed, if $i$ maximizes $\mu_i$ within $g$, then $\widehat\mu_j-\widehat\mu_i\le2u_g$ for all $j\in g$. For a true group maximizer $i_*$ and a surviving arm $i$, the retention rule implies $\widehat\mu_{i_*}-\widehat\mu_i\le2u_g$. Adding the two estimation errors gives $\mu_{i_*}-\mu_i\le4u_g$. These statements hold because the survivor rule uses the non-strict retention inequality, including equality at its boundary.

Call a group good at scale $t$ when

$$
b_g<M_gd_g(t).
$$

Such a group contains a globally optimal arm, because $d_g(t)\le1$. Hence on $E_1$ no globally optimal arm is deleted from it, and each of its surviving arms is within $4u_g$ of $\theta$. Let $e_g=M_g-x_g$ be the number of deletions. All $e_g$ deleted arms are suboptimal. The surviving fraction of bad arms is therefore bounded by the original fraction, since

$$
\frac{b_g-e_g}{M_g-e_g}\le\frac{b_g}{M_g}.
$$

Here $M_g-e_g\ge1$ and $b_g\le M_g$, and cross-multiplication gives the inequality. Define $v_g=x_g^{-1}\sum_{i\in S_g}\mu_i$, the value of a uniform recommendation over the survivors. For a good group on $E_1$,

$$
\begin{aligned}
\theta-v_g
&\le4u_g\frac{b_g}{M_g}\\
&\le\frac{48\sqrt L}{w_g}\frac{b_g}{M_g}\\
&\le48\sqrt L\,t.
\end{aligned}
$$

The last inequality follows from $b_g/M_g<d_g(t)\le tw_g$.

If $D(t)>K$, any group witnessing it has $b_g\le K<M_gd_g(t)$, so the direct selection branch has already found a good group.

Otherwise, $P(t)>K$ since $t>s$. There exists a good group $g\in\mathcal O(t)$, because if $b_g\ge M_gd_g(t)$ for every group in $\mathcal O(t)$, then summing those inequalities gives $K\ge P(t)>K$. This good group belongs to the candidate collection $\mathcal V$ on $E_1$. To see it, first suppose $tw_g<1/2$. All its optimal arms survive and

$$
x_g\ge M_g-b_g>M_g/2.
$$

Since $M_gz_gt^2\ge1$, this gives $x_gz_gt^2>1/2$. In the other case $tw_g\ge1/2$, we have $w_g>1$ since $t<1/2$. Thus $z_g=w_g^2$, and even with one survivor we have

$$
x_gz_gt^2\ge (tw_g)^2\ge1/4.
$$

A good group with the stated value bound is therefore always present among the validation candidates on $E_1$ whenever this branch is taken. The rare group can never be a validation candidate since $z_g=0$. This causes no difficulty for the direct branch.

### Confidence for validation after adaptive screening

Fix arbitrary first-part data, which determines all the sets $S_g$ and $\mathcal V$. The second part and acceptance coins have their original distribution by independence. The following calculations hold for every fixed first-part record, including those outside $E_1$. This allows us to integrate them against the distribution of the first part without losing any confidence due to selection.

For a fixed candidate group $g$, an observation in the second part is accepted into $g$ with probability $\alpha_g=x_gz_g/n$. Indeed, for every $i\in S_g$,

$$
\Pr(I_j=i,\ \text{accepted into }g)
=p_i\frac{z_g}{np_i}=\frac{z_g}{n}.
$$

These mutually exclusive events have the same mass. They give the uniform action distribution on $S_g$ conditional on acceptance. Because candidate groups are disjoint and rejection depends on the arm and a fresh coin only, the reward noise keeps its original independent law after acceptance. In particular, an accepted reward has the law of $\mu_J+\xi$, where $J$ is uniform on $S_g$, $\xi$ has the original noise law, and $J$ and $\xi$ are independent.

For all second-part positions, the triples consisting of action, noise and rejection coin are independent. Fixing the vector of acceptance indicators for this one group preserves independence across positions with acceptance, and the accepted rewards all have the conditional law just described. In detail, any specification of measurable reward sets for the accepted positions intersects independent one-position events. The probability of that intersection factors, and dividing by the probability of the acceptance pattern gives the product of the conditional accepted-reward probabilities. This applies to every indicator pattern with positive probability. Thus conditioning on the count or on the full indicator vector can be used to obtain the same random-count concentration bound. Counts for different groups may be dependent. The proof only uses their individual tails and a union bound.

Let $N_g^{\rm val}$ be the number of accepted observations for the group. It is binomial with conditional mean $q_g=n_2\alpha_g$. By the cutoff for candidate membership and $n_2\ge n/2$,

$$
q_g\ge\frac{x_gz_g}{2}\ge\frac{1}{8t^2}>32L.
$$

The last strict inequality uses $t\sqrt L<1/16$. The binomial Chernoff bound gives

$$
\Pr(N_g^{\rm val}<1/(16t^2))\le Q^{-4},
$$

with all probabilities here taken under the second-part and coin law for the fixed first part.

The accepted-reward mean is $v_g$. To bound deviations, the centered variable $X=\mu_J-v_g$ satisfies $\mathbb E X=0$ and $|X|\le1$. Convexity of the exponential function implies $e^{\lambda x}\le ((1+x)/2)e^\lambda+((1-x)/2)e^{-\lambda}$ for $x\in[-1,1]$. Taking expectations yields $\mathbb E e^{\lambda X}\le\cosh(\lambda)\le e^{\lambda^2/2}$. The second inequality follows term by term from the power series, using $(2k)!\ge2^kk!$ for $k\ge0$. Independence of $X$ and the noise $\xi$ now gives

$$
\mathbb E e^{\lambda(X+\xi)}\le e^{\lambda^2}.
$$

Thus the accepted reward centered at $v_g$ is sub-Gaussian with variance proxy two, which suffices here. With at least $1/(16t^2)$ accepted observations, the conditional probability of a deviation from $v_g$ larger than $16\sqrt L\,t$ is at most

$$
2\exp\left(-\frac{(16\sqrt L\,t)^2}{64t^2}\right)
=2Q^{-4}.
$$

Clipping cannot increase the error since $v_g\in[0,1]$. Averaging the bound over the indicator patterns with sufficient count, and adding the count failure probability, gives at most $3Q^{-4}$ for each candidate.

Let $E_2$ be the event that $|\widehat v_g-v_g|\le16\sqrt L\,t$ for every validated candidate, interpreted as the whole sample space when the validation branch has no candidates or is not used. There are at most $A$ candidates. For each fixed first record, the failure probability of $E_2$ under the second-part and coin law is at most

$$
3A Q^{-4}\le \delta/2.
$$

Indeed $Q\ge6A$. The previously established measurability and independence of the two parts allow integration of this conditional bound, giving $\Pr(E_2^c)\le\delta/2$ without conditioning on the unknown good-group event. When $n=1$, for $t<1/2$ no group can satisfy $M_gz_gt^2\ge1$, so the validation branch is never needed in the nontrivial case.

### Combining the bounds

In the nontrivial case the events $E_1$ and $E_2$ hold together with probability at least $1-\delta$ by the union bound. On these events, direct selection has conditional expected loss at most $48\sqrt L\,t$. If validation is used, let $g_0$ be any good group known to exist in the candidate collection by the preceding argument, and let $\widehat g$ denote the chosen group of maximal estimated value. Then

$$
\begin{aligned}
v_{\widehat g}
&\ge\widehat v_{\widehat g}-16\sqrt L\,t\\
&\ge\widehat v_{g_0}-16\sqrt L\,t\\
&\ge v_{g_0}-32\sqrt L\,t.
\end{aligned}
$$

The actual recommendation is uniformly distributed over $S_{\widehat g}$ conditional on all the data and acceptance coins, so its conditional expected loss is $\theta-v_{\widehat g}\le80\sqrt L\,t$. On the complement of the confidence events, the conditional expected loss is still at most one because the rule always recommends an arm. Integrating over the log and acceptance coins and using $t=2s$, $\delta\le s$ and $L>1$ gives

$$
\begin{aligned}
\mathbb E[\theta-\mu_{\widehat a}]
&\le80\sqrt L\,t+\delta\\
&\le161\sqrt L\,s.
\end{aligned}
$$

The same constant covers the trivial branches. The construction is independent of the unknown means and noise law, and the bound holds uniformly over every instance with exactly $K$ suboptimal arms and every admissible common noise law. We conclude that

$$
\boxed{R_{n,K}(p)\le161\sqrt L\,s.}
$$

## 3. The lower bound

We use independent standard Gaussian noise. It is admissible, so the worst-case risk under this restriction lower-bounds the original risk.

The lower bound has two related components. Even the observations from a well-sampled group can be insufficient to identify the common optimal mean if a small number of inferior means are hidden in the group. At a group with very few observations in total, a common upward shift can be hard to distinguish from sparse downward shifts. The former difficulty is related to one-sided Gaussian contamination. Carpentier, Delattre, Roquain and Verzelen (2021), *Estimating minimum effect with outlier selection*, established moment-matched mixtures with high masses at different common endpoints, including bounds on Gaussian-convolved laws and a sparse contamination budget. We use an explicit Chebyshev interpolation construction for these mixtures and adapt the likelihood comparison to the logged actions. We additionally need posterior loss bounds for a data-selected arm and the restriction to exactly $K$ suboptimal arms. [Published article](https://doi.org/10.1214/20-AOS1956), [proof appendix, Lemmas A.2–A.4](https://arxiv.org/pdf/1809.08330v1#page=27).

### Feasible scales and their arm partition

Use the partition from Section 1. For an arm $i$ in group $g(i)$ abbreviate $w_i=w_{g(i)}$. Then

$$
w_i\ge 1,\qquad 0<z_i\le 2w_i^2.
$$

The total expected count of all the rare arms is less than one. For all the other groups we have

$$
z_gM_g\le\sum_{i\in g}z_i\le 2z_gM_g.
$$

The number $J$ of nonempty groups is at most $2+\lceil\log_2(An)\rceil$. Indeed, every regular index lies between $\lfloor-\log_2 A\rfloor$ and $\lfloor\log_2 n\rfloor$. The difference between the endpoints is at most $\lceil\log_2(An)\rceil$, and there is at most one rare group. Since $L\ge\log 400>5$ and $\log 2\ge 1/2$, we obtain

$$
J\le 4L,\qquad A\le e^L/200.
$$

Fix any feasible $t$, meaning that both test inequalities hold. We will show that at this scale every recommendation rule has worst-case expected loss at least $\rho/40$, where

$$
\rho=\frac{t}{10^{10}L^3}.
$$

The scale divides the arms into three disjoint sets. Call a group observable at this scale if $M_g z_g t^2\ge 1$.

- $\mathcal H$ consists of observable groups' arms with $tw_g\ge 1$.
- $\mathcal M$ consists of observable groups' arms with $tw_g<1$.
- $\mathcal U$ consists of all the arms of groups with $M_g z_g t^2<1$.

Let $h=|\mathcal H|$. For the arms in $\mathcal M\cup\mathcal U$ we have $tw_i\le 1$. This follows from the definition for $\mathcal M$. For a group in $\mathcal U$ with $w_g=1$ it follows from $t\le 1$. If $w_g>1$ then $w_g^2=z_g$ and $M_g z_g t^2<1$, so $tw_g<1$ since $M_g\ge 1$.

The two feasibility inequalities therefore imply

$$
h+t\sum_{i\in\mathcal M}w_i\le K,
$$

$$
t\sum_{i\in\mathcal U}w_i\le JK.
$$

The left side of the first inequality equals the observable-group sum, split into its saturated and unsaturated terms. For the second inequality each unobservable group contributes $tM_gw_g=M_gd_g(t)\le D(t)\le K$. The total expected number of observations on the unobservable arms is bounded separately. Let

$$
Z_U=\sum_{i\in\mathcal U}z_i.
$$

The regular groups in this sum each contribute at most $2M_g z_g<2/t^2$. Including the rare group gives

$$
Z_U\le\frac{2J}{t^2}+1
\le\frac{8L+1}{t^2}.
$$

Set the integer degree $d=\lceil 4L\rceil$ and, for each arm $i$, the positive radius

$$
a_i=\frac{1}{100w_iL}.
$$

We have $4L\le d\le 5L$, $a_i\le 1/(100L)<1/4$, and $0<\rho<1/4$. For $i\in\mathcal M\cup\mathcal U$ define

$$
q_i=\frac{\rho}{a_i}
=\frac{tw_i}{10^8L^2}.
$$

In particular, for these arms, $0<q_i\le 10^{-8}/L^2$ and $\rho\le a_i$. Moreover,

$$
d^2 q_i\le 25\cdot 10^{-8}tw_i<\frac14.
$$

These estimates will allow us to keep the number of inferior arms small while using high-order moment equality to hide changes in the common optimum.

### The moment-matched endpoint construction

For a number $q>0$ satisfying $d^2q\le 1/4$, we construct two probability measures $\nu_0$, $\nu_1$ on $[-1,q]$ with equal moments through degree $d$. The first will be supported on $[-1,0]$ and have a large mass at zero. The second will be supported on $[-1,0]\cup\{q\}$ and have a large mass at $q$.

Set $y=1+2q$ and let $r_j=\cos(j\pi/d)$, for $j=0,\ldots,d$, be the strictly descending extrema of the degree-$d$ Chebyshev polynomial $T_d$. Define the Lagrange interpolation coefficients at $y$ by

$$
c_j=\prod_{k\ne j}\frac{y-r_k}{r_j-r_k}.
$$

For every real polynomial $f$ of degree at most $d$,

$$
f(y)=\sum_{j=0}^d c_j f(r_j).
$$

This follows because the interpolation polynomial agrees with $f$ at $d+1$ distinct points and has degree at most $d$. Every numerator factor in $c_j$ is positive since $y>1$. Exactly $j$ denominator factors are negative, so $c_j$ has sign $(-1)^j$. Also $c_0\ge 1$ since $r_0=1$ and all of its factors are at least one.

Interpolation of the constant polynomial gives $\sum_j c_j=1$. Since $T_d(r_j)=(-1)^j$, interpolation of $T_d$ gives

$$
\sum_{j=0}^d|c_j|=T_d(y).
$$

Pull the nodes back to $x_j=(r_j-1)/2\in[-1,0]$, so $x_0=0$. The signed measure

$$
\sigma=\sum_{j=0}^d c_j\delta_{x_j}
$$

reproduces evaluation at $q$ on every polynomial of degree at most $d$. This is the interpolation identity applied to the polynomial $x\mapsto f((x-1)/2)$.

Let $\sigma^+$ and $\sigma^-$ be the positive and negative parts of $\sigma$, and write $B$ for the total mass of $\sigma^+$. The identities for $\sum_j c_j$ and $\sum_j|c_j|$ imply

$$
B=\frac{1+T_d(1+2q)}{2}\ge 1,
$$

and $\sigma^-$ has mass $B-1$. Define

$$
\nu_0=\frac{\sigma^+}{B},\qquad
\nu_1=\frac{\sigma^-+\delta_q}{B}.
$$

Both are probability measures. For every integer $m$ from zero to $d$, their moment difference is

$$
\int x^m\,d(\nu_0-\nu_1)(x)
=\frac{1}{B}\left(\int x^m\,d\sigma(x)-q^m\right)
=0.
$$

Moreover, $\nu_0(\{0\})=c_0/B\ge 1/B$ and $\nu_1(\{q\})=1/B$. To bound the deficit in these endpoint masses, recall the identity $T_d(\cosh v)=\cosh(dv)$, which follows from the Chebyshev recurrence and the addition identity for hyperbolic cosine. As $\cosh v\ge 1+v^2/2$ for $v\ge 0$, we have $\operatorname{arcosh}(1+2q)\le 2\sqrt q$. By the nonnegative power series, $\cosh u-1\le u^2$ for $0\le u\le 1$. Our condition $d^2q\le 1/4$ ensures $2d\sqrt q\le 1$. It follows that

$$
T_d(1+2q)-1\le 4d^2q.
$$

Consequently the probability of missing the indicated endpoint in either measure is at most

$$
1-\frac1B\le B-1\le 2d^2q.
$$

The same construction at a physical radius $a_i$ gives probability measures on $[-a_i,0]$ and $[-a_i,0]\cup\{a_i q\}$, by multiplying the locations by $a_i$. The moments through degree $d$ are still equal.

### Two product priors and conditioning on the label budget

All shifts are relative to the reference mean $1/2$. The two priors have nominal optimal means

$$
\theta_0=\tfrac12,\qquad
\theta_1=\tfrac12+\rho.
$$

Under each prior, the latent means of distinct arms are independent. Construct the priors as follows.

- Every arm in $\mathcal H$ has mean $\theta_0$ under both priors.
- On $\mathcal U$ the first prior assigns the mean $\theta_0-a_i$ with probability $q_i$ and $\theta_0$ with probability $1-q_i$. On the second prior the mean of every such arm is $\theta_1$.
- For each arm in $\mathcal M$, take the preceding moment-matched measures with parameter $q=q_i$. Multiply the locations by $a_i$ and add $\theta_0$. Use the resulting first measure under the first prior and the second under the second prior.

Let $\Pi_0,\Pi_1$ denote these priors. Every supported mean lies in $[0,1]$. On side $b\in\{0,1\}$ all means are at most $\theta_b$. Before conditioning, it is possible that no mean equals this nominal optimum. We therefore work with the nonnegative nominal gap $G_i^{(b)}=\theta_b-\mu_i$ and call a strictly positive nominal gap a bad label. Actual regret will coincide with the nominal gap after the cardinality conditioning below.

For $i\in\mathcal H$ the first prior has gap zero and the second has gap $\rho$. For $i\in\mathcal U$ the first prior's unconditional expected nominal gap is $q_i a_i=\rho$. Under the second prior its gap is zero. For $i\in\mathcal M$, equality of the first moments gives

$$
\mathbb E_{\Pi_1} \mu_i
=\mathbb E_{\Pi_0} \mu_i\le\theta_0,
$$

so $\mathbb E_{\Pi_1}G_i^{(1)}\ge\rho$. In either prior the bad-label probability on such an arm is at most

$$
2d^2q_i\le 5\cdot 10^{-7}tw_i.
$$

By the two feasibility inequalities,

$$
\begin{aligned}
\sum_{i\in\mathcal M}2d^2q_i
&\le 5\cdot10^{-7}(K-h)\\
&\le (K-h)/1000,
\end{aligned}
$$

$$
\begin{aligned}
\sum_{i\in\mathcal U}q_i
&\le\frac{JK}{10^8L^2}
\le\frac{4K}{10^8 L}\\
&\le K/1000.
\end{aligned}
$$

The first prior has no deterministic bad labels and its expected count of bad labels is at most $K/500$. The second prior has exactly $h$ deterministic bad labels in $\mathcal H$, and the expected number of additional bad labels is at most $(K-h)/1000$.

Now condition the first prior on the event $E_0$ that at most $K$ labels are bad. By Markov's inequality, $\Pi_0(E_0^c)\le 2/1000$. Condition the second prior on the event $E_1$ that at most $K-h$ of the arms in $\mathcal M$ have bad labels. When $K>h$ its rejection probability is at most $1/1000$, again by Markov's inequality. If $K=h$ then the feasibility inequality forces $\mathcal M$ to be empty, so $E_1$ holds surely. In both cases the event has positive prior probability.

Write $\bar\Pi_b=\Pi_b(\cdot\mid E_b)$ for the conditioned prior. Every vector they support has at most $K$ positive nominal gaps. Since $K<A$, at least one nominal gap is zero. Thus $\theta_b$ is the actual optimal mean under every conditioned realization and the gaps $G_i^{(b)}$ give the regret of recommending each arm. We first control the risk on these priors and later impose exact cardinality.

### Likelihoods and a simultaneous good event

For the rest of the proof, we can center the logged rewards at $1/2$. For each arm let

$$
N_i=\sum_{\ell=1}^n\mathbf 1_{\{I_\ell=i\}},
$$

$$
S_i=\sum_{\ell\,\mid\,I_\ell=i}(Y_\ell-\tfrac12).
$$

Conditional on the action sequence, the likelihood ratio for this arm's observations with physical shift $u$, relative to the reference shift zero, is

$$
F_i(u)=\exp(uS_i-N_i u^2/2).
$$

This follows by multiplying the ratios of standard Gaussian densities. For $N_i=0$ the sum is zero and the ratio is one. Given the log's action sequence and a fixed mean vector, the observations at different arms are independent. When means are drawn independently from a product prior, integrating the Gaussian observations over the means preserves this factorization conditional on the action sequence. In particular the likelihood of the complete log relative to the all-zero-shift reference is the product of the $F_i$ factors. The action-sequence likelihood is common to all the mean vectors.

Under any of our mean vectors, $N_i$ has binomial distribution with parameters $n,p_i$. Its exponential moment satisfies

$$
\mathbb E[e^{N_i}]\le\exp((e-1)z_i).
$$

As $e-1<2$, Markov's inequality gives

$$
\Pr(N_i>2z_i+4L)\le e^{-4L}.
$$

Let $C$ be the event that this count bound holds for all arms. Then $\Pr(C^c)\le Ae^{-4L}$, with the same probability under every mean vector. On $C$, for any arm,

$$
\begin{aligned}
N_i a_i^2
&\le\frac{4w_i^2+4L}{10^4w_i^2L^2}\\
&\le\frac{8}{10^4L}<\frac14.
\end{aligned}
$$

These constants also cover the rare group.

For every fixed vector supported by either prior and each $i\in\mathcal M\cup\mathcal U$, its shift $u_i=\mu_i-1/2$ satisfies $|u_i|\le a_i$. Conditional on the log's actions, $S_i-N_i u_i$ is centered Gaussian with variance $N_i$. With probability at least $1-2e^{-4L}$ its absolute value is at most $\sqrt{8N_i L}$. When $N_i=0$ this bound holds identically. Taking a union bound with the count event, define the measurable log event

$$
\mathcal G=C\cap\bigcap_{i\in\mathcal M\cup\mathcal U}
\{|S_i|\le N_i a_i+\sqrt{8N_i L}\}.
$$

Its probability of failure for any supported mean vector is at most $3Ae^{-4L}<1/100$, using $Ae^{-L}\le 1/200$ and $L\ge 5$. Averaging this uniform estimate over any distribution on the supported vectors gives the same failure bound, including the conditioned prior.

On $\mathcal G$ each ratio at a variable arm, for every $|u|\le a_i$, satisfies

$$
\begin{aligned}
|\log F_i(u)|
&\le \tfrac32 N_i a_i^2+a_i\sqrt{8N_i L}\\
&\le\frac{12}{10^4L}+\frac8{100}
\le\frac12.
\end{aligned}
$$

We use the resulting conservative rational bounds

$$
\frac13\le F_i(u)\le 3.
$$

The arms in $\mathcal H$ have no variable shifts. The posterior comparison will use these rational bounds on the variable arms and cancel the common likelihood factors from any deterministic arms.

### Closeness of the data laws

Write $Q_0,Q_1$ for the unconditioned log laws induced by $\Pi_0,\Pi_1$ and $\bar Q_0,\bar Q_1$ for the log laws from $\bar\Pi_0,\bar\Pi_1$. For probability measures $P,Q$ let

$$
\operatorname{TV}(P,Q)=\sup_{E}|P(E)-Q(E)|,
$$

where the supremum ranges over measurable events. If $P$ has density $f$ with respect to $Q$, this distance is $\tfrac12\mathbb E_Q|f-1|$, and it is at most $\tfrac12\sqrt{\mathbb E_Q(f-1)^2}$ by Cauchy–Schwarz. We will bound the distance between the data laws by changing the mean priors on the two variable sets separately.

**Moment-matched arms.** Conditional on any fixed action sequence, let $Q_i^*$ be the reference law of the $N_i$ reward observations from a single arm centered at shift zero. For any fixed shifts $u,v$,

$$
\mathbb E_{Q_i^*}[F_i(u)F_i(v)]
=\exp(N_i uv).
$$

Indeed, under $Q_i^*$, $S_i$ is centered Gaussian with variance $N_i$, so this identity follows from the Gaussian moment-generating function. Let $\lambda_{i,0}$ and $\lambda_{i,1}$ denote the two physical shift laws on a moment-matched arm. Their mixture-data densities relative to $Q_i^*$ are $f_{i,0}=\int F_i(u)\,d\lambda_{i,0}(u)$ and $f_{i,1}=\int F_i(u)\,d\lambda_{i,1}(u)$.

For $b\in\{0,1\}$ let $m_{b,k}=\int u^k\,d\lambda_{i,b}(u)$. The Gaussian product identity, integrated against the shift laws, gives

$$
\begin{aligned}
\mathbb E_{Q_i^*}(f_{i,0}-f_{i,1})^2
&=\sum_{k\ge 0}\frac{N_i^k}{k!}
           (m_{0,k}-m_{1,k})^2\\
&=\sum_{k>d}\frac{N_i^k}{k!}
           (m_{0,k}-m_{1,k})^2.
\end{aligned}
$$

Since all shifts have magnitude at most $a_i$ and all prior laws have finite support, the exponential series here is absolutely convergent and can be integrated termwise. The second equality is exactly the moment matching. The remaining terms are at most

$$
4\sum_{k>d}\frac{(N_i a_i^2)^k}{k!}.
$$

For any action sequence in $C$, $N_i a_i^2\le 1/4$, so replacing the factorial by one and summing a geometric series gives the bound $(16/3)4^{-(d+1)}$. By Cauchy–Schwarz in the reference law the TV distance between the two conditional arm-data laws is less than $2^{-d}$.

For this comparison keep an identical independent law on the other arms. Conditional on the whole action sequence, the data laws are products over arms. The TV distance between two product laws on finitely many factors is at most the sum of their factor distances. One may subtract the products of their densities by telescoping one factor at a time and integrate the absolute differences, using normalization of the other factors. Thus the conditional distance is at most $A2^{-d}$ on $C$ and at most one outside $C$. Finally average over the common action-sequence marginal. An arbitrary event in the entire log is an event in the reward coordinates for every fixed action sequence, so bounding the event probabilities conditionally and averaging also bounds their unconditional difference. The whole moment-matched comparison costs at most

$$
B_M=A2^{-d}+Ae^{-4L}.
$$

Using $d\ge 4L$, $\log 2\ge 1/2$ and $A\le e^L/200$ shows $B_M\le(e^{-L}+e^{-3L})/200<1/1000$.

**Unobservable arms.** Let a reference law now use shift zero on all of $\mathcal U$ and any fixed independent law on its complement. On side zero, a random set $B\subseteq\mathcal U$ of labels has negative shifts $-a_i$, with independent inclusion probabilities $q_i$. For fixed $B$, the likelihood ratio of its full log to the reference law is denoted by $L_B(\mathcal D)$. In this comparison the other arms have the identical law on each side and are independent of $B$. Their reward factors cancel conditional on the actions, leaving only the factors from $\mathcal U$ in the ratio.

Take two independent copies $B,B'$ of the random set. The Gaussian product identity, applied to a single draw, shows that a logged action in $B\cap B'$ contributes $e^{a_i^2}$ to the expected product of likelihood ratios. Actions elsewhere contribute one. Conditional on the action sequence, each reward draw relevant to this ratio is independent under the reference, even if a common prior has been mixed over the other arms. Averaging over the independent actions then gives

$$
\mathbb E_*[L_B L_{B'}]
=\left(1+\sum_{i\in B\cap B'}p_i
       (e^{a_i^2}-1)\right)^n,
$$

where $\mathbb E_*$ is expectation under the reference law. In particular this accounts for the randomness and dependence of the realized arm counts. The mixture density is $\mathbb E_B L_B$, so its chi-square divergence from the reference is $\mathbb E_*[(\mathbb E_B L_B-1)^2]$. Using $(1+x)^n\le e^{nx}$ for $x\ge 0$, and averaging over the independent labels in both copies, yields

$$
1+\chi^2\le\prod_{i\in\mathcal U}
  \left(1+q_i^2
      (e^{z_i(e^{a_i^2}-1)}-1)\right).
$$

Here each intersection indicator has probability $q_i^2$ and the indicators are independent over arms.

For $0\le x\le 1/2$ we have $e^x-1\le 2x$, by bounding the exponential series by the geometric series $1/(1-x)$. For every arm,

$$
a_i^2\le 1/2,\qquad
z_i a_i^2\le\frac{2}{10^4L^2}\le 1/4.
$$

Apply the exponential bound first with $x=a_i^2$, and then with $x=z_i(e^{a_i^2}-1)\le 1/2$. Since $1+x\le e^x$, each factor in the product is at most $\exp(4z_i q_i^2 a_i^2)$. Set the exposure at the shifted scale to be

$$
T=\rho^2 Z_U.
$$

As $q_i a_i=\rho$ on $\mathcal U$, the last product is bounded by $e^{4T}$. Our grouping estimate and choice of $\rho$ ensure that

$$
0\le T\le\frac{8L+1}{10^{20}L^6}
\le 10^{-20}.
$$

Consequently $e^{4T}-1\le 8T$ and the TV distance for replacing the first side on $\mathcal U$ by the zero-shift reference is at most $\sqrt{2T}$.

On side one, the shift on each arm in $\mathcal U$ is instead deterministically $\rho$. Its data density $f$ relative to the same reference satisfies

$$
\mathbb E_*f^2
=\left(1+\sum_{i\in\mathcal U}p_i
             (e^{\rho^2}-1)\right)^n
\le e^{2T}.
$$

The computation is the same Gaussian identity with both shifts equal to $\rho$ on the indicated arms. Since $e^{2T}-1\le 4T$, its TV distance to the reference is at most $\sqrt T$.

**Combining and conditioning.** Starting with the first prior, replace its random shifts on $\mathcal U$ by the reference shifts zero. Switch the moment-matched distribution on $\mathcal M$ to the second prior, keeping the reference on $\mathcal U$. Then shift $\mathcal U$ to the deterministic second-side value $\rho$. The arms in $\mathcal H$ have the same data law throughout. The bounds just proved are each valid with the common independent prior in force at that step. The triangle inequality gives

$$
\operatorname{TV}(Q_0,Q_1)
\le \sqrt{2T}+B_M+\sqrt T.
$$

The TV distance between a prior and its restriction to an event $E_b$ of positive probability, renormalized, equals the rejection probability. This follows by integrating the absolute difference between one and the density $\mathbf 1_{E_b}/\Pi_b(E_b)$. Applying the observation kernel to that prior can only decrease TV. In fact, a mixture probability of any event is an average of conditional probabilities in $[0,1]$, and TV bounds the difference of expectations of every such function. The conditioning costs are therefore at most $2/1000$ for the first prior and $1/1000$ for the second. Combining them with $B_M<1/1000$ and $T\le 10^{-20}$ gives

$$
\operatorname{TV}(\bar Q_0,\bar Q_1)\le \frac1{10}.
$$

These data-law comparisons remain valid if we append an independent recommendation seed. A recommendation is a measurable function of the log and its seed, so the probability of any set of recommended arms differs by at most the same TV bound. This also covers arbitrary randomized recommendations specified as conditional distributions over the finite arm set.

### Posterior gaps for a data-dependent recommendation

Data-law closeness alone does not control the gap at the selected arm. The selection can use that data to favor arms whose posterior probability of a positive gap is small. We show that neither side's variable-coordinate gaps can be reduced by a large factor on the simultaneous good event, even after conditioning on their cardinality budgets.

Fix a log in $\mathcal G$. For clarity, first take the unconditioned product prior on side $b$. Since the joint likelihood factors over arms, the posterior over the latent means factors over arms as well. For a variable arm, the posterior mass of a possible shift $u$ is its prior mass multiplied by $F_i(u)$ and divided by the prior mean of $F_i$. This normalizer is between $1/3$ and $3$ by the simultaneous likelihood bounds on $\mathcal G$. Thus, at each shift in the prior's support, its posterior-to-prior mass ratio lies in $[1/9,9]$. Any deterministic arm's likelihood factor cancels when normalizing the joint posterior.

Let $\mathcal V_b$ be the variable arm set on side $b$, namely $\mathcal V_0=\mathcal M\cup\mathcal U$ and $\mathcal V_1=\mathcal M$. Denote the allowable number of their bad labels by $m_b$, with $m_0=K$ and $m_1=K-h$. The prior expected count of these labels is at most $m_b/500$. Hence the unconditioned posterior expected count at our fixed good log is at most $9m_b/500$.

Suppose $m_b>0$ and fix any variable arm $i$. Under this unconditioned posterior the other arms' means remain mutually independent and independent of the mean of arm $i$. Conditional on a value of that mean giving a positive gap $G_i^{(b)}>0$, the count budget can fail only when at least $m_b$ of the other arms have positive gaps. Their posterior expected count is at most $9m_b/500$, even given the specified value of arm $i$. Markov's inequality thus bounds the conditional chance that the budget fails by $9/500$. Values with zero gap contribute zero to its expectation. Summing over the prior's finite support for arm $i$ yields

$$
\mathbb E_{\Pi_b}[G_i^{(b)}\mathbf 1_{E_b}\mid\mathcal D]
\ge (1-9/500)\,
     \mathbb E_{\Pi_b}[G_i^{(b)}\mid\mathcal D].
$$

The posterior for the conditioned prior is the unconditioned posterior restricted and renormalized to $E_b$. This follows directly from Bayes' formula by multiplying the prior density by the indicator of $E_b$. The denominator $\Pr_{\Pi_b}(E_b\mid\mathcal D)$ is strictly positive because the prior conditioning event has positive probability and each Gaussian likelihood is positive. It is also at most one. Combining these facts with the lower bound $1/9$ on each variable arm's posterior-to-prior mass ratio gives

$$
\begin{aligned}
&\mathbb E_{\bar\Pi_b}[G_i^{(b)}\mid\mathcal D]\\
&\qquad\ge \frac{1-9/500}{9}
              \mathbb E_{\Pi_b}G_i^{(b)}\\
&\qquad\ge \frac1{10}\mathbb E_{\Pi_b}G_i^{(b)}.
\end{aligned}
$$

This argument is unnecessary when $m_b=0$, because in that case $b=1$ and $\mathcal V_1=\mathcal M$ is empty.

We obtain two complementary conclusions on every good log. Under $\bar\Pi_0$, each arm in $\mathcal U$ has posterior expected regret at least $\rho/10$, since its unconditioned expected gap is $\rho$. Under $\bar\Pi_1$, each arm in $\mathcal M$ has posterior expected regret at least $\rho/10$, since equality of first moments ensures its unconditioned expected gap is at least $\rho$. The arms in $\mathcal H$ have a deterministic regret of $\rho$ on side one, unchanged by observations or conditioning. Thus on side one the bound holds for every arm in the complement of $\mathcal U$, including both $\mathcal M$ and $\mathcal H$.

Now fix any measurable, possibly randomized, recommendation rule. Condition on its independent seed as well as its log, so its recommended arm $\widehat I$ is fixed. The posterior bound just proved holds also given the seed and log, since the seed is independent of the means and observations. On the conditioned prior $\bar\Pi_b$, averaging these conditional losses gives its Bayes risk $B_b$. The risks are nonnegative throughout. Let $E$ be the event that the recommendation belongs to $\mathcal U$. Write $\widetilde Q_b$ for the joint law of the independent seed and the log drawn from $\bar Q_b$.

If $\widetilde Q_0(E)\ge 1/2$, the first conditioned prior has

$$
B_0\ge \frac\rho{10}\left(\frac12-\frac1{100}\right).
$$

In the other case, $\widetilde Q_0(E^c)>1/2$. The data-law comparison transfers this to $\widetilde Q_1(E^c)\ge 1/2-1/10$. After restricting to the good event for that side, we get

$$
B_1\ge\frac\rho{10}\left(\frac12-\frac1{10}
                                 -\frac1{100}\right).
$$

In both cases we subtract failure probabilities before multiplying by the lower bound on the posterior gap. The resulting lower bound remains at scale $\rho$ even though the failure probability is a fixed constant.

The argument holds if either $\mathcal U$ or its complement is empty, as the impossible case of the selection event simply cannot occur. In all cases,

$$
\max(B_0,B_1)\ge\frac{39}{1000}\rho.
$$

### Exact cardinality and the frequentist lower bound

The conditioned priors have at most $K$ inferior arms. To impose exact cardinality we use a small perturbation. Fix a side $b$ and a supported mean vector with $k\le K$ strictly suboptimal arms. At least one arm attains $\theta_b$. Choose the first $K-k$ optimal arms in a fixed ordering of the arms and decrease each of their means by

$$
\eta=\min\!\left(\theta_b,\frac{\rho}{200n}\right)>0.
$$

Because $K<A$, there are enough optimal arms for this modification and at least one remains at $\theta_b$. The new mean vector lies in $[0,1]^A$, has exactly $K$ strictly suboptimal arms and has the same optimal mean. Each arm's new gap is at least its original gap.

We need to control the change in the rule's data distribution as well. Fix the original vector and let $C_\eta$ be the set of arms whose means were decreased. Let $Q^{\rm old}$ and $Q^{\rm new}$ be the original and perturbed Gaussian log laws at these two fixed vectors. The second moment of the perturbed likelihood ratio relative to the original law is

$$
\left(1+\sum_{i\in C_\eta}p_i
                     (e^{\eta^2}-1)\right)^n.
$$

This is again the one-draw Gaussian identity followed by independence across the $n$ logged draws. It applies to any fixed original means by translating the conditional Gaussian reference to those means. Put $T_\eta=n\eta^2\sum_{i\in C_\eta}p_i$. Since $n\ge 1$, $\rho\le 1$ and $\eta\le\rho/(200n)$, we have

$$
0\le T_\eta\le n\eta^2\le (\rho/200)^2.
$$

Exactly as in the deterministic-shift comparison, $\eta^2\le 1/2$ and $T_\eta\le 1/8$ give a second-moment bound of $e^{2T_\eta}$. It follows that

$$
\operatorname{TV}(Q^{\rm old},Q^{\rm new})
\le\sqrt{T_\eta}\le\frac{\rho}{200}.
$$

The same bound applies to the induced recommendation laws. For fixed original means the original gap of the recommended arm is a function taking values in $[0,1]$. Its expected value can decrease by at most $\rho/200$ when the recommendation law changes. The new regret as a function of the arm is no smaller than the old gap. Thus the original expected regret of the fixed rule is at most its expected regret under the exact-$K$ vector plus $\rho/200$. Integrating over either conditioned prior preserves this comparison because the bound is uniform in the supported original vectors.

Choose whichever of the two conditioned prior risks was at least $39\rho/1000$. Its resulting exact-$K$ prior has average expected regret at least

$$
\left(\frac{39}{1000}-\frac1{200}\right)\rho
\ge\frac\rho{40}.
$$

Every vector in this prior is an admissible deterministic Gaussian instance. Hence the supremum of the rule's expected regret over all admissible instances is at least the prior average. The argument was for an arbitrary recommendation rule, including any independent randomization and full use of the known $p$ and $K$. Taking the infimum over these rules proves, at every feasible scale $t$,

$$
R_{n,K}(p)\ge\frac{\rho}{40}
=\frac{t}{4\cdot10^{11}L^3}.
$$

Finally the set of feasible scales is nonempty. For example, take $t_0=1/[4A(1+\sqrt n)]$. As $M_g z_g\le n$, no group is observable at $t_0$. The weights satisfy $w_g\le\max(1,\sqrt n)$ and $M_g\le A$, so $D(t_0)\le 1/4\le K$, while $P(t_0)=0$. Taking the supremum of the displayed lower bound over feasible $t$ thus gives the claimed positive rate

$$
\boxed{R_{n,K}(p)\ge
\frac{s}{4\cdot10^{11}L^3}.}
$$

This final step only uses the definition of the supremum, so attainment of feasibility at the supremum is unnecessary. The argument applies for every $A,n,K,p$ in the stated range, including groups with no realized observations. The small exact-cardinality perturbation uses the absence of a fixed minimum positive gap in the parameter space.
