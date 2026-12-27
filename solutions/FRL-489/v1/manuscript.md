# What randomization buys in self-directed apple tasting

## Rates and protocol

The answer to the randomized question is **yes**. In fact, the learner can announce a deterministic order of the whole pool before seeing any labels. A fresh random choice about whether to taste the current example suffices. Deterministic learners can pay the extra square root of a logarithm even with complete freedom to choose the order and a fixed hidden target. The first VC dimension where this happens is two.

Use the game of [Devale, Phillips and Ramaswami, Definitions 3.2–3.3](https://arxiv.org/pdf/2611.06677v1#page=4). There are at most $n$ occurrences in the known multiset. Write $H$ for the nonempty binary class and $d$ for its VC dimension, with $1\le d\le n$. Each occurrence must be predicted once. Prediction one reveals the label and prediction zero reveals nothing. Count both kinds of mistakes. All true labels on a play, including hidden ones, must agree with a member of $H$. In particular a repeated point has a single true label. Use natural logarithms.

For every such class the randomized expected number of mistakes against a consistent adaptive adversary is at most
\[
 5\sqrt{dn}. \tag{1}
\]
This needs no star assumption. A class with infinite empty-set-centered star number always has a lower bound $\sqrt n/4$. For a suitable fixed class for each $d$, the lower bound is $\sqrt{dn}/4$. Both lower bounds allow a randomized learner to choose the order adaptively and use only fixed targets.

Here is a more detailed answer to the question in [Section 9](https://arxiv.org/pdf/2611.06677v1#page=20). Consider the worst case over VC-$d$ classes with infinite empty-set-centered star number. Optimize over learners after the pool is given. For a failure probability $0<\delta\le 1/4$, the confidence criterion is the smallest budget $b$ guaranteeing $\Pr\{\text{mistakes}>b\}\le\delta$ uniformly over admissible adversaries. The learner can use $\delta$. Put
\[
 D=d\log(en/d), \qquad L=\log(1/\delta).
\]
Up to absolute factors the rates are

| Criterion | $d=1$ | $2\le d\le n$ |
| --- | --- | --- |
| Randomized expectation | $\sqrt n$ | $\sqrt{nd}$ |
| Randomized confidence | $\sqrt n$ | $\sqrt{n\min\{d+L,D\}}$ |
| Deterministic worst case | $\sqrt n$ | $\sqrt{nD}$ |

The lower bounds hold with oblivious targets, the upper bounds with adaptive labels. A single countable class for each dimension suffices for all three lower bounds simultaneously over all $n$ and $\delta$. This is a worst-case comparison. A particular class can be easier. Our statements concern mistake complexity and allow enumeration of the traces of $H$.

## The randomized bound and the role of the adversary

There is a quick route to the order in (1) for the exact information structure in the question. Fix the order of the pool. The label kernel in Definition 3.3 sees previous **true** labels and instances and the current instance. It has no access to learner predictions or to which labels the learner has observed. Its entire label sequence can consequently be sampled in advance independently of the learner's coins. Represent each distinct labeling of the pool by an expert. The [classical finite-class apple-tasting bound of Helmbold, Littlestone and Long](https://doi.org/10.1006/inco.2000.2870), also discussed by [Chase and Mehalel, Section 1.1.4](https://proceedings.mlr.press/v291/chase25a.html), gives the relevant improvement over a plain square-root entropy bound. For example one may pad to $\lceil(en/d)^d\rceil$ experts, with repetitions, and to $n$ trials. At $d/n$ bounded below use the trivial bound. Otherwise the expert rate has numerator $n\log M$ and denominator of order $\log(n/\log M)$ under the square root, for $M$ the padded count. Since $\log M$ is of order $d\log(en/d)$ and $\log(n/\log M)$ is of order $\log(n/d)$ as $n/d$ grows, the factors cancel. Padding adds only nonnegative mistakes, and duplicate advisers can also be simulated by distinct concepts on unused points.

We give a self-contained calculation with an explicit constant that continues to work if the labeler sees all **past** predictions and feedback, or if the order among the supplied occurrences is chosen adaptively. The label and prediction must be conditionally independent given the full past and the current point, with the learner using fresh coins. This restriction matters. A labeler reacting to the current sampled action need not satisfy the calculation.

Let $V$ contain one copy of each surviving **trace** on the support of the original pool. Initially use all traces. Retain exactly those agreeing with labels revealed by tastes. At each time let $u$ be the fraction of $V$ labeling the selected point one. Concealed labels do not enter this calculation. On every feasible history $V$ contains a witness for the true labels so far. In particular when the label is one we have $u>0$, and when it is zero we have $u<1$.

The initial log cardinality $B$ satisfies
\[
 B\le d(1+\log(n/d))=D. \tag{2}
\]
For completeness, for any family $F$ on $m$ distinct points of VC dimension at most $d$, and $0<r\le1$, we have $|F|r^d\le (1+r)^m$. Split at one coordinate, projecting the two slices to the others. Their union has VC dimension at most $d$ and their intersection has dimension at most $d-1$, since any set shattered by the intersection can be enlarged by that coordinate. At $d=0$ the intersection is empty. The sum of the cardinalities of union and intersection equals the old cardinality. Induction from $m=0$ gives the claim, with a factor $r$ on the intersection term. Use $r=d/n$, $m\le n$ and $\log(1+r)\le r$.

Set $y=(n/d)^{1/4}$. If $y<2$, even $n$ mistakes are at most $4\sqrt{nd}$. Otherwise put
\[
 \theta=1/y,\qquad \rho=2/y^2,\qquad \lambda=1/(\rho\log y).
\]
Taste with probability one when $u\ge\theta$, and with probability $\rho$ otherwise. Let $\Delta$ be the decrease of $\log|V|$ in a round. It is zero without a taste. For every current label separately we have
\[
 \mathbb E[\text{mistake}\mid\text{past, point, label}]
 \le \rho+\lambda\mathbb E[\Delta\mid\text{past, point, label}]. \tag{3}
\]
Indeed a zero label at high $u$ costs one and drops the log by $-\log(1-u)\ge u\ge1/y$. This pays the full cost since $\log y\le y/2$ for $y\ge2$ and hence $\lambda\ge y$. A zero at low $u$ costs $\rho$ in expectation. A one at high $u$ costs nothing. A one at low $u$ gives conditional expected decrease $\rho\log(1/u)\ge\rho\log y$, which pays even one full mistake. Conditioning on the label preserves the tasting probability.

Summing (3) and using nonnegativity of the terminal log cardinality yields
\[
 n\rho+\lambda B
 \le 2\sqrt{dn}+\frac{y^2d}{2\log y}(1+4\log y)
 \le 5\sqrt{dn},
\]
where $\log y\ge\log 2\ge1/2$. No independence between future labels and current observations is needed.

## Two upper bounds for confidence

First keep the same threshold and change the low-$u$ taste probability to $p=\sqrt{(d+\log(2/\delta))/n}$. Use the trivial bound if $p\ge1$ or $y<2$. Let $A$ be the number of negative labels above or at threshold, $Z$ the number of positive labels below threshold, $C$ the number of those $Z$ that were tasted and $W$ the number of negative labels tasted below threshold. All four counts can be defined on the full history even though $Z$ is unobservable. Pathwise,
\[
 A/y+C\log y\le B,\quad C\le6d,\quad
 A\le 6dy\log y\le 3\sqrt{nd}. \tag{4}
\]
For $c=1-e^{-1}$ the process $\exp(cp Z-C)$ formed with running counts is a nonnegative supermartingale. Conditional on the history, the current point and a low-$u$ positive label, its expected multiplier is $e^{cp}(1-cp)\le1$. Otherwise the multiplier is one. Also $\mathbb E e^W\le e^{(e-1)np}$ by the corresponding Bernoulli moment bound. Markov's inequality gives, jointly with probability at least $1-\delta$,
\[
 Z\le(6d+\log(2/\delta))/(cp),\qquad
 W\le (e-1)np+\log(2/\delta).
\]
The mistakes are $A+Z-C+W$. This proves the $O(\sqrt{n(d+L)})$ bound.

Second, there is a deterministic cap. For a pool of size $m\le n$ call two traces far if they disagree on more than $s=\lceil2\sqrt{nD}\rceil$ occurrences. If $m\le s$ we are done. Otherwise $s$ independent uniform draws of occurrences with replacement miss the disagreements of a fixed far pair with probability at most $e^{-s^2/m}$. By (2), there are at most $e^{2D}$ ordered pairs. The union bound is strictly below one, so fix a separating list deterministically. Taste its distinct selected occurrences first and complete the pool using any trace consistent with those labels. The true labeling of the completed play and this trace agree on the list, so there are at most $2s$ mistakes altogether. This argument only needs final realizability. Choose the better of this cap and the preceding confidence guarantee.

For $d=1$ a deterministic $O(\sqrt n)$ bound holds. Here is the construction. Fix a reference trace $v$ and form, for each point, the set of traces that disagree there with $v$. The nonempty such sets are laminar. Two crossing ones would give the patterns $11,10,01$ in disagreement coordinates, and $v$ supplies $00$, shattering that pair. Give each distinct nonempty set the weight of all occurrences inducing it.

Make a tree rooted at the full trace set. Attach each weighted set to its smallest strict superset in this family including the root, placing its weight on the incoming edge. The reference guarantees that no weighted set is the root. Attach a separate leaf of weight zero for each trace to the smallest containing node. The distance between trace leaves is exactly the number of disagreeing occurrences, since each weighted edge counts precisely the pairs on opposite sides of its split. Total weight is at most $n$.

Process vertices from leaves to root. At a vertex, cut every child edge whose weight plus the maximum downward path length still connected at that child exceeds $b=\sqrt n$. Charge each cut the weight of that edge and such a remaining downward path. The charged edges are disjoint since the whole child component is disconnected before a higher cut is considered. There are at most $n/b$ cuts, and every resulting component has diameter at most $2b$ by the height test at its top vertex. A cut always has positive edge weight since the residual child height is at most $b$. Taste one occurrence for each cut. Any two agreeing traces lie in one component, since every cut on the path would distinguish them. Complete with a consistent trace as above to obtain at most $3\sqrt n$ mistakes.

## A lower bound from a star using truncated costs

For $a$ sites with all-zero and all singleton traces available, present $a$ copies of each. Use the prior that puts half its mass on zero and half uniformly on the singletons. Fix the learner's random tape and follow its play against zero. Let $Q$ be the number of distinct sites it tastes. It pays at least $Q$ mistakes there. For each of the other $a-Q$ choices of active site, the whole observed transcript is unchanged, by induction on the choice of next occurrence and prediction. The learner pays at least $a$ misses. Thus even the expected **truncated** number of mistakes, capped at $a$, is at least
\[
 Q/2+(a-Q)a/(2a)=a/2. \tag{5}
\]
Averaging the tape proves the lower bound for some fixed target. This argument bypasses strategy reductions in [Theorem 4.11](https://arxiv.org/pdf/2611.06677v1#page=14). Take $a=\lfloor\sqrt n\rfloor$ for an infinite star.

For a simultaneous lower bound in $n$ and $d$, use the class of subsets of size at most $d$ on a countably infinite domain. Take $d$ disjoint groups of $a=\lfloor\sqrt{n/d}\rfloor$ sites with $a$ copies each. Use independent copies of the prior. Conditional on the tape and the targets of every other group, (5) applies to one group even when visits to groups are interleaved. Their truncated costs sum to a random variable in $[0,da]$ of expectation at least $da/2$. It is at least $da/4$ with probability at least $1/3$. This proves the expectation lower bound and a constant-probability lower bound for some fixed targets. The same proof works for any class containing this subfamily on a subdomain.

## A class of dimension two with many missed ranges

The obstruction behind the deterministic lower bound is the sharp lower bound for VC-dimension-two epsilon nets of Pach and Woeginger, discussed in [Pach and Tardos](https://arxiv.org/abs/1012.1240). For the confidence bound we need many heavy ranges missed by **each** small set. We give the probabilistic construction, including this multiplicity.

For all sufficiently large integers $t$ there is a list of $t^6$ subsets of a block of $t^6$ points with the following properties, where $p_t=(\log t)/(8t^5)$.

1. Every row has at least $p_t t^6/2$ points.
2. For every set of $j\le t^5$ points, at least a fraction $\frac12 e^{-2p_t j}$ of the rows avoid the set.
3. No triple of points has all four row patterns $111,110,101,011$.

Use independent Bernoulli entries of parameter $p_t$. The probability of failing the first test is at most $t^6\exp(-t\log t/64)$ by a multiplicative Chernoff bound. For a fixed set the number of avoiding rows has mean $t^6(1-p_t)^j\ge t^6 e^{-2p_t j}\ge t^{23/4}$. The probability of less than half the mean is at most $\exp(-t^{23/4}/8)$. There are at most $(t^5+1)t^{6t^5}$ sets to test. Finally an offending triple requires four distinct rows and nine specified ones. The expected number of ordered witnesses is at most $t^{18+24}p_t^9$, which tends to zero. Thus the sum of the failure probabilities tends to zero.

Fix one such list for each sufficiently large $t$ on pairwise disjoint blocks. Take as concepts the individual rows, each supported only on its block, together with zero and every singleton. Include all subsets on a separate two-point block as well, again zero elsewhere. A triple inside a large block still lacks at least one of the four patterns, and a triple straddling blocks lacks $111$. This fixed countable class has VC dimension exactly two and infinite empty-set-centered star number.

Here is a useful parameter choice for a pool budget $m$ in one copy. For all large $m$ and every real $1\le h\le \log(em)$ choose the first available $t$ with $p_t\le\sqrt{h/m}$. Uniformly over this interval, as $m$ grows,
\[
 \tfrac12\sqrt{h/m}\le p_t\le\sqrt{h/m},\qquad
 t^6\le m,\qquad t^5\ge \sqrt{mh}/128. \tag{6}
\]
Indeed the first eligible index tends to infinity, $p_t/p_{t-1}\to1$ and $t\le\lceil m^{1/7}\rceil$ for large $m$ by testing that index. Also $5\log t\ge\frac12\log(m/h)+\log\log t-\log 8$ implies $\log t\ge\log(em)/16$ for large $m$. Now $t^5=\log t/(8p_t)$ gives the last inequality.

Use $\lfloor m/t^6\rfloor$ repetitions of every point of this block. A row has at least $p_t m/4\ge\sqrt{mh}/8$ positive occurrences. Put $s=\sqrt{mh}/512$. On the zero transcript of a deterministic learner there are two possibilities.

* If it tastes at least $s$ distinct sites it pays at least $s$ on zero.
* Otherwise a uniform row avoids all tasted sites with probability at least $\frac12 e^{-2p_t s}$. Whenever this happens the transcript is unchanged and at least $s$ positive occurrences are missed.

Consequently a target drawn by mixing zero and a uniform row with equal weights preserves the zero transcript and costs at least $s$ with probability at least
\[
 \tfrac14 e^{-2p_t s}\ge e^{-2h}. \tag{7}
\]
Here preserving the transcript means preserving selected points, predictions and observed labels. The hidden labels are allowed to differ.

## Products and quantifiers

For $d\ge2$ let $k=\lfloor d/2\rfloor$ and take a direct product of $k$ copies of the fixed dimension-two class on disjoint domains. For odd $d$ add one independent bit. The VC dimensions add, since shattering restricts to each factor and shattered sets combine. On one more disjoint countable domain allow the subsets of size at most $d$ used in (5), taking the **union** of this class and the product, each extended by zero off its own domain. No mixed set meeting both domains can be shattered. The resulting fixed class has the required dimension and star property.

Give each of the $k$ large factors a budget $m=\lfloor n/k\rfloor$ and use the same $h$ in all. For a fixed random tape follow the joint all-zero trajectory once. Independently draw targets of the factors as in (7). Define success in each factor from its tasted sites on this one reference trajectory. The events are independent conditional on the tape. If all occur, induction on the rounds gives **one** unchanged transcript for the whole learner, with at least $ks$ mistakes. Thus
\[
 \Pr\{\text{mistakes}\ge k\sqrt{mh}/512\}\ge e^{-2kh}. \tag{8}
\]
Average over the tape. Since the prior is chosen independently of it, some fixed target gives at least this probability over the learner's randomness.

For a deterministic learner, take $h=\log(em)$. Positive probability in (8) gives a fixed forcing target. For confidence with $L\ge4k$, take $h=\min\{\log(em),L/(4k)\}$. The probability in (8) is at least $\sqrt\delta>\delta$. Since $d/3\le k\le d/2$ and $n/(2k)\le m\le n/k$, these budgets have the orders asserted in the table. When $L<4k$, the constant-probability lower bound from (5) suffices. When $m$ is below the absolute threshold for (6), $\log(en/d)$ is bounded by an absolute constant, so (5) covers both criteria, with adjusted constants. At $d=1$ use just the singleton class including zero.

This proves the table. In particular a demand for sufficiently small failure probability restores the deterministic logarithmic penalty. Adaptive labeling is unnecessary for either lower bound. The deterministic mechanism is a pool on which a small set of revealed labels leaves large alternatives. A randomized learner can manage their expected cost by probing rarely.

## Scope

The calculations concern realizable sequences and a known pool. The order can be arbitrary in (1) once the pool is known. An adversary supplying previously unknown points is a different model, as is regret relative to an imperfect classifier. The finite-expert rate and the sharpness of general VC epsilon nets are classical ingredients. The argument here applies them to the label information in the self-directed problem and tracks the confidence dependence under arbitrary interleaving.
