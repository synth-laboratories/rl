# Which variance makes Matrix Hedge adaptive?

## 1. A proposed answer and two limits

An online learner selects a positive semidefinite matrix $W_t$ of trace one, then sees a real symmetric loss matrix $L_t$ and pays $\operatorname{tr}(W_tL_t)$. The comparator $U$ is any positive semidefinite matrix of trace one. Put
$$
 X_t=\operatorname{tr}(W_t L_t)I-L_t,\qquad r_t=\operatorname{tr}(U X_t),\qquad R=\sum_{t=1}^T r_t .
$$
The distinction in the title is between
$$
 V=\sum_t\operatorname{tr}(U X_t^2),\qquad v=\sum_t r_t^2,\qquad
 V_\theta=\theta V+(1-\theta)v,\quad 0\le\theta\le1 .
$$
Always $v\le V$, by scalar Jensen in each $X_t$ eigenbasis. The question uses $V$. The smaller quantity $v$ can change the dimension dependence dramatically.

Use natural logarithms unless the base is specified. Let $\Pi$ be any fixed positive definite density matrix and set
$$
 D=D(U\|\Pi)=\operatorname{tr}(U\log U)-\operatorname{tr}(U\log\Pi),
$$
using $0\log0=0$. For FRL-623 take $\Pi=I/d$, so $0\le D\le\log d$. The analysis also applies over complex Hermitian matrices. There are no commutation assumptions.

**Theorem 1 (the catalogue bound).** For $0\preceq L_t\preceq I$ there is a deterministic learner such that, simultaneously for every $T$ and $U$,
$$
 R\le C\{\sqrt{V A}+A\},\qquad A=D+1+\log(1+\log(1+V)).             \tag{1}
$$
Here and below $C$ is numerical. This gives the requested bound since $V\le T$. The harmless constants handle small $T$. The algorithm does not use $V$, $D$, the rank of $U$ or the horizon. Along any sequence of instances with $V/A\to\infty$ it gives
$$
 R\le (1+o(1))\sqrt{2 V A}.                                        \tag{2}
$$
With unknown finite loss ranges there is a second deterministic learner. Let $B$ be the largest spectral diameter seen through time $T$, and $A_T=D+1+\log(1+\log(1+T))$. Then
$$
 R\le C\{\sqrt{V A_T}+B A_T\}.                                     \tag{3}
$$
With $B>0$ and $V/(B^2 A_T)\to\infty$, its leading upper bound is $(1+o(1))\sqrt{2V A_T}$. These are pathwise bounds, including for adaptive losses. Both algorithms use polynomial work per round in the spectral arithmetic model described below. The normalized bound also has a rational polynomial-time implementation.

**Theorem 2 (sharp leading terms).** Even diagonal losses in dimension two require the leading constant in (2) for one strategy valid at all times. A second diagonal construction forces the same constant when the relative entropy dominates. This second construction includes comparators of growing rank.

**Theorem 3 (interpolating the two variances).** For $d\ge2$, take the maximally mixed prior and restrict the comparison to $D\le1$. For $T\ge1$ define
$$
 P(d,T,\theta)=\inf_{\mathcal A}\ \sup_{L_{1:T},\,U:\,D\le1}\{R-V_\theta\},
 \qquad 0\preceq L_t\preceq I .
$$
The infimum is over deterministic online learners and the supremum is over fixed sequences. The learner here may know $T$ and $\theta$. With $1/0=\infty$,
$$
 P(d,T,\theta)\asymp
 d^2\log\left(1+\frac{\min\{\sqrt T,1/\theta\}}{d^2}\right).         \tag{4}
$$
Both constants are numerical and independent of all three parameters. The lower bound uses well-conditioned comparators in a fixed small neighborhood of $I/d$ in relative operator norm. The upper bound is an existence result without a computational claim. In particular, replacing $V$ by $v$ in (1) fails, even allowing a multiple of $\log d$ in $A$. The obstruction applies even if all that is sought is the second-order inequality, without the sharp leading constant.

We also give a related result about online prediction with logarithmic loss. We propose rates for every dimension and horizon with a uniform additive error in the long regime (Theorem 4). Theorems 5–7 concern the finite value, the exact additive constant for fixed dimension and a strict advantage for measurement schedules that respond to data. The upper bound allows singular states. It is useful to distinguish this statistical experiment from the linear loss in FRL-623.

### Attribution

The frozen problem is a matrix specialization of themes in [Koolen and van Erven, §5](https://proceedings.mlr.press/v40/Koolen15a.pdf#page=12). The discussion immediately before §5 explicitly anticipates matrix prediction and suggests combining their approach with the mix loss bounds of Warmuth and Kuzmin. Section 5 asks about learning rates, lower bounds and unknown loss ranges. The displayed matrix problem is a catalogue formulation. Their iProd and Squint potentials inspire the update. We combine these ideas with the trace exponential as in [matrix exponentiated gradient](https://www.jmlr.org/papers/volume6/tsuda05a/tsuda05a.pdf#page=9). Range adaptation in the vector case has also been studied since the original question. We give further comparisons below. These are proposed results, with no claim of priority.

## 2. A trace inequality shared by all the algorithms

Call a positive definite matrix $Z$ an account and $\operatorname{tr}Z$ its mass. An active account has a fixed rate $\eta>0$. Let
$$
 M=\sum_i\eta_i Z_i,\qquad W=M/\operatorname{tr}M.
$$
If no account is active use $\Pi$. For a symmetric increment $X$ satisfying $\operatorname{tr}(WX)=0$ and $\eta_i\|X\|_{\rm op}\le1/2$, update all active accounts by
$$
 Z_i^+=\exp\{\log Z_i+\log(I+\eta_i X)\}.                           \tag{5}
$$
They need not commute with $X$ or with one another. The Golden–Thompson inequality gives
$$
 \operatorname{tr}Z_i^+\le \operatorname{tr}Z_i+
                    \eta_i\operatorname{tr}(Z_iX).
$$
Thus total mass cannot increase. This accounts for the factor $\eta_i$ in $M$. The argument uses the inequality separately on each update. Replacing the exponential of an arbitrary sum by a product of many exponentials would need a different argument.

Here is a polynomial increment option. For $0\le b\le1/2$ and $x\ge-b$,
$$
 \log(1+x)\ge x-c(b)x^2,\qquad c(b)=1/[2(1-b)].                    \tag{6}
$$
Indeed $x-\log(1+x)$ is the integral of $u/(1+u)$ from zero to $x$. In either direction the denominator is at least $1-b$, so this difference is at most $x^2/[2(1-b)]$. No upper limit on positive $x$ is needed. Replacing the second logarithm in (5) by $\eta_i X-c(b_i)\eta_i^2 X^2$ is valid whenever $\eta_i\|X\|_{\rm op}\le b_i$. By the spectral theorem the exponential of just this increment is at most $I+\eta_i X$ in positive semidefinite order. This suffices for the same trace argument since $Z_i$ is positive.

Suppose an account starts at $p\Pi$, subsequently receives a product $a$ of scalar discounts in $(0,1]$ and finishes with trace at most $C_0$. Then
$$
 \eta\sum_{t\ {\rm active}}\operatorname{tr}(UX_t)
 \le D+\log\frac{C_0}{pa}+
       \eta^2\sum_{t\ {\rm active}}c(b_t)\operatorname{tr}(U X_t^2).  \tag{7}
$$
For the logarithmic update take any admissible $b_t$, even in hindsight. To check (7), take a trace against $U$ in the additive recursion for $\log Z$ and use
$$
 \operatorname{tr}(U\log Z)-\operatorname{tr}(U\log U)
 \le\log\operatorname{tr}Z .
$$
One proof of this variational inequality diagonalizes $Z$. The diagonal $p'$ of $U$ in this basis is a doubly stochastic transform of its eigenvalues, so $\sum p'_i\log p'_i\le\operatorname{tr}(U\log U)$ by convexity. Apply the scalar log-sum inequality to $p'$ and the normalized eigenvalues of $Z$. This argument covers rank-deficient comparators.

## 3. A grid with delayed entries

For integer $j\ge1$ put
$$
 k_j=1+\lfloor\log_2 j\rfloor,\quad
 p_j=\frac{1}{2^{k_j-1} k_j(k_j+1)},\quad
 \eta_{ji}=\frac{2^{-j}}{1+i/k_j},\qquad i=0,\ldots,k_j-1 .
$$
The $p_j$ sum to one by grouping equal $k_j$. Before round $2^{j-1}$ add the $k_j$ accounts at these rates, each with initial matrix $(p_j/k_j)\Pi$. There are no discounts. Use the polynomial increment with $b_i=\eta_{ji}$ and $X=X_t$. The spectral diameter is at most one, so $\|X_t\|_{\rm op}\le1$. The sum of masses is at most one, even counting all future entry payments.

For every rate on the grid, regardless of entry by $T$,
$$
 R\le\frac{D+\log(k_j/p_j)+1}{\eta_{ji}}+c(\eta_{ji})\,\eta_{ji}V.    \tag{8}
$$
Indeed the missed regret multiplied by the rate is at most $2^{j-1}2^{-j}$, including the case of an entirely missed run.

For a target $\lambda\in(0,1/2]$ choose $j$ with $2^{-j-1}<\lambda\le2^{-j}$. Rounding the denominator $2^{-j}/\lambda$ down on the mesh gives $\lambda\le\eta\le(1+1/k_j)\lambda$. Take
$$
 \lambda=\min\{1/2,\sqrt{2A/V}\},
$$
using $1/2$ at zero. Then $j\le C(1+\log(1+V))$ and
$$
 \log(k_j/p_j)\le \log j + 3\log(1+\log_2 j)+\log 2 .
$$
This gives (1), including $V\le8A$ where the rate $1/2$ suffices. In the regime of (2), $j\to\infty$, $\eta/\lambda\to1$, $c(\eta)\to1/2$ and $D+\log(k_j/p_j)+1\le A+o(A)$. Substitution proves (2).

For example, choose $U$ uniform on a subspace of dimension $r$ with $\Pi=I/d$. Then $D=\log(d/r)$. A fixed-fraction subspace costs constant entropy even if it has no common eigenbasis with any loss. Computing the trace of $U X_t^2$ is solely an analysis step.

## 4. Unknown range, finite grid and no global restart

We give details because the variation in scale could be enormous even on two consecutive rounds. The clipping step follows [Mhammedi, Koolen and van Erven, equation (4)](https://arxiv.org/pdf/1902.10797v2#page=5), who credit Cutkosky for this argument. Here we let one group of rates fund new groups as the observed cumulative range crosses thresholds.

Let $b_t$ be the spectral diameter at step $t$, $S_t=\sum_{s\le t}b_s$ and $B_t=\max_{s\le t}b_s$, starting at zero. All are available after the step. Until the first positive diameter use $\Pi$. Let $b_*$ be that first positive diameter. The absolute thresholds are $g_j=b_*2^j$ for $j\ge0$. Use (5), with increment
$$
 X'_t=X_t\min\{1,B_{t-1}/b_t\}
$$
when $b_t>0$ and zero otherwise. The total difference in regret from this clipping is at most $\sum_t(B_t-B_{t-1})=B_T$. Each squared contribution can only decrease. In particular a record jump does not break (5).

After the update discard every group with $g_j<2B_t$. At this time process the new thresholds
$$
 S_{t-1}<g_j\le S_t,\qquad 2B_t\le g_j
$$
in increasing order. For a group born at this time put
$$
 m_t=1+\lfloor\log_2 t\rfloor,\quad k_t=1+\lfloor\log_2 m_t\rfloor,\quad
 f_t=\frac{1}{2m_t k_t(k_t+1)} .
$$
Multiply all existing matrices by $1-f_t$ and add $k_t$ accounts with initial matrix $(f_t/k_t)\Pi$ each. Their rates, fixed at birth, are
$$
 \eta_i=\frac{1}{g_j(1+i/k_t)},\qquad 0\le i<k_t .
$$
Every funding step preserves the bound one on total mass. Every active account has rate at most $1/(2B_{t-1})$ at the time of prediction. There are at most $1+\log_2 t$ surviving groups after round $t$, since they lie in $[2B_t,S_t]$. A large jump may cross many discarded thresholds. Only thresholds in this last interval need to be enumerated. The time index in $f_t$ concerns the calendar, irrespective of the number of discarded groups.

### Cost of funding later groups

Fix any $g_j\ge2B_T$ reached by $S_T$ and let $s$ be the first crossing. The group was added and stays active from $s+1$ through $T$. For every later threshold $g_{j+a}$ funded at time $t$,
$$
 tB_T\ge S_t\ge2^a g_j,\qquad t\ge2^{a+1}.
$$
Thus $\sum f_t$ over the subsequent funding events is bounded by
$$
 \frac12\sum_{a\ge1}\frac{1}{a\,k_a(k_a+1)}\le\frac12,
 \qquad k_a=1+\lfloor\log_2 a\rfloor .
$$
The last estimate groups the $a$ by $k_a$. Since $-\log(1-f_t)\le2 f_t$, the total log discount charged to the group is at most one. This bound uses the fact that a group still relevant at $T$ rules out fast growth of the cumulative range relative to its own threshold. Charging one constant for every change in the scale would be too expensive.

Before entry the total possible positive regret is at most $S_s\le g_j+B_T$. Clipping costs at most another $B_T$. For any of its rates (7) gives, with $B=B_T$,
$$
 R\le\frac{D+\log(k_s/f_s)+3}{\eta_i}+c(\eta_i B)\eta_i V.           \tag{9}
$$
All these comparisons hold simultaneously, since no comparator was used to set the weights.

For $B>0$ target $\lambda=\min\{1/(4B),\sqrt{2A_T/V}\}$ using just the cap at zero. Take the largest threshold $g_j\le1/\lambda$. Then $g_j>1/(2\lambda)\ge2B$. If it was never reached, $R\le S_T<g_j$ suffices for (3). Otherwise the same rounding as before gives $\eta_i/\lambda\in[1,1+1/k_s]$ and $\log(k_s/f_s)\le\log m_T+3\log k_T+\log4$. This proves (3). If $V/(B^2 A_T)\to\infty$, then $S_T\ge V/B$ implies that this threshold is reached and $s\ge g_j/B\to\infty$. Hence the rate ratio tends to one. The log cost is at most $\log(1+\log(1+T))+o(A_T)$ and $c(\eta_i B)\to1/2$, proving the sharp leading upper bound. For $B=0$ every loss is scalar and every regret vanishes.

Both procedures are invariant to adding an arbitrary multiple of the identity on each round. In the second, multiplying all losses by the same positive number rescales the rates inversely and leaves every prediction unchanged.

## 5. Computation

Each account uses a Hermitian matrix, spectral functions on $d$ dimensions and scalar operations. There are $O((1+\log T)(1+\log(1+\log T)))$ active matrices. The spectral arithmetic model counts a symmetric eigendecomposition, exponentiating or taking the logarithm of a scalar, and extracting a binary exponent as polynomial-cost primitives. For (1) there is no need for a matrix logarithm after initialization. Store each additive score. For (3) a binary exponent locates the largest threshold no larger than $S_t$.

### Rational implementation of (1)

Here take $\Pi=I/d$ and rational losses. This deliberately conservative construction is polynomial in $d$, the round index and the total input bit length so far. Write the account as $(p_j/(dk_j))\exp H$ with $H$ the accumulated polynomial increments. Use the actual rational actions in computing every increment.

In round $t$ each $\|H\|_{\rm op}\le t$, since one increment has norm at most $1/2+1/4$. Use the Taylor polynomial of degree $100(t+1)$ for each exponential. At each eigenvalue the absolute error is at most
$$
 e^t\left(\frac{et}{100(t+1)+1}\right)^{100(t+1)+1}
 \le e^{-10(t+1)} e^{-t}
$$
by the remainder formula and $n!\ge(n/e)^n$. Thus the approximate matrices differ in both semidefinite directions by at most a relative $\varepsilon_t=e^{-10(t+1)}$. Positive summation preserves this sandwich for $M$. The normalized rational result $W'$ has trace-norm distance at most $4\varepsilon_t$ from the exact action for the current scores. Indeed after normalization test both inequalities on the positive and negative spectral projections of the difference. The sum of the two errors is at most $2\varepsilon_t/(1-\varepsilon_t)$ since the two projections together weigh at most one under the exact action.

Round $W'$ symmetrically entrywise on a binary grid with error at most $h=2^{-20(t+1+\lceil\log_2 d\rceil)}$. Add $dh I$ and normalize the trace again. The unnormalized change is positive semidefinite with trace at most $2d^2h$, since entrywise error $h$ implies operator error at most $dh$. This normalization costs at most $4d^2 h$ in trace norm. Take the resulting density as $W_t$. Its encoding has polynomial length independent of intermediate denominators.

Against a loss in $[0,I]$ the action error is at most $e_t=4\varepsilon_t+4d^2 h$. Thus the trace argument with the actual centered loss increases active mass by at most $e_t\operatorname{tr}M$. Active plus unspent mass grows by a factor at most $1+e_t$ per round. Since $\sum e_t<1/2$, (7) costs less than an extra $1/2$ in the numerator. The missed rounds of (8) used only $1/2$ there, so (8) still holds verbatim.

One may recompute scores from the transcript with a common denominator per matrix. Its bit length is bounded by the sum of the bit lengths of individual increment denominators, each polynomial in the current input and rounded action lengths. Powers through degree $n$ can use the $n$th power of the common denominator times $n!$ for the Taylor sum. Entry sizes grow by at most a polynomial number of bits by the norm bound and these denominators. The number of accounts is polynomial. Rounding at each step prevents recursive growth of the earlier action denominators.

## 6. Why the leading terms occur

### Two directions suffice for the iterated logarithm

Use two losses on the diagonal, $(0,1)$ or $(1,0)$ with fresh fair signs. Let $p_t$ be the learner’s weight on the first diagonal entry and $\sigma_t$ the sign of the difference of the second loss and the first. The pure comparator regrets have increments
$$
 (1-p_t)\sigma_t,\qquad -p_t\sigma_t .
$$
For each, $V=v$ equals the cumulative sum of the squared coefficients. The two sums add to at least $T/2$. At least one diverges.

For clarity, the martingale law used here is the bounded predictable sign case of the [law of the iterated logarithm for martingales](https://doi.org/10.1007/BF00533299). With predictable $|a_t|\le1$ and $Q_n=\sum_{t\le n}a_t^2$, on $\{Q_n\to\infty\}$ almost surely,
$$
 \limsup_n\frac{\sum_{t\le n}a_t\sigma_t}{\sqrt{2 Q_n\log\log Q_n}}=1.
$$
One direct justification embeds each sign step as the Brownian exit from the interval of radius $|a_t|$ about the current position. Choose the sign to match the displacement, and use independent signs at zero coefficients, so the generated history has the required law. By strong Markov and scaling, the waiting time has conditional mean $a_t^2$ and variance bounded by $C a_t^4$. The unit exit has geometric tails at integer times by the positive probability of a move longer than two in one unit of time, and its mean follows by stopping the squared Brownian motion minus time. The centered waiting times divided by $1+Q_t$ have summable expected conditional variances since
$$
 \sum_t a_t^4/(1+Q_t)^2\le\int_0^\infty (1+x)^{-2}\,dx .
$$
Martingale convergence and Kronecker’s lemma give total elapsed time $(1+o(1))Q_n$ on divergence. Before each exit the displacement from the previous endpoint is at most one. Thus the Brownian law of the iterated logarithm transfers to these endpoints. This argument applies separately to each sign process and the two probability-one statements intersect.

Consequently for every deterministic anytime strategy some fixed infinite diagonal sequence and one of the two pure comparators attain the limsup above, with $D=\log2$. In particular a constant overhead in place of $\log\log V$ fails on arbitrary prefixes. This argument concerns the actual variance clock. It makes no assertion about a prescribed time of crossing.

### Many directions force the entropy constant

For a precedent on the leading constant see [Negrea et al., Theorem 1 and Appendix C, p. 19](https://arxiv.org/pdf/2110.14804#page=19). Their quantile lower bound in expectation uses elapsed time and the order statistic of the best experts. Here we track the realized second moment for a single uniform distribution over a subspace.

Fix $0\le\alpha<1$, $r=\lfloor d^\alpha\rfloor$, $D=\log(d/r)$, $T=\lceil(\log d)^4\rceil$ and $\Pi=I/d$. Against any deterministic strategy, including one with this particular horizon, we exhibit a fixed diagonal sequence and a uniform comparator of rank $r$ such that
$$
 V/D\to\infty,\qquad R\ge(1-o(1))\sqrt{2VD}.                         \tag{10}
$$
Draw an array of independent fair signs $Y_{ti}$ for all $T$ times and $d$ coordinates. Let $p_{ti}$ be the predicted diagonal. Before revealing the new row flag all coordinates with $p_{ti}>T^{-3}$. Change the current signs on these coordinates to $-1$, leaving the others untouched, and call the resulting row $Z_t$. Use loss $(I-\operatorname{diag}Z_t)/2$. Write $m_t$ for flagged mass and $e_t$ for the learner’s weighted sum of unflagged signs, so the full weighted sum is $e_t-m_t$. The conditional second moment of $e_t$ is at most $T^{-3}$ and hence $\mathbb E\sum_t|e_t|\le T^{-1/2}$. With probability tending to one this sum is at most one. At most $T^4$ distinct coordinates were ever flagged.

With probability tending to one at least $r+T^4$ original columns have sum at least
$$
 z=(1-D^{-1/4})\sqrt{2TD}.
$$
Indeed take just the first binomial atom of admissible parity at or above $z$. By Stirling its log probability is at least
$$
 -z^2/(2T)-O(1+\log T+z^4/T^3).
$$
This follows by expanding the binary divergence about $1/2$ at displacement $z/(2T)+O(1/T)$. Multiplying the probability by $d$ gives an expected count exceeding $r+T^4$ by a factor tending to infinity. The columns before flagging are independent, so their count concentrates by the variance bound for a binomial variable.

Choose $r$ of these columns never flagged. Put $m=\sum_t m_t$. With the uniform comparator on the chosen columns,
$$
 2R\ge z+m-1,\qquad 4V\le T+3(m+1).
$$
For the latter use $(Z-y)^2\le1+3|y|$ for a sign $Z$ and $|y|\le1$. When $m=o(T)$, also $4V\ge T-2(m+1)$, which proves (10). On any subsequence where $m/T$ is bounded below, $R$ is of order $T$, $V\ge R^2/T$ and $V\le T$, giving (10) there as well. This proves the full asymptotic by subsequences. Fix a successful array. Since the strategy is deterministic the resulting loss sequence can be computed before play. The lower bound is thus valid for an oblivious sequence. Allowing high-rank comparators introduces the ratio $d/r$ explicitly.

## 7. Upper bound for the interpolation problem

Write $M_0=d^2$ and $z=\min\{\sqrt T,1/\theta\}$. First consider $z\le M_0$. With a single rate $\eta\le1/2$, (7) gives
$$
 R\le D/\eta+\eta V .
$$
Use $\eta=\min(1/2,T^{-1/2})$ for $O(\sqrt T)$ or $\eta=\theta/2$ for $R-V_\theta\le2/\theta$ when $\theta>0$. Thus for $D\le1$ the better bound gives $O(z)$.

### Turning a scalar square into a matrix square

Here is a useful inequality without an entropy restriction. For any positive integer $k$ there is a strategy with
$$
 R\le2\log {M_0+k-1\choose k}+\tfrac12\{v+(V-v)/k\}.                \tag{11}
$$
Use a space of dimension $d^2$ consisting of two factors of dimension $d$. A unit vector $u$ formed by arranging the entries of $\sqrt U$ in a vector satisfies
$$
 \langle u,(A\otimes I)u\rangle=\operatorname{tr}(UA)
$$
for every Hermitian $A$, by taking the row index first. On $k$ copies use the loss
$$
 \overline L=\frac1k\sum_{i=1}^k (L\otimes I)^{(i)}
$$
where the superscript specifies the one copy acted on. This positive contraction commutes with permutations of copies, hence preserves the symmetric subspace. That subspace has dimension $\binom{M_0+k-1}{k}$ by the count of monomials. Run the single-rate learner there with maximally mixed prior and $\eta=1/2$. Any predicted density on the subspace gives a valid original prediction by averaging the one-copy marginals on the first factors. Equivalently the predicted loss is a positive linear functional of $L$ taking value one at $I$, so it is represented by a density $W$ available before seeing $L$.

Compare to the unit vector $u^{\otimes k}$ in this subspace. Its instantaneous regret is $r_t$. Squaring the lifted excess matrix gives $k$ diagonal terms with expectation $\operatorname{tr}(U X_t^2)$ and $k(k-1)$ off-diagonal terms, each with expectation $r_t^2$ by factorization on the product vector. Restriction to the subspace does not change this square because the whole sum preserves it. Now (7) gives (11).

When $z>M_0$ choose
$$
 k=\left\lceil\min\{T/M_0,1/\theta\}\right\rceil .
$$
If $k\ge1/\theta$ the variance term in (11) is at most $V_\theta$. Otherwise its excess is at most $T/(2k)\le M_0/2$. In either case
$$
 \log\binom{M_0+k-1}{k}\le M_0[1+\log(1+k/M_0)].
$$
Since $k/M_0\le 1/M_0+(z/M_0)^2$ in this regime, (11) proves the upper bound in (4). The construction can use exponentially large matrices. The complexity claim for the original question uses §§2–5 alone.

## 8. A lower bound using many almost uniform comparators

We prove the reverse inequality of (4) over real matrices. The same proof works against Hermitian predictions. The penalty is fixed at one. The construction will turn small penalized regret into a good probability assignment to many unknown coin biases at once.

### Many visible coordinates

Let $q\le d$ be a power of two, $q\ge2$, and $m=q(q+1)/2-1$. There are $m$ trace-zero symmetric matrices $B_i$ on $q$ coordinates with $B_i^2=I$ and $\operatorname{tr}(B_i B_j)=q\,{\bf1}_{i=j}$. Indeed take tensor products of
$$
 I_2,\quad \begin{pmatrix}0&1\\1&0\end{pmatrix},\quad
 \begin{pmatrix}1&0\\0&-1\end{pmatrix},\quad
 \begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$
They form an orthogonal basis of all real matrices by the product trace identity. Each is symmetric or skew, so those with an even number of skew factors span the symmetric matrices. Omit the identity. Each remaining symmetric product is orthogonal and traceless.

Let $a=1/32$ and take independent uniform $x_i\in[-a/q,a/q]$. The matrix $A(x)=\sum x_i B_i$ has operator norm at most $1/2$ with probability at least $1/2$. For any unit real $u$, orthogonality applied to $uu^\top$ gives $\sum_i(u^\top B_i u)^2=q-1$. Hoeffding bounds the probability of $|u^\top A(x)u|>1/4$ by $2\exp(-q/(32a^2))$. Take a Euclidean $1/4$-net of size at most $9^q$ by disjoint ball packing. Its maximum absolute quadratic form controls half the operator norm, by expanding the difference at a nearest net point. The union bound suffices.

Condition the uniform law on this good set. Its differential entropy is at least
$$
 h(x)\ge m\log(2a/q)-\log2 .                                       \tag{12}
$$
Let $b=\lfloor d/q\rfloor$. Repeat $B_i$ in $b$ diagonal blocks, zero elsewhere, to get $E_i$. Use the comparator
$$
 U_x=\frac1d\left(I+\sum_i x_i E_i\right).
$$
It has eigenvalues in $[1/(2d),3/(2d)]$ and $D\le\log(3/2)$. Moreover $\operatorname{tr}(E_i U_x)=\gamma x_i$ where $\gamma=bq/d\ge1/2$. The leftover coordinates have the original uniform mass.

### A prediction experiment

For $n$ repetitions of each coordinate in a fixed order, draw a sign $\sigma$ independently conditional on $x$ with probability
$$
 P_x(\sigma\mid i)=\frac{1+\kappa\sigma\gamma x_i}{2},
 \qquad \kappa=1/8 .
$$
Let $Y$ denote the entire string of signs. Then
$$
 I(x;Y)\ge \frac m2\log(n/q^2)-C_1m                               \tag{13}
$$
for a numerical $C_1$. In fact, the average sign for coordinate $i$ divided by $\kappa\gamma$ estimates $x_i$ with mean square error at most $4/(n\kappa^2)$. Subtract these estimates inside $h(x\mid Y)$, drop the conditioning, use subadditivity and the Gaussian maximum entropy bound on each error. Subtract from (12). This calculation does not require independence of the coordinates after conditioning.

Take any deterministic learner. For one sign let $y=\operatorname{tr}(E_i W_t)$ and define its predictive probability $Q(\sigma\mid Y_{<t})=(1+\kappa\sigma y)/2$. This defines a law on strings, because the following feedback can be reconstructed from the signs so far and the strategy:
$$
 L_t=\tfrac12 I-\frac{\kappa\sigma E_i}{4(1+\kappa\sigma y)} .
$$
Here $|y|\le1$, so this is a positive contraction. Each likelihood ratio is exactly
$$
 \frac{P_x(\sigma\mid i)}{Q(\sigma\mid Y_{<t})}=1+4r_t .
$$
Since $|4r_t|\le2\kappa/(1-\kappa)<1/2$, integrating $u/(1+u)$ gives $\log(1+4r_t)\le4r_t-4r_t^2$. The expected total log ratio is $I(x;Y)$ plus the divergence of the marginal sign law from $Q$. Using $V\le mn$ gives
$$
 \mathbb E(R-V_\theta)
 \ge \tfrac14 I(x;Y)-\theta mn .                                    \tag{14}
$$
Fix a realization at least as good as this expectation. The constructed losses are functions of the learner and the fixed string and can be precomputed, as required for a deterministic strategy against fixed sequences.

### Tuning and short runs

Take $z=\min(\sqrt T,1/\theta)$, $n=\lfloor z\rfloor$ and $q$ the largest power of two no bigger than $\min(d,\sqrt{z/C_2})$, with $C_2$ a sufficiently large numerical constant. Suppose first $z\ge4C_2$. Then $mn\le T$, so pad with zero losses. Also $\theta n\le1$ and $n/q^2\ge C_2/2$. Equations (13)–(14) give at least
$$
 c m\log(1+z/q^2).
$$
Here $C_2$ absorbs the constant entropy cost and the unit penalty per coordinate. Since $q^2\ge\min(d^2,z/C_2)/4$ and $m$ is comparable to $q^2$, this bounds (4) from below. Explicitly, when $z<C_2d^2$ it gives at least a fixed multiple of $z$, and otherwise it gives at least a fixed multiple of $d^2\log(1+z/d^2)$.

For the bounded remaining range of $z$, use a diagonal $E$ with equally many $+1$ and $-1$ entries and at most one zero. Choose its sign so that $\operatorname{tr}(W_1 E)\le0$. Put $U=(I+E/2)/d$, $L_1=I/2-E/32$, and all subsequent losses zero. Then $r_1\ge1/96$ because at least $2/3$ of the entries are nonzero. Also $V_\theta\le V\le1/256$. This proves the needed numerical lower bound. Replacing $1/2$ in the neighborhood of the uniform state by a smaller fixed radius works by decreasing $a$ and rescaling the one-step example, with constants depending on that radius.

The obstruction to the smaller variance now follows directly. Any bound $R\le C(\sqrt{v A}+A)$ implies $R-v\le (C^2/4+C)A$. For $T=d^4$ the lower bound in (4) has order $d^2$ even with $D\le1$. A logarithmic dimensional surcharge in $A$ cannot suffice.

## 9. A related minimax question with logarithmic loss

The reduction in §8 compares an online learner to a probability assignment on quantum measurements. This raises a second question in which logarithms are the actual losses. We treat it separately. None of the next results is required for the claim about linear losses in FRL-623.

Take the game in [Li and Tseng, pp. 1–2](https://arxiv.org/pdf/2610.21273v1#page=1). Against an online prediction $W_t$ the adversary chooses any nonzero positive semidefinite $A_t$. Loss is $-\log\operatorname{tr}(W_t A_t)$. The scale of $A_t$ cancels from regret, so one can impose $A_t\preceq I$. Let
$$
 \mathcal R_d(T)=\inf_{\mathcal A}\sup_{A_{1:T}}\ \sup_U
   \sum_t\log\frac{\operatorname{tr}(U A_t)}{\operatorname{tr}(W_t A_t)}.
$$
Predictions and comparators are densities, with the game played either entirely over complex Hermitian or entirely over real symmetric matrices. Use deterministic strategies and allow the adversary to see the prediction. If any learner score vanishes, define the regret on that branch to be infinite. The offline optimum is finite since $I/d$ has positive score on every nonzero effect. This convention avoids interpreting a ratio of two zeros. Full-rank predictions always suffice up to arbitrary additive error, by mixing a small fixed amount of $I/d$ into the outputs. The comparator is allowed to be singular. No computation claim is made in this part.

**Theorem 4 (proposed logarithmic-loss minimax law).** Let $\beta=2$ for the complex game and $\beta=1$ for the real game, and let
$$
 N=d+\beta d(d-1)/2,\qquad m=N-1 .
$$
Then, uniformly for $d\ge2$ and $T\ge1$,
$$
 \mathcal R_d(T)\asymp
 \begin{cases}
 T\log(1+d/T), &T\le d,\\
 \sqrt{dT}, & d\le T\le d^3,\\
 m\log(1+T/d^3), & T\ge d^3 .
 \end{cases}                                                       \tag{15}
$$
As $d/T\to\infty$ the sharper expression is $T\log(d/T)+O(T)$. Throughout $R_0=T/d^3\ge1$ one has
$$
 \mathcal R_d(T)=\frac m2\log R_0+O(m),                            \tag{16}
$$
with numerical constants. The coefficient for fixed complex dimension is $(d^2-1)/2$.

[Li and Tseng, Theorem 1.1](https://arxiv.org/pdf/2610.21273v1#page=4) already establish the necessity of the quadratic polynomial dependence in a logarithmic bound. Their [discussion on p. 12](https://arxiv.org/pdf/2610.21273v1#page=12) asks for the minimax rate and sharper constants. Equation (15) distinguishes the three horizons. The proof uses special measurement experiments for lower bounds, but upper bounds allow arbitrary effects, even ones that are singular or vary with every prediction.

[Senge’s LAIF report, §10.30.21, pp. 88–89](https://arxiv.org/pdf/2612.01141#page=88) records a 7 November 2026 claim with the complex long-horizon lower coefficient in (18). The report states a volume correction and gives the numerical divisor $2.47d^3$ for $2\le d\le 10^5$. It describes a uniform rank-one measurement, mutual information and linear inversion. It reports scalar formal work and numerical checks. We have not independently verified that submission. Below we use a finite moment design and a conditioned cube in both fields to give a numerical $O(m)$ remainder for all $d$. The corresponding upper estimate, the shorter horizons and the fixed-dimension limit require separate arguments.

The key upper-bound device is to let a distribution over sequences choose the centering separately at every history. An individual centered effect may have a very large trace. Its **conditional mean** is bounded in matrix order. We exploit this by grouping the traces. In the long run a single Gaussian perturbation of a trace-one parameter handles the groups with moderate trace. Those perturbations may be indefinite. They are used only in an integral inequality. All actual predictions remain densities.

## 10. Lower bounds for logarithmic loss

A finite family of positive semidefinite matrices $M_j$ summing to $I$ defines an experiment, with outcome probabilities $\operatorname{tr}(U M_j)$. Given a random $U$, generate $T$ independent outcomes conditional on $U$. Play their effects as losses. A learner’s conditional probabilities on these outcomes define a joint law $Q$. As in §8, expected regret against $U$ is the mutual information between $U$ and the data plus the divergence of the marginal data law from $Q$. Thus mutual information lower bounds minimax regret. One may pad any experiment by $I$ steps.

For the first regime take $n=\min(T,\lfloor d/2\rfloor)$ independent uniform coordinate outcomes. On these rounds expected cumulative loss is at least $n\log d$ by the scalar log-sum inequality. A comparator uniform on the observed coordinates has loss at most $n\log n$. This proves the short lower bound and gives $\Omega(d)$ once $T\ge d$.

### A finite experiment that sees squared distance

This step uses established arguments on distinguishability. For complex states see [Matthews, Wehner and Winter, pp. 10–11, (15) and Lemma 11](https://arxiv.org/pdf/0810.2327#page=10), who credit [Ambainis and Emerson](https://arxiv.org/abs/quant-ph/0701126) for the fourth-design estimate. The passage from moments to an absolute first moment is Berger’s inequality. Our total variation convention includes a factor of one half. We include details for both fields since we reuse the experiment in §16.

Let $v$ be uniform on the sphere of radius $\sqrt d$ in the relevant field. Replace this distribution by a finite probability measure $\nu$ matching all real monomials through degree eight in its coordinates. Such a measure exists by taking the vector of moments in the convex hull of the compact image and applying Carathéodory. Use effects $\nu(v)vv^*$, which sum to $I$. The law under $U$ has density $p_U(v)=v^*U v$ relative to $\nu$.

For trace-zero Hermitian $F$ with Frobenius norm $\|F\|_F$, the spherical moment identities give
$$
 \begin{split}
 \mathbb E_\nu (v^*Fv)^2 &= \frac{2d}{\beta d+2}\|F\|_F^2 ,\\
 \mathbb E_\nu (v^*Fv)^4 &\le C\|F\|_F^4,\\
 \mathbb E_\nu p_U(v)(v^*Fv)&=\frac{2d}{\beta d+2}\operatorname{tr}(UF).
 \end{split}                                                       \tag{17}
$$
To verify the first two, replace $v$ by a standard Gaussian with independent entries of mean squared modulus one, circular in the complex case. After diagonalization the quadratic form is a sum of independent centered variables $\lambda_i(|g_i|^2-1)$ with variance sum $(2/\beta)\sum_i\lambda_i^2$. Expansion of the fourth power bounds it by $C(\sum_i\lambda_i^2)^2$ since each centered squared modulus has bounded fourth moment. The Gaussian radius is independent of its direction and its fourth moment is $d^2+2d/\beta$. Its eighth moment is at least $d^4$. This gives the first two identities, and the third follows by polarization after removing $I/d$ from $U$. Also $\mathbb E_\nu p_U^2\le C$.

Hölder interpolation between the first and fourth absolute moments now gives
$$
 \|P_U-P_W\|_{\rm TV}\ge c\|U-W\|_F .
$$
Indeed apply (17) to $F=U-W$ and use $\mathbb E |Y|\ge(\mathbb E Y^2)^{3/2}/(\mathbb E Y^4)^{1/2}$. The affinity $\sum_v\sqrt{P_U(v)P_W(v)}$ is at most $\exp(-c'\|U-W\|_F^2)$ by Cauchy applied to the sum and difference of the square roots.

### The middle regime

For related packing arguments in tomography see [Haah et al., pp. 9–11](https://arxiv.org/pdf/1508.01797#page=9). Here it is useful to obtain Frobenius separation at a prescribed rank.

For $1\le r\le d/2$ choose a family of $(d-r)$-by-$r$ sign matrices scaled by $1/\sqrt{d-r}$, of pairwise Hamming distance at least $r(d-r)/4$ and log cardinality comparable to $rd$. Greedy packing works because a Hamming ball of this radius occupies at most an exponentially small fraction of the cube, by the fair-bit tail bound. For each such matrix $Z$ use the state
$$
 U_Z=\frac1{2r}\begin{pmatrix}I\\ Z\end{pmatrix}
                    \begin{pmatrix}I& Z^*\end{pmatrix}.
$$
Its trace is one by the entry magnitudes. The off-diagonal blocks alone give pairwise squared Frobenius distance at least $1/(2r)$. Under the finite experiment, the probability that any specified other state matches or beats the true likelihood is at most $\exp(-cT/r)$ by taking the square root of the likelihood ratio. A union bound therefore gives error at most $1/4$ for the maximum-likelihood decoder when $T\ge C d r^2$. Fano’s inequality for the uniform prior gives at least $c rd$ information, for $rd$ above a numerical constant. Bounded $rd$ is covered by the coordinate argument.

Choose $r$ of order $\sqrt{T/d}$ with a small enough constant, rounding down and capping at $\lfloor d/2\rfloor$. When this would be zero use the coordinate argument. This gives $\Omega(\sqrt{dT})$ for $d\le T\le d^3$ and $\Omega(d^2)$ thereafter.

### The long regime

The information and inversion argument here has a direct precedent in the [LAIF lower-bound claim](https://arxiv.org/pdf/2612.01141#page=88) discussed in §9.

Let $F_1,\ldots,F_m$ be a real Frobenius-orthonormal basis of trace-zero Hermitians. Take
$$
 U_x=(I+\textstyle\sum_i x_i F_i)/d ,
$$
where $x$ is uniform on $[-a/\sqrt d,a/\sqrt d]^m$ conditioned on $\|\sum_i x_i F_i\|_{\rm op}\le1/2$. For small numerical $a>0$, the conditioning event has probability at least $1/2$. This is the argument of §8 with $\sum_i |u^*F_i u|^2\le1$ and a net of size at most $9^{\beta d}$. Hence $h(x)\ge m\log(2a/\sqrt d)-\log2$.

From (17), the average of $v^*F_i v$ over the observations multiplied by $(\beta d+2)/2$ estimates $x_i$ without bias. Its mean square error is at most $C d^2/T$, by Cauchy applied to $\mathbb E_\nu p_U(v)(v^*F_i v)^2$ and (17). The entropy calculation from §8 now gives
$$
 \mathcal R_d(T)\ge \frac m2\log(T/d^3)-C m .                       \tag{18}
$$
Together with the middle regime this proves all the lower bounds. The parameter count is real dimension even when the matrices are complex.

## 11. Upper bounds via conditional centering

### Short runs

A simple mixture of pure states suffices for $T\le d$. Start from $g$ standard Gaussian in the relevant field and take the density $gg^*/\|g\|^2$. Use exponential weights under logarithmic loss, predicting the current mixture of these densities. The cumulative product of the learner’s predicted payoffs equals the prior average product. This follows by taking the ratio of the normalizing constants before and after each observation.

Against any comparator $U$ change the law of $g$ to the centered Gaussian of covariance $I+TU$. The cost in relative entropy is
$$
 \frac\beta2\{T-\log\det(I+TU)\}\le T .
$$
For a nonzero effect $A$, diagonalize the quadratic form in a standard Gaussian representation. Concavity of log and the finite expectation of the log of a single squared standard Gaussian modulus give
$$
 \mathbb E\log(g^*A g)\ge\log\operatorname{tr}((I+TU)A)-C .
$$
Also $\mathbb E\log\|g\|^2\le\log(d+T)$. Applying the Gibbs inequality to the product gives regret at most $T\log(1+d/T)+C'T$.

### An upper bound by testing every finite distribution

For the other regimes, fix any law on a finite collection of effect sequences. Denote conditional expectation given the observed history by $\mathbb E_{t-1}$. Let the prediction at that node maximize $\mathbb E_{t-1}\log\operatorname{tr}(W A_t)$ over densities. Such a maximizer exists by compactness and upper semicontinuity. Each possible next effect has strictly positive score there, since $I/d$ scores finitely. Put
$$
 B_t=\frac{A_t}{\operatorname{tr}(W_t A_t)}.
$$
The one-sided derivative toward each pure density is nonpositive. Thus
$$
 \mathbb E_{t-1} B_t\preceq I.                                       \tag{19}
$$
We will bound $\mathbb E\sup_U\sum_t\log\operatorname{tr}(U B_t)$ uniformly over all such laws.

For completeness, this suffices for a pathwise deterministic strategy. On any finite game tree of candidate sequences restrict each prediction to have minimum eigenvalue at least $\epsilon/d$ for $0<\epsilon<1$. Mixing the preceding predictions with $\epsilon I/d$ costs at most $-T\log(1-\epsilon)$. The payoff on any fixed branch is continuous and convex in the product of restricted actions, with the offline optimum constant on that branch. By finite-dimensional convex minimax against the simplex of branch laws, the same upper bound with this extra cost holds simultaneously on the finite set of sequences. For arbitrary sequences take the product of the compact action sets over all histories. Each sequence imposes a closed constraint depending on finitely many coordinates. The finite intersection property gives a single strategy, and we may send $\epsilon$ to zero in the infimum. This procedure never requires an adversary to choose from a fixed measurement or play independently.

### Trace truncation and an integral inequality

Let $b_t=\operatorname{tr}(B_t)/d$. By (19), $\mathbb E_{t-1}b_t\le1$. Cap this trace ratio at $H\ge1$ by multiplying $B_t$ by $\min(1,H/b_t)$. This only decreases the conditional mean. The original regret exceeds the truncated one by $\sum_t\log^+(b_t/H)$, with expectation at most $T/H$. Hereafter $B_t,b_t$ denote the truncated variables. Write $x_t=\operatorname{tr}(U B_t)$.

Use disjoint groups of trace ratios covering $(0,H]$. The following observation permits a group to be chosen **after** seeing the current effect. For a fixed group let $J_t$ be its indicator. Choose a prior $P$ on a parameter $g$, and a positive multiplier $F_t(g)$ equal to one off the group. Set
$$
 Z=\int\prod_{t=1}^T\frac{F_t(g)}{\mathbb E_{t-1} F_t(g)}\,dP(g).
$$
All multipliers below have finite positive conditional means. By the product martingale identity for each $g$ and Tonelli, $\mathbb E Z=1$. For each posterior $Q_U$ absolutely continuous with respect to $P$, of finite relative entropy and with the displayed logarithms integrable,
$$
 \sum_t\left[\mathbb E_{Q_U}\log F_t-
               \mathbb E_{Q_U}\log\mathbb E_{t-1} F_t\right]
 \le {\rm KL}(Q_U\|P)+\log Z .                                      \tag{20}
$$
This follows pathwise by changing measure and applying Jensen. The Gaussian posteriors below meet the conditions. On a finite tree the multipliers and their conditional averages have at most polynomial growth in the parameter and a strictly positive lower bound at each history. The entropy costs are bounded in (22) and (26). It therefore holds for every $U$ at once. All normalizers use the conditional expectation over the **entire** next observation, including group membership. There is no conditioning on a realized group count.

Each group will bound the sum
$$
 \sum_t\left[J_t\log x_t-\mathbb E_{t-1}\{J_t(x_t-1)\}\right].        \tag{21}
$$
In the conditional term $U$ is a fixed argument of a random function. Summing these conditional terms over groups gives a nonpositive quantity for every density by (19). This pointwise matrix inequality remains valid when evaluating at the best comparator in hindsight. A component with $x_t=0$ cannot improve the supremum and can be omitted from consideration. The random terms $\log Z$ in the resulting bounds do not depend on the chosen comparator and have nonpositive expectation. These two facts allow all bounds on (21) below to be summed before taking the supremum and expectation.

## 12. A Gaussian test for one trace group

Take a group with $b_t\le l$, $l\ge1$, of expected size at most $2T/l$. For example use $(l/2,l]$ or the first group $[0,1]$. In (20) use a centered Gaussian vector $g$ with prior covariance $I/d$ and posterior covariance $U+I/(dl)$. All complex Gaussian laws here are circular. The relative entropy is
$$
 \frac\beta2\{\operatorname{tr}(dU+I/l)-d-\log\det(dU+I/l)\}
 \le C d(1+\log l)=:K_l .                                          \tag{22}
$$
In the group set $s_t=b_t/l$ and
$$
 F_t=1+\eta(g^*B_tg-s_t-1),\qquad 0<\eta\le1/8 .
$$
As stipulated above it equals one outside. It is always at least $3/4$. The posterior mean of $g^*B_tg-s_t$ is $x_t$. Jensen therefore bounds the second term in (20), before its minus sign, by
$$
 \mathbb E_{Q_U}\log\mathbb E_{t-1} F_t
 \le \eta\,\mathbb E_{t-1}[J_t(x_t-1)] .
$$

We claim that throughout the group
$$
 \mathbb E_{Q_U}\log F_t \ge \eta\log x_t-C\eta^2 .                 \tag{23}
$$
The Gaussian quadratic form is a weighted sum of squared standard moduli with weights summing to $x_t+s_t$. By concavity of log it suffices to use $(x+s)Z_1$ for the form, with $Z_1$ one squared modulus of mean one, second moment at most three, $x=x_t$ and $0\le s=s_t\le1$. For $x\le4$ use $\log(1+u)\ge u-u^2$ for $u\ge-1/2$. The first term has mean $\eta(x-1)$ and the second is bounded in expectation by $C\eta^2$. For $x\ge4$ write $a=1-\eta(1+s)$. The derivative in $\log x$ of the scalar expected log is
$$
 \eta x\,\mathbb E\frac{Z_1}{a+\eta(x+s)Z_1}
 \ge \frac{\eta x}{a+3\eta(x+s)}
 \ge\eta .
$$
The derivative is bounded by one, and Jensen with probability weight $Z_1$ justifies the first inequality. This proves (23) also for large $x$, with no bound on the spectrum of a normalized effect beyond group membership.

Consequently (21) is bounded pathwise, uniformly over $U$, by
$$
 \frac{K_l+\log Z}{\eta}+C\eta\sum_t J_t .
$$
Choosing $\eta=\min\{1/8,\sqrt{K_l l/T}\}$ gives an expected cost of at most
$$
 C\{\sqrt{d(1+\log l)T/l}+d(1+\log l)\}.                             \tag{24}
$$

For $d\le T\le d^3$ use $H=T/d$. Apply (24) at $l=1,2,4,\ldots$ up to the first power of two at least $H$. The square-root terms sum to $O(\sqrt{dT})$. The other terms sum to $O(d(1+\log H)^2)$, also $O(\sqrt{dT})$ since $(1+\log H)^2/\sqrt H$ is bounded on $[1,\infty)$. The cap costs at most $d$. This proves the middle upper bound.

For $T\ge d^3$ write $r=R_0=T/d^3$. Cap at $H=dr$, at cost at most $d^2$. Reserve the group $b_t\le r^{5/4}$ for a different test. Only if $d>r^{1/4}$ do we need any other group. In that case use (24) on successive intervals above $r^{5/4}$ with endpoints $2r^{5/4},4r^{5/4},\ldots$ up to the first one at least $H$. The total cost of those groups is at most
$$
 C\{d^2 r^{-1/8}\sqrt{1+\log r}+d(1+\log d)^2\}\ \le\ C'd^2.      \tag{25}
$$
Indeed the square-root terms form a summable series after dividing by the first term, by comparison with $\sum_{j\ge0}2^{-j/2}\sqrt{1+j}$. There are $O(1+\log d)$ groups and $\log H\le5\log d$ whenever the groups are needed. This leaves only the group of moderate traces.

## 13. A perturbation adapted to small eigenvalues

For the remaining trace group, equal noise in all matrix entries would be too costly. Here is an integral estimate which avoids that problem. Work in the real inner product space of Hermitians, inner product $\operatorname{tr}(XY)$, with its induced Lebesgue and surface measures. In this section write $R_0\ge1$ as $r$, let $D_0=dU$ and
$$
 A=D_0+I/r^{3/2},\qquad \mathcal L_A(X)=(AX+XA)/2 .
$$
This operator has eigenvalues $\lambda_i(A)$ on diagonal coordinates and $(\lambda_i(A)+\lambda_j(A))/2$ on the $\beta$ real coordinates of each off-diagonal pair, in an eigenbasis of $A$.

**Perturbation lemma.** There is a prior $P$ on the affine hyperplane $\operatorname{tr}Y=d$, independent of $U$, and a Gaussian $Q_U$ there with mean $D_0$ such that
$$
 {\rm KL}(Q_U\|P)\le\tfrac m2\log r+C m,\qquad
 \operatorname{Var}_{Q_U}\operatorname{tr}(Y B)
 \le\frac{\operatorname{tr}(A B^2)}{d r}                             \tag{26}
$$
for every Hermitian $B$. The hyperplane includes indefinite matrices.

### Choice of the prior

Write $|Y|$ for the matrix absolute value. Use density proportional to
$$
 f(Y)=\exp(-d\operatorname{tr}|Y|)\,
       \det(\mathcal L_{|Y|+I/r})^{-3/4},                            \tag{27}
$$
with the determinant on the full $N$-dimensional real space. The normalizing integral on the hyperplane is at most $e^{C m}d^{-m/2}$. We give the details because its uniformity in $r$ matters.

First integrate over the full space. Divide the result by the integral of $\exp(-d\operatorname{tr}Y^2/2)$, which equals $(2\pi/d)^{N/2}$. By the Weyl integration formula for symmetric or Hermitian matrices the ratio equals the ratio of eigenvalue integrals, each with the same factor $\prod_{i<j}|y_i-y_j|^\beta$. One way to see this factor is to differentiate $Y=Q\operatorname{diag}(y)Q^*$ at distinct eigenvalues. Each independent off-diagonal rotation is multiplied by $y_i-y_j$, in $\beta$ real coordinates. The angular integral and multiplicities cancel. The set of repeated eigenvalues has measure zero.

In the numerator drop $I/r$ for an upper bound, ignoring zero eigenvalues on a null set. Each individual eigenvalue contributes $|y_i|^{-3/4}$ and for each pair
$$
 \frac{|y_i-y_j|^\beta}{((|y_i|+|y_j|)/2)^{3\beta/4}}
 \le 2^{3\beta/4}\big((1+|y_i|)(1+|y_j|)\big)^{\beta/4}.
$$
Thus the numerator is bounded by $e^{C d^2}$ times a product of $d$ integrals of
$e^{-d|y|}|y|^{-3/4}(1+|y|)^{\beta(d-1)/4}$. Each integral is bounded by a numerical constant using $\log(1+u)\le u$ and integrability at zero. The denominator is at least $e^{-C d^2}$. Restrict $y_i$ for $1\le i\le d$ to the intervals $[(i-1)/d,(i-1/2)/d]$. The separations are at least $(j-i)/(2d)$, the Gaussian costs at most $d^2/2$ in negative log and the volume costs $d\log(2d)$. The remaining negative log is bounded by $\beta d\sum_{k=1}^d\log(2d/k)=O(d^2)$.

To pass to the slice, integrate along $Y\mapsto tY$ with $\operatorname{tr}Y=d$ and $1/2\le t\le1$. Its Jacobian is $\sqrt d\, t^m$ since the unit normal is $I/\sqrt d$. Along these rays $f(tY)\ge f(Y)$. The full integral bound therefore implies the stated slice bound, with a change of numerical constant. Positivity of the normalizer is immediate.

### Choice of the Gaussian

Start with a centered Hermitian Gaussian of covariance $\mathcal L_A$ and condition its trace to be zero by Gaussian projection. Add this noise divided by $\sqrt{dr}$ to $D_0$. Projection decreases all variances, proving the second part of (26). In orthonormal coordinates with last vector $I/\sqrt d$, the determinant of the conditioned covariance on the trace-zero subspace before division is
$$
 \det(\mathcal L_A)/(\operatorname{tr}(A)/d).
$$
This is the Schur complement identity. The denominator lies in $[1,2]$. Consequently the differential entropy on the slice is
$$
 h(Q_U)=\tfrac m2\log(2\pi e/(dr))+
         \tfrac12\log\det\mathcal L_A-\tfrac12\log(\operatorname{tr}(A)/d).
                                                                         \tag{28}
$$

We need control of the log prior at the perturbed matrix even if $U$ has a kernel. Let $G$ have independent standard real entries, or standard circular complex entries of mean squared modulus one. The unconditioned noise can be represented by
$$
 c_\beta(A^{1/2}G+G^* A^{1/2}),\qquad c_\beta=\sqrt{\beta}/2 .
$$
Indeed its inner product with $B$ has variance $\operatorname{tr}(A B^2)$. Use instead $G_0$ obtained by removing the one real Gaussian direction corresponding to the trace. This realizes precisely the conditional covariance. We have $\mathbb E\|G_0\|_{\rm op}^2\le Cd$. For instance use two $1/4$-nets on the unit sphere of sizes at most $9^{\beta d}$ and the Gaussian tail bound for each real and imaginary part of $u^*G_0 v$, whose variances are at most one by projection. The norm is at most twice the maximum absolute value on the nets. Integrating the union bound above a large constant times $\sqrt d$ gives the estimate.

With $C_0=c_\beta G_0/\sqrt{dr}$ we have
$$
 Y=A-I/r^{3/2}+A^{1/2}C_0+C_0^*A^{1/2}.
$$
Completing the square gives $Y\succeq-I/r^{3/2}-C_0^*C_0$ and $Y\preceq 2A+C_0^*C_0$. Put $K=1+r\|C_0\|_{\rm op}^2$, so $\mathbb E K\le C$. Every negative eigenvalue has magnitude at most $K/r$, and the $i$th largest positive eigenvalue is at most $2\lambda_i(A)+K/r$ in decreasing order. The $i$th largest absolute eigenvalue is also at most this quantity. Indeed any value exceeding $K/r$ must come from the positive list, in the same order. This gives $\mathbb E\operatorname{tr}|Y|\le C d$.

Compare the eigenvalue lists of $\mathcal L_{|Y|+I/r}$ and $\mathcal L_A$ in corresponding diagonal and pair positions. If the matching entry for $\mathcal L_{D_0}$ is $s\ge0$, the first list has an entry at most $(3+K)(s+1/r)$ and the second has $s+r^{-3/2}$. Now
$$
 (s+1/r)^{3/2}\le\sqrt2(1+\sqrt s)(s+r^{-3/2}).
$$
The coefficients $3/4$ in the prior and $3/2$ in $A$ were chosen together. Multiplying the log inequality by $1/2$ and summing gives
$$
 \tfrac34\mathbb E\log\det\mathcal L_{|Y|+I/r}\le
 \tfrac12\log\det\mathcal L_A+C N.
$$
Here $\sum s=N$ since $\operatorname{tr}D_0=d$, and $\sum\log(1+\sqrt s)\le N$ by Cauchy. Thus the mismatch in the determinant terms of (27)–(28) costs at most $C N$, even when the state has a large kernel. In the relative entropy calculation the slice normalizer cancels the $(m/2)\log d$ contribution, and $d\mathbb E\operatorname{tr}|Y|\le C d^2$. This proves (26).

## 14. Using the perturbation without ever predicting a negative probability

Consider the group $b_t\le r^{5/4}$. In this group use (26) in (20) and define
$$
 h=\frac1{2r^{1/4}},\quad \eta=1-h,\quad
 v_t=\frac{b_t}{dr},\quad z_t=\operatorname{tr}(Y B_t)/d,\qquad
 F_t(Y)=\max\{v_t,h+\eta z_t+200v_t\}.
$$
The $v_t$ here is a local scale for this test, unrelated to the cumulative scalar variance in the linear game. Outside the group the multiplier equals one. The posterior mean of $z_t$ is $x_t$. Put $y_t=h+\eta x_t$ and $u_t=\eta(z_t-x_t)$. Using $B_t^2\preceq db_t B_t$ gives
$$
 \mathbb E_{Q_U} u_t^2
 \le\frac{\operatorname{tr}((dU+I/r^{3/2})B_t^2)}{d^3r}
 \le v_t(x_t+b_t/r^{3/2})\le2v_t y_t.                                \tag{29}
$$
The last step uses $b_t/r^{3/2}\le2h$ and $\eta\ge1/2$. The factor $d$ in the denominator of $v_t$ matters for the transition at $d^3$.

Here is the scalar estimate behind the choice of the multiplier. Let $u$ be centered Gaussian with variance at most $2vy$, where $v,y>0$. Set $M=y+200v$ and $F=\max\{v,M+u\}$. Then
$$
 \mathbb EF\le y+201v,\qquad \mathbb E\log F\ge\log y.             \tag{30}
$$
Indeed $F\le M+u+u^2/[4(M-v)]$ by completing a square. For the logarithm,
$$
 \log F\ge \log M+u/M-u^2/M^2-16u^4/(vM^3).
$$
For $u\ge-M/2$ use (6). Otherwise the last term in magnitude is at least $M/v\ge\log(M/v)$, and $F\ge v$. Since $\mathbb Eu^4\le12v^2 y^2$, the expected loss from the two powers is at most $194v/M$. The shift pays for this by $\log M-\log y\ge200v/M$. This estimate also works for a degenerate Gaussian.

Consequently
$$
 \begin{split}
 \mathbb E_{Q_U}\log F_t&\ge J_t\eta\log x_t,\\
 \mathbb E_{Q_U}\log\mathbb E_{t-1}F_t
 &\le \eta\mathbb E_{t-1}[J_t(x_t-1)]+201\mathbb E_{t-1}[J_tv_t].
 \end{split}
$$
Use concavity of log for the first line and $\log s\le s-1$ for the second. The two lines use different averages. In particular the second line integrates over all possible next effects before taking the logarithm. Equation (20) now bounds (21) by a quantity independent of $U$ with expectation at most
$$
 \frac{1}{1-h}\left\{\tfrac m2\log r+C m+201\frac{T}{d r}\right\}
 \le\tfrac m2\log r+C'm.
$$
Indeed $\mathbb E_{t-1} b_t\le1$, $T/(d r)=d^2$ and $r^{-1/4}\log r$ is bounded. Add (25) and the cap cost, then apply §11. Together with (18) and the middle lower bound at $d^3$ this proves (15)–(16).

This proof leaves open the exact constant at $T$ proportional to $d^3$ as $d$ grows, an efficient minimax optimizer and the best remainder uniformly over growing dimensions. Gaussian test parameters have no effect on the class of legal actions. The next sections sharpen the answer at fixed dimension.

## 15. An exact finite-horizon formula for the logarithmic game

Here a measurement is a finite list of positive semidefinite effects adding to the identity, also called a POVM. A measurement tree chooses the next measurement after the earlier outcomes. For a leaf $w$ write
$$
 P_U(w)=\prod_{t=1}^T\operatorname{tr}(UA_t(w)),
$$
where $A_t(w)$ is the effect of the observed outcome. Zero effects may be dropped. For each $U$ this is a probability distribution.

**Theorem 5 (proposed finite formula).** In the game of §9,
$$
 \exp\mathcal R_d(T)=
 \max_{\text{measurement trees}}\ \sum_{w}\max_U P_U(w).           \tag{31}
$$
One may require rank-one effects and at most $m+1$ outcomes per node. This is an exact variational answer. The trees can be exponentially large.

The right side is a contextual Shtarkov sum maximized over trees, as in [Liu, Attias and Roy, Theorem 3.2](https://arxiv.org/pdf/2410.03849v1#page=6). Their probability game reveals the context before prediction and the learner may output an arbitrary distribution. Here the learner must give a density matrix before learning *any* part of the test. The supporting-plane argument below explains the equality of the two values for this class of tests. The diagonal version has the classical portfolio precedent of [Ordentlich and Cover](https://statistics.stanford.edu/technical-reports/cost-achieving-best-portfolio-hindsight).

[Koolen, Kotłowski and Warmuth, §§3.4–4](https://proceedings.neurips.cc/paper_files/paper/2011/file/3493894fa4ea036cfc6433c3e2ee63b0-Paper.pdf#page=7) study matrix Shtarkov prediction for $-\operatorname{tr}(A\log W)$. On p. 8 they also consider the log trace loss used here, give the optimizing bisector for two dyads and report a counterexample to equality with the classical minimax regret, without presenting that example.

**Lower bound.** Run any strategy on the histories of effects in a given measurement tree. Its scores assign probabilities to the leaves, since the outcomes at each node sum to $I$. A uniform factor against $\max_U P_U(w)$ must be at least the sum in (31), by adding the inequalities at the leaves. The strategy sees only the realized effects. No information about unobserved siblings is needed.

**Upper bound.** Define a value $C(h)$ on prefixes $h$ of arbitrary nonzero effects, starting at depth $T$ with the best fixed product at that leaf. Work backward using
$$
 C(h)=\max_{(A_i):\,\sum_i A_i=I}\sum_i C(h,A_i).                    \tag{32}
$$
Extend by zero when any effect is zero. The terminal function is continuous, convex and positively homogeneous in each individual argument. These properties persist at every earlier depth. Here are the details.

At one node put $f(A)=C(h,A)$ on trace-one inputs. Divide the effects of a measurement by their traces and give the resulting states weights $\operatorname{tr}(A_i)/d$. The mean is $I/d$. Conversely any finite law with this mean gives such a measurement. Thus (32) divided by $d$ is the value of the concave envelope of $f$ at $I/d$. The graph is compact by induction, and so is its convex hull. The upper hull has a supporting affine majorant at this relative interior point. On trace-one matrices it can be written $\operatorname{tr}(HA)$ for a Hermitian $H$ in the field under consideration. At contact,
$$
 \operatorname{tr}H=C(h),\qquad
 \operatorname{tr}(HA)\ge C(h,A)\quad(A\succeq0).
$$
The extension to arbitrary scales uses homogeneity. Positivity of the right side for nonzero inputs, by the uniform state and the singleton continuation $I$, implies $H$ is positive definite.

Convexity of $f$ permits refinement into pure states by spectral decomposition without decreasing the maximum. Each maximizing support point then lies in the contact plane. By Carathéodory in the $m$-dimensional trace-one space, at most $m+1$ such pure states suffice to give mean $I/d$. This also justifies the induction on continuity. The maximum can be taken over a single compact family of probability vectors and pure states with the prescribed mean, allowing zero weights. The objective is a continuous function of prefix and design. Convexity and homogeneity in each prefix effect follow by taking the maximum in (32).

Now predict $H/C(h)$ at the node. Its score on every possible effect is at least $C(h,A)/C(h)$. Multiplying these inequalities proves the upper bound, and (32) unrolls to (31).

## 16. The additive constant at fixed dimension

Fix $d$ and the field. Write $\mathcal D$ for the density matrices. Use real orthonormal coordinates $F_1,\ldots,F_m$ for the trace-zero space with the Frobenius inner product. Use Euclidean volume $dU$ in these coordinates and define $a(A)_i=\operatorname{tr}(F_i A)$. For positive definite $U$ and a measurement $M$, its classical Fisher information is
$$
 I_M(U)=\sum_{A\in M}\frac{a(A)a(A)^\top}{\operatorname{tr}(UA)} .
$$
Only individual effects are permitted, with zero contributions from zero effects. Define
$$
 h(U)=\max_M\sqrt{\det I_M(U)},\qquad
 J_d=\int_{\operatorname{int}\mathcal D} h(U)\,dU,                    \tag{33}
$$
where $\operatorname{int}$ is relative interior. This is local D-optimal experimental design integrated over states. A coordinate change multiplies $h$ by the absolute Jacobian in the substitution for $U$, so the integral does not require orthonormal coordinates if information and volume use the same chart.

**Theorem 6 (proposed fixed-dimension expansion).** For either field and fixed $d\ge2$,
$$
 \mathcal R_d(T)=\frac m2\log\frac{T}{2\pi}+\log J_d+o(1).           \tag{34}
$$
The error is additive. The volume itself satisfies, with dimension-independent constants,
$$
 (c/d^{3/2})^m\le J_d\le(C/d^{3/2})^m.                              \tag{35}
$$
This recovers the scale $T/d^3$ in the two leading terms. The fixed-dimension limit alone would not justify the uniform assertion (16).

The form of (34) is classical for regular parametric prediction with a given observation law. See the [survey and results of Takeuchi and Barron](https://arxiv.org/pdf/2406.17929#page=1) on Bayes mixtures, Jeffreys priors, boundary effects and observed curvature. Here the experiment varies, the sequence can be adversarial, and a different optimal experiment may be needed at each state. The maximum in (33) is **inside** the integral. We prove the required statements directly, including singular offline optima.

### Existence, positivity and integrability

For fixed full-rank $U$, each measurement gives the mean of
$$
 \left(A,\,d\,a(A)a(A)^\top/\operatorname{tr}(UA)\right)
$$
under weights as in §15 on trace-one inputs $A$, with first component $I/d$. The second component of that mean is the information. The image of $\mathcal D$ is compact. Carathéodory bounds support by $1+m+m(m+1)/2$, uniformly in $U$. Maximization is thus over a fixed compact set of designs. On compact subsets of the interior everything is jointly continuous, so $h$ is continuous. Measurements spanning the Hermitian space give positive definite information. For instance one may take pairs proportional to $I\pm c F_i$ with $c>0$ small.

For the lower estimate in (35), use the finite sphere measurement of §10 and its fourth-design distinguishability estimate, credited there. In any traceless direction $F$ the information is
$$
 \mathbb E_\nu\frac{(v^*Fv)^2}{v^*Uv}
 \ \ge\ (\mathbb E_\nu |v^*Fv|)^2\ \ge\ c\|F\|_F^2.
$$
Cauchy, $\mathbb E_\nu v^*Uv=1$ and (17) justify both steps. The conditioned cube used for (18) occupies at least half the volume of a cube of side $2a/(d\sqrt d)$ in the $U$ coordinates. This proves the claim.

For the upper estimate, parametrize $U=X^2$ on the positive definite part of the unit Frobenius sphere of Hermitians. This is a smooth bijection with smooth inverse, since $D\mapsto XD+DX$ is invertible before restriction and sends the tangent space onto the trace-zero space. In a unit tangent direction $D$, a measurement contributes
$$
 \sum_{A\in M}
 \frac{(2\operatorname{Re}\operatorname{tr}(XAD))^2}{\operatorname{tr}(X^2 A)} .
$$
The full ambient sum of diagonal entries of this quadratic form is at most $4d$. In fact the squared norm of the linear functional in the numerator is at most $4\|XA\|_F^2=4\operatorname{tr}(X^2 A^2)$, and $A^2\preceq(\operatorname{tr}A)A$. The radial direction contributes exactly four. Thus by arithmetic-geometric mean the square root determinant on the tangent is at most $[4(d-1)/m]^{m/2}$. This bounds the pullback of (33). The entire sphere has area $2\pi^{(m+1)/2}/\Gamma((m+1)/2)\le(C/\sqrt m)^m$. As $m\asymp d^2$, this proves (35).

## 17. Upper bound in (34), including the boundary

For any prior probability on densities use its posterior mean after weighting by the past product of scores. The learner's product is the prior integral of the product. We construct a prior whose integral on every sequence is large enough relative to its maximum. Normalize each effect to trace one. Let
$$
 L(U)=\prod_t\operatorname{tr}(U A_t),\qquad
 L(U_*)=\max_U L(U),\qquad f_t=\operatorname{tr}(U_*A_t).
$$
All $f_t$ are positive by comparison with $I/d$. Differentiation of $\log L$ toward every density gives
$$
 G=\sum_t A_t/f_t\preceq TI,\qquad (TI-G)\sqrt{U_*}=0 .              \tag{36}
$$
For the second conclusion use $\operatorname{tr}[(TI-G)U_*]=0$.

### Interior

Take the unnormalized density $h$. For any fixed $\delta>0$, uniformly when $\lambda_{\min}(U_*)\ge\delta$,
$$
 \int L(U)h(U)\,dU\ \ge\ (1-o(1)) L(U_*) (2\pi/T)^{m/2}.             \tag{37}
$$
To see this, (36) gives $G=TI$, so the effects $A_t/(Tf_t)$ themselves form a measurement. Its information at $U_*$ is exactly the negative Hessian of $\log L$ divided by $T$ on the trace-one slice. Call this matrix $H$. Hence $\sqrt{\det H}\le h(U_*)$. This observation is why a *single* copy suffices in the definition of (33).

On any fixed ball in $z=\sqrt T(U-U_*)$ coordinates the log product difference is $-z^\top H z/2+o(1)$ uniformly. Third derivatives per term are bounded by a constant depending on $\delta,d$ since every denominator is at least $\delta/2$ there. The gradient on the slice vanishes. For a fully uniform integral argument take a subsequence along which $U_*$ and $H$ converge, possible by compactness and the same denominator bounds. Integrate first on fixed balls and then increase the radius. If the limiting Hessian is singular the limiting Gaussian integral over the whole space is infinite. Otherwise its value is $(2\pi)^{m/2}/\sqrt{\det H_{\rm lim}}$, and the limiting density is at least $\sqrt{\det H_{\rm lim}}$. The subsequence argument proves (37) even when the curvatures approach degeneracy.

### A boundary reserve of vanishing total mass

Let $X=\sqrt{U_*}$, including the singular case. Use the entire unit sphere of Hermitians and push its surface measure through $Y\mapsto Y^2$. For $D$ tangent at $X$, put
$$
 Y=(X+D)/\sqrt{1+\|D\|_F^2},\qquad
 u_t=\operatorname{Re}\operatorname{tr}(X A_t D)/f_t .
$$
Cauchy on $A_t^{1/2}X$ and $A_t^{1/2}(X+D)$ gives
$$
 \frac{\operatorname{tr}(Y^2 A_t)}{f_t}
 \ge \frac{(1+u_t)^2}{1+\|D\|_F^2}.
$$
We have $\sum_t u_t=0$ by (36) and tangency. Also
$$
 \sum_t u_t^2\le\sum_t\operatorname{tr}(A_tD^2)/f_t
     =\operatorname{tr}(GD^2)\le T\|D\|_F^2.                          \tag{38}
$$
In particular on $\|D\|_F\le1/(4\sqrt T)$ each $|u_t|\le1/4$. By (6) and $\log(1+x)\le x$ for $x\ge0$, the log product ratio is at least $-3T\|D\|_F^2$. The area Jacobian of this chart is $(1+\|D\|_F^2)^{-(m+1)/2}$ by differentiating the normalization, so this patch contributes at least $c_d L(U_*)T^{-m/2}$ for some $c_d>0$ independent of the sequence.

If $\lambda_{\min}(U_*)<\delta$, the patch lies in $\{\sigma_{\min}(Y)\le2\sqrt\delta\}$ for all sufficiently large $T$, by the operator norm perturbation bound on singular values. Give this band a fixed multiple $(2\pi)^{m/2}/c_d$ of surface measure before pushing forward. The band mass tends to zero as $\delta\downarrow0$, since singular Hermitians have surface measure zero. This last fact follows by normalizing an ambient Gaussian and using that the determinant polynomial is nonzero off its null set.

Add this reserve to $h(U)dU$ and normalize. The normalizer is $J_d+o_{\delta\downarrow0}(1)$. The patch and (37) cover every sequence. Taking first $T\to\infty$ and then $\delta\downarrow0$ proves the upper side of (34). The reserve allows singular *comparators*. The prior also contains an interior density, so its posterior mean always has full rank.

## 18. Lower bound in (34) by learning the experiment

Fix $0<\alpha<1$ and a finite menu of measurements. In the first $\lfloor\alpha T\rfloor$ rounds use one fixed informationally complete measurement $M_0$. Its effects span the Hermitian space. Invert the empirical vector of outcome frequencies by a fixed linear left inverse and project onto $\mathcal D$. Mix the estimate with $I/d$ with weight $1/T$ so that it has full rank. For the remaining rounds use the menu item maximizing $\det I_M$ at this estimate, with fixed tie breaking. This is an admissible tree. It can depend on $T$, but it does not use the true state.

For a leaf let $\widehat L=\max_V P_V(w)$ and let $\bar L=\int P_V(w)q\,dV$ for the **constant** probability density $q=1/\operatorname{vol}(\mathcal D)$. Summing over leaves gives the exact identity
$$
 \sum_w\widehat L=\int_{\mathcal D} q\,\mathbb E_U[\widehat L/\bar L]\,dU. \tag{39}
$$
Here outcomes are sampled from the tree at fixed $U$. Nonzero effects guarantee a positive mixture probability. In the likelihood at a *given leaf*, the design choices are already fixed functions of its past outcomes. There are no derivatives of the design-selection rule.

To prove the limit fix an interior $U$. Couple all horizons using one infinite sequence of independent pilot outcomes and an independent infinite sequence for each possible second measurement, all with their true outcome laws. The strong law gives almost sure convergence of the estimate to $U$ and of all these empirical frequencies. A menu item used along any infinite constant-choice subsequence must maximize the determinant at $U$ by continuity.

For clarity, on such sample paths let $\widehat U$ maximize the likelihood. Almost surely, for all sufficiently large horizons, the normalized log likelihood is strongly concave with some fixed positive modulus depending on $U,\alpha,M_0$. Indeed, at any point with positive scores the pilot contribution to the negative normalized Hessian dominates the sum of the matrices $a(A)a(A)^\top$ weighted by their empirical counts divided by $T$. The omitted denominators are squared scores at most one, and the limiting pilot weights are all positive. These matrices span the directions needed for positive definiteness, since the pilot separates states. The inequality along segments extends to endpoints by limits. The normalized score vector at $U$ tends to zero, since for each measurement the true average score is $\sum_A a(A)=0$ and the menu is finite. Strong concavity implies $\widehat U\to U$ by comparing the likelihoods at those two points.

Along any subsequence with fixed second choice $M$, the negative normalized Hessian at $\widehat U$ tends to
$$
 H_\alpha=\alpha I_{M_0}(U)+(1-\alpha) I_M(U).
$$
Rescale about $\widehat U$ by $\sqrt T$. The rescaled likelihood divided by $\widehat L$ tends pointwise to $\exp(-z^\top H_\alpha z/2)$ by the interior Taylor expansion, and is bounded by an integrable Gaussian by the global strong concavity just proved. Extend by zero outside the rescaled domain. Dominated convergence gives
$$
 (2\pi/T)^{m/2}\widehat L/\bar L\ \longrightarrow\
 \sqrt{\det H_\alpha}/q
 \ \ge\ (1-\alpha)^{m/2}\max_{M'\text{ in menu}}\sqrt{\det I_{M'}(U)}/q.
$$
The last inequality follows from positive semidefinite order. It holds for the lower limit over all horizons because the menu is finite. Fatou's lemma in the coupling and then in (39), ignoring the null boundary, now yields the same lower bound integrated against $q\,dU$.

Finally increase the menu to a countable dense set in the compact design space used in §16. Continuity at each interior point and monotone convergence give $J_d$ times $(1-\alpha)^{m/2}$. Send $\alpha$ to zero and use (31). This proves (34). The argument uses the ratio in (39) itself. Using only the expectation of its logarithm would lose a constant in this calculation.

## 19. Closed forms and the cost of fixing the experiment

### Two observations

For either field,
$$
 \exp\mathcal R_d(2)=\frac{d^2}{4}(1+d^{-1/2})^2.                  \tag{40}
$$
Indeed use rank-one effects by (31). For pure projectors onto $v,w$, the maximum product of the two scores is $(1+|\langle v,w\rangle|)^2/4$. The bisector used here already appears in [Koolen, Kotłowski and Warmuth, p. 8](https://proceedings.neurips.cc/paper_files/paper/2011/file/3493894fa4ea036cfc6433c3e2ee63b0-Paper.pdf#page=8). The arithmetic mean bound follows from the top eigenvalue of their sum and equality holds at the bisecting vector after choosing a phase. In the second measurement the trace weights sum to $d$ and the weighted sum of squared overlaps with $v$ is one. Cauchy bounds the weighted sum of absolute overlaps by $\sqrt d$. Equality is possible using any orthonormal basis in which $v$ has constant coordinate magnitude. Such a basis exists by rotating the uniform unit vector to $v$. Sum over the first measurement, whose trace weights also sum to $d$.

### Two dimensions

Use the usual traceless Pauli coordinates, omitting the imaginary one over the reals. Write $U=(I+s\cdot\sigma)/2$ with $|s|<1$, and a measurement as effects $w_j(I+n_j\cdot\sigma)$, where $\sum w_j=1$, $\sum w_j n_j=0$ and $|n_j|\le1$. In these coordinates,
$$
 I_M=\sum_j\frac{w_j n_j n_j^\top}{1+n_j^\top s},\qquad
 \operatorname{tr}[(I-ss^\top)I_M]\le\sum_j w_j(1-n_j^\top s)=1.
$$
Here the identity in the trace acts on the parameter coordinates. Thus $\det I_M\le m^{-m}/(1-|s|^2)$. Uniformly sampling an axis from an orthonormal frame containing the radial direction and measuring the two signs attains equality. For the Fisher trace bound and adaptive spin estimation see [Gill and Massar, Theorems II and VI–VII](https://arxiv.org/pdf/quant-ph/9902063#page=7). This is the qubit optimal-design calculation of [Suzuki, p. 17](https://arxiv.org/pdf/2012.11949v1#page=17), included to evaluate (33). Integration on the disk or ball yields
$$
 J_2=\pi\quad(\text{real}),\qquad J_2=\frac{\pi^2}{3\sqrt3}
       \quad(\text{complex}).                                      \tag{41}
$$
Indeed the radial integrals after $s$ is written in polar coordinates are $\int_0^1 t/\sqrt{1-t^2}\,dt=1$ and $\int_0^1 t^2/\sqrt{1-t^2}\,dt=\pi/4$. For instance the real answer is $\log(T/2)+o(1)$.

### A strict advantage for adaptive measurements

We compare Shtarkov sums. In the restricted sum, the measurement at each time is fixed before any outcomes are drawn. It may depend on time and on the horizon. This restriction is on the experiments in (31), not on the class of state predictions in the original game.

A design $\mu$ is any probability measure on $\mathcal D$ with mean $I/d$. Set
$$
 I_\mu(U)=d\int\frac{a(A)a(A)^\top}{\operatorname{tr}(UA)}\,d\mu(A),
 \qquad J_d^{\rm fixed}=\max_\mu \int_{\mathcal D}\sqrt{\det I_\mu(U)}\,dU .
$$
As in §16, the integrand is bounded by $h(U)$ on the interior. These designs are compact for weak convergence, and the integral is continuous by dominated convergence. Finite designs approximate any design weakly while preserving the mean. Partition into small sets and use each conditional mean as representative.

**Theorem 7 (proposed experiment gap).** For fixed $d\ge2$, the largest Shtarkov sum over fixed sequences of measurements, interpreted as a supremum, equals
$$
 (T/(2\pi))^{m/2}\big(J_d^{\rm fixed}+o(1)\big),
 \qquad 0<J_d^{\rm fixed}<J_d.                                     \tag{42}
$$
This is an additive gap between the logarithms. It concerns prediction against the best fixed density on a path. The [adaptive tomography literature](https://arxiv.org/abs/2206.05265) studies other criteria including learning a state from samples.

For the lower bound in (42), take a finite design, mix in a small fraction of a spanning measurement and repeat the resulting tagged measurement. The lower argument of §18 for this single measurement gives the integral of its information volume. Take limits by continuity.

For the upper bound, consider any sequence of fixed schedules. Append $\lceil\epsilon T\rceil$ repetitions of a spanning measurement to each schedule for a fixed $\epsilon>0$. This can only increase the sum, since on any given prefix its maximizing state can be used for all suffixes. Write $n$ for the new length. Pass to a subsequence along which the average design of the enlarged schedule converges weakly to some $\mu$. This average includes a fixed positive fraction of the spanning measurement in the limit.

At each interior $U$, independent sampling according to this schedule gives normalized score tending to zero in probability and observed information per sample tending to $I_\mu(U)$. In fact single-observation derivatives are bounded uniformly at this $U$ by trace normalization. Use the second moment bound for averages and weak convergence for the expectations. With probability tending to one there is a uniform positive modulus of strong concavity from the appended rounds as in §18. Therefore the likelihood maximum converges in probability to $U$. Its normalized negative Hessian converges in probability to $I_\mu(U)$ by the local third derivative bound.

For the necessary uniform domination use the **unnormalized** measure
$$
 \nu_\delta=h(V)\,dV+\text{the boundary reserve of §17}.
$$
For all sufficiently large $n$ the ratio
$$
 B_n=(2\pi/n)^{m/2}\frac{\max_V P_V(w)}{\int P_V(w)\,d\nu_\delta(V)}
$$
is at most two on every leaf by §17. At fixed interior $U$, keeping only the $h$ part in the denominator and integrating first over bounded rescaled balls around the maximizing state gives
$$
 \limsup_n\mathbb E_U B_n\le\sqrt{\det I_\mu(U)}/h(U).
$$
For example from every subsequence one can extract one with the preceding local convergences almost sure, apply the fixed-ball bound and then use the bound by two. Now (39) works with $\nu_\delta$ in both places. The contribution of the band is at most twice its mass, and reverse Fatou bounds the interior contribution by $J_d^{\rm fixed}$. Send $\delta$ to zero and then $\epsilon$ to zero to remove the factor $(n/T)^{m/2}$. The argument applies to a subsequence approaching the upper limit.

To see strictness, equality would require a single maximizing design with $\sqrt{\det I_\mu(U)}=h(U)$ throughout the interior, by continuity. Choose a unit vector $e$ such that the design has no atom at $P=ee^*$. Put
$$
 U_t=tP+(1-t)(I-P)/(d-1),\qquad 0<t<1/2.
$$
A measurement mixing the binary test $(P,I-P)$ and a fixed spanning measurement in equal proportions gives $\det I_M(U_t)\ge c_d/t$. Indeed the spanning component gives a uniform positive information floor by bounding scores above by one, and the $P$ outcome adds a fixed nonzero rank-one term divided by $t$.

In contrast, in the subspace of traceless directions $F$ satisfying $e^*Fe=0$ one has
$$
 |\operatorname{tr}(FA)|^2\le C_d\|F\|_F^2(1-\operatorname{tr}(PA)).
$$
This follows from $\|A-P\|_F^2\le2(1-\operatorname{tr}(PA))$. The corresponding $m-1$ diagonal entries of $I_\mu(U_t)$ in an adapted orthonormal basis are bounded since $\operatorname{tr}(U_t A)\ge(1-\operatorname{tr}(PA))/(2(d-1))$. The last diagonal entry times $t$ tends to zero by dominated convergence. Indeed $t/\operatorname{tr}(U_t A)$ is bounded for small $t$ and converges to zero for every $A\ne P$. Hadamard's determinant inequality now gives $t\det I_\mu(U_t)\to0$, contradicting equality. Positivity of $J_d^{\rm fixed}$ follows from a spanning measurement.

## 20. Comparisons and remaining questions

The comparison in the frozen catalogue benefits from several qualifications.

* [Koolen and van Erven, pp. 3–5](https://proceedings.mlr.press/v40/Koolen15a.pdf#page=3) give the expert potentials. Their [Theorem 8, p. 12](https://proceedings.mlr.press/v40/Koolen15a.pdf#page=12) concerns Component iProd on a subset of a cube. It has a factor equal to the number of coordinates on the grid overhead. The question in this catalogue specializes their more general discussion to the spectraplex.
* [Tsuda, Rätsch and Warmuth, Eq. (2.3)](https://www.jmlr.org/papers/volume6/tsuda05a/tsuda05a.pdf#page=3) give the trace inequality and [§3](https://www.jmlr.org/papers/volume6/tsuda05a/tsuda05a.pdf#page=9) uses it in a matrix update. Their §4 studies DefiniteBoost. [Kotłowski and Neu, §5](https://proceedings.mlr.press/v99/kotlowski19a/kotlowski19a.pdf#page=11) study bandit feedback in PCA. The full-information analysis here does not resolve their bandit problem.
* Comparator entropy in matrix learning is already an explicit subject of [Gong, Li, Wang and Zhang, Theorem 23](https://arxiv.org/pdf/2509.08911#page=25). Their displayed bound depends on $T$ and comparator entropy, with an additive term of order $\sqrt T$. The distinction in (1) is the replacement of elapsed time by the individual second moment in the question. [Mhammedi, Koolen and van Erven, Theorem 3](https://arxiv.org/pdf/1902.10797v2#page=6) already adapt to an unknown range in the vector problem. Our construction in §4 uses absolute thresholds and discounts the surviving rates at births.
* The issue for $v$ differs from aggregation of learning rates alone. Equation (11) uses the familiar symmetric tensor dimension and purification. Equation (4) locates the change in the penalized game as the coefficient of the operator second moment goes to zero. It leaves open a comparably efficient interpolation algorithm and sharper results as the allowed entropy radius changes.
* For logarithmic loss, [Li and Tseng, Remark 3.4](https://arxiv.org/pdf/2610.21273v1#page=8) make the distinction between the power of $d$ and the minimax rate explicit. Their proof uses the link to state estimation. The [LAIF report by Senge, §10.30.21](https://arxiv.org/pdf/2612.01141#page=88) specifically anticipates the long-horizon complex lower bound and its measurement method, as discussed in §§9–10. [Tseng et al., ALT 2025](https://proceedings.mlr.press/v272/tseng25a.html) study efficient algorithms. Our proposed upper bound uses an existence argument. Our lower bounds also draw on the established use of separated states and measurement experiments in [quantum tomography](https://arxiv.org/abs/1508.01797).
* The determinant weight in (27) has a classical precedent. On positive spectra the power $-1/2$ without regularization gives, up to normalization on trace one, the eigenvalue denominators of the Bures volume element studied by [Sommers and Życzkowski](https://arxiv.org/abs/quant-ph/0304041). We use the stronger power $-3/4$ with a positive shift on the entire affine hyperplane. This permits the smaller covariance near a kernel needed for the uniform additive remainder.
* The fixed-dimension argument draws on established prediction and design theory. The [matrix Shtarkov paper of Koolen, Kotłowski and Warmuth, pp. 6–8](https://proceedings.neurips.cc/paper_files/paper/2011/file/3493894fa4ea036cfc6433c3e2ee63b0-Paper.pdf#page=7) already considers both matrix log losses and gives the two-dyad calculation. [Liu, Attias and Roy](https://arxiv.org/pdf/2410.03849v1#page=6) give the contextual Shtarkov characterization, and [Suzuki](https://arxiv.org/pdf/2012.11949v1#page=17) computes the optimal local design for qubits. Our proposed steps are the simultaneous prediction argument, the integrated design expression for the constant, and the strict comparison with designs chosen in advance. The last comparison allows arbitrary measurements, with each acting on a single copy.

These arguments address two different feedback laws with the entire matrix visible. In the second game the logarithm changes the loss and hence the analysis of the prediction. Observing only a scalar sample, restricting the rank of each prediction, or requiring efficient computation of the logarithmic minimax strategy raises separate questions. The manuscript does not establish priority.
