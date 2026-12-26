# Three states that make distributional control cycle

Fix a discount $0<\gamma<1$. Consider a finite tabular MDP with bounded rewards. Choose a greedy action by the mean of its current return law, using hard maximization. A policy in this article takes one action at each state unless we explicitly allow randomization. Unique optimality means a strict ordinary expected-return gap at every decision state.

There is a sharp difference between preserving the first moment, projecting onto a bounded grid, and fitting quantiles. Our answers to [the question](../../../questions/FRL-618/v1/) are as follows.

* **Exact laws.** With a unique optimal policy, synchronous and asynchronous Robbins–Monro updates converge almost surely to the correct table. With ties, a fixed priority rule can give persistent oscillation even if it is never used. In a sampled example the entire segment between two return laws is visited in the limit. Section 2 gives a necessary and sufficient pathwise test for convergence and characterizes when all optimal tie choices are harmless.
* **Categorical laws.** Without clipping, the same answers hold. The unique-policy result in this case already appears in [Rowland et al., Theorem 2](https://arxiv.org/pdf/1802.08163v1#page=8). With clipping, two grid points still give convergence to a projected fixed point. For **every uniform grid size of at least three**, including 51, a three-state problem with a unique optimal policy gives an almost sure cycle, even with fresh transition samples.
* **Quantiles.** For **every number of quantiles of at least two**, a three-state problem with a unique optimal policy cycles under the displayed population update. The construction works for mixtures of laws and also for location averaging. Separate examples give almost sure cycles for sampled tabular quantile regression, including the quantile Huber loss of any fixed positive width. With a single quantile, scalar location averaging is contractive at the operator level, but literal averaging of laws can still cycle.
* **Cycle geometry.** The examples give a polygon of subsequential limits of the three action gaps after a constant rescaling. Its six sides are traversed in a fixed order. On a logarithmic clock the period is $6\log\varphi$, where $\varphi=(1+\sqrt5)/2$. Decreasing steps hide the cycle on short time windows. The gap oscillations retain a positive amplitude.

The negative results include synchronous updates and schedules updating just one row at a time. They refute universal convergence under the specified Robbins–Monro assumptions. They do not say that every admissible stepsize, schedule or initialization produces nonconvergence. In particular the word cycle refers to persistence in the limit, not exact periodicity at integer times.

## 1. The updates and the quantifiers

A row $i=(s,a)$ has a joint law for reward and next state $(R,Y)$. A terminal transition has continuation zero. Equivalently one may add a zero absorbing state with one action initialized at zero for the law updates. The sampled regression examples use a terminal mask, so a terminal sample trains only the current row. Let $F_i^\pi\eta$ be the law of
$$
 R+\gamma X,\qquad X\mid(R,Y)\sim\eta(Y,\pi(Y))
$$
before projection, or this law after the indicated projection. Use $F_i^{\pi_t}$ with $\pi_t$ greedy for the current table. The mixture update at time $t$ is
$$
 \eta_{i,t+1}=(1-\alpha_{i,t})\eta_{i,t}
                         +\alpha_{i,t}\widehat F_{i,t}.
$$
Steps and the selected rows can depend on the past, are fixed before drawing the corresponding fresh samples, belong to $[0,1]$, and obey $\sum_t\alpha_{i,t}=\infty$, $\sum_t\alpha_{i,t}^2<\infty$ almost surely for each row. Unselected rows have zero step. At each decision we choose a maximizer before seeing the target noise. A randomized selector can be drawn before the transition. In the positive results we also allow fresh action randomization with a prescribed predictable distribution at the successor. A selector cannot use a sample to bias the conditional reward law.

In population updates $\widehat F_{i,t}=F_i^{\pi_t}\eta_t$. For exact and categorical laws, sampling a transition and pushing the entire successor law through it gives a conditionally unbiased random measure. One may also draw the successor return or randomize categorical rounding without bias. For the positive results we use these bounded-support updates or, more generally, conditionally unbiased probability targets with a common compact support. For exact laws we start on a common compact interval, expanded to contain the discounted reward bounds. For a grid use the interval from its first to last point. The distance is maximum rowwise $W_1$. On compact intervals convergence also holds in each finite $W_p$ and, on a finite grid, in every norm on the vector of masses.

The categorical projection rounds linearly to bracketing grid points, clamping to the nearest endpoint outside the grid. No clipping means all targets stay in the grid interval, including for updates along the run. A sufficient condition is invariance of that interval under every one-step return map. Our positive no-clipping results hold under this sufficient condition, and also when the actual unprojected **population** targets along the path eventually stay inside the interval, with the qualification in Section 2 for comparisons across policies.

The quantile projection uses the lower inverse CDF at $\tau_j=(j-1/2)/N$ for $j=1,\ldots,N$, with equal mass $1/N$ at the resulting locations. Three different steps matter.

1. Mixing the **projected law** with the previous law is the equation in the question. The mixture need not have $N$ atoms.
2. Averaging the old and new **locations** componentwise preserves $N$ ordered coordinates.
3. A sampled **loss gradient** moves the coordinates in proportion to quantile scores. Projecting a sample by itself is generally biased for projection of a population law. [Dabney et al., Proposition 1 and equations (8)–(13)](https://arxiv.org/pdf/1710.10044v1#page=4) explain the distinction. We give separate arguments for the three updates. We study tabular semi-gradients with current greedy targets. We make no assertion about deep networks, Adam, replay or lagged target networks.

A fixed point is always for the indicated time-independent selection convention. When we say a map has no pure fixed point, no consistent choice of maximizing actions, even at a tie, solves its equation. A mixture supported on ties is a different convention.

## 2. A convergence test using only the action record

For exact laws and for **any** categorical grid, including clipped targets, define $b_i(t,n)$ for $0\le t<n$ as the surviving weight of the update at time $t$,
$$
 b_i(t,n)=\alpha_{i,t}\prod_{t<u<n}(1-\alpha_{i,u}),\qquad
 b_i(-1,n)=\prod_{0\le u<n}(1-\alpha_{i,u}).
$$
The weights sum to one including $-1$. The weight of any fixed finite prefix vanishes. Average the selected successor policies using these weights for each incoming row separately. Give $-1$ any policy. Denote the result by $p_n(i,y,a)$. Thus $p_n$ is computed from the choices and step record, without averaging any value distributions. If the choices were sampled in the target itself, use the predictable kernels that enter its conditional expectation. One may preselect a whole policy before sampling to define these kernels even on unvisited successors.

For an array $p$, use successor probabilities $p(i,y,\cdot)$ in row $i$ to define $F^p$. Write $D(p)$ for its unique fixed table, allowing different policies on arrival from different rows.

**Theorem 1.** On one event of probability one, the mixture iterates converge if and only if all accumulation points $p$ of $p_n$ have the same $D(p)$. The common value is the limit. Equivalently, test whether the diameter of the tail of $D(p_n)$ goes to zero. For any one prescribed stationary tie convention the limit is a fixed point exactly when that convention, applied to the limit, reproduces it in the Bellman equation.

**Proof.** Rounding on a grid has a monotone coupling for any two inputs. Within a bin use the same uniform random variable, and outputs from ordered disjoint bins are already ordered. The expected absolute difference is the difference in clipped means, at most the input distance. This proves $W_1$ nonexpansion by coupling the inputs first. Exact pushforward and categorical rounding therefore both satisfy
$$
 W_1(F_i^p\eta,F_i^p\xi)\le\gamma d(\eta,\xi),
 \qquad d(\eta,\xi)=\max_i W_1(\eta_i,\xi_i).
$$
Use the same $(R,Y)$ and random action. Completeness gives $D(p)$, and continuity in the finite policy array follows from the contraction bound and mixing. The dependence of $F^p\eta$ on $p$ is affine, also for categorical projection.

The unrolled update differs from its conditional-target sum by
$$
 \sum_{t<n} b_i(t,n)\big(\widehat F_{i,t}-F_i^{\pi_t}\eta_t\big).
$$
This tends to zero in the dual Lipschitz norm almost surely. Indeed, for each function in a countable dense family of anchored 1-Lipschitz functions, the series with weights $\alpha_{i,t}$ in place of $b_i(t,n)$ converges by bounded martingale differences and square summability. Localize by the accumulated squared step if necessary. On any tail use summation by parts with the nondecreasing factors $\prod_{t<u<n}(1-\alpha_{i,u})$ in $[0,1]$. The weighted tail is bounded by twice the largest absolute partial tail sum. The finite head vanishes. Compactness of the anchored test class and total variation at most two give the simultaneous norm conclusion. This argument allows future steps to depend on observed samples.

For every candidate table $\xi$, on this same event,
$$
 d(\eta_n,F^{p_n}\xi)
 \le o(1)+\gamma\max_i\sum_{t<n}b_i(t,n)d(\eta_t,\xi).
 \tag{1}
$$
The initial weight contributes a vanishing term uniformly in $\xi$. If $\eta_n\to\xi$, every cluster operator fixes $\xi$. Conversely if every cluster operator fixes $\xi$, compactness gives $F^{p_n}\xi\to\xi$. Taking limsups in (1) gives $l\le\gamma l$ for $l=\limsup d(\eta_n,\xi)$. This proves the equivalence. The same proof permits $\xi$ selected from the realized path.

Under common synchronous steps and one common successor policy, each $p_n$ is an ordinary stationary randomized policy. With different steps or different incoming selection rules this conclusion need not hold. In particular one should not equate convergence to a law, convergence to a fixed point of a prescribed priority operator, and eventual stabilization of the greedy choices.

### Unique optimality and harmless ties

Without clipping, taking the mean gives the ordinary optimal Bellman recursion plus bounded centered noise. To see the almost sure convergence directly, subtract $Q^*$, unroll the rows and apply the scalar version of the noise argument. The limsup of the maximum error is at most $\gamma$ times itself by the maximum inequality. A finite initial period of clipping is immaterial if subsequent population targets have no clipping. Thus suboptimal actions disappear after a finite random time. With unique optimal actions $p_n$ converges, which proves convergence of the laws to $D(\pi^*)$. Its means are $Q^*$, so it is a fixed point of hard control. This is the exact-law argument and recovers the categorical result of [Rowland et al.](https://arxiv.org/pdf/1802.08163v1#page=8).

For exact laws or an invariant categorical grid, the following three properties of an MDP are equivalent.

1. Every deterministic stationary optimal policy has the same action-conditioned fixed table.
2. Every update schedule and tie selection as in Section 1 converges almost surely to a common law table, fixed under every selection of optimal actions.
3. Even just the synchronous population recursion with a common harmonic step converges from every initial table for every time-dependent choice among exact ties.

Indeed, if (1) in this list holds, the common table is fixed by mixtures of optimal choices even with row-dependent probabilities. For each incoming row average the equations of deterministic optimal policies with the desired successor marginals. Theorem 1 gives (2), which implies (3). If the tables of two optimal deterministic policies differ, initialize at one of them. The means equal $Q^*$ throughout any sequence of these two choices. During a block with policy $\pi$ the distance to $D(\pi)$ decreases by a factor at most $\prod_t(1-(1-\gamma)\alpha_t)$. Alternate blocks of increasing total step. The ends approach two different tables. This proves the converse. A prescribed fixed priority is a more restrictive quantifier, considered next.

With **two grid points**, even clipping gives a separate positive theorem. The grid law is determined by its mean. At each realized transition the expected clipped target is the affine interpolation, at the successor mean, of the endpoint values of $z\mapsto\operatorname{clip}(R+\gamma z)$. This is nondecreasing and $\gamma$-Lipschitz. Compose with the maximum of successor means and integrate. The result is a scalar contraction, so the same unrolling argument gives convergence to its unique fixed table under all tie choices. The projected policy need not be optimal for the original process. A one-point grid is trivial.

## 3. Exact laws can fail with a fixed action order

[Bellemare, Dabney and Munos, Theorem 1 and Propositions 1–3](https://arxiv.org/pdf/1707.06887v1#page=5) distinguish convergence to a set, a fixed point and convergence of undamped distributional iteration. Here we use diminishing steps. There is no dependence on a specially programmed tie rule.

Take a predecessor with one action giving zero and moving to a decision state. There action $B$ terminates at zero. Action $A$ terminates at an independent fair sign. Both have mean zero. Initialize the decision rows at zero, use the sample-mixture update with $\alpha=1/(n+1)$ after $n$ samples, and use any fixed action order. For exact laws the empirical mean of $A$ has the sign of a simple random walk $S_n$. The same is true for categorical updates on the grid $\{-2,-1,0,1,2\}$ with $\gamma=1/2$, without clipping. The predecessor target, when $A$ is selected, tends almost surely to the scaled fair-sign law $\nu$ (rounded on the grid for categorical). When $B$ is selected it is $\delta_0$.

Almost surely the occupation fractions of strict positive and strict negative walks each have limsup one. Here is an elementary block proof. Take disjoint consecutive blocks with deterministic lengths $m_k$ so large that the total of all earlier lengths is $o(\sqrt{m_k})$. Fix $0<\epsilon<1$. With probability bounded below independently of large $k$, the sum of the first $\lfloor\epsilon m_k\rfloor$ increments in block $k$ exceeds $4\sqrt{m_k}$, by the central limit theorem. Independently, with probability at least $3/4$, the remaining partial sums stay within $2\sqrt{m_k}$ of zero by Kolmogorov's maximal inequality. The two events together force strict positivity for the rest of that block, regardless of the past. Use independence of the blocks, both signs and countably many $\epsilon\downarrow0$. The fraction of times choosing $A$ thus has liminf zero and limsup one. Its increments vanish. Every intermediate fraction is an accumulation point. This proves that the predecessor cluster set is exactly
$$
 \{u\nu+(1-u)\delta_0:0\le u\le1\}.
$$
The predecessor averages the past targets and the difference between the empirical and limiting $A$ targets has vanishing Cesàro average. Synchronous sampling works, as does a one-row cyclic sweep with the predecessor updated before its successors, one update of each row per sweep. This is almost sure failure despite convergence of all means and existence of a fixed point for each priority order.

### Diminishing steps with no finite-time ties

For a population example add a three-state cycle with single actions, zero rewards and deterministic motion $j\mapsto j+1\bmod 3$. Let $A$ give a fair sign then move to state 1 on this cycle. Initialize its mean equal to that of cycle state 0. Use common steps $1/(n+1)$ and $\gamma=1/2$. Then the mean of $A$ stays equal to that of state 0. Choose the three initial cycle means to be a small positive multiple of $\Re(e^{i\beta}\omega^j)$, where $\omega=e^{2\pi i/3}$. The mean of state 0 at time $n$ is the same multiple of
$$
 \Re\left(e^{i\beta}\prod_{k=1}^n
          \left[1+\frac{\gamma\omega-1}{k}\right]\right).
$$
Each complex factor is nonzero. Exclude countably many phases to avoid every finite-time tie. The unwrapped phase is $\gamma\Im(\omega)\log n+\beta'+o(1)$ by the summable quadratic remainder of the logarithm. There are arbitrarily late intervals $[n,\lfloor cn\rfloor]$ of either strict sign for a fixed $c>1$. The cycle laws converge to zero and $A$ converges to the fair-sign law by policy evaluation. On a long constant-choice interval the weight of the old predecessor row tends to $1/c$. If that row converged, taking limits across such intervals would force its limit to equal both $\nu$ and $\delta_0$. The same grid works. All initial means can be realized on it.

Conversely, the table can converge and fail the fixed-point test for a specified priority. In the two-terminal-action **population** example initialize $A$ with positive mean and take steps $1/(n+2)$, starting at $n=0$. Its mean decreases strictly to zero without reaching it. The predecessor tends to $\nu$. Priority for $B$ at the limiting tie would instead give $\delta_0$.

## 4. The common three-state dynamics

The next examples have no optimal ties in the underlying MDP. Number states cyclically by $0,1,2$. At a state let $x_i$ be a positively rescaled difference of the two estimated action means. Write $s_i=1$ when $A$ is selected and $s_i=-1$ when $B$ is selected, so $s_i x_i=|x_i|$. A useful normalization is
$$
 x_{i,n+1}=x_{i,n}+\frac{-x_{i,n}-s_{i+1,n}+e_{i,n}+U_{i,n+1}}{n+1}.
 \tag{2}
$$
Start at a fixed positive integer $n_0$. The perturbations $e_{i,n}$ are bounded and tend to zero almost surely. The $U_{i,n+1}$ are bounded martingale differences. We also allow deterministic updates with no noise. Ties are resolved by a pure choice, for instance by fixed priority. In applications we absorb finite initial transients into the perturbations. For the random choice of an updated row in (2), condition **before** that choice, with the full greedy policy fixed. Row selection noise is included in $U$.

Set $z_n=nx_n$, $S(z)=\sum_i |z_i|$, and $M_n=\sum_{n_0\le j<n}U_{j+1}$. Then
$$
 \Delta z_{i,n}=-s_{i+1,n}+e_{i,n}+U_{i,n+1}. \tag{3}
$$
In a mixed pattern of signs, exactly one adjacent pair agrees. Consequently
$$
 S(z_{n+1})-S(z_n)
 \ge -\sum_i s_{i,n}s_{i+1,n}
       +\sum_i s_{i,n}(e_{i,n}+U_{i,n+1}),
 \qquad -\sum_i s_i s_{i+1}=1
 \tag{4}
$$
when the pattern is mixed. The last equality becomes $-3$ for unanimous signs. In the unperturbed synchronous population recursion a mixed pattern persists. The unique sign facing itself may switch, while each of the other two coordinates moves strictly in the direction of its own sign. These two cover both signs. Thus $S(z)$ grows by at least one per step starting from a mixed choice. This simple inequality by itself excludes damping to zero.

**A stronger discrete obstruction.** For $e=U=0$, a strictly mixed start (at least one positive and one negative coordinate) also precludes convergence for every common positive step $0<\alpha_n\le1$ with $\sum_n\alpha_n=\infty$, replacing $1/(n+1)$ in (2). At each step the two coordinates facing opposite signs are updated strictly into their chosen half-lines, and the absolute-value inequality now reads $S(x_{n+1})\ge(1-\alpha_n)S(x_n)+\alpha_n$. Thus the norm stays above or equal to $\min(S(x_0),1)>0$. Under convergence some coordinate would have a nonzero limit. Its predecessor would have a strictly opposite limit. For example if the successor is eventually positive and the predecessor has a nonnegative limit, the predecessor is eventually above $-1/2$ and decreases by at least $\alpha_n/2$ each step, an impossibility. Iterate around the odd cycle. If just the initial choices are mixed, with possible zeros in the starting vector, the first positive step produces a strictly mixed vector and the proof applies from then on. This proves nonconvergence for the population examples with invariant forms in Sections 5 and 6 for $N\ge2$, even when the periods on the integer clock differ. The polygon analysis below uses the harmonic choice.

### The polygon

The following lemma also covers sampled iterates. We give details because tracking a discontinuous vector field by appealing to a smooth ordinary differential equation could miss a solution that stays forever at the origin.

**Lemma 2.** For (2), almost surely there are only two possibilities. Either $x_n\to0$, or the cluster set is the polygon with six consecutive vertices
$$
 v,\ Cv,\ C^2v,\ldots,C^5v,\qquad
 v=(0,\varphi^{-2},-\varphi^{-1}),\quad
 C(a,b,c)=(-b,-c,-a).
 \tag{5}
$$
In the second case $S(x_n)\to1$. More precisely, every subsequence of the paths $x_{\lfloor n\exp(t)\rfloor}$ has a further subsequence converging on compact $t$ intervals to a phase translate of the same periodic motion, of period $6\log\varphi$.

**Proof, rescaling.** Almost surely $M_n=o(n)$ by bounded increments and the martingale maximal inequality or Azuma's inequality. Rescale the piecewise linear interpolation of $z$ to $y(u)=\lim_{k\to\infty}z(n_k u)/n_k$ on compact subsets of $[0,\infty)$ along a subsequence. Extend $z$ by its initial value before $n_0$. Such limits exist by bounded increments and a diagonal subsequence argument. They are Lipschitz, start at zero and satisfy
$$
 y_i'(u)=-\operatorname{sign} y_{i+1}(u)
                  \quad\text{where }y_{i+1}(u)\ne0
 \tag{6}
$$
almost everywhere. Indeed on a compact interval of strict sign the signs are eventually fixed and the cumulative perturbations divided by $n_k$ vanish. The same conclusion for local rescalings holds whenever the cumulative perturbations vanish on the rescaled intervals.

Here and below a vector is **strictly mixed** if it has some positive and some negative coordinate. On any small interval where one coordinate is strictly positive or negative, its predecessor is affine of slope $1$ or $-1$. Its predecessor in turn is piecewise affine with at most one break, and so on around the triangle. Thus zeros there are locally finite, and there are no intervals of indeterminacy off the origin. In a strictly mixed region $S(y)'=1$ almost everywhere. A strictly mixed solution stays strictly mixed forward. To see this, at a proposed first exit with nonzero vector, suppose there is a positive coordinate and all others are nonnegative. If exactly one is zero it has negative derivative from the left, so all three were positive just before exit. If two vanish, the predecessor of the positive one was positive just before exit, and the remaining coordinate was also positive by the same reasoning. Both conclusions contradict strict mixing on approach. Negate the argument for a negative coordinate. Exit at zero is excluded by $S(y)'=1$.

We record a stability fact for discrete paths. Fix any $\delta>0$. For a large start index $m$ put $H=S(z_m)>0$. Suppose
$$
 \max_i z_{i,m}\ge\delta H,\qquad \min_i z_{i,m}\le-\delta H .
$$
There are constants $H_0$ and $\epsilon>0$ depending only on $\delta$ and an increment bound, such that if $H\ge H_0$ and
$$
 \left\|\sum_{k=m}^{m+h-1}(e_k+U_{k+1})\right\|_\infty
            \le\epsilon(H+h)\qquad(h\ge0), \tag{7}
$$
then at every subsequent time $m+h$ the path is strictly mixed and $S(z_{m+h})\ge(H+h)/2$. This statement also holds if the sign is read from coordinates differing from $z$ by a fixed bounded amount, with $H_0,\epsilon$ allowed to depend on this bound.

Otherwise take counterexamples with $H\to\infty$, $\epsilon\downarrow0$ and first failure at $h$. Divide space and elapsed time by $H+h$. On the rescaled interval the cumulative errors converge uniformly to zero. Pass to a limit with initial norm $\rho=\lim H/(H+h)$ and terminal time $1-\rho$. If $\rho>0$ the solution starts strictly mixed and ends strictly mixed with norm one. If $\rho=0$, at every interior time $u>0$ the norm is at least $u/2$ and the vector has both a nonnegative and a nonpositive coordinate by first failure. Off the origin the isolated-zero argument implies strict mixing almost everywhere. The first-exit argument gives strict mixing at the endpoint as well, and integrating $S'=1$ gives terminal norm one. Both alternatives contradict failure. The bounded sign error disappears on this scale.

**Proof, identifying all limits.** A nonzero rescaled limit from zero must somewhere be strictly mixed. Otherwise, wherever the norm is positive, signs are unanimous almost everywhere and $S'=-3$, impossible on a component with zero left endpoint value. A strictly mixed point gives arbitrarily large starting indices with both signs of order the index. At these indices (7) holds eventually with any fixed $\epsilon>0$, since $M_n=o(n)$ and $e_n\to0$. The stability fact yields persistent strict mixing and $\liminf S(z_n)/n\ge1/2$ on the actual path. Thus either $x_n\to0$ or **every** limit path is nonzero for all $u>0$, strictly mixed there and has $S(y(u))=u$. This last inference again uses isolated zeros, the first-exit argument and integration.

For such a limit, take a switch and, after a cyclic permutation and possibly a global change of sign, write the vector there as $(0,a,-b)$, $a,b>0$. There cannot be two simultaneous zero coordinates by the first-exit argument. The switching time is $t=a+b$. Until the next switch the slopes are $(-1,1,1)$. After duration $b$ the vector is $(-b,a+b,0)$. The next duration after that is $a+b$, then $a+2b$, and so on. Switches must continue in both directions, with accumulation only at zero backwards. Indeed the coordinate with the same sign as its successor reaches zero in finite time, zeros are locally finite, and starting from zero a first open interval with fixed mixed signs would drive that agreeing coordinate in the wrong direction. The positive durations therefore obey the Fibonacci recurrence on a bi-infinite index set. Its second characteristic root is $-1/\varphi$, whose term would alternate and dominate backwards. Its coefficient vanishes. Hence $t/b=\varphi$, the next time is $\varphi t$, and the normalized switch vector is $v$ as in (5). The normalized next vector is $Cv$. Between switches $y(u)/u$ follows the joining segment, with the same parametrization in $\log u$ after the corresponding rotation. This proves the periodic-motion assertion and the entire cluster set assertion. Indeed one compact logarithmic interval of length $6\log\varphi$ contains every phase of any limit.

### Ruling out convergence to the origin under sampling

Here is an escape criterion for bounded increments in (3) with exact sign readout. It avoids a presumption that independent noise automatically rules out convergence at a discontinuity.

**Lemma 3.** Suppose that for every $K<\infty$ and arbitrarily large fixed $H$ there are a fixed $\delta>0$ independent of $H$, a finite number of steps $b$ and a probability $p>0$ (both may depend on $K,H$) with the following property. At sufficiently late times $m$ with $S(z_m)\le K$, a block of $b$ steps has conditional probability at least $p$ of ending with
$$
 S(z_{m+b})\ge H,\qquad
 \min_i z_{i,m+b}\le-\delta S(z_{m+b}),\quad
 \max_i z_{i,m+b}\ge\delta S(z_{m+b}).
 \tag{8}
$$
It suffices that this bound hold when predictable auxiliary conditions are met eventually almost surely. Then the polygon alternative holds almost surely.

**Proof.** Put $E=\{x_n\to0\}$. First show that on $E$, outside a null set, $S(z_m)\to\infty$. Given $K$, choose (7) for the $\delta$ in (8). For $H$ large enough, at the end of any prescribed finite block, the conditional probability that
$$
 \|M_{m+b+h}-M_{m+b}\|_\infty\le \epsilon(H+h)/2
 \quad\text{for every integer }h\ge0
$$
is at least $3/4$. Apply Azuma and sum over $h\ge1$ using $(H+h)^2/h\ge H+h$. The event $\sup_{j\ge m}\|e_j\|_\infty>\epsilon/2$ has conditional probability given the history at $m$ tending to zero almost surely. For this, bound the decreasing tail events by each fixed earlier one and apply convergence of conditional expectations to indicators in the limiting history. Thus, at late visits to the bounded set, conditional probability at least $p/2$ guarantees escape by (7)–(8). Conditional probabilities of $E$ tend to its indicator, so infinitely many such visits are impossible on $E$. Use integer $K$.

It remains to exclude sublinear divergence of $S(z_m)$ on $E$. This step matters because the previous argument only used bounded sets. Write $B$ for a uniform bound on each increment of $z$. For $D>0$ let $G_{m,D}$ be the event
$$
 \|M_{m+j}-M_m\|_\infty\le D+|j|^{3/4}
 \quad\text{for every integer }j\ge-\lfloor m/2\rfloor
$$
at late deterministic $m$. The probability of its complement tends to zero as $D\to\infty$, uniformly in such $m$. For negative $j$ apply the same forward bounded-difference inequality starting at $m+j$, then sum the two tails. No reverse martingale assumption is needed.

Fix $D$. On any path of $E$ as above, along any sequence $m\to\infty$ where $G_{m,D}$ holds, put $h_m=S(z_m)$. Then $h_m\to\infty$ and $h_m/m\to0$. Extract a local limit of
$$
 u\longmapsto z(m+h_m u)/h_m
$$
on compact subsets of the **whole real line**. It has norm one at zero and satisfies (6). A strictly mixed point anywhere in this limit gives (8)'s sign and size margins at indices $m+O(h_m)$. The centered bound in $G_{m,D}$ implies (7) there for all future times, since
$$
 \sup_{r\ge0}\frac{2D+O(h_m^{3/4})+O(r^{3/4})}{h_m+r}\longrightarrow0 .
$$
The perturbation averages also vanish. This contradicts $E$. The local limit is therefore never strictly mixed. At time zero all three coordinates must be strictly positive or all strictly negative. For example, one positive coordinate forces its predecessor to have slope $-1$ on a neighborhood and to remain nonnegative there. That predecessor must be strictly positive at the interior time, so repeat the argument once. Hence eventually at all such indices $m$ the actual coordinates have unanimous signs and magnitudes exceeding $B$. Otherwise a violating subsequence and the same compactness argument would contradict strict unanimity. Sending $D\to\infty$ shows that on $E$ the probability of a violation at deterministic $m$ tends to zero.

Let $d_m$ be the conditional drift of $S(z_m)$. It is bounded and equals $-3+o(1)$ at unanimous times with magnitudes exceeding $B$. Thus $\mathbb E[1_E d_m]\to-3\Pr(E)$. The sum of the centered norm increments divided by $n$ tends to zero in $L^2$ by orthogonality. Multiplying by $1_E$, taking expectations and telescoping gives
$$
 0=\lim_{n\to\infty}\mathbb E[1_E S(z_n)/n]=-3\Pr(E),
$$
where bounded increments justify the first equality. This proves the lemma.

### One-row population schedules

In population examples having $e=U=0$ in (2), we can also update rows serially, one visit per sweep, using current values and steps $1/(n+1)$ throughout sweep $n$. In the applications the reference row is already fixed or its update is placed **after** all active rows, as specified below. The successor sign used in a sweep may then read a value already changed by $O(1/n)$, a bounded sign-read error on the $z$ scale. The scalar input to each active row has the stated value for either sign, including if its successor just moved. Start with a fixed strictly mixed vector and take $n_0$ sufficiently large. The stability proof with bounded sign-read error and zero perturbation gives the same polygon. Intervening within-sweep differences vanish. All steps in this schedule satisfy the rowwise Robbins–Monro conditions.

## 5. Categorical control with clipping

**Theorem 4.** For every $0<\gamma<1$ and $M\ge2$, there is a three-state MDP on a uniform grid of $M+1$ points with a unique true optimal policy, no pure greedy categorical fixed point and the polygon (5) of normalized mean gaps. This holds for synchronous population steps from mixed starts, for a cyclic population schedule from suitable starts, and almost surely for synchronous independent transition samples or independent uniform one-row sampling with compensating steps. In the stochastic cases one can start at equality of all action means.

**Construction.** Use grid $0,1,\ldots,M$. At each state $i$,

* $B$ gives reward 1 and terminates,
* $A$ with probability $p$ gives $M-\gamma$ and moves to $i+1$, and otherwise terminates at zero.

Take the unique $p$ in $(1/M,1)$ satisfying
$$
 2(pM-1)=\gamma p(1-p),\qquad d=pM-1>0.
 \tag{9}
$$
The difference of the two sides increases strictly and changes sign. Always taking $A$ has value $p(M-\gamma)/(1-p\gamma)=1+d/(1-p\gamma)>1$. Thus $A$ is the unique optimal action everywhere. For a different equally spaced grid shift and scale all returns. With shift $b$ and spacing $h>0$ replace $R$ by $hR+b$ on termination and $hR+(1-\gamma)b$ otherwise.

The success branch of the projected $A$ backup sends grid point zero to a mixture on $M-1,M$ with mean $M-\gamma$ and sends every positive grid point to $M$. If the selected successor law has mass $u$ at zero the projected target has mean
$$
 p(M-\gamma u)
$$
and mass $1-p$ at zero. At a fixed point $B=\delta_1$. A successor playing $B$ thus makes the target mean $1+d$. A successor playing $A$ makes it $1-d$ by (9). A pure greedy fixed point would require each state to choose the opposite of its successor. This is impossible on a triangle. The argument uses strict inequalities and also excludes a pure fixed point for all nearby $p$ satisfying $pM>1>p(M-\gamma(1-p))$.

For population updates initialize $B$ correctly and give each $A$ row mass $1-p$ at zero and remaining mass on $M-1,M$. This is invariant. Both possible target laws belong to this interval of mixtures, so it is possible to initialize either sign strictly. For example their midpoint has mean 1. Normalize by $x_i=(\mathbb E\eta(i,A)-1)/d$. Equation (2) holds with $e=U=0$. The growth argument or the serial argument in Section 4 applies. This effect is caused by clipping. Even though the true action gap is positive, the backup can distinguish the zero mass of two successor laws in a way not determined by their means.

**Sampled updates.** Keep $B$ initialized correctly. At each site choose a transition by a fresh Bernoulli draw, rounding the pushed successor law as in [Rowland et al., Algorithm 2](https://arxiv.org/pdf/1802.08163v1#page=11). Use all rows with steps $1/(n+1)$, or pick one of the six rows uniformly and independently and use $6/(n+1)$ with $n_0\ge6$. The latter has the required per-row sums almost surely by independent selection and square summability, or by the law of large numbers and partial summation. Let $u_{i,n}$ be the mass of the $A$ row at zero. Its conditional drift after multiplying by $n+1$ is $1-p-u_{i,n}$. The noise is bounded, so $u_{i,n}\to1-p$ almost surely by unrolling the scalar average. Consequently (2) holds with
$$
 e_{i,n}=-\frac{\gamma p}d\,1_{\{s_{i+1,n}=1\}}
                       (u_{i+1,n}-(1-p)).
$$
The deviations from the conditional drift in (2) are bounded. Supplying one update for $A$ has an especially simple effect. The sample mean on success is at least $M-\gamma>1$, and failure gives zero. With $S(z_m)\le K$, force successes at site 0 and failures at sites 1 and 2 for a fixed number of rounds. In the one-row scheme specify a repeated sequence of visits to these rows with the same outcomes. Every such block has a positive probability independent of $m$. In the synchronous scheme the signed changes in the desired directions in (3) have lower bound $\min(M-\gamma-1,1)/d$. In the serial random scheme each selected row has six times this contribution and there is also a term $(1-6I_i)x_i$ in $\Delta z_i$, where $I_i$ is its selection indicator. On a fixed block from a bounded set this term is uniformly $o(1)$ as $m\to\infty$. Therefore the two opposite margins grow linearly in the block length with bounded total growth, proving (8). Lemma 3 gives the almost sure conclusion. The proof uses independent samples for the forced blocks and works with any fixed priority. It allows arbitrary initial categorical $A$ rows.

For example, take $M=2$, $p=8/15$, $\gamma=15/28$ and $d=1/15$. In this case only three probabilities per row are needed to reproduce the sampled phenomenon.

## 6. Population quantiles

**Theorem 5.** For every $N\ge2$ there is a three-state MDP with a unique true optimum, no pure greedy fixed point under midpoint quantile projection, and the same cycle (5) for law mixing and for averaging locations. This holds synchronously and with serial sweeps. No quantile ambiguity is used.

Take $B$ terminal at 1. Let $A$ give zero and terminate with probability $1-p$, or give $r=N-\gamma/2$ and move to $i+1$ with probability $p=1/(2N-1)$. Since $p(r+\gamma)<1$, the true optimum is $B$ at every state. Initialize $B$ exactly. Give an $A$ row mass $(N-1)/N$ at zero and mass $1/N$ at a positive location near $N$. In law mixing the last mass can spread over a positive interval. In location averaging it stays at one point.

The first $N-1$ levels are below $1-p$ and the last is above $1-p$. For the last level the required conditional quantile on success is
$$
 1-\frac{1}{2Np}=\frac{1}{2N}.
$$
Thus it reads zero from an $A$ successor and one from a $B$ successor. All these comparisons are strict. The projected $A$ mean is $1-\gamma/(2N)$ or $1+\gamma/(2N)$, respectively. The indicated forms of the laws are invariant under the two steps. Use $x_i=(\mathbb E\eta(i,A)-1)/(\gamma/(2N))$. We get (2) exactly, so mixed starts give the population result. For the fixed-point claim there is no need to assume invariance of the starting laws. At a fixed point the smallest location is nonnegative, since a negative minimum would have every target strictly above it. Therefore every $A$ row has exactly $N-1$ zero locations and one positive location and the same impossible requirement of opposite actions holds. The same minimum argument applies to bounded fixed laws since projection leaves them finitely supported.

For this finite example a conditionally unbiased random probability measure for the **projected population target** can be sampled if the model is available. For example, sample a single atom of the explicitly computed target. Sampling one environment transition and projecting just that conditional return law is a different operation. Neither is the quantile-regression update considered in Section 7.

### One quantile and the difference made by mixing measures

With a single location per row, maximizing the mean maximizes that scalar. For two scalar tables at maximum distance $h$, couple $(R,Y)$ in the two optimal backups. Their target variables differ by at most $\gamma h$. Their lower medians differ by at most $\gamma h$. This gives a contraction, hence convergence for population location averaging and bounded unbiased scalar targets, synchronously or asynchronously. The same reasoning works for a fixed level other than the median. This conclusion concerns **locations**.

In contrast, here is a cycle with one lower median if the formula in the question is read literally as averaging probability measures. This example uses a CDF threshold hit exactly. Let $K=3$, $L_0=4,L_1=5,L_2=6$. Initialize $A_i$ at $\delta_K$ and $B_i$ at $\delta_{L_i}$. The action $B_i$ pays 1 and terminates. The action $A_i$ terminates at 20 with probability $1/2$, and otherwise pays
$$
 r_i=1-\gamma(K+L_{i+1})/2
$$
and moves to $i+1$. The true optimal value of $A$ followed by stopping is greater than 1 at every state, so $A$ is uniquely optimal. At any finite time the initial atoms retain positive mass under steps $1/(n+1)$ with $n_0>0$. If the two row maxima at site $i+1$ are still $K,L_{i+1}$, the entire continuation branch lies below 20. The lower median of the backup is exactly its **largest** point, hence
$$
 1-d_i\quad\text{or}\quad 1+d_i,\qquad
 d_i=\gamma(L_{i+1}-K)/2>0,
$$
according as the successor chooses $A$ or $B$. Both are less than $K$. This proves the maxima invariant by induction. Normalizing the **difference of the two current means** by $d_i$ gives (2) with zero errors. The three initial coordinates $(K-L_i)/d_i$ are negative and have a unique largest value. Under unanimous negative signs all $z_i$ increase by one per step. Take $n_0$ large so the gap between the two largest scaled entries exceeds two. The path becomes strictly mixed and the polygon follows.

For a serial version, we give a separate initialization with the same maxima. Put an arbitrarily small fixed positive mass at each specified maximum and place the remaining mass to realize initial means $1$ in the $B$ rows and $1\pm d_i/2$ in the $A$ rows with mixed signs. Now $B$ means stay at one and the serial argument of Section 4 applies. These starts are measures. One can also use the original point starts with the following sweep order. Determine all three choices at the start for analysis and visit $A$ rows first, then $B$ rows. Such a sweep reads current values and changes any mean by at most a constant times $1/n$. Thus the sweep recursion for $z$ has bounded sign-read error and no other error. Up to the first switch neighborhood the three coordinates advance by one. The initial gaps are proportional to $n_0$. In the corresponding limit on this scale the leading coordinate crosses with velocity one while the other two are still strictly negative. A little after the crossing the signs have macroscopic opposite margins. Explicitly, on any bounded rescaled interval there is subsequential compactness as in Lemma 2, starting from $(K-L_i)/d_i$ in the rescaled $z$ variables. Up to the crossing all slopes must be one, and for a fixed short time after it the two lagging coordinates stay negative by the slope bound. The leader is then still forced upwards. This proves the margins for all sufficiently large $n_0$. Apply (7). A vanishing amount of mass can determine an entire projected target at a CDF boundary, despite uniqueness of the scalar fixed point.

## 7. Actual sampled quantile and quantile Huber gradients

The population construction alone does not settle what happens when a transition is sampled and quantile loss is differentiated. We give a separate construction. It uses continuous density near the fitted targets. Its oscillation does not require a jump in a population quantile at the fitted level.

**Theorem 6.** For any $N\ge2$, $0<\gamma<1$ and any fixed Huber width including zero, there is a three-state MDP with bounded rewards and unique optimal actions where tabular hard-greedy quantile semi-gradients have the polygon (5) almost surely. This holds for independent synchronous transition samples and for independent uniform single-row updates, with harmonic steps. The initialization can be taken nonnegative and equal across states, including a zero start.

Use the midpoints $\tau_j$. At row $(i,a)$ update each location $\theta_j$ by the step times the average of the following score over the selected successor locations, with $y$ the resulting one-step target,
$$
 g_{\tau,k}(y-\theta)=
 \begin{cases}
 \tau-1_{\{y<\theta\}} & k=0,\\
 \tau\min((y-\theta)_+/k,1)
 -(1-\tau)\min((\theta-y)_+/k,1)& k>0 .
 \end{cases}
 \tag{10}
$$
This is the negative derivative in the location variable of the loss in [Dabney et al., Eqs. (8)–(10)](https://arxiv.org/pdf/1710.10044v1#page=4), divided by $k$ for positive width, with a specified subgradient at zero for the pinball loss. The deterministic normalization is absorbed into the stepsize. A terminal sample uses its reward alone. A single uniformly sampled successor location instead of the average also works. We never sort the coordinates for the dynamics. The greedy score is the average of all $N$ coordinates, with the next-state action of Eq. (13). We take fresh transitions and do not differentiate through their targets.

### A way to match the restoring slopes

We first work in units in which $k$ is small. Define
$$
\begin{aligned}
 p&=2/(3N),\quad w=5\gamma,\quad
 \lambda=\frac{p(N-1)}{Nw},\quad h=\frac{N}{4(N-1)},\\
 b&=\frac{\gamma}{100N},\quad r=b/10,\quad 0\le k\le r/4,\\
 a_j&=jb\quad(1\le j<N),\qquad
 \bar a=\frac1{N-1}\sum_{j<N}a_j,\qquad
 B=10N,\quad D=B+N-1 .
\end{aligned}
$$
Here and below coordinate indices run from 1. The letters $A,B$ also label actions, with $B$ as a number referring to the last reference location. Set
$$
 d_j=(1-2\tau_j)k/2,\qquad
 u=D-\gamma(1/2+\bar a)-wh-d_N.
$$
If a target CDF $F$ has constant density $\lambda$ on the width-$k$ neighborhood of $\theta$, with no atom there, then
$$
 \mathbb E g_{\tau_j,k}(Y-\theta)=\tau_j-F(\theta)+\lambda d_j. \tag{11}
$$
Indeed the lost right triangle has area $\tau_j k\lambda/2$ and the restored left triangle has area $(1-\tau_j)k\lambda/2$. For $k=0$ this is the ordinary score at a continuity point.

At each state define the following reward laws.

* $B$ terminates. Its fitted centers are $a_j+1$ for $j<N$ and $B$ for $j=N$.
* $A$ terminates on a low component of **total probability** $1-p$. Its fitted low centers are $a_j$ for $j<N$. With remaining probability $p$ it moves to $i+1$ and earns an independent uniform reward on $[u,u+w]$.

For either set of terminal centers $c_j$, put density $\lambda$ on $[c_j-r,c_j+r]$ and set the total mass to the left of $c_j$ to $\tau_j+\lambda d_j$. Put the required preceding mass at zero for $A$ and at one for $B$, and fill each gap at its midpoint. For $A$ finish the total $1-p$ by an atom at $Nb$. For $B$ finish the total one by an atom at $1000N^2$. The masses here are unconditional. The construction is feasible. The patches are disjoint, $\lambda r<1/(1000N)$, $|d_j|\le r/8$, adjacent prescribed levels are separated by at least $1/N-\lambda r/4$, the first level is near $1/(2N)$ and the final spare masses before inserting the last half-patches are at least $5/(6N)-\lambda r/8$ for $A$ and $1/(2N)-\lambda r/8$ for $B$. In particular both first atoms and both last atoms have strictly positive mass. The high terminal atom of $B$ has mass greater than $1/(4N)$. Thus its true value exceeds $250N$. The immediate mean of $A$ is at most $Nb+p(D+5)$, less than 12. Since $p\gamma\le1/3$, stopping with $B$ is strictly optimal at every state.

Use steps $1/(\lambda(n+1))$ for a synchronous round and $6/(\lambda(n+1))$ on the one uniformly chosen row otherwise. Start the clock sufficiently late that steps are at most one. For any specified positive physical Huber width $\kappa$, choose $0<k\le r/4$ and multiply all quantities with reward units, including locations and steps for the normalized score, by $\kappa/k$. This preserves (10) at the new width. Converting to the derivative of the unnormalized Huber loss just divides the scaled step by $\kappa$. The offset of the harmonic clock can be enlarged to keep steps at most one under either convention. Use no rescaling when $\kappa=0$.

### Localization at the fitted coordinates

All iterates stay bounded. Starting nonnegative, the minimum is at least $-1$ since all low rewards are nonnegative and the uniform success reward exceeds $D-4$. A negative location has nonnegative score. If a common upper bound $C$ includes the initial coordinates and satisfies $\max R+\gamma C\le C-1$, then locations above $C-1$ cannot increase and others have increments at most one. This proves invariance with a finite $C$.

We use the following elementary scalar observation several times. Suppose a bounded recursion has increments $a_n(f_n+\xi_{n+1})$ with $a_n\to0$, $\sum a_n=\infty$, bounded drifts and convergent cumulative noise. If eventually $f_n\ge c>0$ whenever the value is below $l$, its liminf is at least $l$. Indeed staying below forever contradicts boundedness. After a downward crossing, its overshoot vanishes and the sum of the perturbations on any subsequent interval is uniformly small. There is a symmetric upper statement. This applies almost surely to our coordinates by centering the score, including row selection, and using square summability of the steps.

For the reference locations and all low locations, (11) gives drift $\lambda(c_j-\theta_j)$ on the half-patches. All $A$ success targets are far above the low patches. By monotonicity of the score in $\theta$ for every fixed sample, the drift points inward with a uniform margin outside each smaller neighborhood, regardless of the other coordinates. This proves convergence of all those locations to their stated centers.

Write $T_i=\theta_{i,A,N}$. If $T_i<D-5$, all success targets exceed it by more than $k$ (use $u\ge D-3.01$ and the lower bound $-1$). Even if all other samples contribute the most negative score, the expected score is at least $p-1/(2N)>0$. Therefore eventually all $T_i\ge D-6$. Now throughout the strip
$$
 |T_i-D|\le 3\gamma/5
$$
each high successor target lies strictly above the width-$k$ neighborhood and each low successor success interval covers that neighborhood. To verify the latter, the low coordinates are eventually within $b$ of their centers. At the strip endpoints the distance from $T_i$ to the lower end of a low-success interval ranges between
$$
 wh-(1.1+0.02)\gamma-|d_N|
 \quad\text{and}\quad
 wh+(1.1+0.02)\gamma+|d_N|.
$$
Use $1.25\gamma\le wh\le2.5\gamma$ and $w=5\gamma$. High continuation locations are eventually at least $\min(B-1,D-6)\ge15$. There is thus full density $\lambda$ near $T_i$ from the $N-1$ low intervals regardless of the selected action.

Let $\ell$ be the average low location of that chosen action at $i+1$. On the strip the target CDF is $1-p+\lambda(T_i-u-\gamma\ell)$. Since $\lambda wh=p-1/(2N)$, (11) gives the high drift
$$
 \lambda\big[D-T_i+\gamma(\ell-\bar a-1/2)\big]. \tag{12}
$$
Here $\ell=\bar a+(1-s_{i+1})/2+o(1)$ uniformly in the greedy choice. At distances $11\gamma/20$ from the center on either side, the drift points inward with a fixed positive margin for all sufficiently late times. Monotonicity extends these bounds beyond the test points. The scalar observation shows that all $T_i$ eventually stay in the strip, and (12) then applies forever. These comparisons hold for each possible successor action separately. No continuity of the policy as a function of the parameters was used.

### The action gap closes the recursion

Define
$$
 x_i=\frac{\sum_{j=1}^N\theta_{i,A,j}-\sum_{j=1}^N\theta_{i,B,j}}{\gamma/2}.
$$
This has exactly the sign used by greedy control. The reference sum is centered at $\sum_{j<N}a_j+D$. Sum the affine drifts for every location, using (12) for the top location of $A$. After division by $\lambda$ and by $\gamma/2$, the drift is $-x_i-s_{i+1}+o(1)$. Crucially, the mean gap itself has this drift, with no separate approximation of a discontinuous selector. Centering the bounded update gives (2).

For (8), at late visits to $S(z_m)\le K$, force every $A$ sample at site 0 to be a success with reward near the upper end of its interval and every $B$ sample there to equal its **first** atom. In the other two states choose the first atom for $A$ and the last atom for $B$. These events have positive probabilities. At the reference and low coordinates the prescribed observations lie strictly beyond the width-$k$ neighborhoods, with a fixed margin. For the high coordinate, even the smallest continuation on a success near the upper endpoint gives a target above the strip, and a low terminal sample is far below it. Thus every score has its saturated sign and magnitudes at least $1/(2N)$. The sums per selected row have magnitude at least $1/2$. For the random single-row scheme force repeated complete sweeps as well. On a fixed finite block all coordinates move by $o(1)$ as $m\to\infty$. The extra $x_i$ term in the identity $\Delta(nx_i)=x_i+(n+1)\Delta x_i$ is also $o(1)$ on that block from the bounded set. Consequently a sufficiently long fixed block reaches (8) with a uniform fraction of each required sign and a positive conditional probability. This proves the theorem by Lemma 3.

## 8. A sharp point-convergence theorem for sampled quantiles

The role of greedy selection can be made precise. For one quantile the selected successor location is a scalar maximum and is continuous even when the action changes. The following result also strengthens the pointwise conclusion available for policy evaluation when we impose square summability.

For a target variable $Y$ and level $\tau$, write $[l,u]$ for the closed interval of solutions. For pinball loss it is
$$
 \{q:\Pr(Y<q)\le\tau\le\Pr(Y\le q)\}.
$$
For positive Huber width it is the zero interval of the expected score (10). Both intervals are nonempty and compact for a proper real random variable. For pinball loss they can include an entire CDF gap. Taking the lower endpoint everywhere is one convention.

**Theorem 7.** Consider the following two cases of the sampled score algorithm.

* A fixed policy, any number of coordinates, with successor location obtained by sampling its coordinate uniformly or averaging the scores over those coordinates.
* Hard-greedy control with a single coordinate, where the successor location is the maximum.

In either case, every coordinate converges almost surely to **one random point** of the joint solution set. This holds for arbitrary predictable asynchronous coordinate steps with infinite sums and finite squared sums in each coordinate. No lower bound on relative visit frequencies, density at a quantile, or uniqueness of a fitted coordinate is needed. For this statement about the algorithm, rewards can even have arbitrary proper real laws. This last extension does not assign a finite expected-return objective to an MDP without means.

Conversely for deterministic nonnegative steps tending to zero with infinite sum, square summability is necessary for a universal such point guarantee. It is already necessary for one terminal row with two bounded rewards.

[Rowland et al., Theorem 8](https://jmlr.org/papers/volume25/23-0154/23-0154.pdf#page=18) give almost sure convergence **to a set** for synchronous policy evaluation with pinball loss under $\sum_n\alpha_n=\infty$ and $\alpha_n=o(1/\log n)$. This allows nonsquare-summable steps. Conversely, a sparse sequence of spikes can be square summable without this pointwise decay. The distinction matters on a flat part of a CDF. The example below can use steps satisfying their hypotheses.

### Proof of point convergence

In both cases the target for coordinate $i$ at parameter $\theta$ has a representation $Y_i(\theta)$ on common randomness. It is coordinatewise nondecreasing with
$$
 |Y_i(\theta)-Y_i(\xi)|\le\gamma\|\theta-\xi\|_\infty.
$$
So both endpoint maps $l_i(\theta),u_i(\theta)$ are nondecreasing and $\gamma$-Lipschitz in maximum norm. To see this, order of two target variables orders their CDF quantile endpoints, and for Huber it orders their expected scores at every test location. Translating a variable translates both endpoints. Apply these two facts to the common coupling. Irrespective of the choice of a pinball subgradient at equality, the expected score at a trial location $q$ is nonpositive for $q>l_i(\theta)$ and nonnegative for $q<u_i(\theta)$. It is strictly positive below $l_i(\theta)$ and strictly negative above $u_i(\theta)$.

Center the sampled scores. The cumulative weighted martingale noise converges in each coordinate since scores are bounded. We first justify boundedness even for heavy tails. Choose a finite $R$ so that $\Pr(|R_{\rm sample}|>R)$ on every row is less than half the minimum of $\tau_i$ and $1-\tau_i$ over coordinates. On a late tail all steps are below $1/4$ and all cumulative martingale increments on every subinterval have magnitude below $1/4$. Take a finite path-dependent barrier $C$ exceeding the absolute values at the start of that tail by at least two and such that
$$
 (1-\gamma)C>R+k+2.
$$
While the vector stays in the box of radius $C$, the drift of a coordinate above $C-1$ is negative, by saturation on the high-probability reward event. Below $1-C$ it is positive. A first exit is impossible. At the last crossing into a unit boundary strip, the overshoot beyond its inner edge is at most $1/4$, and subsequent outward motion while inside the strip is at most another $1/4$ by the drift sign and cumulative noise bound.

Let $a_i=\liminf\theta_{i,n}$ and $b_i=\limsup\theta_{i,n}$. On any coordinate with $a_i<b_i$ we claim
$$
 b_i\le l_i(b),\qquad a_i\ge u_i(a). \tag{13}
$$
If the first inequality failed, choose a threshold strictly between $\max(a_i,l_i(b))$ and $b_i$. Eventually all inputs are below $b+\epsilon\mathbf 1$ for any fixed $\epsilon>0$. For small $\epsilon$, above the threshold the conditional drift is nonpositive forever. Infinitely many excursions from below to a fixed distance above the threshold are impossible by vanishing steps and the Cauchy property of the accumulated noise. The second inequality follows by descending excursions. Thus for a coordinate of maximal positive oscillation,
$$
 0<\|b-a\|_\infty=b_i-a_i
 \le l_i(b)-u_i(a)\le l_i(b)-l_i(a)
 \le\gamma\|b-a\|_\infty .
$$
This contradiction proves point convergence. Observe that the **inner** endpoints in (13) are essential. Bounds using the two outer endpoints alone would leave a nonzero slack equal to a quantile gap.

At the limit $\theta$, every coordinate belongs to its solution interval. Otherwise the conditional drift there eventually has a fixed sign bounded away from zero. For example below the lower endpoint compare the targets to $Y_i(\theta)-\gamma\epsilon$ and the locations to $\theta_i+\epsilon$, taking $\epsilon$ small enough to retain the strict inequality. Even the smaller pinball score at equality has strictly positive expectation in that comparison. The divergent sum of steps contradicts convergence. This argument, and the oscillation proof, apply on any event on which a fixed successor policy is used eventually, by continuing with the original convergent noise series.

### Necessity and selection

Let the two terminal rewards be $0$ and $J>2k$ with probabilities $\tau$ and $1-\tau$. Track the coordinate at level $\tau$. For $\theta$ in the interior of $[k,J-k]$ the scores are exactly $\xi=\tau-1_{\{Y=0\}}$. Below $J-k$ the actual score is at least $\xi$, and above $k$ it is at most $\xi$. These statements suffice with strict comparisons, including when $k=0$. For independent draws and deterministic bounded steps $\alpha_n$ with $\sum\alpha_n^2=\infty$ the sums $\sum_{j<n}\alpha_j\xi_j$ have limsup $+\infty$ and liminf $-\infty$ almost surely. For instance, divide into successive finite blocks whose standard deviations exceed $m$ times one plus the sum of all earlier absolute step bounds in block number $m$. Each block sum divided by its standard deviation tends in law to a standard normal by the bounded triangular-array central limit theorem. Both signs beyond one standard deviation occur infinitely often by independence. Neither eventual confinement below $J-k$ by a positive margin nor eventual confinement above $k$ by a positive margin is possible. Therefore the locations cannot converge. The choice $\alpha_n=1/\sqrt{n+1}$ illustrates the boundary.

Conversely, even under square summability the random point need not be the lower endpoint. Initialize in the middle of a nontrivial gap. With a sufficiently small positive multiple of the harmonic steps, the probability that all partial weighted sums of $\xi_j$ stay within a quarter of the gap exceeds $1/2$ by the martingale maximal inequality. On this event the trajectory stays strictly inside the solution interval and converges there. The limit for pinball loss solves the quantile inclusion but need not solve the map choosing the lower inverse CDF. With unique target quantiles at the limiting table the two meanings coincide.

### A sufficient test for control with several coordinates

There is also a way to certify stabilization for a given MDP, even if the greedy selector is initially unstable. For bounded rewards begin with all actions admissible in each state. For a current nonempty family of survivors let $\mathcal P$ be the product of their pure choices. Form the two maps
$$
 L_i(\theta)=\min_{\pi\in\mathcal P}l_i^\pi(\theta),
 \qquad U_i(\theta)=\max_{\pi\in\mathcal P}u_i^\pi(\theta).
$$
They are monotone contractions. Compute their fixed vectors $v,w$, respectively. If an action's mean of $w$ coordinates is strictly below another surviving action's mean of $v$ coordinates at the same state, discard it. Repeat until the survivor sets stop changing. Only certified strict inequalities are needed. Finite-accuracy bounds can be used by retaining unresolved comparisons.

Indeed, if actions outside the current family are selected only finitely often, the coordinatewise lower and upper limits obey $a\ge L(a)$, $b\le U(b)$. For the first inequality, a threshold strictly below $L_i(a)$ sees uniformly positive drift at or below it eventually by the same strict comparison used above, uniformly over the finite choices. Use the scalar observation of Section 7. The other inequality is symmetric. Iterating the monotone contractions gives $a\ge v$ and $b\le w$. This proves every deletion by induction. If each state is reduced to a singleton, Theorem 7 gives point convergence, with the strict mean ordering certifying greedy consistency against the eliminated actions. The test need not succeed. Theorem 6 shows why a hypothesis beyond uniqueness of the ordinary optimal policy is needed.

## 9. What the mixture of laws remembers

For population projection, the way the rows are interleaved matters even in a problem with **one action per state**. We give a positive result and matching obstructions. They concern precisely the convex combination of measures in the question.

**Theorem 8.** Fix a stationary successor policy. Under population quantile projection and a **common** step at each round, every projected target location converges and the law table has a point limit. One only needs steps in $[0,1]$ with divergent sum. At the limit every location is a valid quantile of its corresponding unprojected backup. The point need not use the lower endpoint. With row-dependent steps, even allowing differences decreasing exponentially fast, the law table can fail to converge. A serial schedule with one harmonic update per row in every sweep can also fail.

**Proof for common steps.** Write $T$ for unprojected policy evaluation and $U_n=T\eta_n$. Write $q_n$ for all midpoint locations of $U_n$ and $\mu(q)$ for the rowwise uniform laws on those coordinates. The same-step condition gives exactly
$$
 U_{n+1}=(1-\alpha_n)U_n+\alpha_n V_n,\qquad
 V_n=T\mu(q_n).
$$
Affine dependence includes terminal rewards. Couple the same transition, action and index at two times. This gives $W_\infty(V_{i,n},V_{i,m})\le\gamma\|q_n-q_m\|_\infty$. On a common compact interval put
$$
 D=\lim_{k\to\infty}\sup_{n,m\ge k}\|q_n-q_m\|_\infty.
$$
If $D>0$, one coordinate has limsup minus liminf equal to $D$, by finiteness. Choose thresholds $a<b$ strictly between these limits with $b-a>\gamma D$. Write $\tau$ for its level, and $F_n,G_n$ for the corresponding CDFs of $U_n,V_n$. For sufficiently late $n,m$,
$$
 G_n(a)\le G_m(b). \tag{14}
$$
We must have $F_n(a)\ge\tau$ and $F_m(b)<\tau$ each infinitely often. If any sufficiently late $G_m(b)<\tau$, inequality (14) bounds **all** late $G_n(a)$ away from $\tau$ on the low side. Then averaging precludes $F_n(a)\ge\tau$ infinitely often. Otherwise all late $G_m(b)\ge\tau$. The first late time with $F_n(a)\ge\tau$ makes $F_n(b)\ge\tau$, which now persists forever. Both alternatives are impossible. Thus $D=0$.

Averaging the converging projected targets gives $\eta_n\to\mu(q_\infty)$. The target laws $U_n$ converge weakly to $T\mu(q_\infty)$ by the $W_1$ contraction. The inequalities defining the quantile interval pass to this limit by testing fixed open lower and upper half-lines strictly to either side of the limiting coordinate, then taking monotone limits. This proves Theorem 8's positive part. The proof also applies after action stabilization. It makes no assertion of continuity of the lower inverse CDF under weak convergence.

### A three-row counterexample for every resolution

Let $u$ terminate at zero, $v$ terminate at one. Initialize $u$ at $\delta_1$ and $v$ at $\delta_0$. The root moves to each of them with probability $1/(2N)$ at reward zero, and otherwise terminates at 2. All rows have one action. Write $w_u,w_v$ for the residual weights of the initial laws. The zero mass in the unprojected root target is
$$
 \frac{1-w_u+w_v}{2N}.
$$
The first quantile is zero for $w_u\le w_v$ and $\gamma$ for $w_u>w_v$. All other quantiles are 2. Thus a comparison of two vanishing weights determines the full first atom.

In sweep number $j$ give each row exactly one update with step $1/(j+1)$, $j=1,2,\ldots$. At the start of every sweep both residual weights equal $1/j$. The order $u,\text{root},v$ gives first location zero. The order $v,\text{root},u$ gives first location $\gamma$. An arbitrary prescribed binary sequence can be supplied to the root. Alternating blocks of lengths dominating all previous lengths makes the root law diverge in the sense of nonconvergence. In particular fixed-factor oversampling or starving a row is unnecessary.

With simultaneous updates, specify residuals after $n$ rounds as $w_v(n)=1/(n+1)$, $w_u(n)=(1+\epsilon_n)/(n+1)$, where $\epsilon_0=0$ and $\epsilon_n=\pm 2^{-n-4}$ for $n\ge1$. Implement each by the step $1-w(n+1)/w(n)$. These are positive, differ by $O(2^{-n})$ and satisfy the Robbins–Monro conditions. Indeed $(n+1)(|\epsilon_{n+1}|+|\epsilon_n|)<1-|\epsilon_n|$, so both residuals decrease. Again choose the signs in dominant blocks and use ordinary harmonic averaging at the root.

Finally with common steps $1/(n+2)$, initialize $v$ correctly at $\delta_1$ instead. The zero mass is strictly below $1/(2N)$ at every finite time but tends to $1/(2N)$. The root's limiting first location is $\gamma$ whereas the lower inverse CDF at the limit is zero. The point satisfies the quantile inclusion as asserted. Even a fixed policy and truthful convergence of all rows need not yield the specified endpoint.

## 10. What can be certified from an ordinary action gap?

For bounded rewards choose a common interval of length $J$ containing the initialized returns and invariant under one-step return maps. For hard control with population midpoint projection, both law mixing and location averaging have a useful sufficient condition. If the ordinary optimal policy is unique and every competing gap is strictly larger than
$$
 \frac{J}{N(1-\gamma)}, \tag{15}
$$
then the greedy actions stabilize on that policy under arbitrary per-row Robbins–Monro steps (common within a row). For each target law, the midpoint rule for its monotone inverse CDF has mean error at most $J/(2N)$. Indeed on each of $N$ equal intervals the two halves contribute errors of opposite sign, each bounded by its length times the variation on that interval. Sum the variations. Either update therefore gives mean errors from $Q^*$ with limiting maximum at most $J/(2N(1-\gamma))$ by the scalar unrolling argument of Section 2. This proves stabilization. For location averaging it implies convergence to the lower-quantile evaluation fixed point by the maximum-norm contraction for location vectors. For law mixing with common steps apply Theorem 8. Endpoint selection still matters.

For a clipped categorical grid with true optimal action gaps, a related test replaces $J/(2N)$ by the uniform bound on the expected absolute amount clipped from a target. A conservative computable bound is
$$
 h=\max_{s,a}\mathbb E\left[\max_{z\in\{z_{\min},z_{\max}\}}
 \big|R+\gamma z-\operatorname{clip}(R+\gamma z)\big|\right],
$$
using continuation zero on terminal transitions. Convexity in $z$ bounds all successor laws. If every competing gap exceeds $2h/(1-\gamma)$, stochastic and population categorical updates stabilize on the true optimum and converge to its projected table by Theorem 1. The example in Section 5 exploits the failure of a gap-only test that ignores the size of the clipping error.

The two gap tests are sufficient. Neither is a necessity claim, and (15) is not a claim about stochastic loss gradients. For those gradients, the survivor test in Section 8 uses conditional score intervals. All cycle and point-limit results concern the tabular updates stated here. Their stochastic and asymptotic proofs are mathematical arguments. The scope audit specifies which finite statements are also checked in Lean.
