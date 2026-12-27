# A uniform error exponent for Gaussian best-arm identification

## 1. The two orders of limits

A learner has $T$ pulls of $K$ independent unit-variance Gaussian arms and recommends one label. For means $\mu$ with a unique winner $*$ write
\[
 \Delta_i=\mu_*-\mu_i,\quad
 H=\sum_{i\ne *}\Delta_i^{-2},\qquad
 g(T,\mu)=\frac{H}{T}\log\frac1{\Pr_\mu(\mathrm{error})}.
\]
The procedures can depend on $T$, may randomize, and never see the parameters. Denote the two rates in [Komiyama, Tsuchiya and Honda, §5, final item](https://arxiv.org/pdf/2206.04646v1#page=10) by
\[
 U_K=\sup_A\liminf_T\inf_\mu g_A(T,\mu),\qquad
 R_K=\sup_A\inf_\mu\liminf_T g_A(T,\mu).
\]
Thus $U_K\le R_K$. Let $U_{K,B},R_{K,B}$ restrict both sides to at most $B$ batches. Within a batch all pull counts are specified before seeing any responses in that batch. Batch sizes can depend on all earlier responses.

**Theorem 1.** The following statements hold.

1. $U_3=R_3=7/64$. More precisely, for every $T\ge3$ there exists a single learner satisfying, at all instances,
\[
 \Pr_\mu(\mathrm{error})\le
 \frac{199}{200}\exp\left(-\frac{7(T-2)}{64 H}\right).
 \tag{1}
\]
One explicit implementation at $T=16m+2$, $m\ge1$, uses a pilot of $2m$ pulls per arm and then $5m+1$ pairs of pulls. A label left out of a pair can return immediately.
2. As $K\to\infty$,
\[
                  U_K\sim R_K\sim\frac1{2\log K}.
 \tag{2}
\]
In particular this is a leading-constant result with the worst case taken separately at each budget. It includes arbitrarily small values of $T/H$.
3. For each fixed positive $B$ define $d_0=0$, $d_1=1$, $d_b=1+d_{b-1}+d_{b-2}$ for $b\ge2$. Then
\[
       U_{K,B}=\Theta_B(K^{-1/B}),\qquad
       R_{K,B}=\Theta_B(K^{-1/d_B}).
 \tag{3}
\]
For example at three batches the powers are $-1/3$ and $-1/4$. Thus for each fixed $B\ge3$, interchange fails for all sufficiently large $K$ in the $B$-batch class. The constants in (3) may depend on $B$.
4. Even with unrestricted recommendations, two batches have $R_{K,2}<R_K$ for every $K\ge3$.

The proof leaves the exact unrestricted interchange question for individual $K\ge4$ open. Section 2 gives a finite-budget test for this remaining question. Sections 3–6 prove (1), §§7–9 give the uniform construction for (2), §§10–11 prove (3), and §12 proves the strict two-batch gap. Section 13 records the finite numerical bounds used in the proof.

**Comparison.** [Khair and Komiyama, Theorem 1](https://arxiv.org/pdf/2610.22051v1#page=5) already give the pointwise upper bounds needed for (1) and (2). Their Theorem 3 and Corollary 5 give a finite-budget bound with a prefactor and a pointwise approximation ratio. [Komiyama, Jang and Honda, Theorem 2](https://arxiv.org/pdf/2510.23199v3#page=6) compare the pointwise rate to the one-shot game. A multibatch game and delayed tracking are in [Komiyama, Tsuchiya and Honda, Theorem 7](https://proceedings.neurips.cc/paper_files/paper/2022/file/43c18853329c7504996b255252b6cb1f-Paper-Conference.pdf#page=7). We use the earlier exact pointwise evaluation in [FRL-836, §9](https://github.com/synth-laboratories/rl/blob/b0cc4012f26430a2b27ea0a80d414621380a7ccd/solutions/FRL-836/v1/manuscript.md) for §12. That work also supplies the underlying top-rank rule at three arms and the transfer between Gaussian grids. The new issue in (1) is its probability at every signal scale. An exponent proved with a fixed factor greater than one need not give any positive uniform rate by itself.

## 2. A finite-budget characterization

Write $u_n$ for the optimum of $\inf_\mu g(n,\mu)$ over $n$-pull policies. For all $n\ge K$,
\[
             u_n\le U_K\le\frac{n}{n-K+1}u_n .
 \tag{4}
\]
In particular the budget limit exists. A strict loss $U_K<R_K$ is equivalent to a finite obstruction. For some $n$, on some finite list of instances and for some probability vector on that list, the minimum weighted error strictly exceeds the same weighted average of
\[
                 \exp(-(n-K+1)R_K/H).
 \tag{5}
\]
One can use rational means and weights. This characterizes a loss without having to exhibit one fixed hard instance across all budgets.

Here are details. At a fixed horizon the vectors of error probabilities form a compact convex set for pointwise convergence. Use the zero-mean Gaussian law on a full array of $n$ potential observations per label. For each history of actions keep the conditional seed mass, as a function of the array, which follows that history. Include the terminal recommendation branches. Each mass lies between zero and one, is measurable in just the already observed coordinates at the corresponding decision, and the children sum to the parent, starting with unit mass. These conditions are weak-star closed in the finite product of unit balls of $L^\infty$. For measurability use the adjoint of conditional expectation. The masses give a policy by conditional ratios, with arbitrary decisions at zero mass. Expectations at other means test against integrable likelihoods. This proves compactness and convexity, as well as attainment of the closed inequality constraints at the supremum. Every fixed policy has continuous error on each open winner region by total variation continuity of the full array.

A Gaussian tape in real time has independent increments of law $\mathcal N(\mu_i s,s)$ over length $s$. When simulating requests, acquire unit ticks up to the ceiling of each label's cumulative requested length and split each acquired increment by an independent Gaussian bridge as needed. Conditional on the unit increment the bridge law is drift-free. The simulated learner sees only the requested prefix. If total requested time is $D$, the number of acquired ticks is less than $D+K$ pathwise. The same construction works with unused observations and adaptive requests. Dividing each length-$s$ increment by $\sqrt s$ gives an observation with mean $\sqrt s\,\mu_i$ and unit variance.

Repeat any $n$-pull policy with $\lfloor T/n\rfloor$ real pulls per request and apply the scale change $H(\sqrt s\,\mu)=H(\mu)/s$. This proves the left inequality. Conversely simulate a $T$-pull policy using virtual lengths $(n-K+1)/T$ on unit tapes with budget $n$. This proves $n u_n\ge(n-K+1)u_T$ and hence (4), since one can select an optimizer separately at every budget. By (4) a loss is equivalent to infeasibility of (5) at some $n$. Compactness gives finitely many constraints, and separation against the lower orthant of allowable error vectors gives nonnegative weights with strict slack. Use continuity and the uniform total variation bound by the full array for rational approximations. Conversely such a witness gives strict loss by attainment. On any finite list the minimum weighted error is the ordinary Bayesian finite-horizon recursion integrating each possible next Gaussian observation and taking the best action. This does not require a compact parameter domain.

There is also an integer upper bound at fixed $n$. Put
\[
 D_j(w)=\inf_{\substack{g_1,\ldots,g_{j-1}>0,\ \sum g_i^{-2}\le1\\y\in\mathbb R}}
 \left[w_j y^2+\sum_{i<j}w_i(y-g_i)^2\right].
\]
Then
\[
       u_n\le \frac1{2n}
       \max_{\substack{w_i\in\mathbb Z_{\ge0}\\\sum w_i=n}}
            \min_{2\le j\le K}D_j(w).
 \tag{6}
\]
Indeed take an optimal policy with positive rate, the zero-rate case being immediate. At baselines $0,-M,-M^3,\ldots,-M^K$ its first-label recommendation probability goes to one. Pass to a subsequence where one fixed count vector with that recommendation has probability bounded away from zero. Intersect with all centered potential observations bounded by $\sqrt M$ in absolute value. For each $j$, put $a=M^{j+1/2}$ and move the first $j$ means to $a(y-g_i)$ for $i<j$ and $ay$ at $j$, leaving all others alone. This event is now an error. On it, twice the negative log likelihood ratio divided by $a^2$ converges uniformly to the displayed quadratic since the earlier baseline means are $o(a)$, including the baseline at $j$. The new $a^2H$ tends to $\sum g_i^{-2}\le1$. Integrating and using the rate guarantee proves (6).

For $K=3$ the pair constraint gives $D_2\le(w_1+w_2)/4$, with equality only at a balanced pair if the sum is positive. Taking $g_1=g_2=\sqrt2$, $y=7\sqrt2/8$ gives $D_3\le(w_1+w_2+49 w_3)/32$. The minimum can reach $7n/32$ only at $(7n/16,7n/16,n/8)$. Thus $u_n<7/64$ if $16$ does not divide $n$. The pointwise bound $R_3\le7/64$ uses the cited pointwise information theorem, or the same hierarchy with expected proportions after taking the budget limit first.

## 3. The three-arm rule and its error events

Normalize time to $P=32/7$ and put $q=4/7$, $L=2-q$. First sample all three labels to time $q$. Take $n+1$ rounds with $\delta=L/n$, for any positive integer $n$. Leave out a label of smallest current empirical mean and sample the other two for length $\delta$ each. Freeze any empirical mean at count $2$ once it gets there, ignoring any extra draw on that tape. Return a largest final empirical mean. Use a fixed tie order. The total cost is $P+2\delta$. The extra round ensures a comparison at the required **pre-round** counts.

Let $d,e>0$ be the two gaps and put
\[
             r=\frac1{2H},\qquad d+e\ge4\sqrt r .
\]
The inequality follows by convexity of inverse squares. We prove the probability bound
\[
            \Pr(\mathrm{error})\le (199/200)e^{-r}
 \tag{7}
\]
at these normalized times. To obtain (1), scale all lengths by any $s<(T-2)/P$, $s>0$, and choose $n$ large enough that $s(P+2\delta)<T-2$. The grid construction of §2 uses at most $T$ pulls, and (7) applies at means $\sqrt s\,\mu$. Take the limit by compactness in §2. For the explicit integer version use $n=5m$ and $s=7m/2$ with no simulation overhead. These conclusions and the pointwise upper bound prove the first part of the theorem.

Subtract the best mean. For prefixes of lengths $v$ write the three empirical means as
\[
             -W(1/v),\qquad X(1/v)-d,\qquad Y(1/v)-e ,
\]
with independent standard Brownian motions $W,X,Y$. This representation on the whole array of potential prefixes follows from the Gaussian covariance $1/\max(v,v')$. The time parameter in this representation runs **backwards**. Put $a=1/q=7/4$, $b=1/2$, $C=W(b)$, $M=\sup_{b\le t\le a}W(t)$. We use the reflection principle and write $\Phi,\phi,Q=1-\Phi$ for the standard normal distribution function, density and upper tail.

Call a label omitted if it is left out in at least one round. The minimum of the three scores never increases since a minimizer is left in place. Consequently all scores at any earlier round were at least the omitted score at the current round. We use three implications.

* If the best label is omitted, then
\[
                   M+\min(X(a)-d,Y(a)-e)\ge0 .
 \tag{8}
\]
* If the best label is never omitted and the first rival wins, then either $C+X(b)\ge d$, or $X$ reaches $d-C$ from below in $[b,a]$ and at that time or later in Brownian time is at most $Y(a)+d-e$. In fact a winner beating the best without beating it at count $2$ must have been omitted. At an omission its score was at most the other rival's pilot score. The terminal comparison uses a weakly larger count. Interchange the rivals for the other output.
* Suppose the best is omitted, its final count is $q+s$, and the first rival wins. Here $s\in\{0,\delta,\ldots,L\}$. Both rivals have been sampled to at least $2-s$ **before** the last omission of the best. Indeed there are $n+1-s/\delta$ such omissions. Both rivals have been selected at each of the earlier ones. At any grid count $v\in[q,2-s]$ the second rival's score was therefore at least that last omitted score. In particular
\[
             M+Y(1/v)\ge e,\qquad
             W(1/(q+s))+\sup_{b\le t\le1/(2-s)}X(t)\ge d.
 \tag{9}
\]
The first comparison also holds for the other rival with its own gap. The second uses the actual terminal comparison. All prefix assertions hold with the cap because the maximum pre-round number of selections after the pilot is $n$.

These are pathwise statements. No Brownian motion in the following bounds is conditioned on a data-dependent allocation.

## 4. Small signals

Suppose $r\le7/10$. On the event
\[
 \sup_{[b,a]} X<d-C,\qquad \sup_{[b,a]}Y<e-C
\]
the best label wins unless it is omitted. Conditional on $C$, the probability of this event is bounded below by $F(d-C)F(e-C)$ where $F(x)=\max(0,2\Phi(x/\sqrt a)-1)$. We have enlarged the time interval for each supremum to $[0,a]$.

For an error on this event, (8) forces both terminal Brownian values at $a$ to lie within $M-C$ below their respective barriers. Given $W$, put $u=(M-C)/\sqrt{a-b}$. It has the unconditional half-normal law. Given also the starting value of one rival at $b$, let $z$ denote the distance up to its barrier in units of $\sqrt{a-b}$. For $z\le0$ the strict supremum condition fails. For $z>0$ reflection gives the probability of staying below that barrier and ending in the indicated band as
\[
          p(z,u)=2\Phi(z)-\Phi(z-u)-\Phi(z+u).
\]
Indeed reflection subtracts the mass of the band just above the barrier. For $u>0$ this probability is increasing in $u$ and maximized over $z$ at
\[
               z(u)=\frac{\operatorname{arcosh}(\exp(u^2/2))}{u}.
\]
Differentiate in $z$ to obtain the sign of $1-\exp(-u^2/2)\cosh(uz)$. The conditional independence of the rivals now gives
\[
 \Pr(\mathrm{error})
 \le1-\mathbb E[F(d-C)F(e-C)]
           +2\int_0^\infty \phi(u)p(z(u),u)^2\,du.
\]
The finite enclosures in §13 give a lower bound $1-e^{-r}+0.068$ for the expectation and an upper bound $0.062$ for the integral including its factor two. Thus the error is at most $e^{-r}-0.006$, sufficient for (7).

## 5. Intermediate signals

An error with the best never omitted has probability at most $D+J$, where
\[
\begin{aligned}
 D &= \max\{2Q(2\sqrt r),Q(\sqrt{2r})\},\\
 A &= \sqrt{32r/11},\quad \rho=\sqrt{11/7},\\
 J &=4\int_0^\infty\phi(A+x)\Phi(\rho x)\,dx.
\end{aligned}
\tag{10}
\]
For the direct comparisons use $Q(d)+Q(e)\le D$. To verify the maximum write $d=\sqrt{2r/t}$, $e=\sqrt{2r/(1-t)}$ and take $1/2\le t<1$ by symmetry. For $f(t)=Q(\sqrt{2r/t})$ the sign of $f'(t)-f'(1-t)$ for $t>1/2$ is the sign of
\[
              r\frac{2\sinh v}{v}-\frac32,\qquad v=\log(t/(1-t)).
\]
This is increasing, so maxima occur at the endpoints.

For the first rival's indirect comparison in §3, condition on $C,X(b),Y(a)$, starting below $d-C$. Reaching the upper level and then coming down a distance of at least $(e-C-Y(a))_+$ has the probability of reaching the upper level plus that distance. Reflect after the first hit, and then use the usual one-sided maximum formula. Dropping the restriction on the starting value in the resulting endpoint probability gives
\[
          2\Pr(C+X(a)\ge d,\ 2C+X(a)+Y(a)\ge d+e).
\]
Put $V=2C+X(a)+Y(a)$ with variance $11/2$. Conditional on $V=v$, $C+X(a)$ is normal with mean $v/2$ and variance $7/8$, as is $C+Y(a)$. For $v\ge d+e$ the sum of the two conditional tail probabilities is at most $2\Phi((v-d-e)/\sqrt{7/2})$. Indeed among intervals of a fixed length a centered interval has maximal standard normal mass. Integrate and use $d+e\ge4\sqrt r$ to obtain $J$.

By (8) the probability that the best is omitted is at most
\[
             I=4\int_0^\infty\phi(x)Q(\sqrt{32r/21}+x/\sqrt3)\,dx .
 \tag{11}
\]
To see this, use the full maximum of $W$ from zero, whose law is $|\mathcal N(0,a)|$. Bound its density by twice the unreflected normal density. Write the rival minimum as
\[
 \frac{X(a)+Y(a)}2-\frac{d+e}2
 -\left|\frac{X(a)-Y(a)}2-\frac{d-e}2\right|.
\]
The two centered combinations are independent. Removing the shift in the absolute value only increases the bound. The variance of the unreflected normal plus the average is $3a/2$ and that inside the absolute value is $a/2$, giving (11).

It suffices to bound $e^r(D+J+I)$ at the endpoints of $[7/10,11]$. In fact this expression is convex. For $J$ use the event that independent standard normals $Z,U$ satisfy $Z\ge A$, $U\le\rho(Z-A)$. For $I$ use $U\ge0$, $Z\ge\sqrt{32r/21}+U/\sqrt3$. On each fixed ray these are empty or the part beyond a radius proportional to $\sqrt r$. The planar standard Gaussian has radial tail $\exp(-x^2/2)$. Multiplication by $e^r$ and angular integration therefore give convex functions. The same argument with an unused second coordinate applies to the two terms in $D$, and taking a maximum preserves convexity. Section 13 bounds the two endpoint totals by $0.99$ and $0.85$ respectively.

## 6. Large signals

Let $r\ge11$. The direct and indirect cases (10) have $e^r(D+J)<0.09$ by the ordinary normal tail bound $Q(x)\le\phi(x)/x$ and $J\le4Q(A)$. We bound the remaining error using (9).

First cover $0\le s\le 4/r$. At the least grid count $v\ge2-4/r$ both rival scores are at least the last omitted score. Average these two comparisons. With the full maximum of $W$, then twice its unreflected density, we obtain
\[
       2Q(2\sqrt{r/V_0}),\qquad
       V_0=\frac74+\frac1{2(2-4/r)}=2+\frac1{2r-4}.
\]
After multiplication by $e^r$ this is less than $0.24$ by the same normal bound. The bound uses the **same deterministic count** on both tapes for all $s$ in this interval.

For $l\le s\le h$ with $0<l<h\le L$, average (9), using the least grid count $v\ge2-h$. Set $t=1/(q+l)$. For the two appearances of $W$ together an upper bound is
\[
 \sup_{[0,t]}W+\frac12\sup_{[t,a]}(W(\cdot)-W(t)).
\]
The two terms are independent scaled half-normals. The first rival contributes at most one half of a half-normal with variance parameter $1/(2-h)$, the second one half of a centered normal of variance at most $1/(2-h)$. Using twice the normal density for each half-normal and counting both possible outputs gives
\[
    16Q(2\sqrt{r/V(l,h)}),\quad
    V(l,h)=\frac3{4(q+l)}+\frac1{4q}+\frac1{2(2-h)} .
 \tag{12}
\]
For the intervals starting at $4/r$ and doubling until capped at $2/5$,
\[
                 2/V(l,h)-1\ge 3l/4.
\]
Indeed $(1+3l/4)V(l,\min(2l,2/5))$ is convex on each side of $1/5$, and its values at $0,1/5,2/5$ are at most two. This follows immediately by writing each ratio of affine functions as a constant plus a positive multiple of a reciprocal affine function. Use the remaining cuts
\[
                 2/5,\quad18/25,\quad1,\quad61/50,\quad10/7 .
\]
On these four intervals $2/V-1$ is at least $0.24,0.31,0.28,0.15$ respectively. The scaled sum of (12) is at most
\[
 \frac{16}{\sqrt{44\pi}}
 \left(\frac1{e^3-1}+e^{-2.64}+e^{-3.41}+e^{-3.08}+e^{-1.65}\right)<0.57.
\]
Here $2^j\ge j+1$ suffices for the doubling intervals. The three bounds sum to less than $0.90$. This proves (7).

## 7. Elimination with fresh observations

We first give a probability bound that is useful when the budget is so small relative to $H$ that one needs a lower bound on success. All observation lengths in §§7–9 can be real. The unit-cost implementation follows by §2.

Let $m_0>m_1>\cdots>m_b=1$ be survivor counts with $m_0=K$. At stage $l$ take fresh independent means at length $t_l$ on each current label and keep the $m_l$ largest. For positive $D$ suppose $t_l=D/m_l$. There is an absolute constant $C_0$ such that if $m_{l-1}/m_l\ge3/2$ at all stages, then
\[
\begin{aligned}
 \Pr(\mathrm{success}) &\ge (1+C_0 H/D)^{-1},\\
 \Pr(\mathrm{error}) &\le (C_0 H/D)\exp(-D/(8H)).
\end{aligned}
\tag{13}
\]
In particular the error is at most $\exp(-c_0D/H)$ for some absolute $c_0>0$. For this last assertion use the second bound at large $D/H$ and the first below that cutoff.

**A reciprocal probability argument.** Pre-generate every rival's observations. Run a process on the rivals alone which always reserves one slot for the best label. At stage $l$ keep the top $m_l-1$ rivals and set the entrance threshold equal to the $m_l$-th rival score, measured in standard deviations above the true best mean. Until an actual loss the same rival sets occur in the original game. Conditional on the rivals, the probability of best survival through any stage is the product of $Q$ at these thresholds. Write it as $p_l$, with $p_0=1$.

The following cancellation also applies to an initial sequence of stages using cumulative means with **deterministic** common observation times on every surviving label. In that case $p_l$ is the probability that a best-mean Gaussian path clears all thresholds jointly. For a given rival $i$ and stage $l$ with $m_l\ge2$,
\[
                  \mathbb E\,\frac{\mathbf1_{\{i\text{ retained}\}}}{p_l}\le1,
 \tag{14}
\]
where retention refers to the process reserving a slot. Fix all other rivals, now reserving two slots, one for $i$ too. Use the $(m_j-1)$-st other-rival score as the threshold at each $j\le l$ and keep the first $m_j-2$ other rivals. These thresholds are independent of $i$'s tape. Label $i$ is retained in the one-slot process precisely if it clears all the new thresholds. When it does, the thresholds in the two processes agree. A path of drift $\mu_i$ has probability at most that for drift $\mu_*$ of clearing the fixed thresholds, by adding the same positive shift to its means. This proves (14), including for cumulative means. All ties have probability zero.

For a fresh stage with $m=m_l\ge2$, condition on the preceding rival data and put $S=\sum_i\exp(-t_l\Delta_i^2/4)$ over the current rivals. Write $Z$ for the threshold. Then
\[
                  \mathbb E(1/Q(Z)-1)\le C S/m
 \tag{15}
\]
for an absolute $C$. The part $Z\le0$ is bounded by $2\Phi(Z)$, at most $2/m$ times the sum of $\Phi$ of all standardized scores. The individual expectations are $Q(\sqrt{t_l/2}\,\Delta_i)$. For $Z>0$ first bound the probability of positivity by $S/m$. For $v\ge1$, having $1/Q(Z)-1>v$ requires at least $m$ scores above $Q^{-1}(1/(1+v))\ge0$. Their expected number is at most $S/(1+v)$ by shifting the normal density. By independence the second factorial moment is at most the square of that bound. The tail probability is at most $\min(1,2(S/m)^2/(1+v)^2)$, whose integral on $[1,\infty)$ is $O(S/m)$. This proves (15).

In the final stage integrate out the fresh rival scores too. Conditional on the earlier rival data let $p_{\rm end}$ be $p_{b-1}$ times the conditional fresh win probability. If $S\le1/2$ a union bound gives that probability at least $1-S$. Otherwise take a nonnegative threshold with upper tail $1/(4S)$. The best clears it independently of the rivals, and the probability that any rival clears it is at most $1/4$. Hence the inverse of the fresh win probability is at most $1+C S$ in both cases.

Now telescope the successive expected reciprocals up to $1/p_{\rm end}$. Each fresh stage costs at most
\[
            \frac C{m_l}\sum_{i\ne *}e^{-t_l\Delta_i^2/4}
\]
by (14) at the preceding stage, including the trivial initial case. For each gap the sum over stages is at most $C'/ (D\Delta_i^2)$. Indeed $x_l=D\Delta_i^2/m_l$ increases geometrically, and $\sum_l x_l e^{-x_l/4}$ is absolutely bounded by integration over the disjoint intervals $[2x_l/3,x_l]$. Jensen gives the first bound of (13).

For the error bound, if the best is lost at stage $l$ at least $m_l/4$ rivals with $\Delta_i^2\ge 3m_l/(4H)$ beat it. Indeed fewer than $3m_l/4$ labels can have a smaller squared gap, by the definition of $H$ (a weak inequality suffices). Sum the individual pairwise tails $Q(\sqrt{t_l/2}\,\Delta_i)\le e^{-x_l/4}$ over rivals in this range and multiply by $4/m_l$. Now $x_l/4\ge D/(8H)+x_l/12$ on this set. The geometric sum with denominator twelve gives (13) as stated.

## 8. Cumulative sampling and rare success

We prove the leading constant in (2). It suffices to attain error $e^{-r}$ at every instance in total time $(1+o(1))\log K$, still with $r=1/(2H)$. The $o(1)$ is deterministic as $K\to\infty$. Simulating this experiment on scaled tapes as in §2 loses only $O(K)$ unit observations as $T\to\infty$ with $K$ fixed. Conversely the pointwise upper bound cited in §1 has reciprocal $43/7+2\sum_{j<K}1/j$.

Use $M=\lceil(\log K)^4\rceil$ and $\eta=(\log\log K)^{-1/3}$, always taking $K$ sufficiently large. Starting at $K$, decrease the survivor count $m'$ to $m=\max(M,\lfloor m'/(1+\eta)\rfloor)$ until $M$ is reached. At each such stage bring all surviving labels to the **cumulative** length
\[
                            t=(1+5\eta)/m
\]
and keep the top $m$ by their means. The number of stages is $O((\log K)/\eta)$ and consecutive ratios are at most $1+2\eta$. The cost is
\[
       (1+5\eta)\left[1+\sum_{m'\to m}(m'-m)/m\right]
                  \le(1+O(\eta))\log K+O(1).
\]
On reaching $M$, use the fresh rule of §7 on the survivors, halving their count with floor rounding to one. Choose a fixed $D$ so large that $C_0/D\le0.005$ and $c_0 D\ge 10$. This costs $O(\log M)$. Call the resulting label the main choice.

### 8.1. A simultaneous bound for the rival thresholds

Use the process reserving a slot from §7 on the cumulative stages. Write $-h_j$ for its threshold in standard deviation units relative to the true best mean at time $t_j$, and $p_j$ for the probability that an independent standard Brownian motion $B$ satisfies
\[
                B(t_i)/\sqrt{t_i}\ge-h_i\quad(i\le j).
\]
Here $B$ represents the best label's centered **sums** in forward time. For deterministic thresholds, write $P_k(j)$ for the probability of the same event with drift $-\Delta_k$ added to $B$. With probability $1-o(1)$ over the rivals the following inequalities hold at every stage at the actual thresholds:
\[
              m_j\le(1+\eta)\sum_{k\ne *}P_k(j).
 \tag{16}
\]
The exceptional probability bound is independent of the gaps.

To prove this, pre-generate all rival paths. At the actual thresholds exactly $m_j$ paths clear the previous thresholds strictly and the current one weakly. For fixed thresholds this count is a sum of independent indicators. At each coordinate discretize the threshold by quantiles of the equally weighted mixture of the rival marginals at mesh $K^{-3}$ in probability including both infinite endpoints. Rounding all thresholds down to the next lower coordinate, using the weak comparisons, enlarges the count and increases its expectation by at most $j/K^2$ from the original fixed-threshold expectation. Almost surely there are no ties at finite grid values. If (16) fails, one such rounded rectangle of expectation at most $(1-\eta/2)m_j$ has count at least $m_j$. Its probability is at most $\exp(-c\eta^2 M)$ by the exponential moment bound for independent Bernoulli variables. The log of the number of rectangles over all prefixes is $O((\log K)^2/\eta)=o(\eta^2 M)$. This proves (16) simultaneously and avoids conditioning a count on its own threshold.

For any fixed barriers and $u=\Delta_k\sqrt{t_j}$ we have
\[
          \frac{P_k(j)}{p_j}\le\frac{\Phi(h_j-u)}{\Phi(h_j)}.
 \tag{17}
\]
The drift likelihood on this prefix is $\exp(-uZ-u^2/2)$ at $Z=B(t_j)/\sqrt{t_j}$. Conditional on the last value the probability of the earlier comparisons is increasing in $Z$, by the drift-free bridge representation. Conditioning further on them can only reduce the expectation of this decreasing likelihood given $Z\ge-h_j$. This proves (17).

### 8.2. What happens if the best path has little chance of surviving

Use $\omega_k=\Delta_k^{-2}/H$, $u_k(t)=\Delta_k\sqrt t$ and
\[
          f(u,h)=u^2\Phi(h-u)/\Phi(h).
\]
On (16), since $m_j t_j=1+5\eta$, we have
\[
                   \frac1{p_j}\le H\sum_{k\ne *}\omega_k f(u_k(t_j),h_j).
 \tag{18}
\]
Two numerical constants are useful. For $u\ge0$, put $\theta=3/4$. Then
\[
\begin{array}{ll}
 f(u,h)<1.17 & (h\le1.35),\\
 2.12 f(u,h)\le\exp(\theta uh-\theta^2u^2/2) & (h\ge1.35).
\end{array}
 \tag{19}
\]
A one-dimensional verification is given in §13.

Suppose $r\le 1/10$. If $1/p_j$ ever reaches $1.17H$, let $j_0$ be the first such stage. At that and every later stage, (18)–(19) imply $h_j>1.35$. More importantly, on a best path failing any such threshold the process
\[
 L_t=\sum_{k\ne *}\omega_k
       \exp(-\theta\Delta_k B(t)-\theta^2\Delta_k^2t/2)
\]
reaches at least $2.12\cdot1.17$. This is a positive mean-one martingale on the deterministic grid. Its maximal inequality shows that the probability of clearing **all** the thresholds from $j_0$ on is at least $1-1/(2.12\cdot1.17)$. The event of clearing them and the event of clearing the earlier thresholds are both increasing in the independent Brownian increments. Their intersection has probability at least the product, by association (iterate the one-variable covariance inequality). The probability of clearing the earlier thresholds exceeds $1/(1.17H)$, also when $j_0$ is the first stage. The thresholds are fixed throughout this argument once the rivals have been specified.

If the crossing never occurs the same lower bound follows directly. Thus the last survival probability $p$ on (16) satisfies
\[
             p\ge\frac{1-1/(2.12\cdot1.17)}{1.17 H}>\frac{0.51}{H}.
 \tag{20}
\]
Using only a fixed-confidence estimate here could lose the leading constant when the desired success probability tends to zero.

Let $H_S$ sum the inverse squared gaps on the last $M-1$ retained rivals. By (14), $\mathbb E(H_S/p)\le H$. Conditional on those rival paths, the success probability including the fresh rule is at least $p/(1+0.005 H_S)$. Cauchy–Schwarz on the event (16) gives the unconditional bound
\[
      \Pr(\text{main choice correct})
      \ \ge\ \frac{(1-o(1))^2}{H/0.51+0.005 H}
      \ >\ 1.01r .
 \tag{21}
\]
Only the first reciprocal term uses the good event. The second uses the unconditional cancellation. In particular the exceptional probability need not be $o(r)$.

### 8.3. Very large signals

Write $R=(\log\log K)^3$. For $r\ge R$, the main choice has error at most $e^{-r}/4$ for all sufficiently large $K$. To see this at a cumulative stage with target count $m$, the best mean estimate falls below its truth by $(1-\eta)\sqrt{m/H}$ or more with probability at most
\[
                         \exp(-(1+5\eta)(1-\eta)^2r).
\]
This uses its pre-generated prefix irrespective of prior survival. Otherwise, losing the best requires at least $\eta m/2$ rivals with $\Delta_i\ge(1-\eta/2)\sqrt{m/H}$ to cross that same score level, by the gap sum. Each probability is at most
\[
                       \exp(-\eta^2 t\Delta_i^2/8)
\]
since the required noise is at least $\eta\Delta_i/2$. The sum of these probabilities is at most $C H (\eta^2t)^{-1}\exp(-c\eta^2r)$ by extracting half the exponential and using $e^{-x}\le1/x$ for the rest. Independence on the full array and the Bernoulli upper tail bound $(e\,\mathbb E N/k)^k$ at $k\ge\mathbb E N$ give probability at most $\exp(-c'\eta^3 m r)$ for $k=\lceil\eta m/2\rceil$ and sufficiently large $K$. Both estimates sum to $o(e^{-r})$ over the grid since $\eta R\gg\log\log K$, $\eta^2R\to\infty$, and $\eta^3 M\to\infty$. The fresh ending costs at most $e^{-20r}$ in error conditional on correct survival, by (13).

## 9. Joining the signal ranges

An independent procedure of cost $O(R+\log\log K)$ can return a second label with error at most $e^{-2R}/8$ whenever $H\le5$. The following details also explain why arbitrarily large gaps cause no overhead. This is a fixed-confidence construction with real observation lengths and a deterministic cap.

Start with all labels. Use squared precision parameters $v_l=2^l/K$ from $l=0$ until the first $v_l\ge 1000$, and set $a_l=1/\sqrt{v_l}$. Let $J$ be the number of stages. At each stage obtain a reference value within $a_l$ of the active maximum with failure probability at most $\xi=e^{-2R}/(100J)$, at cost $O(n_l v_l\log(1/\xi))$ for $n_l$ active labels. For completeness, repeatedly keep the top floor half by independent fresh averages. At the $j$-th halving from $j=0$ allow a drop of $\epsilon_j=(a_l/8)(3/4)^j$ and failure probability $\xi 2^{-j-2}$. Using length $C\epsilon_j^{-2}\log(2^{j+2}/\xi)$ makes both the chance the maximum is underestimated by $\epsilon_j/2$ and the expected fraction overestimated by that much at most $\xi 2^{-j-2}/5$. Markov's inequality and the retained fraction of at least $1/3$ give the claimed drop guarantee. The costs sum geometrically with ratio $8/9$ apart from the linear growth of the logarithm. Estimate the last candidate freshly to $a_l/2$ with failure probability $\xi/2$. This is the median-elimination argument.

Independently estimate each active arm with length $C v_l\log(1/\xi)$ and retain estimates within $2a_l$ below the reference or higher. Stop on a singleton, and return an arbitrary label on an empty set or if the cap or the last stage is exhausted without a singleton. While the reference is accurate and the best is present, it is lost with probability at most $\xi$. After the last stage all rival gaps exceed $6a_l$ when $H\le5$. More generally a rival with $\Delta_i\ge6a_l$ remains after an accurate reference, with the best present, with probability at most
\[
                   \exp(-C v_l\Delta_i^2\log(1/\xi)/8).
\]
All constants multiplying sampling lengths can be taken sufficiently large and absolute.

Here is the cap argument. Analyze the uncapped process up to a reference or best-label failure. For the best, the sum of active $v_l$ is bounded by an absolute constant. For each rival charge its first stage and all stages whose previous precision has $v_{l-1}\Delta_i^2<36$. Their total over the labels is at most $1+C'H$ by the geometric sum. The expected remaining charge before failure is at most $C''\xi H$ with $C''$ as small as desired by increasing $C$. Indeed sum $2v_j\exp(-C v_j\Delta_i^2\log(1/\xi)/8)$ starting at $v_j\Delta_i^2\ge36$, using the geometric progression. Include one fictitious stage at twice the last precision to count any final surviving rival. Markov's inequality bounds the chance of an extra charge of one or more by $\xi$ when $H\le5$. In particular this covers a surviving rival after the final stage. Capping the cost at an absolute multiple of $\log(1/\xi)$ and adding the $2J\xi$ reference and best-label bound proves the assertion.

Finally compare the main and the second choices by fresh independent samples of the same sufficiently large **constant** length $N$ on each, keeping the main choice unless the other wins by more than $1/10$. If the choices agree, return that label. At every gap the probability of overriding a correct main choice is at most
\[
                   \exp(-N(\sqrt{2r}+1/10)^2/4)\le0.001 e^{-r}.
\]
When $r\ge1/10$, the probability of missing a correct second choice against a wrong main choice is at most $\exp(-N(\sqrt{2r}-1/10)^2/4)\le e^{-r}/4$. These are conditional statements given the candidates. For $r\le1/10$ use (21) and multiply success by $0.999$. For $1/10\le r\le R$ use the second choice guarantee, and for $r\ge R$ use §8.3. This gives error at most $e^{-r}$ throughout. The extra costs are $o(\log K)$, proving (2).

## 10. A fixed number of batches under the uniform criterion

### 10.1. Lower bound on the attainable rate

For $K^{1/B}\ge4$, use $m_l=\lceil K^{1-l/B}\rceil$ for $0\le l\le B$. Consecutive ratios are between $K^{1/B}/2$ and $2K^{1/B}$. The fresh rule (13) has cost at most $2B K^{1/B}D$. At integer budget $T>KB$ take $D=(T-KB)/(2B K^{1/B})$ and round each separate fresh length up, using extra independent Gaussian noise to reduce the precision to exactly the requested one. This costs at most $T$, uses at most $B$ batches, and proves $U_{K,B}\ge c_0/(2B K^{1/B})$.

### 10.2. Hiding a single best label

Put $s=K^{1/B}\ge8$, $a_j=K/s^j$ for $0\le j<B$, and $a_B=8$. Use $\gamma=1/(65536 B^3)$ and $\lambda=\sqrt{\gamma s/T}$. Draw independent levels for each label, with
\[
               \Pr(L\ge j)=a_j/K,\qquad 0\le j\le B.
\]
Give level $j<B$ mean $-\lambda\sqrt{a_j}$ and level $B$ mean $-\lambda$. Call this the reference experiment. In the test experiment choose a uniform label $I$ independently and replace just its mean by zero. It is the unique best and
\[
           \mathbb E H\le(B+8)/\lambda^2
 \tag{22}
\]
since the expected number at each level is at most its tail count $a_j$.

Let $N_j(i)$ be the cumulative count through batch $j$, chosen by the end of batch $j-1$. Let $D=16B$, $c_j=DT/a_{j-1}$ for $1\le j\le B$, and $p_j=\Pr(N_j(I)>c_j)$ in the test experiment. In batch one $p_1\le1/D$. We show for $2\le j\le B$ that
\[
                  p_j\le p_{j-1}+1/D+1/(64B).
 \tag{23}
\]
Compare to the reference conditioned on $L_I\ge j-1$. The probability of the count event in that experiment is at most $1/D$. Indeed in the unconditioned reference $I$ is independent of the observations and decisions, so the probability is at most $T/(Kc_j)$ before dividing by $a_{j-1}/K$.

Compare the histories only up to the decision for batch $j$, stopping before taking any samples that would put $I$ past $c_{j-1}$ in the earlier batches. The latent levels have the same law under this comparison, since the overwritten level in the test can be drawn conditionally without affecting any observation. Only $I$ has different Gaussian means. Its displacement is at most $\lambda\sqrt{a_{j-1}}$. By the Gaussian likelihood chain rule the stopped relative entropy is at most $c_{j-1}\lambda^2 a_{j-1}/2=D\gamma/2$. The total variation is at most $\sqrt{D\gamma}/2\le1/(64B)$ by Pinsker's inequality. A count event without a prior stop is measurable here, and the probability of the stop on the test side is at most $p_{j-1}$. This proves (23).

At recommendation compare instead to the reference conditioned on $L_I=B$, stopping at $c_B$. Here the maximum shift is $\lambda$ and $a_{B-1}=s$, giving the same variation bound. Under the conditioned reference, announcing $I$ has probability at most $1/8$ by the independent-index calculation. Hence test success is at most $1/8+p_B+1/(64B)<1/3$. By (22) a deterministic instance has $H\le4(B+8)/\lambda^2$ and error at least $1/3$. This gives
\[
             U_{K,B}\le \frac{4(B+8)\log 3}{\gamma K^{1/B}}.
\]
The scale of this family changes with the budget. In particular it supplies no corresponding pointwise bound. There is a direct precedent for this power of $K$. [Karpov and Zhang, Theorem 2](https://proceedings.neurips.cc/paper_files/paper/2020/file/b8b9c74ac526fffbeb2d39ab038d1cd7-Paper.pdf#page=4) give the $K^{1/B}$ budget scale with error prefactor $2KB$ for bounded-reward batched coarse ranking. For best-arm identification their hardness is $H+\Delta_{\min}^{-2}\in[H,2H]$. Their [Theorem 6](https://proceedings.neurips.cc/paper_files/paper/2020/file/b8b9c74ac526fffbeb2d39ab038d1cd7-Paper.pdf#page=6) gives a constant-confidence restriction with a small universal constant in the power. Here (13) handles even vanishing target success probabilities, and (22)–(23) match the exact fixed-$B$ power for Gaussian arms. The separate pointwise powers in §11 concern arbitrary adaptive batch allocations.

The argument concerns the inverse-gap sum over arbitrary profiles. The finite-round worst case under a common gap promise, as in [Agarwal, Agarwal, Assadi and Khanna](https://proceedings.mlr.press/v65/agarwal17c.html), has a different sample parameter.

## 11. The Fibonacci powers for the pointwise criterion

Fix $B$. Write $d=d_B$, $\rho=K^{-1/d}$ and set
\[
       N_j=\rho^{-d_{B-j}}\quad(0\le j\le B),\qquad
       N_0=K,\quad N_{B-1}=1/\rho,\quad N_B=1 .
\]
The recursion is exactly
\[
                      N_j N_{j+1}=\rho N_{j-1}
                      \qquad (1\le j<B).
 \tag{24}
\]

### 11.1. A nested family of responses

Consider any policy sequence, allowing randomized actions and arbitrary batch sizes. Put $n_j=\lceil N_j\rceil$ for $j<B$ and $n_B=2$. For sufficiently large $K$ each size drops by at least a factor two. Under an auxiliary response law start with all labels $S_0$ and, after each allocation is specified, let $S_j$ consist of the $n_j$ labels in $S_{j-1}$ getting the fewest draws **in batch $j$**. Break ties by label. Thus each of them gets at most $2T/n_{j-1}$ draws in that batch.

Give $S_1$ level zero and the others level $-\sqrt K$ in the first batch. In batch $j\ge2$ raise the members of $S_j$ by $\sqrt{n_{j-1}}$ and keep all other levels. Responses in each batch have these levels as means, with independent unit-variance noise. At the end choose one of the two members of $S_B$ different from the recommendation, and define a genuine stationary instance by increasing just its final level by one. Its gap complexity is at most $B+1$, since the other finalist has gap one and each discarded group of size at most $n_j$ has gap at least $\sqrt{n_j}$.

For a realized nested sequence and chosen winner, the squared displacements from the genuine instance in batch $j<B$ are confined to $S_{j+1}$ and each displacement has magnitude at most $(B+1)\sqrt{n_j}$. Consequently the total count-weighted square in that batch is at most
\[
                2(B+1)^2 T n_{j+1}n_j/n_{j-1}\le C_B T\rho.
\]
The last batch costs at most $2T/n_{B-1}$ by the same count restriction. This also works for $B=1$.

There are only finitely many nested sets and final choices at fixed $K,B$. Pass to a subsequence on which one pattern has probability bounded below under the response law. Its associated fixed instance makes that event an error. The log likelihood of the response law relative to this instance is half the count-weighted square plus a centered noise sum with predictable coefficients. The latter divided by $T$ goes to zero in probability by the second moment bound, since the finitely many possible shifts are bounded at fixed $K,B$. Restrict the event to this typical set and integrate. Its probability on the fixed instance is at least $\exp(-C_B T\rho-o(T))$ along the subsequence. The corresponding $H$ bound proves $R_{K,B}=O_B(\rho)$.

### 11.2. A tree of rank groups

The matching direction uses a separate ranking inside each group, keeping every group until the final batch. This lets an underestimated winner compete with labels whose earlier scores were also low. Giving exactly the same budget to every group would introduce logarithmic losses.

The root has capacity $m_0=K$. At each of the first $B-1$ stages sample every current group on a fresh batch, sorting **within** the group. Form one child for each dyadic $m=1,2,4,\ldots$ up to its actual size, containing ranks $m$ through $2m-1$, truncated at the end. Give that child capacity $m$. In particular a path of capacities is nonincreasing, and the capacity may exceed the actual group size. In stage $B$ use a fresh batch on each terminal group. Specify a budget fraction $p_j$ for each group at depth $j$, for use in stage $j+1$. Each member receives
\[
                       \left\lfloor\frac{T p_j}{B m_j}\right\rfloor
\]
pulls. Leftovers may be ignored. At fixed $K,B$ all displayed counts are eventually at least half the unrounded quantity.

Here is the allocation. For $j\ge1$ put $x_j=\log(m_j/N_j)$ along a path and $x_0=0$. Take $0<\alpha<1/(2B^2(1+d))$. Choose $a>0$ small enough that $\sum_{m\text{ dyadic}}a\exp(-\alpha|\log(m/N)|)\le1$ for every $N\ge1$, by two geometric series. Use
\[
      p_j=\tfrac12 a^j\exp\left(-\alpha\sum_{i=1}^j |x_i|\right)
             +\frac1{2(1+\lfloor\log_2 K\rfloor)^j}.
 \tag{25}
\]
There is at most one child per capacity, so the fractions sum to at most one at each depth. They are all at least $b_B\exp(-\alpha B Z)$ along any path with $Z=\max_{0\le i<B}|x_i|$ and some $b_B>0$. The second term ensures that $\rho/p_j=o(1)$ uniformly as $K$ grows at fixed $B$. Take $p_0=1$. In the final batch a group is eligible if
\[
                    2B c \rho\,m_{B-1}/p_{B-1}\le1/16 ,
 \tag{26}
\]
where $c>0$ is a sufficiently small constant depending only on $B$. Recommend a largest final fresh mean among all eligible labels, with an arbitrary fallback if none exist.

### 11.3. Energy needed for a wrong recommendation

For the proof subtract the true best mean and multiply all scores and means by $\sqrt H$. The rescaled gaps have sum of inverse squares one. Suppose the sum of the squared empirical errors in these units, each multiplied by its fresh count, over every label and stage is less than $c\rho T$. Along the path containing the winner the unweighted sum of squared errors in batch $j$ inside its parent is then at most
\[
                  E_j=2B c\rho\,m_{j-1}/p_{j-1}.
\]
If its terminal group is eligible, the winner beats every eligible rival since the final errors there are at most $1/4$ and each gap is at least one. We prove eligibility.

Suppose (26) fails. Then $m_{B-1}\ge2$ for sufficiently large $K$, by the floor term in (25), and so all capacities on this path are at least two. Put $m_B=1$. We claim
\[
                         m_j m_{j+1}\le C E_j\qquad(1\le j<B).
 \tag{27}
\]
For each $j$ consider the $m_j$-th score at the split. If it is greater than $-\sqrt{m_j}/4$, at most $m_j/4$ rivals have gaps below $\sqrt{m_j}/2$. Allowing for the winner, at least $m_j/4$ of the top $m_j$ labels have errors of magnitude at least $\sqrt{m_j}/4$ since $m_j\ge2$. Hence $E_j\ge m_j^2/64$, enough for (27). Otherwise the entire chosen child has score at most $-\sqrt{m_j}/4$. At $j=B-1$ the winner alone costs at least $m_j/16$. At earlier stages at least $m_{j+1}$ labels of this child score at least as well as the winner in batch $j+1$. They all have gaps at most $2\sqrt{E_{j+1}}\le\sqrt{m_j}/8$ for sufficiently large $K$ by the second term of (25). Their old errors therefore cost at least $m_j m_{j+1}/64$. This proves (27) with $C=64$.

To finish put $x_B=0$. By (24)–(27) and the failure of eligibility,
\[
 \begin{split}
 x_{j-1}&\ge x_j+x_{j+1}+A-\alpha BZ\qquad(1\le j<B),\\
 x_{B-1}&\ge A-\alpha B Z
 \end{split}
\]
for a fixed $A>0$ by choosing $c$ small enough, for example $A=1$ and $128 B c\le b_B e^{-1}$. The terminal inequality uses $N_{B-1}=1/\rho$. Thus $x_j\ge-d_{B-j}\alpha B Z$ by backward induction. From $x_0=0$ the same inequalities give $x_j\le x_{j-1}+(1+d)\alpha B Z$ for $1\le j<B$. Consequently $Z\le B^2(1+d)\alpha Z$ forces $Z=0$, contradicting the terminal inequality. The argument also covers $B=1$ where the root is immediately eligible for small enough $c$.

Thus an error costs at least $c\rho T$ in the rescaled squared errors. Before multiplying by $H$ the sum has the $\chi^2_{KB}$ law, since the fresh standardized errors are independent standard normals even conditional on previous rounds. For each fixed instance the exponential moment at $1/4$ gives a normalized pointwise lower exponent at least $c\rho/4$. The prefactor here can be large and depends on $K$. Together with §11.1 this proves the second assertion of (3).

## 12. Why two batches cannot have the optimal pointwise rate

This part uses the unrestricted pointwise identity in [FRL-836, Theorem 6 and §§9.2–9.4](https://github.com/synth-laboratories/rl/blob/b0cc4012f26430a2b27ea0a80d414621380a7ccd/solutions/FRL-836/v1/manuscript.md) for the inverse-gap benchmark. We spell out the inputs. Starting at $q_1=q_2=2$, choose the successive $q_j$ by $D_j(q)=1$ with $D_j$ as in (6). They are positive and decreasing after the initial pair, $q_3=4/7$, and $P=\sum_{j\le K}q_j=1/(2R_K)$. For $j\ge3$ a minimizing pair $(g,y)$ has $\sum_{i<j}g_i^{-2}=1$, $y>0$, and coefficients $\beta_i=(g_i/y-1)^2$ nondecreasing in $i<j$ with $\beta_{j-1}<1$. These properties also follow from the first-order equations $q_i(g_i-y)=c g_i^{-3}$, $c>0$, and $\sum_{i<j}q_i(g_i-y)=q_j y$.

If $R_{K,2}=R_K$, there exists a deterministic vector $v\ge0$ of pilot lengths of sum at most $P$ with the following property. For **every** pilot response vector $x$ there is a final total allocation $w\ge v$ of sum $P$. For **every** vector of second responses $z$ there is a label $o$ such that for every instance $\lambda$ with a different winner
\[
        H(\lambda)\sum_i \left[v_i(x_i-\lambda_i)^2
                    +(w_i-v_i)(z_i-\lambda_i)^2\right]\ge1 .
 \tag{28}
\]
The lengths are in units of $T/P$. To justify this implication even for randomized and discontinuous policies, first take any policy sequence with positive pointwise guarantee $R$. Along a subsequence select first-batch counts having probability at least $(T+1)^{-K}$, and pass to a limit of their scaled vectors. For any $x$, run the first batch under means $x$. Further select second counts with conditional probability at least $(T+1)^{-K}$ and take a further limit. For any $z$ use means $z$ in the second batch. Select an output with conditional probability at least $1/K$ and pass to a subsequence keeping that label fixed. In this auxiliary law, on the selected event, the log likelihood relative to any fixed instance divided by $T$ is the sum in (28) divided by $2P$, up to a vanishing term on a subevent of inverse polynomial probability. Indeed bound all centered batch sums by $T^{2/3}$ for the finitely many tapes, whose failure probability is exponentially small in $T^{1/3}$. No common positive-probability event over all responses is needed. Integrating under the fixed instance as in §11.1 proves (28) with right side $2PR$. The limiting allocations and output along these subsequences work for every fixed $\lambda$ because the guarantee uses a lower limit. Let $R$ increase to $R_K$. Compactness at the three successive choices $v,w,o$, taking further subsequences for each already specified response, gives (28).

Consider pilot responses in order
\[
        x_1=0,\quad x_2=-1/M,\quad x_3=-1/100,\quad
        x_j=-M^j\quad(j>3)
\]
for $M$ increasing to infinity. Choose $w$ as above. At $z=x$ the output is forced to be label one by taking $\lambda=x$. Every limit $w'$ of the total allocations equals $q$. Indeed use alternatives as in (6) with scales $M^{-1/2}$ for label two, $M$ for label three and $M^{j+1/2}$ for $j>3$. At each scale the earlier means and that label's mean are negligible, and later gaps diverge after scaling. Thus $D_j(w')\ge1$ for every $j$. Here is the rigidity argument. Write $S_i=\sum_{h\le i}(w'_h-q_h)$. The pair constraint gives $S_2\ge0$. In the higher-dimensional constraints take the minimizing pair for $q$, subtract equality at $q$ and divide by $y^2$. With $\beta_j=1$ this gives
\[
              S_j\ge\sum_{i<j}(\beta_{i+1}-\beta_i) S_i .
\]
The coefficient of $S_1$ vanishes since $q_1=q_2$. Thus $S_j\ge0$ successively, and $S_K=0$ forces all $S_2,\ldots,S_K$ zero by the strictly positive final coefficient. The pair constraint now forces $w'_1=w'_2=2$. This proves rigidity. Permuting the pilot hierarchy shows $v_i\le q_K\le4/7$ for every label, because $v$ was chosen before $x$.

Keep the original hierarchy and name its first three labels in order $(i,j,k)=(3,1,2)$. Use a different second reply. Leave $i$ and all later labels unchanged and choose the replies at $j,k$ so their combined means over both batches are $1/2,-1$, respectively. This is possible for all large $M$ since their total lengths approach two. For either choice of three true means $\lambda=(\lambda_i,\lambda_j,\lambda_k)$, keep the later means at the pilot values. The limiting quadratic on the left before multiplying by $H$ is at most
\[
  C(\lambda)=\tfrac47(\lambda_i+1/100)^2+
              2(\lambda_j-1/2)^2+2(\lambda_k+1)^2+1 .
\]
In fact the excess for a label of combined mean $m$ is $v w(m-x)^2/(w-v)$, with limiting coefficient at most $(4/7)2/(2-4/7)=4/5$. Both relevant pilot means tend to zero, so the sum of the excesses is at most one.

For $(12,-7/5,-5/2)$ and $(-1,1,-6/5)$ the values of $C H$ on the three-label restriction are respectively
\[
                  64903403981/66066857500,\qquad 8276671/8470000 .
\]
Both are below one. Later labels contribute vanishing inverse squared gaps, and the winners are different. Thus no output is allowed in (28) for large $M$. This proves the strict gap, including against two-batch rules with no elimination or recommendation restrictions.

## 13. Reproducible finite bounds

This section gives all the arithmetic recipes, including the directions of rounding. Scalar functions can be evaluated by interval arithmetic. For the numerical enclosures reported here use real balls with 160-bit precision, the standard error function for $\Phi$, and exact integer sums after the indicated floors. The floors can be certified by checking the entire enclosing interval, treating $\Phi(0)=1/2$ exactly. The largest integer dot product is at most $10^{17}$. No random simulation is used for the bounds.

### 13.1. Small signals

Cover $r\in[0,7/10]$ by $[i/500,(i+1)/500]$ for $0\le i<350$. For the parameter $t$ in §5 use $[j/200,(j+1)/200]$ for $100\le j<200$. The lower gap approximations on this rectangle, in units of $1/128$, are
\[
 L(i,j+1),\quad L(i,200-j),\qquad
 L(i,k)=\min\left(1024,\left\lfloor\sqrt{128^2\cdot4i/(5k)}\right\rfloor\right).
\]
For $-511\le l\le512$ define the integer mass
\[
       w_l=\left\lfloor 10^7[\Phi(\sqrt2\,l/128)-\Phi(\sqrt2\,(l-1)/128)]\right\rfloor
\]
and tabulate $f_n=\lfloor10^5 F(n/128)\rfloor$ for $0\le n\le1536$. The following is a finite lower sum with $x_+=\max(0,x)$:
\[
 \min_{i,j}\left[
 \sum_l w_l f_{(L(i,j+1)-l)_+}f_{(L(i,200-j)-l)_+}
   +\lfloor10^{17}\exp(-(i+1)/500)\rfloor-10^{17}\right]
       =6873820124171110 .
\]
Use integer square root after floor division in $L$. The minimum occurs at $(0,100)$. The right endpoints for $C$ give a lower sum since $F$ is increasing, and discarding the Gaussian mass outside $[-4,4]$ also decreases the expectation. Dividing by $10^{17}$ gives the asserted slack above $0.068$.

For the residual use $u_j=j/256$. The quantity
\[
      2Q(6)+2\sum_{j=1}^{1536}(\Phi(u_j)-\Phi(u_{j-1}))p(z(u_j),u_j)^2
\]
lies between $0.06138$ and $0.06139$. The maximum over $z$ is nondecreasing in $u$, so this is an upper sum.

### 13.2. Intermediate and large signals

At each $r=7/10,11$ take $x_j=j/256$ for $0\le j\le2304$ and put $z=\sqrt{32r/21}$. Use the sums
\[
\begin{aligned}
 J^+ &=4Q(A+9)+4\sum_{j=1}^{2304}
    [\Phi(A+x_j)-\Phi(A+x_{j-1})]\Phi(\rho x_j),\\
 I^+ &=4Q(9)+4\sum_{j=1}^{2304}
    [\Phi(x_j)-\Phi(x_{j-1})]Q(z+x_{j-1}/\sqrt3).
\end{aligned}
\]
They use the increasing and decreasing factors at opposite endpoints. The values of $e^r(D+J^++I^+)$ are in $(0.9811,0.9813)$ and $(0.7845,0.7847)$ respectively.

For $r\ge11$ the direct term costs at most $1/\sqrt{4\pi r}$ after scaling, and the indirect one costs at most $4e^{-5r/11}/\sqrt{2\pi(32r/11)}$. The first interval of §6 costs at most
\[
        2\sqrt{1+1/(4r-8)}\,\exp(r/(4r-7))/\sqrt{4\pi r}.
\]
These upper bounds decrease. At eleven the first two sum to less than $0.087$ and the last is below $0.233$.

### 13.3. The two inequalities in (19)

Write $\psi(x)=\phi(x)/\Phi(x)$. This function is decreasing and convex. For details, if $Z$ is standard normal conditional on $Z\le x$, then $Y=x-Z$ has mean $x+\psi(x)>0$ and second moment $1+x(x+\psi(x))$. Differentiation gives $\psi'=-\psi(x)(x+\psi(x))<0$, so $\Phi$ is log concave. The survival $S(t)=\Phi(x-t)/\Phi(x)$ of $Y$ therefore satisfies $S(s+t)\le S(s)S(t)$ for $s,t\ge0$. Integration gives $\mathbb E Y^2\le2(\mathbb E Y)^2$. A second differentiation gives $\psi''(x)=\psi(x)(2(\mathbb E Y)^2-\mathbb E Y^2)\ge0$.

Thus $f(u,h)$ increases weakly in $h$. For $h\ge h_0=1.35$ and $0<u\le b=4.5$,
\[
       \frac{\psi(h-u)-\psi(h)}u
       \le\frac{\psi(h_0-b)-\psi(h_0)}b<0.722<\theta .
\]
Consequently $f(u,h)e^{-\theta u h+\theta^2u^2/2}$ decreases in $h$ on this range, by its logarithmic derivative. It suffices to check both maxima at $h_0$. For $j=0,\ldots,4607$ put $l=j/1024$, $v=(j+1)/1024$. The maxima over the indicated integers of
\[
       B_j=v^2\Phi(h_0-l)/\Phi(h_0),\qquad
       B_j\exp(-\theta h_0 l+\theta^2 v^2/2)
\]
are below $1.162$ and $0.468$, respectively. These bound the full intervals in $u$. For $u\ge b$, the first expression to bound, $f(u,h_0)$, is at most $u^2\exp(-(u-h_0)^2/2)/(2\Phi(h_0))<0.2$. For the second, if $h_0\le h\le u$ use $\Phi(h-u)\le\exp(-(u-h)^2/2)/2$ and complete the square to obtain $u^2\exp(-3u^2/16)/(2\Phi(h_0))$. If $h\ge u$, use $u^2\exp(-15u^2/32)/\Phi(h_0)$. Both bounds decrease past $b$ and are below $0.26$ there. This proves (19).
