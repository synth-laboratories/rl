# Can clipped Gaussian Thompson sampling attain both optimal regret rates?

**Yes.** The constant choice $\alpha=4$ and $\rho(K,T)=1$ satisfies both requirements of [FRL-321](../../../questions/FRL-321/v1/). The archived formulation permits $\rho=1$, the endpoint examined by the source's Lemma 5. The variance of the raw Gaussian draw before clipping can equal the reward variance divided by the current sample count. The proof bounds the number of low-score inferior selections jointly across all arms, truncates a reward-dependent charge at the horizon, and controls a fractional moment of that whole charge. For the exact logarithmic coefficient, a separate estimate with fixed positive thresholds gives the required first moment.

## 1. The algorithm and the two rates

Let $K\ge2$ and $T\ge K$ be integers. Arm $i$ has independent rewards with law $N(\mu_i,1)$. The means are arbitrary real numbers and have a unique maximizing arm $b$. Write $\mu_* =\mu_b$ and $\Delta_i=\mu_*-\mu_i$.

Initialize by sampling each arm once in a fixed order. After $t\ge K$ completed pulls, write $n_i=N_i(t)$ for the number of observations of arm $i$ and $\widehat\mu_i(n_i)$ for their empirical mean. Set $m=T/K$, $\log_+(x)=\max(0,\log x)$, and
$$
c_i(n)=\widehat\mu_i(n)+\sqrt{\frac4n\log_+(m/n)}.
$$
At each decision $t=K,\ldots,T-1$, draw independent standard normal variables $Z_{t,i}$, form the scores
$$
Y_{t,i}=\min\{\widehat\mu_i(n_i)+Z_{t,i}/\sqrt{n_i},\ c_i(n_i)\},
$$
and choose the arm $A_t$ with the greatest score. Break ties by any fixed priority order. The expected regret including initialization is $R_\mu(T)=\sum_i\Delta_i\mathbb E_\mu N_i(T)$. Under the ordinary observed history, a fresh reward has conditional mean equal to the chosen arm's mean, even given the current score noises. Taking expectations and summing over rounds gives this count formula for expected loss relative to always choosing the best arm.

**Theorem 1.** There is an absolute constant $C>0$ such that for every $K,T$, mean vector, initialization order and tie priority as above,
$$
R_\mu(T)\le C\left(\sqrt{KT}+\sum_i\Delta_i\right).
$$
For every fixed $K$, fixed mean vector and fixed initialization and priority orders, each $i\ne b$ satisfies
$$
\lim_{T\to\infty}\frac{\mathbb E_\mu N_i(T)}{\log T}
=\frac{2}{\Delta_i^2}.
$$
Consequently,
$$
\lim_{T\to\infty}\frac{R_\mu(T)}{\log T}=\sum_{i\ne b}\frac{2}{\Delta_i}.
$$
The cap and score variance are the same in both assertions.

[Jin et al. (2021)](https://proceedings.mlr.press/v139/jin21d/jin21d.pdf#page=4) give the minimax bound for fixed $1/2<\rho<1$. For Gaussian rewards their Theorem 2 states the logarithmic coefficient $\sum_{i\ne b}2/(\rho\Delta_i)$. Our argument does not use this fixed-parameter equality. For sufficiently large horizons their horizon-dependent schedule attains the exact coefficient with an extra iterated logarithmic factor in the finite-time guarantee. Their MOTS-J algorithm attains both rates using symmetrized Rayleigh scores. They ask in the [conclusion](https://proceedings.mlr.press/v139/jin21d/jin21d.pdf#page=9) whether the clipped Gaussian algorithm can attain both. The earliest explicit formulation we located was in the [June 2020 preprint](https://arxiv.org/pdf/2003.01803v2#page=11).

The boundary $\rho=1$ poses a difficulty for the inverse-tail term in the source's regret upper bound (Lemma 5). Our comparison develops the count decomposition of their Lemma 3, which credits Agrawal and Goyal and the treatment by Lattimore and Szepesvári. A joint count across inferior arms in a gap group already appears in [Jin et al. (2022), Lemma E.1 and its proof](https://arxiv.org/pdf/2206.03520v1#page=34) and [Jin et al. (2023), Lemma 3.1](https://proceedings.mlr.press/v202/jin23b/jin23b.pdf#page=5). Those estimates restrict prefixes by confidence events. Here the minimum of the horizon and the total inverse-tail charge enters inside the expectation over reward histories. In Sections 2–4 we retain a conditional charge with a horizon truncation, then bound its fractional moment. Section 5 groups the inferior arms by gap using the resulting joint estimate. The aggregate obstruction in the [proof of Lemma 5, equations (65)–(66)](https://proceedings.mlr.press/v139/jin21d/jin21d-supp.pdf#page=17) concerns the untruncated term in their equation (12). The supporting calculation includes a subtraction of one in its pointwise estimate. Its aggregate conclusion is consistent with our bound and alone gives no regret lower bound. [Source, Lemmas 3–5](https://proceedings.mlr.press/v139/jin21d/jin21d.pdf#page=6). [Jin et al. (2022)](https://arxiv.org/pdf/2206.03520v1#page=11) revisit this proof limitation and obtain the exact coefficient for unclipped Gaussian Thompson sampling, with a worst-case bound that retains a factor of $\sqrt{\log K}$. Their ExpTS+ variant uses a greedy mixture to obtain both rates. [Jin et al. (2023)](https://proceedings.mlr.press/v202/jin23b/jin23b.pdf#page=4) prove both rates for a Gaussian policy that chooses the empirical mean with probability $1-1/K$ in each arm’s score. The [prior-work review](review/literature.md) details these results.

The [Lean proof](lean/Solution.lean) establishes Theorem 1 on the actual finite-product reward and score laws with fixed priorities. It checks existence of absolute constants in the clipping, total-charge, fractional-moment and gap-grouping bounds, the count upper bound and both exact limits. The explicit constants and integral comparisons below are written derivations. Section 8 gives a further written theorem, including a strictly interior schedule for the original parameter range.

## 2. A joint bound on low-score selections

Pregenerate independent reward arrays $X_{i,n}\sim N(\mu_i,1)$ for $1\le n\le T$, and an independent score array $Z_{t,i}\sim N(0,1)$ for all $0\le t<T$. Each pull reveals the next reward from its arm. The arrays therefore realize exactly the specified sequential experiment. All policy events are measurable, by recursion on the finite decision sequence with measurable scores and deterministic priorities. For the best arm put
$$
S_n=\sum_{s=1}^n(X_{b,s}-\mu_*).
$$
Let $\Phi$ be the standard normal distribution function and $w(z)=1/\Phi(z)-1$. This function is positive and decreasing. For a threshold $\delta>0$ define
$$
q=\mu_*-\delta,\qquad
B_\delta=\{c_b(n)>q\text{ for all }1\le n\le T\}.
$$
Define the reward-dependent charge
$$
H_T(\delta)=\sum_{n=1}^T w(S_n/\sqrt n+\delta\sqrt n),
$$
and the count of low-score inferior selections
$$
L_\delta=\sum_{t=K}^{T-1}\mathbf1\{A_t\ne b,\ Y_{t,A_t}\le q\}.
$$
The charge will only depend on the best-arm reward prefixes. The count includes all inferior arms.

Fix the entire reward array and the score noises strictly before decision $t$. The counts and empirical means at $t$ are then determined. The current score noises remain independent standard normals, even after conditioning on the reward array. On $B_\delta$, if the best arm has count $n$, the probability that its clipped score exceeds $q$ is
$$
g_n=\Phi(S_n/\sqrt n+\delta\sqrt n).
$$
Indeed $c_b(n)>q$, and the raw Gaussian score exceeds $q$ with this probability. Now fix the other arms' fresh scores and let $M$ be their maximum. An inferior selection with score at most $q$ implies both $M\le q$ and $Y_{t,b}\le q$. Conversely $M\le q$ and $Y_{t,b}>q$ force a best-arm selection. Let $\mathcal F_t$ denote the reward array and all past score noises, and put $Q_t=\Pr(M\le q\mid\mathcal F_t)$. By conditional independence, the low inferior event has probability at most $(1-g_n)Q_t$ given $\mathcal F_t$, while the best arm is selected with conditional probability at least $g_nQ_t$. Since $g_n>0$, the following comparison holds even when $Q_t=0$.
$$
\Pr(A_t\ne b,\ Y_{t,A_t}\le q\mid\mathcal F_t)
\le (g_n^{-1}-1)\Pr(A_t=b\mid\mathcal F_t),
$$
on $B_\delta$. Strictness of the forcing comparison handles the possible equal scores after clipping.

Sum over adaptive rounds and average over the past scores, with the reward array still fixed. Each best-arm selection has a distinct previous count $n$, since this count increases by one at each such selection. Its weight $g_n^{-1}-1$ is a term of $H_T(\delta)$. Nonnegativity of all weights therefore bounds the conditional expected count by $H_T(\delta)$ on $B_\delta$. There is also the deterministic bound $L_\delta\le T$. Thus on $B_\delta$ the conditional expectation given the rewards is at most $\min(T,H_T(\delta))$ before integrating over the rewards. On the complement of $B_\delta$ use this last bound alone. Averaging over reward arrays proves
$$
\mathbb E L_\delta\le T\Pr(B_\delta^c)+\mathbb E\min(T,H_T(\delta)). \tag{1}
$$
All prefix probabilities used to estimate the right side concern the original, pregenerated reward law. This avoids conditioning a Gaussian reward sum on the adaptive event that its sample count is reached. The truncation is applied to the entire charge inside its reward expectation.

## 3. Gaussian bounds for possible sample counts

For the centered best-arm sums, and equally for any other arm's centered sums, Gaussian moment generating functions give
$$
\Pr\left(\max_{1\le n\le \min(N,T)}(-S_n)\ge u\right)
\le e^{-u^2/(2N)},\qquad u\ge0, N\ge1. \tag{2}
$$
Here $N$ is an integer. For $\theta>0$ the process $\exp(-\theta S_n-n\theta^2/2)$ is a nonnegative mean-one martingale. On a crossing by time $\min(N,T)$ it reaches at least $\exp(\theta u-N\theta^2/2)$. Stopping at the first crossing or the last available time and applying the martingale expectation identity bounds the crossing probability by $\exp(-\theta u+N\theta^2/2)$. Choose $\theta=u/N$ for $u>0$. The case $u=0$ follows from the bound by one. The same argument for $S_n$ gives the ordinary positive Gaussian prefix-tail estimate.

For $z\ge0$, Gaussian Chernoff and $\Phi(z)\ge1/2$ give
$$
w(z)\le2e^{-z^2/2},\qquad
w(-z)\le C_0(1+z)e^{z^2/2}. \tag{3}
$$
For the second inequality, Gaussian symmetry gives $\Phi(-z)=\Pr(Z\ge z)$ for a standard normal $Z$. Integrate the Gaussian density on $[z,z+1/(1+z)]$. Throughout that interval the difference of the squared exponent from $z^2/2$ is at most $3/2$. Its mass is at least $e^{-z^2/2-3/2}/(\sqrt{2\pi}(1+z))$, and $w(-z)\le1/\Phi(-z)$. Thus $C_0=\sqrt{2\pi}e^{3/2}$ suffices.

**Clipping failures.** The cap uses the [MOSS index of Audibert and Bubeck](https://www.cs.mcgill.ca/~colt2009/papers/022.pdf#page=3). Its concentration estimate is classical. [Jin et al., proof of Lemma 1](https://proceedings.mlr.press/v139/jin21d/jin21d-supp.pdf#page=13) cite [Lattimore and Szepesvári, Lemma 9.3](https://tor-lattimore.com/downloads/book/book.pdf#page=133). We give a direct Gaussian derivation.

In a dyadic block $a\le n<2a$ with $a=2^j$, $j\ge0$, the event $c_b(n)\le\mu_*-\delta$ requires $-S_n\ge n\delta+\sqrt{4n\log_+(m/n)}$. Using $n\ge a$ and $\log_+(m/n)\ge\log_+(m/(2a))$ yields
$$
-S_n\ge a\delta+\sqrt{4a\log_+(m/(2a))}.
$$
Apply (2) with $N=2a$ and discard the nonnegative cross term in the squared threshold. Since $e^{-\log_+(m/(2a))}\le 2a/m$, the crossing probability in the block is at most
$$
\frac{2a}{m}e^{-a\delta^2/4}.
$$
For $v>0$, comparison with the integral of $e^{-vx}$ over $[a/2,a]$ gives $\sum_{j\ge0}2^j e^{-v2^j}\le2/v$. The union bound over blocks meeting $[1,T]$ yields
$$
T\Pr(B_\delta^c)\le16 K/\delta^2. \tag{4}
$$
The dyadic bound applies across the entire clipping boundary, including when $m/(2a)\le1$.

## 4. Fractional moment of the whole charge

Use the exponent $p=2/3$ and the geometric ratio $r=4/3$. For $j\ge0$ put $a=r^j$ and form blocks of integer sample counts $I_j=\{n\in[1,T]\colon a\le n<ra\}$. Let
$$
M_j=\max\big(\{0\}\cup\{-S_n/\sqrt n:n\in I_j\}\big).
$$
If $u>0$ and $M_j\ge u$, then some $n\le\min(\lfloor ra\rfloor,T)$ has $-S_n\ge u\sqrt a$. Thus (2) gives
$$
\Pr(M_j\ge u)\le e^{-3u^2/8}. \tag{5}
$$
This holds also for empty blocks, whose maxima are zero.

**Lemma 1.** For any finite nonnegative random variable $M$ satisfying (5) at every $u>0$ and any $\eta\ge0$,
$$
\mathbb E w(\eta-M)^{2/3}\le C_1e^{-\eta^2/384}
$$
with an absolute constant $C_1>0$.

**Proof.** On $M\le\eta/2$, (3) gives $w(\eta-M)^p\le2^pe^{-p\eta^2/8}$. On $M>\eta/2$, monotonicity and the other bound in (3) give
$$
w(\eta-M)^p\le C_0^p(1+M)^p e^{M^2/3}.
$$
The elementary inequalities $\log(1+x)\le x$ and $(x-16)^2\ge0$ for $x\ge0$ give $(1+x)^p\le e^{x^2/48+16/3}$. Hence on this event the last display is at most $C_0^pe^{16/3}e^{17M^2/48}$. Set $\lambda=35/96$. Since $\lambda-17/48=1/96$ and $M^2>\eta^2/4$, this is at most
$$
C_0^pe^{16/3} e^{-\eta^2/384}e^{\lambda M^2}.
$$
Combining both cases gives a pointwise upper bound of this form with prefactor $2^p+C_0^pe^{16/3}$.

Partition $M^2$ into the intervals $[k,k+1)$, $k\ge0$. By (5), $\Pr(M^2\ge k)\le e^{-3k/8}$, also for $k=0$. Their contributions to the exponential moment sum to at most
$$
\mathbb E e^{\lambda M^2}\le\frac{e^{35/96}}{1-e^{-1/96}}.
$$
This gives the claimed constant by multiplication. In particular, no independence is required for its application to several block maxima.

The block $I_j$ has at most $1+a/3\le 3a$ integers and the argument of $w$ at each of them is at least $\delta\sqrt a-M_j$. For finite sums of nonnegative numbers and $0<p<1$, the power $p$ is subadditive, so $H_T^p$ is bounded by the sum of the block charges raised to $p$. Lemma 1 therefore gives
$$
\mathbb E H_T(\delta)^p
\le3^p C_1\sum_{j\ge0}r^{jp} e^{-\delta^2r^j/384}.
$$
For $v>0$, comparison on $[r^{j-1},r^j]$ yields
$$
\sum_{j\ge0}r^{jp}e^{-vr^j}
\le\frac{p\,\Gamma(p)}{1-r^{-p}}v^{-p}.
$$
Indeed on each interval the exponential is at least its value at the right endpoint, and the integral of $x^{p-1}$ over that interval is $r^{jp}(1-r^{-p})/p$. Summing the integrals and enlarging the domain to $(0,\infty)$ gives the estimate. All sums bounding the actual charge are nonnegative. We conclude that some absolute $C_2>0$ satisfies
$$
\mathbb E H_T(\delta)^{2/3}\le C_2\delta^{-4/3}. \tag{6}
$$
The pointwise inequality $\min(T,y)\le T^{1-p}y^p$ for $y\ge0$ follows separately for $y\le T$ and $y\ge T$. Equations (1), (4), and (6) now prove the following uniform estimate, with an absolute $C_L>0$.
$$
\mathbb E L_\delta\le C_L\left(\frac{K}{\delta^2}+\frac{T^{1/3}}{\delta^{4/3}}\right). \tag{7}
$$
The exponent $p$ must leave room both for the Gaussian exponential moment in Lemma 1 and for the summation over gap scales below. The geometric ratio $r=4/3$ gives the slack $p/2<1/(2r)$ in that moment estimate, while $p>1/2$ makes the large-gap sum finite.

## 5. The uniform regret bound

Initialization contributes exactly $\sum_i\Delta_i$. Divide the adaptive rounds using $x_0=1/\sqrt m=\sqrt{K/T}$. A round selecting an arm with $\Delta_i<x_0$ incurs less than $x_0$, so all such rounds contribute at most $Tx_0=\sqrt{KT}$.

For an arm $i$ with $d=\Delta_i\ge x_0$, call an adaptive selection high if $Y_{t,i}>\mu_*-d/2$ and low otherwise. Bound the two contributions separately.

**High selections.** Their count $J_i$ can be charged to distinct own-arm sample counts before selection. Put $v=d\sqrt m\ge1$ and $n_0=\lceil128\sqrt m/d\rceil$. At $n\ge n_0$ we have $nd^2\ge128v\ge1$ and $m/n\le v^2$. Consequently $\log_+(m/n)\le2\log v\le2v$. The clipping bonus at such a count satisfies
$$
\frac4n\log_+(m/n)\le\frac{8v}{n}\le\frac{d^2}{16}.
$$
If the clipped score exceeds $\mu_*-d/2=\mu_i+d/2$, then so does the cap. The empirical mean must therefore exceed $\mu_i+d/4$. Let $S_{i,n}=\sum_{s=1}^n(X_{i,s}-\mu_i)$. Pathwise,
$$
J_i\le n_0+\sum_{n=1}^T\mathbf1\{S_{i,n}\ge nd/4\}.
$$
Distinct own-arm counts justify the injection of selection times into the summation, which covers all possible Gaussian reward prefixes. Each term has probability at most $e^{-nd^2/32}$. Summing this geometric series and using $e^z-1\ge z$ gives $\mathbb E J_i\le n_0+32/d^2$. Multiply by $d$, use $n_0\le128\sqrt m/d+1$ and $1/d\le\sqrt m$, to obtain
$$
d\,\mathbb E J_i\le d+160\sqrt m. \tag{8}
$$
Summing over the large-gap arms gives at most $\sum_i\Delta_i+160\sqrt{KT}$ since $K\sqrt m=\sqrt{KT}$.

**Low selections.** We use geometric grouping as in [Jin et al. (2023), Section 3](https://proceedings.mlr.press/v202/jin23b/jin23b.pdf#page=5), here with the joint count bound from the clipped rule. Group the gaps of these selections into intervals $[x_j,8x_j)$ where $x_j=8^j x_0$ for $j\ge0$. A low selection in bucket $j$ has score at most $\mu_* - \Delta_i/2\le\mu_*-x_j/2$ and incurs regret less than $8x_j$. Its count is bounded by the joint count $L_{x_j/2}$. Since there are finitely many finite gaps, finitely many buckets suffice to cover every large gap. Their total expected low-selection regret is at most
$$
\sum_{j\ge0}8x_j\mathbb E L_{x_j/2}
\le C_L\sum_{j\ge0}\left(\frac{32K}{x_j}+\frac{8\cdot2^{4/3} T^{1/3}}{x_j^{1/3}}\right).
$$
The first geometric sum is at most $64K/x_0=64\sqrt{KT}$. The second is at most $64 T^{1/3}x_0^{-1/3}$, using $2^{4/3}\le4$ and $8^{-1/3}=1/2$. But
$$
T^{1/3}x_0^{-1/3}=\sqrt T\,K^{-1/6}\le\sqrt{KT}.
$$
The large-gap low regret is thus at most $128 C_L\sqrt{KT}$. Each use of (7) is for the common threshold of one bucket. Hence it incurs the joint count charge once per gap scale.

Adding initialization, small-gap, large-gap high and large-gap low contributions gives
$$
R_\mu(T)\le2\sum_i\Delta_i+(161+128C_L)\sqrt{KT}.
$$
For example $C=163+128C_L$ proves the first part of Theorem 1. The estimates hold for arbitrarily large gaps, as well as gaps approaching zero jointly with the horizon or the number of arms. The additive initialization cost is needed in this unbounded mean model. At $T=K$ there are no adaptive rounds and the initialization cost alone gives the regret.

## 6. Fixed-instance upper limit

For the Gaussian inverse-tail first moment at fixed slack and the complementary high-score count estimate, see [Lattimore and Szepesvári, Exercise 36.6(a)–(b)](https://tor-lattimore.com/downloads/book/book.pdf#page=484). We include the argument to show how the original cap affects the calculation. For the exact coefficient, a low-score threshold $\delta$ can be held fixed while $T$ diverges. We first establish a first-moment bound for $H_T(\delta)$ that is uniform in $T$ for any fixed $\delta>0$.

Fix a positive sample count $n\le T$, let $Z=S_n/\sqrt n$, set $\eta=\delta\sqrt n$, and write $h=\delta/2>0$. Thus $\eta\ge2h$ and $\Pr(-Z\ge u)\le e^{-u^2/2}$ for $u\ge0$. Apply (3) and split into three cases.

On $\eta+Z\ge\eta/2$, the contribution to the expectation of $w(\eta+Z)$ is at most $2e^{-\eta^2/8}$. On $0\le\eta+Z<\eta/2$, the integrand is bounded by two and $-Z>\eta/2$, so the same expectation bound holds.

On $\eta+Z<0$ let $y=-(\eta+Z)$. Divide this event into intervals $kh\le y<(k+1)h$ for integers $k\ge0$. Its contribution from interval $k$ is at most
$$
C_0(1+(k+1)h)e^{(k+1)^2h^2/2}e^{-(\eta+kh)^2/2}.
$$
Here the last factor bounds the probability by the Gaussian tail of $-Z$. Since $e^u\ge\max(1,u)$ for $u\ge0$,
$$
1+(k+1)h\le(1+h+2/h)e^{kh^2/2}.
$$
Combining the three exponential factors gives an exponent at most $h^2/2-\eta^2/2-kh^2/2$, using $\eta\ge2h$. Summing the geometric series proves
$$
\mathbb E w(\eta+Z)\le4e^{-\eta^2/8}+D_h e^{-\eta^2/2},
$$
where $D_h=C_0(1+h+2/h)e^{h^2/2}/(1-e^{-h^2/2})$ is finite. In particular,
$$
\mathbb E H_T(\delta)\le C_\delta,\qquad
C_\delta=\frac{4+D_{\delta/2}}{1-e^{-\delta^2/8}}. \tag{9}
$$
This follows by summing the geometric upper bound $(4+D_h)e^{-n\delta^2/8}$ over $n\ge1$. The constant can grow as $\delta$ decreases. By (1), (4) and (9),
$$
\mathbb E L_\delta\le 16K/\delta^2+C_\delta.
$$
This last bound is independent of $T$ for fixed $K$ and fixed $\delta$.

Now fix a particular inferior arm $i$. Choose $\delta,\xi>0$ such that $d=\Delta_i-\delta-\xi>0$, put $q=\mu_*-\delta$, and let $n_0=\lceil2\log T/d^2\rceil$. Every adaptive selection of $i$ falls into at least one of the following groups.

- Its selected score is at most $q$. Such selections are bounded by $L_\delta$.
- Its own count before selection is below $n_0$. At most $n_0$ selections can occur with such counts.
- Its empirical mean exceeds $\mu_i+\xi$. Charge such selections to distinct own-arm prefix deviations. Their expected total is at most $\sum_{n\ge1} e^{-n\xi^2/2}<\infty$.
- It exceeds score $q$, with count $n\ge n_0$ and empirical mean at most $\mu_i+\xi$.

For the last group, condition on the reward array and past score noises, so $n$ and the empirical mean are known. Since the cap only decreases the score, exceeding $q$ requires $Z_{t,i}>d\sqrt n$. Its conditional probability is bounded by $e^{-nd^2/2}\le 1/T$. The expected number of rounds with such an event is at most one over the whole horizon. This also bounds the expected selections in that group.

Together with initialization and rounding of $n_0$, these four bounds give
$$
\mathbb E N_i(T)\le\frac{2\log T}{(\Delta_i-\delta-\xi)^2}+C_{i,\delta,\xi,K}, \tag{10}
$$
with a finite constant independent of $T$. One may take $C_{i,\delta,\xi,K}=16K/\delta^2+C_\delta+3+(1-e^{-\xi^2/2})^{-1}$. First take the limsup as $T$ tends to infinity, then send the two positive slacks to zero while maintaining their sum below $\Delta_i$. This proves
$$
\limsup_{T\to\infty}\frac{\mathbb E N_i(T)}{\log T}\le2/\Delta_i^2. \tag{11}
$$
It also gives $O(\log T)$ expected counts for each inferior arm at every fixed instance in the model.

## 7. Matching lower limit by a finite-prefix change of measure

The target lower bound is the classical [Lai–Robbins information coefficient](https://doi.org/10.1016/0196-8858(85)90002-8). We give a finite-prefix argument to account directly for the dependence of this policy on the horizon. Fix an inferior arm $i$ and a real number $c$ with $0<c<2/\Delta_i^2$. Choose a mean shift $d>\Delta_i$ close enough to $\Delta_i$ that $cd^2/2<1$. Let $\nu$ be the environment obtained by raising only arm $i$'s mean by $d$. Its unique best arm is $i$. At any given horizon the policy parameters, tie priorities and initialization are identical under $\mu$ and $\nu$.

For each sufficiently large $T$ put $\ell_T=\lfloor c\log T\rfloor$ and $E_T=\{N_i(T)\le\ell_T\}$. For these horizons $1\le\ell_T\le T/2$. Under $\nu$, (10) bounds the total expected number of pulls of all arms other than $i$ by $C'\log T$ for a fixed finite $C'>0$. The event $E_T$ entails at least $T-\ell_T\ge T/2$ such pulls. Markov's inequality gives
$$
\Pr_\nu(E_T)\le2C'\log T/T. \tag{12}
$$

**Locality of the event.** For this policy, two reward arrays with the same first $\ell_T$ rewards of arm $i$, the same other-arm arrays and the same score array must agree on $E_T$. Indeed, until a decision selects arm $i$ for the $(\ell_T+1)$st time, every consumed reward agrees and each next decision is a fixed function of the same history and fresh equal scores. This next selection, if it occurs within the horizon, is enough to falsify $E_T$ in both arrays. If it never occurs, the event is true in both. In particular, the law of $E_T$ under $\nu$ is the same as under the partially shifted reward law which raises just the first $\ell_T$ coordinates of arm $i$ by $d$.

The density of the partially shifted experiment relative to the original full experiment is exactly $e^{-V_T}$, where
$$
V_T=\ell_T d^2/2-d\sum_{s=1}^{\ell_T}(X_{i,s}-\mu_i).
$$
This follows by multiplying the Gaussian density ratios over the changed coordinates, with all other reward coordinates and all score coordinates left at their original law. Since the event $E_T$ is local as just proved, for every $u\in\mathbb R$ we have
$$
\Pr_\nu(E_T)
\ge e^{-u}\Pr_\mu(E_T,\ V_T\le u). \tag{13}
$$
This compares a deterministic prefix of the reward tape, including only coordinates relevant to this event.

Set $\kappa=(1-cd^2/2)/4>0$ and $u=(1-\kappa)\log T$. Since $\ell_T\le c\log T$ and $cd^2/2\le1-2\kappa$, the event $V_T>u$ implies
$$
-\sum_{s=1}^{\ell_T}(X_{i,s}-\mu_i)>\kappa\log T/d.
$$
The centered sum is Gaussian with variance $\ell_T\le c\log T$. Its lower-tail estimate gives
$$
\Pr_\mu(V_T>u)\le T^{-\kappa^2/(2cd^2)}.
$$
Combining this with (12)–(13) yields
$$
\Pr_\mu(E_T)\le\frac{2C'\log T}{T^\kappa}+T^{-\kappa^2/(2cd^2)}\longrightarrow0.
$$
Thus $\mathbb E_\mu N_i(T)\ge\ell_T\Pr_\mu(N_i(T)>\ell_T)$, whose ratio to $\log T$ has liminf at least $c$. Since $c$ can approach $2/\Delta_i^2$ from below, this proves the required liminf. Combining it with (11) gives the individual count limits in Theorem 1. Multiplying by the fixed gaps and summing over the finite set of arms gives the regret limit.

## 8. Written extension to interior schedules

The theorem above answers the archived question at $\rho=1$. The next result also handles the original strict parameter interval. This section is a written proof. The Lean certificate covers Theorem 1.

**Theorem 2.** Keep $\alpha=4$ and all the assumptions on rewards and orders in Theorem 1. At each horizon use any single deterministic $\rho=\rho(K,T)\in[1/2,1]$ throughout the run. In the raw score replace $Z_{t,i}/\sqrt{n_i}$ by $Z_{t,i}/\sqrt{\rho n_i}$. Keep the same cap. There is one absolute constant for the bound
$$
R_\mu(T)\le C\left(\sqrt{KT}+\sum_i\Delta_i\right)
$$
simultaneously for all these choices. If for a fixed $K$ the parameters converge to $\rho_\infty$, then at every fixed instance with that many arms and every $i\ne b$,
$$
\lim_{T\to\infty}\frac{\mathbb E_\mu N_i(T)}{\log T}
=\frac{2}{\rho_\infty\Delta_i^2},\qquad
\lim_{T\to\infty}\frac{R_\mu(T)}{\log T}
=\sum_{i\ne b}\frac{2}{\rho_\infty\Delta_i}.
$$
In particular $\rho(K,T)=T/(T+1)$ lies strictly between $1/2$ and $1$ for every $T\ge K\ge2$ and gives both requested guarantees. For constant interior $\rho$ the limit agrees with the coefficient stated by Jin et al. The proof below includes a direct lower bound for that coefficient. For comparison, [Fan and Glynn, Section 4, Proposition 1, equation (107)](https://arxiv.org/pdf/2210.05660v1#page=27) give the corresponding almost-sure logarithmic counts for unclipped Thompson sampling tuned to a fixed Gaussian variance. Here we prove expected counts under the horizon-dependent cap and allow a different parameter at each horizon. No rate of convergence of the parameters is required.

### Uniform upper bounds

The conditional argument of Section 2 holds with $w_\rho(x)=w(\sqrt\rho\,x)$ in place of $w(x)$ because the probability of clearing the threshold is now $\Phi(\sqrt\rho\,x)$ on the good-cap event. The modified function is decreasing, and (1) still holds with
$$
H_{T,\rho}(\delta)=\sum_{n=1}^{T} w_\rho(S_n/\sqrt n+\delta\sqrt n)
$$
in place of $H_T(\delta)$. The cap and all reward laws are unchanged. For $x\ge0$ equation (3) gives
$$
w_\rho(x)\le 2 e^{-x^2/4}.
$$
For $x\le0$ monotonicity gives $w_\rho(x)\le w(x)$. On $M\le\eta/2$ in Lemma 1 we therefore have $w_\rho(\eta-M)^p\le 2^p e^{-p\eta^2/16}$, which still has $p/16>1/384$. On the other event $\sqrt\rho(\eta-M)\ge-M$, so the same bound by $w(-M)^p$ applies. This proves (6) for the modified charge with the same absolute constant. The high-selection bound (8) uses the cap alone. Thus (7) and the gap summation of Section 5 prove the asserted uniform regret bound.

For fixed $\delta>0$, the first case of Section 6 now contributes at most $2e^{-\eta^2/16}$ to the expectation of $w_\rho(\eta+Z)$. The second case still contributes at most $2e^{-\eta^2/8}$ and the negative-argument case can only decrease. Summing as in (9) gives $\mathbb E H_{T,\rho}(\delta)\le(4+D_{\delta/2})/(1-e^{-\delta^2/16})$, independent of both $\rho$ and $T$. In the high-score argument for arm $i$, use
$$
n_0=\left\lceil\frac{2\log T}{\rho(\Delta_i-\delta-\xi)^2}\right\rceil.
$$
Above this count and with empirical mean at most $\mu_i+\xi$, the chance of exceeding $\mu_*-\delta$ is again at most $1/T$. The remaining counts in Section 6 obey the same estimates. Together these give
$$
\mathbb E N_i(T)\le\frac{2\log T}{\rho(\Delta_i-\delta-\xi)^2}+C'_{i,\delta,\xi,K}
$$
with a finite constant independent of $\rho$ and $T$. The per-arm upper limit follows on taking $T$ to infinity and then decreasing the slacks to zero.

### A direct lower bound for the inflated scores

Fix $i\ne b$ and $0<c<2/(\rho_\infty\Delta_i^2)$. Choose $\varepsilon>0$ so small that
$$
\frac{\rho_\infty c}{2}(\Delta_i+2\varepsilon)^2<1,\qquad
\Delta_i+2\varepsilon<\frac{2}{\sqrt c}.
$$
Both conditions are possible because $c\Delta_i^2<2/\rho_\infty\le4$. Fix a number $\beta<1$ strictly larger than the first displayed expression and put $q=\mu_*+\varepsilon$, $h_T=\lfloor c\log T\rfloor$. Eventually $1\le h_T<T$ and $h_T/\log T\to c$.

Use common infinite potential reward streams for all horizons and fix a realization on which every stream's empirical averages converge to its mean. Such realizations have probability one. We use the first $T$ reward values per arm for a run of length $T$, with a score array independent of the streams. This conditioning leaves all fresh score noises independent and standard normal. For each sufficiently large $T$ the following comparisons hold for **every** adaptive history with current count $1\le n_i\le h_T$.

First, the cap of arm $i$ exceeds $q$. Indeed for all sufficiently large counts $n_i$, its empirical mean is at least $\mu_i-\varepsilon$. The bonus is nonincreasing in the count and at $h_T$ converges to $2/\sqrt c$. For the finitely many smaller counts the bonus diverges as $T$ grows.

Second, the raw draw of arm $i$ exceeds $q$ with probability at least $T^{-\beta}$ eventually, uniformly over these counts. At the finitely many smaller counts there is a fixed positive lower bound since the means are fixed on the stream and $\rho\in[1/2,1]$. At larger counts the probability is at least
$$
\Phi\big(-\sqrt{\rho c\log T}\,(\Delta_i+2\varepsilon)\big).
$$
The Gaussian lower bound used in (3) makes this at least a constant times $T^{-\rho c(\Delta_i+2\varepsilon)^2/2}/(1+\sqrt{\log T})$. The exponent is eventually separated below $\beta$ by a fixed margin.

Third, all other raw scores are at most $q$ with probability at least some $u>0$ independent of $T$ and of their current counts. For each arm $j\ne i$ the empirical average is eventually below $q$ because $\mu_j<q$. At those counts the probability is at least one half. At the finitely many others it has a positive minimum over the compact parameter interval. Multiply the per-arm bounds using independence. The resulting $u$ can depend on the fixed streams and instance.

These three facts force selection of $i$ with conditional probability at least $uT^{-\beta}$ while its count is at most $h_T$. For a direct count argument, define $I_t$ to be the indicator of selecting $i$ at adaptive decision $t$ if its previous count is at most $h_T$, and set $I_t=1$ if that threshold has already been exceeded. Condition on the streams throughout. Given the past, the conditional expectation of $e^{-I_t}$ is at most $1-(1-e^{-1})uT^{-\beta}$. Iterating this bound over the $T-K$ decisions gives
$$
\Pr(N_i(T)\le h_T\mid\text{reward streams})
\le \exp\!\left(h_T-(1-e^{-1})u(T-K)T^{-\beta}\right).
$$
Indeed on the event on the left the indicators sum to $N_i(T)-1\le h_T$, with one initial pull already counted. The right side tends to zero for every convergent collection of streams. Bounded convergence applied to the conditional probabilities gives $\Pr(N_i(T)>h_T)\to1$. Consequently the lower limit of the expected count divided by $\log T$ is at least $c$. Let $c$ increase to $2/(\rho_\infty\Delta_i^2)$. This proves the count limits and hence the regret limit.
