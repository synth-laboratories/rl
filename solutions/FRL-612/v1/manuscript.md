# Which rewards are fixed? Two rates for private contextual bandits

An experiment can have exactly the privacy guarantee requested in a fixed-input definition and have no such guarantee on a table of potential rewards. In this problem the difference can change the minimax regret from sublinear to linear.

Here is the proposed answer. We prove matching bounds up to logarithms in a high-privacy regime of the fixed-scalar formulation, with a joint dependence on the dimension and the number of arms. One of the terms comes from **testing whether the chosen action affects the observed reward**. We also give a constructive bound for privacy on entire reward tables. We do not obtain the minimax curve at all privacy parameters.

## 1. Two experiments

There are $T$ rounds and $K\ge2$ arm labels. The menu $X_t=(x_{ta})_{a=1}^K$ consists of vectors of Euclidean norm at most one in $\mathbb R^d$, $d\ge1$. Repetitions are allowed. Menus are arbitrary and fixed before play. After seeing the menu the learner plays a label $A_t$ and sees a scalar reward of conditional mean $x_{tA_t}^\top\theta$, where $\|\theta\|\le1$. Noise is conditionally $1$-sub-Gaussian given past interactions, the current menu and the chosen action. We use the stochastic bandit convention that private coins of the learner are independent of the environment given the public interaction on which the environment acts. We allow bounded signed rewards, in particular $\{-1,1\}$. The upper bounds permit unbounded rewards under the stated tail assumption. Regret is the expectation of the sum of gaps $\max_a x_{ta}^\top\theta-x_{tA_t}^\top\theta$.

For privacy, fix deterministic inputs and take probability over the policy's coins. Any two tapes differing at one position $i$ must give laws $P,Q$ of the **other** labels $(A_t)_{t\ne i}$ satisfying $P(E)\le e^\varepsilon Q(E)+\delta$ for all events, in both orders.

* **Scalar tape.** An entry is $(X_t,r_t)$. The experiment returns the fixed number $r_t$ for *any* label chosen at $t$.
* **Table.** An entry is $(X_t,(r_{ta})_{a=1}^K)$. The experiment returns $r_{tA_t}$. The whole entry can be replaced.

Table privacy implies scalar privacy by taking constant rows. Neither formulation gives the learner access to unplayed rewards. These are tests of the randomized policy. Its stochastic regret is evaluated in the bandit model, where changing the selected label can change the conditional mean.

[Azize and Basu's COLT problem, Definitions 1 and 2](https://proceedings.mlr.press/v247/azize24a/azize24a.pdf#page=2) uses a context and one reward at each position, with future labels as output. [Saha et al., Definition 5](https://arxiv.org/pdf/2611.40126v1#page=5) display scalar inputs and all other labels. [Zhou, pp. 3–4, Definition 2.2](https://arxiv.org/pdf/2612.04644v1#page=3) specifies one potential response for every action, with all other labels as output. We use the all-other output of the catalogue. Our scalar lower bound needs only future outputs. We take these displays literally as executions on fixed inputs. They are distinct from conditioning stochastic play on the event that a particular reward history occurred.

Put $q=\min\{K,d\}$ and $b=\min\{d,\log(2K)\}$. The symbol $\widetilde O$ in the theorems can hide powers of $\log(2dT/\delta)$, **without** hiding further dependence on $K$. Write $\widetilde\Theta$ with the same convention.

**Theorem 1 (scalar tapes).** For every $0<\delta<1/2$ there is a $(0,\delta)$ policy of regret
$$
  \widetilde O\left(\sqrt{dTb}+d^{1/4}\sqrt{qT}\right).                    \tag{1}
$$
For $T\ge C d^3$, $0\le\varepsilon\le1/T$ and $0<\delta\le1/T^2$, the minimax regret has this order up to the indicated logarithms. In dimension one, $(0,0)$ suffices for $O(\sqrt T)$ when rewards are in $[-1,1]$, and $O(\sqrt{T\log(2T)})$ for the sub-Gaussian model.

**Theorem 2 (tables).** For $0<\varepsilon\le1$, $0<\delta<1/2$, a table-private policy achieves
$$
 \widetilde O\left(\sqrt{dTb}+d^{3/2}/\varepsilon\right).                  \tag{2}
$$
Even in dimension one, table privacy can require order $T$ regret when $\varepsilon\le1/T$ and $\delta\le1/T^2$ for sufficiently large $T$. All upper bounds can be capped at $2T$.

### Rounding a reward

The algorithms below use the following reduction. Let $B=\sqrt{100\log(20T)}+1$. Convert an observed reward $r$ to a fresh sign $Y$ of mean $\operatorname{clip}(r/B,-1,1)$. This defines the policy even on arbitrary privacy tapes. In the regret experiment we can analyze ideal signs with conditional mean $x^\top\theta/B$ at the played arm. Indeed the conditional absolute clipping bias before division by $B$ is bounded by $2\int_{B-1}^\infty e^{-s^2/2}\,ds$, uniformly in the past. The total variation cost for one sign is at most this bound divided by $2B$. Coupling sequentially until the first mismatch costs less than $1/T$ in expected cumulative regret. The learner must discard the raw reward once rounded. In the ideal experiment each arm and time can be assigned its own independent sign with the specified mean, and only the played sign revealed. This observation will allow conditioning on designs that are independent of the signs used in a particular regression.

## 2. Two arms suffice to see the distinction

Take $d=1$, with any $K$. Until making a permanent choice of sign, play uniformly between a largest and a smallest feature, ties resolved by index. Use a fresh fair sign $U_t$ to choose respectively the larger or smaller extreme, even in a tie. Retain only $W_t=U_tY_t$. On a fixed scalar tape this is a fair sign independent of the entry. In particular it remains fair conditional on the complete past. After
$$
 \left|\sum_{i\le t} W_i\right|>\sqrt{2t\log(4T^3)}
$$
choose the extreme of the indicated sign on every subsequent menu. At any replaced position, conditional on the past, the transition of the retained state has the same law under both scalar tapes. The hidden label at that position is excluded. Subsequent outputs use only that state, fresh randomness and unchanged inputs. This proves $(0,0)$ privacy for all the other labels jointly.

While exploring, the conditional mean of $W_t$ in ideal stochastic play is $\theta(\max_a x_{ta}-\min_a x_{ta})/(2B)$. Analyze the continuation that keeps exploring for all $T$ steps. By Hoeffding's inequality and a union bound, with probability at least $1-1/(2T^2)$ every centered prefix sum is within its displayed threshold. Every crossing has the correct sign when $\theta\ne0$. Before crossing, the sum of absolute conditional means is at most twice the threshold, since the means have a common sign. Each actual gap is at most $2B$ times the absolute mean. Adding at most two for the crossing round proves a first bound of order $B\sqrt{T\log(2T)}$. We remove the extra logarithmic factor from the stopping rule below.

For the table comparison take constant menus with features $-1,1$ and deterministic rewards $\theta x$ for $\theta=\pm1$. Write $p_t^+,p_t^-$ for the probabilities of the positive feature. The label at $t$ is protected against changes to the first $t-1$ rows under table privacy. The entry at $t$ has the same menu and its reward has yet to be seen. Changing one earlier row at a time gives
$$
 p_t^+\le e^{(t-1)\varepsilon}p_t^-+\delta\sum_{j=0}^{t-2}e^{j\varepsilon}
 \le e p_t^- + e/T .
$$
Thus $(1-p_t^+)+p_t^-\ge(1-e/T)/e$. Averaging regret over the two parameters proves the linear lower bound. The same comparison applies if the protected output consists only of future labels. The scalar guarantee is insufficient when table privacy is intended.

### A sharp two-policy bound without stopping

Here is an alternative update. It works against either of two fixed policies that use only time and the current menu, one suggesting a label called $+$ and the other a label called $-$ on every menu. The suggestions may coincide. For dimension one use the largest and smallest features. Write $m_+,m_-$ for the two conditional reward means on the current menu. For rewards bounded by one take $B=1$ in the rounding step, which is then exact. Otherwise work with the ideal signs from §1.

Take $0<\eta\le1$ and start with weights $p=q'=1/2$. In this calculation write $q'=1-p$, reserving $q$ for the dimension parameter. Put
$$
 \bar p=(1-\eta)p+\eta/2,\qquad r=2\min(\bar p,1-\bar p).
$$
With probability $r$ run a comparison. Choose by a fresh fair sign $U$ and let $h=\eta UY/(2r)$. Otherwise play the more likely suggestion under $\bar p$ and let $h=0$. Then the probability of using suggestion $+$ is $\bar p$. The weights at the next round are proportional to
$$
 \frac{p}{1-q'h},\qquad \frac{q'}{1+p h}.
$$
Keep only those normalized weights. On any fixed scalar tape the transition is a mixture of no change and two equally likely updates with opposite $h$. This mixture depends on the incoming state alone, so the all-other argument of §2 applies unchanged.

The denominator $Z$ that normalizes the two weights satisfies
$$
 Z=1+\frac{p q' h^2}{(1-q'h)(1+p h)}\le 1+4p q'h^2,
$$
since $r\ge\eta$ and $|h|\le1/2$. Thus both weights remain strictly positive. Using $\log z\le z-1$ on $Z$ and each individual denominator, the change in log weight is at least $q'h-4pq'h^2$ for $+$ and $-p h-4pq'h^2$ for $-$. In ideal stochastic play,
$$
 \mathbb E[h\mid\text{past}]=\eta(m_+-m_-)/(4B),\qquad
 \mathbb E[h^2\mid\text{past}]=\eta^2/(4r).
$$
Since $r\ge 2\min(p,q')\ge p q'$, the expected quadratic charge per round is at most $\eta^2$. Using $\bar p$ in place of $p$ costs at most $\eta$ in expected reward. The expected increment of either log weight is therefore at least $\eta/(4B)$ times the expected regret to that suggestion in the round, minus $2\eta^2$. Sum and bound the final log weight by zero. Against either fixed policy the expected regret in the ideal experiment is at most
$$
 4B(\log(2)/\eta+2\eta T).
$$
Take $\eta=T^{-1/2}$. For $d=1$ one of the two policies is optimal throughout. This proves the asserted rates including the case $B=1$ with bounded rewards.

### Many policies at zero privacy parameters

There is also an exact $(0,0)$ guarantee in every fixed dimension. Take $N\ge2$ fixed policies that depend only on time and the current menu. Maintain positive weights $p_i$ summing to one, initially uniform. Take $0<\eta\le 1/(4N)$, $\gamma=2N\eta$ and $s_i=(1-\gamma)p_i+\gamma/N$. Draw independent indices $I,J$ from $s$, then choose between their suggestions by a fair sign $U$, positive for $I$. With $Y$ as before, set
$$
 h_i=\eta UY\left(\frac{\mathbf1\{I=i\}}{s_i}-\frac{\mathbf1\{J=i\}}{s_i}\right).
$$
Use the normalized weights proportional to $p_i/(1-h_i)$. Keep no other record. Conditional on the ordered pair and incoming state, $UY$ is fair on a fixed scalar tape. Thus the entire transition again has a law independent of this row, even when the labels coincide.

In ideal stochastic play let $m_i$ denote each suggestion's reward mean. Conditional on the past,
$$
 \mathbb E h_i=\eta(m_i-s^\top m)/B,\qquad
 \mathbb E h_i^2\le 2\eta^2/s_i .
$$
Indeed the conditional expectation of $UY$ given the pair is $(m_I-m_J)/(2B)$. Since $|h_i|\le1/2$, the normalizer is at most $1+\sum_i p_i(h_i+2 h_i^2)$ by the geometric remainder formula. Taking expected log increments gives, for every index $j$,
$$
 \mathbb E[\Delta\log p_j]\ge
 \eta(m_j-p^\top m)/B-8N\eta^2 .
$$
Here $p_i/s_i\le2$. Playing from $s$ instead of $p$ costs at most $2\gamma$ per round. As a result expected regret to each fixed policy is at most $B(\log(N)/\eta+12N\eta T)$, up to the clipping error. Optimizing $\eta$ or using the trivial $2T$ bound when $T$ is too small yields $O(B\sqrt{NT\log N})$. This uses the usual finite-expert importance weighting idea. The comparison sign is essential for the privacy calculation.

For $d\ge2$, take greedy policies for a Euclidean $\xi$-net of the unit sphere of size at most $C_d\xi^{1-d}$ for $0<\xi<1$. For instance disjoint balls of radius $\xi/2$ around a maximal separated set lie in a shell with radii $1\pm\xi/2$, giving this size by volume comparison. The closest net point to the direction of a nonzero parameter loses at most $2\xi$ per menu. At parameter zero all gaps vanish. With $\xi=T^{-1/(d+1)}$ for $T\ge2$, the result is $\widetilde O_d(T^{d/(d+1)})$ at $(0,0)$, where only logarithms of $2T$ are suppressed. No polynomial dependence on dimension is asserted.

## 3. A test with a private reference experiment

The following construction explains the second term in (1). We need a policy that behaves predictably on every fixed scalar tape, but can change its behavior in response to evidence of an effect of actions on rewards.

For each menu choose a deterministic distribution $p_t$ on the labels and let $m_t$ and $C_t$ be the mean and covariance of its feature. Require
$$
  \big(\theta^\top(x_{ta}-m_t)\big)^2\le q\,\theta^\top C_t\theta
  \quad\text{for every }a,\theta.                                      \tag{3}
$$
Such a distribution depends on the current menu alone. Use lifted vectors $(x_{ta},1)$ in their linear span of dimension $r\le\min(K,d+1)$. Maximize the log determinant of their second moment on that span, with a fixed tie rule. A nonsingular mixture exists there. Differentiation toward any point mass shows that each squared Mahalanobis length is at most $r$. Centering the first block subtracts one from this bound for the centered features. Equivalently the new moment matrix has diagonal blocks $C_t,1$ on the transformed span, giving (3) by Cauchy–Schwarz. One may take the least Euclidean norm maximizer, selecting by rank strata to ensure measurability.

**Reference.** Always draw labels independently from these distributions. Let $g_i=(x_{iA_i}-m_i)Y_i$. Under a forced scalar tape,
$$
 \mathbb E g_i=0,\qquad \mathbb E g_i g_i^\top=C_i.
$$
The second identity uses $Y_i^2=1$. Under ideal stochastic play the second identity remains true, while $\mathbb E g_i=C_i\theta/B$. Within either experiment the vectors are independent for fixed menus. In the first, sign rounding is independent of the label even if the predetermined scalar is extreme.

For each prefix of length $s$ put
$$
 C=\sum_{i\le s} C_i,\qquad M=8I+C,\qquad
 Q_s=\left\|M^{-1/2}\sum_{i\le s}g_i\right\|^2-\operatorname{tr}(M^{-1}C).
$$
Use $L=\log(100dT^3/\delta)$ and the threshold $D=c_0\sqrt d\,L^2$, with a sufficiently large absolute constant. Play the reference policy until the first $Q_s>D$. Starting at $s+1$, discard the prefix and run a new nonprivate learner with regret $\widetilde O(\sqrt{dTb})$. Section 7 supplies such a learner by omitting perturbations and using unit weights. Only the first crossing is used.

### Why the test works

We give the estimates, including their dependence on dimension. We use the usual scalar Bernstein and Freedman inequalities. In either application a centered sum with increments bounded by $h$ in absolute value and conditional variance sum at most $v$ has two-sided deviation at most $2\sqrt{v u}+2h u$ outside probability $2e^{-u}$. For a random variance bound the exception concerns the intersection of the deviation with the event that the variance sum is at most $v$.

Fix the end $s$ before doing any whitening. For $i\le s$ define
$$
 z_i=M^{-1/2}g_i,\quad H_i=M^{-1/2}C_i M^{-1/2},\quad
 \mu_i=\mathbb E z_i,\quad \xi_i=z_i-\mu_i,\quad R_j=\sum_{i\le j}\xi_i.
$$
Then $\|\xi_i\|\le2$, $\mathbb E\xi_i\xi_i^\top\preceq H_i$, and $\sum H_i\preceq I$. We claim, simultaneously over prefixes with exception probability at most $\delta/(4T)$ for each experiment,
$$
 \left|\|R_s\|^2-\sum_{i\le s}\mathbb E\|\xi_i\|^2\right|
 \le c_1\sqrt d\, L^2 .                                                \tag{4}
$$
Indeed the diagonal sum of centered squared lengths has total variance at most $4\sum\operatorname{tr} H_i\le4d$. For the cross terms take fixed orthonormal eigenbases of all $H_i$. By scalar Bernstein, every coordinate of $R_{i-1}$ in the corresponding basis is bounded by $c_2 L$ except on the stated scale of probability. It suffices to take $u=4L$ and union bound over at most $dT^2$ projections. Thus
$$
 \sum_{i\le s}R_{i-1}^\top H_i R_{i-1}\le c_2^2 L^2 d,\qquad
 \max_{i\le s}\|R_{i-1}\|\le c_2 L\sqrt d .
$$
The cross terms $2R_{i-1}^\top\xi_i$ are martingale differences with total conditional variance at most four times the first sum. Stop **before** any increment violating the predictable norm condition on $R_{i-1}$, bounding each increment by $4c_2L\sqrt d$. Freedman's inequality with the displayed variance bound gives (4). This argument uses only deterministic bases, even when the number of arms is exponential.

The same scalar inequality applied to the deterministic direction of $\mu=\sum_{i\le s}\mu_i$ gives $|2\mu^\top R_s|\le\|\mu\|^2/4+c_3 L^2$. Include these events in the same union bound, using $u=4L$ throughout. Expanding,
$$
 Q_s=\|\mu\|^2-\sum_{i\le s}\|\mu_i\|^2+
       2\mu^\top R_s +\|R_s\|^2-\sum_{i\le s}\mathbb E\|\xi_i\|^2.
$$
In the scalar experiment all means vanish, so no threshold is crossed on this event. The policy agrees with its reference on a fixed tape except with probability at most $\delta/(4T)$. The reference law for labels other than $i$ is the same on both neighboring tapes. The triangle inequality for total variation gives $(0,\delta)$ privacy, without any assumption on the policy after a crossing.

In the ideal stochastic experiment put $U=\theta^\top C\theta$. Since $C_i\preceq I$ and $M\succeq8I$, spectral calculus gives
$$
 \|\mu\|^2=\theta^\top C M^{-1}C\theta/B^2\ge(U-8)/B^2,\qquad
 \sum\|\mu_i\|^2\le U/(8B^2).
$$
It follows that every prefix without a crossing has $U\le c_4 B^2\sqrt d\,L^2$. By (3) the **realized** sum of gaps on such a prefix is at most $2\sqrt{qTU}$. Include at most two for the crossing itself. This reasoning uses the reference continued on the whole sequence, so there is no conditioning on a low test statistic. After a crossing, a fresh learner faces a fixed suffix with fresh signs, and its bound is uniform over all starting times. Charging $2T$ on the exceptional event and using §1 for rounding proves (1).

The proof exploits a distinction between two probability laws. The trigger is rare for every fixed scalar input. Under stochastic interaction a single fixed input need not describe what would happen for all realizations of the policy's coins. The argument gives no reason for the trigger to be rare on a reward table.

## 4. Lower bound from an unknown subspace

We show why the testing term in (1) can be necessary. In the lower bound one direction in each menu can have a nonzero reward. The learner can try to recognize it by comparing many menus. At sufficiently strong privacy, that comparison cannot yield many observations of these directions on the null experiment. The alternatives have to be compared with this null **after averaging over the parameter**. A direct bound on the information required to estimate the parameter would miss the possibility of changing behavior as soon as there is evidence for any signal.

Take $m=\lfloor d/2\rfloor\ge2$, $k=\min(K,m+1)$, and draw a uniformly random $m$-dimensional subspace $V$ of $\mathbb R^d$. At each time independently given $V$, form an ordered orthonormal frame of size $k$ as follows.

1. Choose a uniformly random position $J_t$. Put an independent uniform unit vector $v_t$ from $V$ there.
2. In the remaining positions put a uniform ordered orthonormal frame from $V^\perp$, independently. Duplicate the first position to reach $K$ labels if necessary. Treat each copy as the same position as its original when counting plays.

These menus are sampled before play. Identify $V$ with $\mathbb R^m$ in an orthonormal basis. A single frame without conditioning on $V$ is Haar distributed for each fixed $J_t$, by orthogonal invariance. In particular $J_t$ is independent of that menu.

### Counting under the null

At parameter zero let rewards be independent fair signs. Write $P_0$ for this law including the menus and their hidden variables. Call a play of position $J_t$ a hit. For a fixed tape of these signs the law of $A_t$ changes by at most a factor $e$ and an additive $e/T$ upon replacing all earlier menus by a fixed list, since $\varepsilon T\le1$ and $\delta T^2\le1$. This follows by applying privacy once per earlier menu to the event that the chosen label belongs to the given position. The comparison is pointwise in the whole menu realization and $J_t$. With fixed earlier menus, nonanticipation and independence of the signs make the mean hit probability $1/k$. Consequently,
$$
 \mathbb E_0\,\#\text{hits}\le e T/k+e.
$$
This argument works even for future-only privacy. It uses fixed signs sampled independently of actions, a property specific to the null.

Fix a large absolute constant $A$, for example $10^5$. Stop just after $n=\lceil A T/k\rceil$ hits or after $T$ rounds, whichever comes first. We use this argument for $k\ge 10^4 A$ so $n/T$ is small. Bounded $k$ will be covered by the ordinary lower bound. By Markov's inequality the null probability of reaching $n$ hits is less than $1/100$. Stopping is for the comparison only and is allowed to use the hidden positions.

Let $N$ be the stopped number of hits, $S$ the sum of reward times $v_t$ at these hits, and $G$ the sum of $v_t v_t^\top$ there. Use $\ell=\log(100T)$. Under $P_0$, with probability at least $0.99$,
$$
 \big|\|S\|^2-N\big|\le C_1 n\sqrt{\ell/m},\qquad
 \|S\|^2\le C_1 n,\qquad
 \|G\|_{\rm op}\le C_1 n\ell/m.                                        \tag{5}
$$
Here and below $C_i$ in numerical bounds are absolute constants, separate from the menu covariances of §3.

To verify (5), the partial sums $S_t$ in the stopped experiment are a vector martingale with final mean squared norm $\mathbb E_0 N\le n$. With exception probability at most $1/1000$, the squared norms never exceed $1000 n$, by the maximal inequality for nonnegative submartingales. Each $v_t$ is fresh given $V$ and earlier history. With exception probability at most $1/1000$ over all rounds,
$$
 |S_{t-1}^\top v_t|\le C_2\sqrt{\ell/m}\,\|S_{t-1}\|.
$$
This is a spherical tail bound **before** selection. For a uniform unit vector $v$ and any fixed unit $h$, $\mathbb E\exp(m(h^\top v)^2/4)\le2$. Indeed the $2j$-th moment of its first coordinate is $(2j-1)!!/[m(m+2)\cdots(m+2j-2)]$, by writing a standard Gaussian as independent radius and direction. Expanding the exponential gives the claimed bound. The assertion for all $t$ follows by conditioning and a union bound.

The increments of $\|S_t\|^2-N_t$ on hits are $2r_t S_{t-1}^\top v_t$. Truncate them to zero if either predictable bound fails, where predictability here means before drawing the fresh sign. The modified sum has second moment at most $C_3 n^2\ell/m$ by orthogonality of the increments and the hit cap. Chebyshev gives the first two conclusions.

For the third, apply the same exponential moment bound to every subset of $n$ of the $T$ active vectors and a $1/4$-net of the unit sphere with at most $9^m$ points. For fixed subset and net point $h$, the probability that the sum of squared projections exceeds $C_4 n\ell/m$ is at most $2^n e^{-C_4 n\ell/4}$. Since $n\ge m$, this suffices even for $9^m T^n$ choices. Every smaller subset can be enlarged and passing from the net to the operator norm loses a factor at most two. This proves (5) without presuming that the selected vectors are uniform.

### A shifted integral

Set
$$
 \sigma=c\,m^{1/4}/\sqrt{n\ell}
$$
with a small universal $c>0$. Independently of the menus given $V$, draw $\theta$ in $V$ from $N(0,\sigma^2 I_m)$ conditioned on norm at most $1/4$. Rewards are signs of the specified linear means, generated independently given the parameter, menus and current choice, using fresh randomness. These centered rewards are $1$-sub-Gaussian by Hoeffding's lemma. Write $P_1$ for the **mixture** on the stopped observations and hidden menu variables, integrating out $\theta$.

The likelihood ratio with respect to $P_0$ is an average of $\prod_{\rm hit}(1+r_t v_t^\top\theta)$. Policy factors cancel, including for adaptive policies. One may include the whole private coin sequence in both experiments. The stop is the same function of the data under either law. We show that on (5) the likelihood ratio is at least $0.98$.

Use as comparison law $\theta=h+Z$ with $h=\sigma^2 S$ and $Z$ a centered Gaussian with the same unconditioned covariance truncated to norm at most $1/8$. Since $n\ge m^{3/2}$, on (5) we have $\|h\|\le C_5 c^2\sqrt{m/n}/\ell\le1/8$. Also $m\sigma^2\le c^2$. The entropy of the comparison relative to the prior is at most
$$
 \frac{\|h\|^2}{2\sigma^2}-\log(1-64c^2).
$$
Indeed the cross term integrates to zero by symmetry, the larger truncation probability is at most one, and the smaller is at least $1-64c^2$ by Markov's inequality. We have $\mathbb E ZZ^\top\preceq\sigma^2 I$ by radial truncation and $\mathbb E|v^\top Z|^3\le C_6\sigma^3$ for each unit $v$.

Restrict the likelihood integral to the comparison support and use Jensen's inequality after dividing by the comparison density. This lower bounds its logarithm by the comparison average log likelihood minus the relative entropy. On $|z|\le1/4$, $\log(1+z)\ge z-z^2/2-2|z|^3$. The linear sum has average $S^\top h$. The quadratic sum has average at most $h^\top Gh+\sigma^2 N$. For the cubic sum use $|a+b|^3\le4(|a|^3+|b|^3)$ and $\sum |v_t^\top h|^3\le\|h\|h^\top Gh$ over hits. Combining gives
$$
 \log\frac{dP_1}{dP_0}\ge
 \frac{\sigma^2}{2}(\|S\|^2-N)
 - C_7\big(\sigma^4 S^\top G S+n\sigma^3+c^2\big).                       \tag{6}
$$
By (5) the absolute value of the first term is at most $C_8 c^2/\sqrt\ell$. The next two quantities in parentheses are at most $C_9 c^4/\ell$ and $c^3/\ell^{3/2}$ since $n\ge m^{3/2}$. Taking $c$ sufficiently small proves the claim. The cancellation in (6) is the reason that this comparison works at a larger signal than the direct comparison with one fixed parameter.

### Turning the comparison into regret

The probability under $P_1$ of failing to reach $n$ hits is at least $0.98(1-0.01-0.01)>0.95$. This is also the probability of fewer than $n$ hits in the full alternative experiment.

With probability at least $0.9$ the parameter has norm at least $\sigma\sqrt m/2$. This follows, for the large $m$ under consideration, by the mean $m$ and variance $2m$ of a chi-square and the truncation bound above. Conditional on such a parameter, each $v_t$ has probability at least $3/32$ of giving $v_t^\top\theta\ge \sigma/4$. Apply the second-moment lower bound of Paley and Zygmund to the square of the first spherical coordinate at one quarter of its mean, use the fourth moment at most $3/m^2$ and split the signs. By independence, with conditional probability at least $0.95$, at least $T/32$ rounds have this property for sufficiently large $T$. On the intersection with fewer than $n$ hits, at least $T/64$ such rounds are missed. Their gaps are at least $\sigma/4$. The events need not be independent.

It follows by averaging over parameters and menus that a fixed instance has expected regret at least
$$
 c_{10}\,m^{1/4}\sqrt{kT/\ell}.
$$
This construction uses unit features and a parameter of norm at most $1/4$. Randomizing over a different instance for the lower bound at each horizon is allowed in the minimax problem.

### The ordinary lower bound

For completeness, take $p=\min(d,\lfloor\log_2 K\rfloor)$ and $g=\lfloor d/p\rfloor$. Use $g$ disjoint groups of $p$ coordinates, each for $M=\lfloor T/g\rfloor$ successive rounds. Its actions are all sign vectors in that group divided by $\sqrt p$, with copies if needed. Remaining rounds have zero vectors. Let the parameter coordinates in the groups have independent random signs and magnitude $\gamma=c\sqrt{p/M}$. Other coordinates are zero. For $T\ge C d^3$ and a sufficiently small $c$ the norm is at most $1/2$. Generate fresh sign rewards of the linear means.

Fix all parameter signs except one. In a round of its group the two conditional reward means on the same history differ by $2\gamma/\sqrt p$ and belong to $[-1/2,1/2]$. The conditional relative entropy is at most $C_{11}\gamma^2/p$ by the Bernoulli chi-square bound. In other groups it is zero. By the chain rule and Pinsker's inequality, the two history laws before any choice have total variation at most $1/2$ for small $c$. The next action's sign in that coordinate therefore errs on average with probability at least $1/4$. Each error costs $2\gamma/\sqrt p$. Summing gives $\Omega(gp\sqrt M)=\Omega(\sqrt{dTb})$. This lower bound also absorbs the second term of (1) when $k$ is bounded by the absolute threshold in §4. Taking the larger of the two bounds proves the lower assertion of Theorem 1.

## 5. A private regression at each level

We turn to the table guarantee. Its proof also gives the nonprivate suffix bound used in §3. A difficulty with noisy least squares is that the inverse of the noisy design depends on the same perturbation that produces the prediction error. To avoid a dimension factor in a fixed direction, we make several releases and use each one only once in an iteration. Later iterations supply directions independent of the noise being tested. To control noise on multiplication by the unknown parameter, the two sides of each released matrix use different normalizations.

Use levels $j=0,\ldots,J$ with $J=\lceil\log_2(2T)\rceil$ and tolerances $\tau_j=2^{-j}$. Each time, the learner of §7 assigns a played sample to at most one level. Before seeing the reward it designates the feature $x$ of the selected arm. At each level unassigned times give zero contributions, and every level uses the same global time axis.

We specify the mechanism at one level. The public matrix just before time $i$ is $P_{i-1}\succ0$, with $P_0=I$. For an assigned sample let
$$
 u_i=\|x_i\|_{P_{i-1}^{-1}},\qquad
 w_i=\min\{1,a\varepsilon/u_i,\ a\varepsilon/(\sqrt d\,u_i^2)\},
 \qquad
 V_s=I+\sum_{i\le s} w_i x_i x_i^\top .                               \tag{7}
$$
At zero leverage use weight one. Here $\|x\|_A^2=x^\top A x$. The $x_i$ in this section are the played vectors. For an unassigned time use $x_i=0$. $V_s$ is for analysis. Decisions use released estimates. We take
$$
 L=\log(100dT^3/\delta),\quad R=\lceil 10\log_2(2T)\rceil,\qquad
 \rho=c_0 L^{-2},\qquad a=c_1 \rho L^{-5}
$$
for sufficiently small absolute constants $c_0$ and then $c_1$, unrelated to the thresholds of §3.

### Blocks and sensitivities

Use all complete aligned dyadic blocks of $\{1,\ldots,T\}$. A block of length $2^r$ starts immediately after a multiple of $2^r$. Each time belongs to at most $D=1+\lfloor\log_2 T\rfloor$ blocks. Each prefix is partitioned into at most $D$ complete blocks by the binary expansion of its length.

When a block ends at $s$, use
$$
 M=P_{s-1},\qquad F=(M^{-1}+I/d)^{-1}.
$$
Use this same pre-round matrix for all blocks ending at $s$. A block releases estimates of the sums of the following contributions, with independent noises for each release. In the vector sum $B Y_i$ is the rounded reward from §1.

| Release | Contribution | Added noise |
| --- | --- | --- |
| Design, once | $w_i x_i x_i^\top$ | $\rho M^{1/2}\operatorname{sym}(G)M^{1/2}/\sqrt d$ |
| Regression matrix, $R$ copies | $w_i x_i x_i^\top$ | $\rho M^{1/2} G F^{1/2}/\sqrt d$ |
| Response vector, $R$ copies | $w_i x_i B Y_i$ | $\rho M^{1/2}g$ |

Here $G$ and $g$ have independent standard normal entries, freshly drawn in each cell and copy, and $\operatorname{sym}(G)=(G+G^\top)/2$.

Before summation **clip each contribution** in the coordinates in which the noise is standard. These coordinates are obtained by undoing the indicated left and right multiplications and scalar factors. Use Frobenius norm for matrices and Euclidean norm for vectors and project onto the ball of radius
$$
 \lambda=10 B a\varepsilon/\rho .
$$
For the design release take full independent matrix noise in these coordinates, then symmetrize. Apply this clipping on every execution. We will show it usually changes nothing. The public $P_s$ is $I$ plus the sum of the design releases in the prefix partition. Replace it by $I$ if it is not positive definite. Denote by $A_{s,h},b_{s,h}$ the corresponding sums from copy $h$ of the regression matrix and response releases, adding $I$ to the matrix only. Do **not** symmetrize regression releases. They will only be multiplied by vectors.

### Table privacy

One can release the entire block transcript privately. Fix all independent coins for rounding via data-independent uniforms, one per time. Other than the Gaussian noises the algorithm can use deterministic tie rules. Condition on a fixed preceding transcript, equivalently regard it as a proposed history of replies to adaptive queries. Each past arm, level assignment and initial weight can then be reconstructed from its own menu, its time and the transcript preceding it. The policy in §7 uses no unreleased history. A rounded response uses its own table row and independent uniform. Thus changing one table row changes at most one summand of any query, including when the level changes. Clipping in the ending matrix's coordinates caps replacement sensitivity by $2\lambda$ for **every** proposed transcript.

For a given neighboring pair only blocks containing the changed time can have nonzero conditional cost. Even counting every level, there are at most $N_0=D(J+1)(1+2R)$ such queries, a deterministic set for this pair. The ordinary Gaussian mechanism with unit standard deviation suffices for privacy parameters $(\varepsilon/N_0,\delta/N_0)$, since
$$
 2\lambda \sqrt{2\log(1.25 N_0/\delta)}\le\varepsilon/N_0
$$
for small enough $c_1$. This follows from $N_0=O(L^3)$ and $B=O(\sqrt L)$. The other queries have identical conditional laws. Adaptive composition, or just the sequential product bound for these kernels, gives $(\varepsilon,\delta)$ privacy. Other labels are post-processing with the other menus fixed. Integrating over the independent rounding coins preserves the guarantee. This argument uses no concentration event and does not need to hide a failure flag.

## 6. Stability and directional prediction

Let $\alpha=1/32$. With exception probability bounded by $(100T^2)^{-1}$, simultaneously in all levels, prefixes and copies,
$$
 \left\|V_s^{-1/2}(P_s-V_s)V_s^{-1/2}\right\|_{\rm op}\le\alpha,\qquad
 \left\|V_s^{-1/2}(A_{s,h}-V_s)V_s^{-1/2}\right\|_{\rm op}\le\alpha.       \tag{8}
$$
No contributions are clipped on this event as constructed below.

To see this, bound all raw matrix noise norms $\|G\|_{\rm op}$ by $C\sqrt{d+L}$. A union bound over two $1/4$-nets of size $9^d$ and the elementary normal tail suffices. For a matrix, approximating each of a maximizing pair of unit vectors loses at most half its operator norm. This bound is on the standard draws before any data-dependent multiplication.

Induct on the prefix. For a block ending at $t\le s$ and any $i$ in it, the preceding design bounds imply
$$
 M=P_{t-1}\preceq 2V_s,\qquad
 M\succeq(1-\alpha)V_{t-1}\succeq(1-\alpha)V_{i-1}\succeq P_{i-1}/2.
$$
Hence $u'=\|x_i\|_{M^{-1}}\le\sqrt2\,u_i$. The three unscaled normalized sizes, before dividing by $\rho$, are bounded by
$$
 \sqrt d\,w_i(u')^2,\qquad
 \sqrt d\,w_i u'\sqrt{(u')^2+\|x_i\|^2/d},\qquad
 B w_i u'.
$$
Using (7), each is at most $4 B a\varepsilon$. There is no clipping, including for blocks that will later be subsumed by others. Also $F\preceq M$ and $F\preceq dI$. Relative to $V_s$, a matrix noise therefore has norm at most $2C\rho\sqrt{1+L/d}$. Multiplication by $D$ bounds the whole prefix error by $\alpha$ for sufficiently small $c_0$. This proves the induction, including positivity without the fallback.

### Prediction by fresh copies

At a prefix $s$, start at $z_0=0$ and use
$$
 z_h=z_{h-1}+P_s^{-1}(b_{s,h}-A_{s,h}z_{h-1}),\qquad 1\le h\le R.          \tag{9}
$$
Use $\widehat\theta_s=z_R$. At time zero take the zero estimate. We will apply the following claim at each level. Assume that its entire design, including enrolled features, depends only on lower levels and on this level's design noises, independently of its own response signs and regression noises. The online implementation of this condition is given in §7.

With probability at least $1-C'/T^2$, for every level, every prefix $s$ and every feature $x$ in any menu,
$$
 |x^\top(\widehat\theta_s-\theta)|\le \beta\|x\|_{P_s^{-1}},\qquad
 \beta=C'' B\sqrt{L+b}.                                                   \tag{10}
$$

For the proof of (10), condition as in the design assumption, fixing this level's design matrices. On the good design event all response and regression contributions have their original sizes without clipping, for **all** signs. Write $V=V_s$ and $P=P_s$ and set
$$
 D_h=I-V^{1/2}P^{-1} A_{s,h}V^{-1/2},\qquad
 f_h=V^{1/2}P^{-1}(b_{s,h}-A_{s,h}\theta).
$$
Under (8), $\|D_h\|_{\rm op}\le2\alpha/(1-\alpha)\le1/2$. The normalized final error $V^{1/2}(\widehat\theta_s-\theta)$ is
$$
 -D_R\cdots D_1 V^{1/2}\theta+
 \sum_{h=1}^R D_R\cdots D_{h+1} f_h .                                    \tag{11}
$$
The initial term has norm at most $2^{-R}\sqrt{T+1}$.

For any prescribed unit vector $v$, $v^\top f_h$ has absolute value at most $C B\sqrt u$ outside probability $2e^{-u}$ for $u\ge1$, enlarging $C$ if necessary. To verify this, first normalize $b_{s,h}-A_{s,h}\theta$ by $V^{-1/2}$. Its deterministic ridge term is $-V^{-1/2}\theta$, of norm at most one. Its centered sign term is sub-Gaussian in every unit direction with proxy variance at most $B^2$ because $\sum w_i^2 x_i x_i^\top\preceq V$. The added response noise has variance at most $2D\rho^2$ in that direction. For the matrix noise acting on $\theta$ the variance is also at most $2D\rho^2$, using $M\preceq2V$ and $\|F^{1/2}\theta\|^2\le d$ separately on every block. Finally $\|V^{1/2}P^{-1}V^{1/2}\|_{\rm op}\le1/(1-\alpha)$. This gives the asserted tail.

For a desired unit direction $v$ in (11), apply this tail to the unit direction of $D_{h+1}^\top\cdots D_R^\top v$, omitting zero directions. These matrices use **later** independent copies and no responses. They are independent of $f_h$ conditional on the design information. We apply the tail before intersecting with the good regression matrix event. The same signs occur in every $f_h$. Independence across the $f_h$ is unnecessary. On intersection with (8), summing the geometric weights costs at most two.

If $\log(2K)\le d$, use the directions of $V^{-1/2}x$ for all nonzero menu vectors. Otherwise use a $1/2$-net of size $5^d$ for the entire normalized error, losing a factor of two. With $u=C_8(L+b)$, a union bound over the selected directions, levels, prefixes and copies suffices. We can condition separately for each level and integrate the failure bounds before the final union. The comparison between $P$ and $V$ now gives (10).

## 7. Elimination and accounting

Start each menu with all labels. Inspect levels in increasing order, using prefix $t-1$ at time $t$.

1. If any surviving feature has $\beta\|x\|_{P^{-1}}>\tau_j$ in the current level, choose the first such label and enroll the sample at this level alone. Stop this menu.
2. Otherwise use this level's prediction (9) on all survivors. Retain labels within $2\tau_j$ of the largest surviving prediction. Go to the next level, or, if there is none, play the first survivor without enrollment.

As always, form each scheduled block release, even if a level received no data. In the ideal experiment one may prepare an independent sign for each time, arm and level, revealing only the selected one. Preceding levels can be simulated for the entire horizon without later ones. In a given level, the arriving sets thus depend only on preceding levels and fixed menus. Enrollment and choice upon enrollment use only these sets and the design, even on times when a prediction would be inaccurate. The entire design of that level can therefore be formed independently of its response signs and regression noise. This proves the assertion used in §6. For privacy one instead fixes a table and uses the representation in §5.

Under (10) no optimal label is discarded. A label passing a comparison has gap at most $4\tau_j$. This gives gap at most $8\tau_j$ upon enrollment, using the trivial gap bound of two initially. A play without enrollment costs at most $4\tau_J$.

On enrollment, (8) gives a squared true leverage $v_i^2=x_i^\top V_{i-1}^{-1} x_i$ within factors $1\pm\alpha$ of $u_i^2$. Also $v_i^2\le1$. Since $w_i v_i^2\le1$, the determinant lemma and $\log(1+r)\ge r/2$ for $0\le r\le1$ give
$$
 \sum_i w_i u_i^2\le C_9 d\log(1+T)
$$
in each level. By (7) every enrollment contributes at least
$$
 \min\{\tau_j^2/\beta^2,\ a\varepsilon\tau_j/\beta,\ a\varepsilon/\sqrt d\}.
$$
For a level with $N_j$ enrollments it follows that, writing $D_0=C_9d\log(1+T)$,
$$
 N_j\tau_j\le
 \beta\sqrt{D_0 N_j}+
 \frac{D_0\beta}{a\varepsilon}+
 \frac{D_0\sqrt d\,\tau_j}{a\varepsilon}.
$$
Indeed one of the three lower bounds attains the minimum. Sum by Cauchy–Schwarz and $\sum_j\tau_j\le2$. Use $b\le d$, charge at most $2T$ on the exceptional event, and apply the rounding comparison. This proves (2).

For the suffix in §3 take $w_i=1$, $P=V$, no perturbation, and use ordinary ridge regression on $B Y_i$. The same argument for a fixed direction applies directly to the ridge and sign terms. Only the first term of the enrollment bound is needed. The signs for each level are independent of its design by the same enrollment rule. This is the usual layered approach to finite-action contextual bandits.

## 8. Relation to the published question

The literature already gives additive privacy penalties in adversarial-context problems. In particular [Saha et al., Corollary 20](https://arxiv.org/pdf/2611.40126v1#page=17) already use a tree with geometry-dependent releases and give terms of orders $d\sqrt T$ and $d^2/\varepsilon$ up to logarithms. [Zhou, Theorem 3.3](https://arxiv.org/pdf/2612.04644v1#page=8) gives an uncertainty-weighted algorithm with rare updates and a $d^{5/2}/\varepsilon$ term. Our analysis uses **oblivious** menus throughout. We credit the ideas of private sufficient statistics to [Shariff and Sheffet](https://arxiv.org/abs/1810.00068), of uncertainty weighting for privacy to Zhou, and of layered exploration to [Chu et al.](https://proceedings.mlr.press/v15/chu11a.html) and the earlier SupLin approach of Auer. The proposed refinement for tables uses (7), the two normalizations in §5 and directional control of (11). As a rate comparison, the number of arms can be small even in a high-dimensional feature space.

Different privacy definitions for bandits have long been studied, including by [Basu, Dimitrakakis and Tossou](https://arxiv.org/abs/1905.12298) and [Azize and Basu](https://arxiv.org/abs/2309.00557). The contribution claimed here concerns the quantitative difference in this particular contextual problem.

[He, Zhang and Zhang, §2](https://proceedings.mlr.press/v162/he22e/he22e.pdf#page=3) describe adjacent histories including the played feature and observed outcome. Their [Proposition 4.3, p. 8](https://proceedings.mlr.press/v162/he22e/he22e.pdf#page=8) invokes a class of private estimators on past data for **both** arms. The construction there also allows sub-Gaussian features. A private estimate on such records is a different requirement from controlling the output law after forcing a single scalar at each time. In particular the latter condition need not protect a conditional future law given the previous actions. The calculation in §2 illustrates the distinction. We do not claim any error in the history-based result.

In the model with bounded features, [the comparison on p. 4 of the COLT problem](https://proceedings.mlr.press/v247/azize24a/azize24a.pdf#page=4) cannot be carried over as a universal additive lower bound on fixed scalar tapes. For example take fixed $d=1$, $K=2$, $\varepsilon=T^{-3/4}$ and $\delta=T^{-2}$. Then $1/(\varepsilon+\delta)$ is sublinear but grows faster than the bound of §2. More generally (1) is uniform in $\varepsilon$. This does not justify using the scalar test for the stronger input convention. The optimal table penalty in general dimension, the intermediate privacy regimes for scalars and sharp higher-dimensional rates at exact zero privacy remain open in this analysis. Priority is unestablished and human review is pending.
