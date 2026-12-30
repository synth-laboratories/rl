# Identifying the best policy by testing ranges of values

## 1. What can be efficient in the small-error limit?

Imagine selecting one policy from a short training trajectory. To defend it we must rule out every decision process in which one of its actions should change. The hard alternatives need not come from a convex set. This paper proposes an algorithm with two features.

* It covers the **evaluation of the proposed policy** by a small number of boxes. An alternative has a box and a profitable deviation. In each such case just one scalar restriction per relevant row is needed. Each restriction gives a bet on the next state and the reward.
* It chooses how to collect the next observations by a linear program. The tests grow at different rates under the truth. The linear program maximizes the smallest predicted rate, subject to the empirical navigation constraints.

The number of boxes is at most logarithmic in the target log confidence, before counting deviations. This is enough for first-order optimality as the error tends to zero on a fixed problem. It can leave boxes very coarse on even a moderate state space. Section 11 gives a second test using only two signs per row and a finite bound for this initial regime. The distinction between polynomial computation on the data and a uniform approximation scheme for the characteristic time matters here.

### Setting and result

Write $S,A$ for the numbers of states and actions. The discount is $0\le\gamma<1$ and $a_0<b_0$ are the known extreme possible rewards, with $[a_0,b_0]\subseteq[0,1]$. At row $i=(s,a)$ the observation consists of a next state $X$ and a reward $Y$, drawn independently with laws $p_i$ and $q_i$ given the history and the row. We use this convention for the additive divergence in [Al Marjani, Garivier and Proutière, §§2–3](https://arxiv.org/pdf/2106.02847v1#page=3) and [Taupin, Jedra and Proutière, §§3–4](https://arxiv.org/pdf/2208.05633v1#page=3). Each reward law can be any probability on the interval. We also handle the papers' common reference measure convention, including gaps in its support, as detailed below. The observation convention and the support convention are discussed further in §10.

Optimality means optimality from every state. The true process $M$ has a unique optimal policy $\pi_*$ and is communicating in the tabular experiment. In that experiment only the action is selectable at the current state. The undirected connectivity of a diagram would not suffice here. We use strong connectivity of the union of the directed positive transition graphs. No aperiodicity is imposed. The initial state can be arbitrary.

For a row allocation $w$ of total mass one let
$$
 D_M(w)=\inf_{M'\in\mathrm{Alt}(M)}
 \sum_i w_i\left\{\mathrm{KL}(p_i\Vert p_i')+
                       \mathrm{KL}(q_i\Vert q_i')\right\},\quad
 D_*=\sup_{w\in\Omega(M)} D_M(w),\qquad T^*=1/D_* .
 \tag{1}
$$
Use $0\cdot\infty=0$, $\inf\varnothing=\infty$ and $1/\infty=0$. Alternatives are in the same model, have a different unique optimal policy and dominate the true observations row by row. In the tabular experiment they are communicating. We discuss the convention that only requires $\pi_*$ to be suboptimal in the alternative. Navigation means
$$
 \Omega(M)=\left\{w\ge 0:\ \sum_i w_i=1,\quad
          \sum_a w_{sa}=\sum_i w_i p_i(s)\quad\text{for every }s\right\}.
 \tag{2}
$$
Use the whole simplex in the generative experiment.

**Theorem 1 (one trajectory).** In the communicating tabular experiment there is a $\delta$-PAC algorithm with finite expected stopping time for every $0<\delta<1$ and
$$
 \limsup_{\delta\downarrow 0}
 \frac{\mathbb E_M\tau_\delta}{\log(1/\delta)}\le T^*(M).
 \tag{3}
$$
This includes stochastic transitions, zeros in their supports, periodic chains and arbitrary bounded reward laws in the model above. The algorithm uses polynomial computation in the explicit problem size, $1/(1-\gamma)$, $\log(2+\log(1/\delta))$ and the data length. More precise bounds are in §8. It evaluates a proposed policy and possible deviations. It neither lists deterministic policies nor calls an oracle for a nonconvex saddle problem.

The bound matches [Al Marjani et al., Proposition 4](https://arxiv.org/pdf/2106.02847v1#page=4) under their hypotheses. For the explicit finite linear model with generative access there is a version with the same constant, described in §9. It uses polynomial time in the **explicit feature input**, including its length. A bound exclusively in the feature dimension, independent of the size of an arbitrarily presented feature table, would require an access and output convention. The tabular result answers the disjunction without that extra convention.

For the common measure case suppose the rewards have densities with respect to a fixed reference with the stated support extrema. Positivity of all densities may be required, as in the tabular paper, or omitted. We use the usual support of a probability equivalent to the reference, which exists for a nonzero sigma-finite reference. Equivalently we need admissible densities with means arbitrarily near each extreme, strictly positive when required. Only the extrema enter the algorithm. An endpoint need not itself have mass. If the two extrema coincide, every row has the same deterministic reward and uniqueness forces just one action. With one action identification is immediate throughout.

### Relation to the two lower bounds

The objective is the exact-policy specialization of [Taupin et al., Proposition 1](https://arxiv.org/pdf/2208.05633v1#page=4) on the linear side. Their §3 permits zero accuracy tolerance. We use the objective at zero, while Proposition 1 is printed with positive tolerance. We interpret their transition domination on p. 4 as comparison with the alternative, as in the following KL formula. We use the navigation equations and the lower-bound calculation from the tabular paper. Both papers also develop tractable relaxations. [Lazzaro, Russo and Pacchiano, §§3–5](https://arxiv.org/pdf/2607.17201v1#page=8) analyze finite confidence and the exact asymptotic rate with access to the optimal design and identify computation as a limitation. Our claim concerns the asymptotic computational question. There is no claim to improve their finite-confidence guarantees.

The use of expected logarithmic growth for identification has substantial precedent. [Degenne and Serré, §§4 and 6](https://arxiv.org/pdf/2612.05673v1#page=21) discuss moment duality, a general achievable rate for controlled sampling of independent sources and cases in which the usual KL expression fails. [Ramdas, §2](https://arxiv.org/pdf/2611.19062v1#page=3) treats log-optimal testing for two samples. Our two factors test a Bellman condition on the sum of two expectations. The proposed result uses the structure of the Bellman witnesses to recover the exact KL rate with finite tests, a computational budget and online navigation. The proof of attainability below is separate from the lower bound.

The rest of the argument gives a construction. We first describe the tests and prove a deterministic approximation theorem. We then learn one design, run it for one block and check all its tests. A fresh, slower identification rule covers atypical runs. This last step lets us control the expectation without requiring any continuity of a particular optimal design.

## 2. A product bet for one row

Let $K\subseteq\Delta_S\times[a_0,b_0]$ be nonempty, compact and convex. Write $(v,r)$ for a candidate next-state distribution and reward **mean**. Let $p,q$ describe the truth on this row. Define the cost
$$
 I(K)=\inf_{(v,r)\in K}\left[
      \mathrm{KL}(p\Vert v)+
      \inf_{\nu:\,\int y\,d\nu=r}\mathrm{KL}(q\Vert\nu)\right]
 \tag{4}
$$
using arbitrary laws on the full closed reward interval. This enlargement is intentional, even with a common reference measure. The connection with (1) is proved below.

Take any positive vector $u$ and any affine $g$ strictly positive at both reward endpoints. Compute
$$
 h_K(u,g)=\max_{(v,r)\in K}\{v\cdot u+g(r)\},\qquad
 B_{K,u,g}(X,Y)=\frac{4u(X)g(Y)}{h_K(u,g)^2}.
 \tag{5}
$$

**Lemma 2.** The expected bet is at most one under each independent pair of laws with parameters in $K$. Under the true pair,
$$
 \sup_{u,g}\ \mathbb E\log B_{K,u,g}(X,Y)=I(K).
 \tag{6}
$$
The same supremum results if all $S+2$ coordinates consisting of the entries of $u$ and the two endpoint values of $g$ are positive dyadic rationals at most one.

**Proof.** Independence gives an expected numerator $4(v\cdot u)g(r)$ bounded by $(v\cdot u+g(r))^2$. For the identity we give details, since an arbitrary composite null need not have a single bet with its information rate.

We will use two elementary variational facts. For probabilities $P,Q$ on a compact interval or finite space,
$$
 \mathrm{KL}(P\Vert Q)=\sup_{f>0\ \mathrm{continuous}}
       (\mathbb E_P\log f+1-\mathbb E_Q f).
 \tag{7}
$$
Indeed Jensen applied under $P$ after division by the density $dP/dQ$, followed by $\log x\le x-1$, gives the upper bound when $P\ll Q$. For the reverse direction truncate the density to $[1/n,n]$. The $Q$-integrals tend to one. For the log integrals use monotone convergence on the positive part and integrability of the negative part, since $-x\log x$ is bounded on $[0,1]$. In the singular case take $f=n$ on a $Q$-null set of positive $P$-mass and one elsewhere. For each fixed $n$ continuous functions clipped to the same range approximate the bounded measurable choice in $L^1(P+Q)$ by regularity. The log is Lipschitz on that range. This also proves weak lower semicontinuity of the divergence in its second argument.

The second fact interchanges an infimum over a compact convex set with a supremum over a convex family if each payoff is continuous affine in the minimizing point and concave in the maximizing choice. To see this, take any $c$ strictly below the infimum of the pointwise suprema. The open sets on which a particular payoff exceeds $c$ have a finite subcover. The vector of those payoffs maps the minimizing set to a compact convex set disjoint from the closed orthant with all entries at most $c$. Strict separation gives nonnegative coefficients, which can be normalized to sum to one. Mixing the finitely many choices achieves more than $c$ everywhere by concavity. This is the compact affine case of the minimax theorem, including unbounded suprema.

Fix a reward mean $r$. Apply the two facts to the weakly compact convex set of probability laws on $[a_0,b_0]$ with this mean. For continuous $f>0$, the supremum of $\int f\,d\nu$ at mean $r$ is the height of the upper boundary of the convex hull of the graph of $f$ at $r$. This hull is compact. Separating the point an arbitrarily small $\varepsilon$ above that boundary from the hull gives an affine majorant $g$ with $g(r)$ at most the height plus $\varepsilon$. The separating normal has positive vertical component by comparison at the very same abscissa, even at an endpoint. Thus replacing $f$ by $g$ increases the log term weakly and costs at most $\varepsilon$ in the linear term. This proves
$$
 \inf_{\nu:\,\int y\,d\nu=r}\mathrm{KL}(q\Vert\nu)
   =\sup_{g}\{\mathbb E_q\log g+1-g(r)\}.
 \tag{8}
$$
For the mean-constrained betting principle see also [Clerico](https://arxiv.org/abs/2412.02640) and the general moment duality of [Degenne and Serré, Theorem 4.10](https://arxiv.org/pdf/2612.05673v1#page=21).

Apply the second fact again on $K$ with payoffs from (7) for transitions and (8) for rewards. We obtain
$$
 I(K)=\sup_{u,g}\{\mathbb E_p\log u+\mathbb E_q\log g+2-h_K(u,g)\}.
$$
For each fixed direction optimize a common positive scale $t$ on both $u$ and $g$. The terms depending on scale are $2\log t-t h_K(u,g)$, maximized at $t=2/h_K(u,g)$. Substitution gives exactly (6). The bet is unchanged under common rescaling. Normalize the largest coordinate to one and approximate by positive dyadics. The logarithms converge uniformly for a fixed strictly positive direction. This proves the lemma. $\square$

There is an important computational consequence. With a polytope $K$, every normalization in (5) uses just a linear program. The data estimate only the two log terms. A separate estimate of the entire reward law is unnecessary. For the finite grid
$$
 \mathcal U_R=\{1/R,2/R,\ldots,1\}^{S+2}
$$
the constant bet one is present and $|\log B|\le 2\log R$. When $R$ is a power of two, the grids are nested as $R$ increases.

## 3. Testing the evaluation of a single policy

We start from the single-deviation reduction of [Al Marjani and Proutière, §4.1(i), Lemma 2](https://proceedings.mlr.press/v139/marjani21a/marjani21a.pdf#page=4). [Ariu et al., p. 14](https://arxiv.org/pdf/2505.15342#page=14) also use it to express a comparison by a difference of two reversed-process values. Here we instead enclose the policy evaluation in boxes and relax rows separately. Fix a proposed policy $\pi$. Use normalized value coordinates $x=(1-\gamma)V^\pi$. In any model with row parameters $(v_i,r_i)$, put
$$
 F_i(z;v_i,r_i)=(1-\gamma)r_i+\gamma v_i\cdot z-z_s,\qquad i=(s,a).
$$
All coordinates of $x$ are in $[0,1]$. The rows selected by $\pi$ have $F_i(x)=0$. The contraction for policy evaluation gives uniqueness of this vector. By the Bellman optimality equation $\pi$ is suboptimal precisely when some other row $d$ has $F_d(x)>0$. This description is independent of which other policy might be optimal.

Partition $[0,1]^S$ into closed boxes of side $1/J$, allowing overlaps at faces. For a box let $z$ be its center and let $e=(1+\gamma)/(2J)$. For each possible deviation $d$ pair the box with $d$ to make a case $c$. Its row polytopes are
$$
 K_{ci}=\left\{(v,r)\in\Delta_S\times[a_0,b_0]:
 \begin{array}{ll}
 |F_i(z;v,r)|\le e & \text{if } i \text{ is selected by }\pi,\\
 F_i(z;v,r)\ge-e & \text{if } i=d,\\
 \text{no further condition} & \text{otherwise}.
 \end{array}\right\}.
 \tag{9}
$$
Drop a case if any of its polytopes is empty. This is linear feasibility. Since $F_i$ is $(1+\gamma)$-Lipschitz in the sup norm, every model in which $\pi$ is suboptimal has at least one retained case containing **all** its row parameters. The enlargement by $e$ is essential to correctness for finite $J$.

### Just three coefficients per row

For (9) one can use a smaller search than $\mathcal U_R$. Consider
$$
 u(t)=\alpha+\lambda\gamma z_t,\qquad
 g(y)=\beta+\lambda(1-\gamma)y.
 \tag{10}
$$
We allow either sign of $\lambda$ and require positivity on the respective domains. These three coefficients suffice for (6).

Indeed, write the restriction as $\ell\le (1-\gamma)r+\gamma v\cdot z\le b$ using finite redundant bounds if necessary. Start with an arbitrary direction $(u_0,g_0)$ in (5). In computing its support maximum, regard $r$ as a convex combination of the two reward endpoints. The linear program has two simplex equalities and the two displayed inequalities. By finite linear programming duality there are multipliers $l_+,l_-\ge 0$ and numbers $\alpha,\beta$ with $\lambda=l_+-l_-$, satisfying
$$
 \alpha+\lambda\gamma z_t\ge u_0(t),\qquad
 \beta+\lambda(1-\gamma)y\ge g_0(y)\quad(y=a_0,b_0),\qquad
 \alpha+\beta+l_+ b-l_-\ell=h_K(u_0,g_0).
$$
The new pair dominates the old and its support maximum is bounded above by the same dual objective. Hence it improves or preserves the log growth. Neither strict feasibility of the row constraints nor full support of the truth is needed.

For a power of two $R$, take coefficients that are multiples of $1/R$ in $[-1,1]$, keeping only triples with all entries of $u$ and both endpoints of $g$ at least $1/R$. Include the constant bet, corresponding to $(1,1,0)$. These lists have at most $(2R+1)^3$ members and $|\log B|\le 2\log(2R)$. Every fixed strictly positive direction in (10) can be rescaled into the interior of the coefficient box and approximated on these lists. The cutoff concerns the function values. The signed coefficients may be negative.

### Why closed tests cost no first-order information

For each retained $c$ let $G_{ci}$ be the largest true expected log bet in this three-coefficient list for row $i$, using (9). Define
$$
 D_{J,R}(w)=\min_c\sum_i w_i G_{ci}.
 \tag{11}
$$
Use $+\infty$ for an empty minimum. The subscript $M$ and dependence on the policy are implicit. The following statement is for $\pi=\pi_*$.

**Lemma 3.** For every strictly positive allocation $w$, as $J,R\to\infty$,
$$
 D_{J,R}(w)\longrightarrow D_M(w)
 \tag{12}
$$
in the extended sense. If $w_{J,R}\to w$, with $w$ strictly positive, the lower limit of $D_{J,R}(w_{J,R})$ is at least $D_M(w)$.

**Proof.** Under any alternative all its rows belong to a common retained case. Validity in Lemma 2 and the log variational inequality imply that the row growth in that case cannot exceed its corresponding divergence to the alternative. This proves the upper bound for fixed $w$.

Take a sequence realizing a finite lower limit and minimizing cases. Pass to a subsequence with a single deviation $d$, centers converging to some $x$ and errors tending to zero. Use $K_i^0$ for (9) with $z=x$ and $e=0$. Each $K_i^0$ is nonempty by compactness and any limit of feasible row parameters lies in it. For each row take a fixed strictly positive triple at $x$ as in (10), scaled so its coefficients have absolute values strictly below one. Approximate it by grid triples, evaluating them at the varying centers. Positivity eventually meets the lower cutoff. By compactness, taking a convergent subsequence of support maximizers for the limsup gives
$$
 \limsup h_{K_{ci}}(u_{ci},g_{ci})\le h_{K_i^0}(u,g).
$$
Thus the lower limit of the row growth is at least the expected log bet of this fixed direction. Take the supremum and use Lemma 2 and (10). All optimized growth rates are nonnegative. The original lower limit is at least $\sum_i w_i I(K_i^0)$, which must then be finite. Strict positivity of $w$ is being used here.

Choose independent row marginals attaining the costs in (4) on the limiting polytopes. Existence follows from weak compactness, continuity of the means and lower semicontinuity from (7). Finiteness implies domination on all rows, so the new dynamics still communicate. The proposed policy has normalized evaluation $x$ and the deviating row has a **weak** advantage.

First take the full bounded-reward convention. Keeping the transitions fixed, mix every reward law with a small common proportion $\eta$ of another law on that row. Use a lower interior mean for all policy rows and a strictly higher interior mean on $d$. In that added component the policy value is constant and the deviation strictly improves it. Policy evaluation is linear in the rewards for fixed transitions. Hence the mixed deviation is strict for every $\eta>0$. Moreover, the added means can be slightly randomized in a full open box while preserving strictness. There are only finitely many zero-deviation hyperplanes for evaluated deterministic policies and unselected actions. Each is proper because the unused action's reward enters with nonzero coefficient and does not enter that policy's value. Avoiding their union ensures a unique optimum. This finite-union argument is only an existence proof. The learner never computes those hyperplanes.

Each reward cost increases by at most $-\log(1-\eta)$, since the new law dominates $1-\eta$ times the old one. Thus the limiting cost is at least the strict-alternative infimum as $\eta\downarrow0$. This also proves equality when alternatives may have multiple optima disjoint from $\pi_*$. The common reference case uses the next observation. $\square$

**Observation 4 (returning to a reference measure).** Let $q$ be admissible, and let an enlarged law $\nu$ have finite $\mathrm{KL}(q\Vert\nu)$ and mean $r$. For attainable $r_n\to r$ there are admissible laws with means exactly $r_n$ and upper limiting cost at most $\mathrm{KL}(q\Vert\nu)$.

To prove this for $a_0<r<b_0$, write $\nu=\nu_a+\nu_s$ relative to the common reference. The divergence only sees $\nu_a$, since $q$ is absolutely continuous. Keep this subprobability and replace the remaining mass by the same mass of an admissible law with mean arbitrarily close to the mean of the normalized singular part. This uses mixtures of laws near the two extremes. A vanishing admixture of $q$ enforces positivity when required. The resulting laws have means tending to $r$ and dominate $(1-o(1))\nu_a$. Adjust the means to $r_n$ by mixing with one of two fixed admissible laws of means strictly on either side of $r$. The adjustment mass is $o(1)$, so the same domination estimate holds. When $r$ is an endpoint, finite cost forces $q=\nu$ to be the point mass there. Mix this law with a fixed admissible law of a different mean to reach $r_n$. The common strictly positive convention precludes this endpoint case on a nontrivial support.

For Lemma 3 apply the observation to each limiting row law and the interior means of the perturbed models. The transition probabilities are unchanged. Thus the strict-alternative approximation holds even if the relaxed laws put mass outside the reference support. This argument uses the extreme rewards in (4), and no knowledge of the mass of any particular interval.

## 4. The algorithm

We give precise schedules to make the computational assertion testable. All constants and exponents used by the learner are independent of $M$. Write
$$
 L=\lceil\log_2(2/\delta)\rceil,\quad
 b=L\log 2,\quad B=\lceil\log_2(L+2)\rceil,\quad
 m=\lceil\sqrt L\rceil,\quad
 J=2^{\lfloor(\log_2 B)/S\rfloor},\qquad
 R=2^{\lfloor\log_2 B\rfloor}.
 \tag{13}
$$
There are at most $B$ value boxes, even for a large input. Fix deterministic tie rules for every choice. The learner may use a rational upper approximation $\bar b$ to $b$ within one. All estimates and score increments below can be rounded as in §8.

**Pilot.** Play uniformly at random for $m$ transitions. If any row is unvisited, use the fallback immediately. Otherwise compute the empirical dynamics $\widehat p$, empirical rewards and one greedy policy $\pi$ for an empirical optimal value, with value error at most $1/L$ allowed. If the empirical union graph is not strongly connected, go directly to the fallback in §7. Otherwise form the cases (9) for $\pi$. If there are none, output $\pi$.

**Learn the bets.** For each retained case $c$ and row $i$, use just the pilot observations at that row to estimate the expected log bet in (5) for each retained triple (10). The estimate is an average, with numerical error at most $1/L$ per log. Give the constant one bet its exact score zero. Keep one triple with maximum estimated score $\widehat G_{ci}$. Estimates subsequently stay fixed. Positive bets apply even when the pilot's proposed policy is wrong.

**Choose one design.** Solve the linear program
$$
 \begin{aligned}
 \text{maximize } & t\\
 w\in\Omega(\widehat p),\qquad
 & w_{sa}\ge \frac{1}{AB}\sum_{a'}w_{sa'}\quad (s,a),\\
 & t\le\sum_i w_i\widehat G_{ci}\quad(\text{all retained }c).
 \end{aligned}
 \tag{14}
$$
It is feasible by the uniform policy. For any feasible point the state masses are strictly positive. Indeed a zero state mass implies zero mass at every predecessor with any positive arc to it, by flow and the floor. Strong connectivity then contradicts normalization. Let $\widehat d$ be the optimum and $\widehat w$ an optimizer. Use the stationary action rule
$$
 u_s(a)=\widehat w_{sa}\big/\textstyle\sum_{a'}\widehat w_{sa'}.
$$
Here $u_s(a)$ denotes sampling probabilities, separate from the vector in (5).

**Fresh block.** If $\widehat d<1/B$, skip to the fallback. Otherwise run the fixed action rule on the same trajectory, for the following number of further transitions, without using a reset:
$$
 n=\left\lceil\frac{\bar b+L/B}{\widehat d}\right\rceil .
 \tag{15}
$$
For each case add the logs of its selected bets at the actual rows visited during this block, starting at zero. Return $\pi$ if every case's sum is at least $\bar b$, using certified lower roundings of the sums. Otherwise use the fallback. Thus the main block has length $O(LB)$ on **every** path. Its length and all its bets were chosen before any of its observations.

**Why the main decision is valid.** Condition on the entire pilot. If $\pi$ is wrong, the real model is inside one retained case. Fix such a case using the real model and pilot only. At every new observation in the block its bet has conditional expectation at most one given the past and the row. Multiplying these factors, successive conditioning bounds the expectation of the product by one. Acceptance implies that this particular product is at least $e^{\bar b}\ge2/\delta$. Thus conditional false acceptance has probability at most $\delta/2$, by Markov's inequality. No independence is required between different case statistics. The test requires every case to be rejected, so the error allocation does not scale with the number of boxes, deviations or pilot choices.

The fallback starts from the actual state with fresh future observations, ignoring previous samples, with error at most $\delta/2$ conditional on every starting history. This proves the unconditional $\delta$-PAC guarantee once §7 is established.

## 5. One trajectory, including periodic chains

Here are bounds for two uses of a stationary action rule. They make the dependence of the argument on a **fixed** instance explicit. Let $p_{\min}$ be the smallest nonzero transition probability of the true model. It is only for the analysis. Suppose every action probability is at least $1/(2AB)$. The induced state chain $P$ is irreducible, with invariant probability $\mu$. Write $w$ for its stationary row frequencies. Put
$$
 H_B=1+S(2AB/p_{\min})^S.
 \tag{16}
$$
Under any such rule, the expected time to hit any fixed state from any starting state is at most $H_B$. In each block of $S$ steps there is a path of length at most $S-1$ with chance at least $(p_{\min}/(2AB))^S$ of hitting the target, unless already there. Iteration gives the bound. It is deliberately crude. It grows polynomially in $B$ for each fixed instance, regardless of periodicity.

Consider an observation score $Z_t$ depending on the state, action, next state and reward, with $|Z_t|\le K$. Let $f(s)$ be its one-step conditional mean given the current state under the rule, and $d=\mu f$. For a reference state $s_0$, define
$$
 h(s)=\mathbb E_s\sum_{t=0}^{\tau_{s_0}-1}(f(S_t)-d),
$$
where $\tau_{s_0}$ includes time zero as a possible hit. Then $\|h\|_\infty\le 2KH_B$ and $h-Ph=f-d$. The equation follows by conditioning on the first step off $s_0$. It holds at $s_0$ as well since both sides have invariant mean zero and $\mu(s_0)>0$.

**Lemma 5 (finite-block bound).** From any start, for $x>0$,
$$
 \Pr\!\left(\left|\sum_{t=0}^{n-1} Z_t-nd\right|>4KH_B+x\right)
 \le 2\exp\!\left(-\frac{x^2}{2n(2K+4KH_B)^2}\right)
 \tag{17}
$$
for $K>0$. Also, for a second transition matrix $\widehat P$ and any invariant probability $\widehat\mu$ for it,
$$
 |\widehat\mu f-\mu f|\le
 2KH_B\max_s\|\widehat P(s,\cdot)-P(s,\cdot)\|_1 .
 \tag{18}
$$

**Proof.** The differences $Z_t-d+h(S_{t+1})-h(S_t)$ are centered given the history through $S_t$ and bounded in absolute value by $2K+4KH_B$. Telescope and apply Azuma's inequality. For the second assertion multiply the Poisson equation by $\widehat\mu$ and use $\widehat\mu(I-P)h=\widehat\mu(\widehat P-P)h$. $\square$

No mixing-time estimator, hitting-time estimate or solution of the Poisson equation is used by the learner. For the pilot and fallback the lower bound on action probabilities can be $1/(2A)$ throughout, so one may use $H_1$. The invariant row probabilities are bounded below by an instance-dependent positive constant uniformly over these sampling rules. For example a state with invariant mass at least $1/S$ has a simple path to each target. Invariance at the length of that path gives mass at least $(p_{\min}/(2A))^S/S$ at the target.

### Pilot estimates

For fixed $M$ define the good pilot event by the following estimates for large $L$.

1. All counts exceed $c_M m$ for some fixed $c_M>0$, the observed supports are exact and every row has empirical transition error in $\ell_1$ and reward mean error at most $L^{-1/8}$ each.
2. The greedy proposal is correct.
3. For every retained case, row and trial direction, the pilot estimate and true expectation of the log bet differ by at most $2L^{-1/8}$.

Its failure probability is $o(B^{-j})$ for **each fixed** $j>0$. For counts use (17) on row indicators with the preceding invariant lower bound, starting from any state. For row estimates use fresh independent stacks of observations for each row. At every possible prefix length between $c_M m$ and $m$ apply Hoeffding's inequality and union bound over prefix lengths. This avoids any claim of independent samples conditional on the realized visit counts. Coordinate tolerances $L^{-1/8}/(2S)$ suffice for transitions. No true zero can be seen and every positive entry is eventually larger than the allowed error. The uniform perturbation bound for optimal Bellman backups at the true optimal value tends to zero. By contraction the estimated optimal values converge uniformly, and uniqueness gives a strictly positive minimum gap. The numerical error tends to zero too, proving the second assertion on the first event for large $L$.

For the third assertion one need only consider the fixed true policy when the second assertion holds. The grids for that policy are deterministic before the pilot. There are at most $B S(A-1)$ cases and $(2R+1)^3$ directions per case per row, all bounded in log by $2\log(2R)$. Apply the same prefix argument with tolerance $L^{-1/8}$, allowing also for rounding. The extra polynomial factors in $m,B$ are absorbed by the exponential bound with exponent of order at least $L^{1/4}/\log^2(2B)$ for fixed $M$. None of these events is tested by the learner.

## 6. The leading constant

For a fixed instance, $D_*>0$ with infinity allowed. A full-support feasible design exists from the uniform rule. If its cost against alternatives approached zero, Pinsker's inequality would force every transition distribution and every reward mean to approach the truth. Discounted contraction and the strict gap contradict suboptimality of $\pi_*$. Furthermore, given any $0<c<D_*$ there exists a strictly positive feasible design with cost strictly above $c$. Indeed start with any better design and mix in a sufficiently small proportion of the uniform rule's invariant row frequencies. The infimum of nonnegative linear costs of the mixture is at least the original cost multiplied by the retained proportion. This includes any zero-weight rows with infinite divergence.

**Lemma 6 (quality of the chosen design).** On good pilots, uniformly for large $L$ with a nonempty case set, $\widehat d\ge c$ for every **fixed** $0<c<D_*$. For each case the selected bets have true stationary log growth under the chosen sampling rule at least $\widehat d-o(1/B)$.

**Proof.** Fix a strictly positive comparison design $w^\circ$ with cost above $c$. Its stationary action probabilities $w^\circ_{sa}/w^\circ_s$ are fixed and positive. In the estimated model their invariant row allocation $\widehat w^\circ$ converges to $w^\circ$ on good pilots, for example by (18) on state indicators. It is feasible for (14) eventually. Lemma 3 applied to this sequence gives a lower limit strictly above $c$ for its minimum score using the true best grid directions. The uniform pilot score error also bounds the difference of the maxima. This proves the first assertion by comparing the linear program with $\widehat w^\circ$. The argument applies to every sequence of good pilots, so it is uniform on the indicated events.

For the selected directions let $f_i$ denote their true conditional log means in one case. Under the estimated row allocation $\widehat w$ we have $\widehat w\cdot f\ge\widehat d-2L^{-1/8}$. The stationary state law in (14) is invariant under the action rule in the estimated model. For clarity allow the actual action probabilities to differ from this rule in row $\ell_1$ norm by at most $1/L$ and retain the floor $1/(2AB)$. The state transition matrices then differ by at most $L^{-1/8}+1/L$ in maximum row $\ell_1$ distance. Also the conditional state scores differ by at most $K/L$ from mixing the same $f_i$ under the two rules, where $K=2\log(2R)$. Use (18) for the actual chain. Its mean is at least
$$
 \widehat d-2L^{-1/8}-K/L-2KH_B(L^{-1/8}+1/L)
       = \widehat d-o(1/B).
 \tag{19}
$$
This bound is uniform over cases and selected rules. In particular convergence of the optimizing actions themselves is unnecessary. $\square$

On the good pilot event the main block, when needed, eventually has
$$
 \frac{b}{K+1}\le n\le 1+\frac{\bar b+L/B}{c}.
$$
The first estimate uses the uniform upper bound on the coefficients in (14). In each case the stationary mean times $n$ exceeds $\bar b$ by at least $L/B-o(L/B)$. Round each score increment down with error at most $1/L$, costing at most $n/L$. In (17) the initial bias term $4KH_B$ is $o(L/B)$. Thus the probability of failing the main decision conditional on any good pilot is bounded, for large $L$, by
$$
 2B S(A-1)\exp\!\left(
 -\frac{(L/(3B))^2}{2n(2K+4KH_B)^2}\right)=o(1).
 \tag{20}
$$
We charged simultaneous errors here to control power under the true optimal proposal. For type I error the single-case argument of §4 still applies. This distinction avoids an additive testing penalty in (15).

Let $F$ be entry into the fallback. We have $\Pr_M(F)=o(1)$ and the expected main-block cost on bad pilots is $O(LB)o(1/B)=o(L)$. Conditional on any entry history the fallback uses at most $C_M(1+L)$ transitions in expectation by §7. Including the pilot,
$$
 \mathbb E_M\tau_\delta\le
   m+1+(\bar b+L/B)/c+o(L)+C_M(1+L)\Pr_M(F).
 \tag{21}
$$
Divide by $\log(1/\delta)$, use $b=\log(1/\delta)+O(1)$ and let $c\uparrow D_*$. For infinite $D_*$ take arbitrarily large fixed $c$. This proves (3) subject to the fallback bound. No comparison uniform in $M$ follows from the passage to the limit.

## 7. A fallback with linear expected cost in log confidence

Starting at the entry state, use uniform exploration or a fixed dyadic approximation giving each action probability at least $1/(2A)$. Use checkpoints after $N=1,2,4,\ldots$ fresh transitions in total. In a generative model sample rows uniformly with the same lower bound relative to uniform. Put $D=SA(S+1)$. At a checkpoint, if each row has been visited at least once, write $n_0$ for the smallest count and form a common confidence radius
$$
 r(n_0)=\sqrt{\frac{\log(8D(n_0+1)^2/\delta)}{2n_0}}+\frac{2}{n_0}.
 \tag{22}
$$
One may use a dyadic upper rounding within $1/n_0$ of this expression, or replace its logarithm by any readily computed upper bound within a constant factor. The function before rounding is decreasing for $n_0\ge1$. For any coordinate of a transition probability or a reward mean at count $k$, the chance of error larger than the square root with $k$ in place of $n_0$ is at most $\delta/(4D(k+1)^2)$. Apply the bound to every prefix of each row's new stack. A union bound over coordinates and positive $k$ gives total failure probability at most $\delta/2$. The extra term permits rounding the empirical rewards.

By contraction, with simultaneous coordinate errors at most $r$, the sup error of the empirical optimal action values is at most
$$
 E(r)=\frac{r+\gamma S r/(1-\gamma)}{1-\gamma}.
 \tag{23}
$$
In fact testing the two Bellman operators on the true optimal action values costs at most the numerator before division by $1-\gamma$. Compute empirical optimal action values to sup error at most $1/n_0$. Accept the approximate greedy policy when at each state its advantage over every other action in these computed values is strictly larger than $2(E(r(n_0))+1/n_0)$. If a count is zero, continue. This decision is correct on the simultaneous event.

Let $\Delta>0$ be the true minimum action gap. By (17) on row indicators, the probability of a minimum count below $c_M N$ is $O_M(e^{-c'_M N})$ for positive constants independent of the entry history. The iid row version follows also by Hoeffding. At all counts above $c_M N$ each coordinate error is below any fixed positive tolerance except with probability $O_M(e^{-c''_M N})$, by summing the prefix bounds for that tolerance. Take the tolerance small enough that (23) is below $\Delta/10$. For $N\ge C_M(1+L)$ with a sufficiently large constant, $E(r(n_0))+1/n_0<\Delta/5$ whenever $n_0\ge c_M N$. This follows from $\log N/N\to0$ and $L/N\le1/C_M$. On the stated high probability event, increasing $C_M$ also makes the approximation error less than $\Delta/10$, so every computed gap exceeds the threshold. In particular the probability of still running after each such checkpoint is exponentially small in $N$, even without conditioning on success of earlier confidence intervals. Summing the lengths of the doubled blocks times these tail bounds gives a uniform $O_M(1+L)$ expectation, and almost sure termination. This completes the statistical proof of Theorem 1.

## 8. Computational accounting

Use rational model inputs such as $\gamma$ and the bounds for the bit complexity assertion. The unknown transition probabilities are not inputs. For a real sampled reward we ask for a certified dyadic interval of width $2^{-h}$ at precision $h$, charged at least $h$ bits. Equivalently a finite encoded observation may be rounded, counting the cost of reading it. The confidence parameter can be supplied as $L$ from (13) with guarantee $2^{1-L}$. For rational $\delta$, $L$ is obtained directly by bit comparisons. In (22) one can use $2^{1-L}\le\delta$ throughout.

The bound per interaction, including at design and stopping times, is polynomial in
$$
 S,\quad A,\quad (1-\gamma)^{-1},\quad
 \text{input bit length},\quad \log(2+L),\quad \log(2+t),
 \tag{24}
$$
where $t$ counts observations so far. The learner need not store or revisit an unbounded reward stream.

* The indices in (13) are computed by counting bits. There are $J^S\le B$ centers, at most $B S(A-1)$ cases and at most $(2B+1)^3$ trial directions per row and case. Construct a center using $S$ digits in base $J$ when $J\ge 2$, with a single center when $J=1$. Emptiness and the maximum in (5) are rational linear programs in $S+1$ row coordinates. The allocation LP has $SA+1$ variables. All sizes have fixed polynomial bounds independent of the dimension in the exponent. Ordinary polynomial bit complexity of rational linear programming suffices. Use an optimal solution of polynomial bit length.
* During the pilot maintain counts, transition counts, reward sums and sums of $\log u(X)+\log g(Y)$ for each center and direction at each row. The latter quantities are independent of the proposal. Only $2\log(2/h_K)$ depends on the row constraint. Thus the policy can be chosen at the end of the pilot. To sample from action probabilities of polynomial bit length in bounded time round the cumulative probabilities monotonically to a dyadic grid of mesh at most $1/(8A^2 BL)$, keeping zero and one fixed. Each probability changes by at most twice the mesh, giving row $\ell_1$ error at most $1/L$ and retaining at least $1/(2AB)$. For the uniform pilot or fallback use a fixed mesh at most $1/(8A^2)$ and retain $1/(2A)$.
* For (10) and (5) the positive arguments are bounded below by $1/R$ for the factors and $2/R$ for their support sum. The reward factor has slope at most one in absolute value. Reward precision $O(\log(2+RL))$ with a sufficiently large constant suffices for log error at most $1/L$ in a score and mean error due to rounding at most $1/L$. Clip the observation interval to the reward range and use directed endpoints. To evaluate logs reduce by powers of two to $x\in[1,2]$ and use $2\sum_{j\ge0} z^{2j+1}/(2j+1)$ with $z=(x-1)/(x+1)$, whose tail is bounded using ratio $1/9$. The same series applies to $\log 2$. These computations with rounding to a common dyadic denominator cost polynomial time in the input bits and required precision. Give each fresh score increment a lower rounding with error at most $1/L$. All design comparisons and (15) use rational arithmetic.
* In the fallback store the reward increment at visit $j$ to a row to error at most $(j+1)^{-2}$. The sum error is bounded by one for each row. Use an increasing number of fractional bits of order $\log(2+j)$ so past dyadic increments remain exact. The radius can be upper rounded by bisection. For example replace the logarithm in (22) by the bit length of $8D(n_0+1)^2 2^{L-1}$, an upper bound within a constant factor of the natural logarithm for the dyadic error parameter. Compute this length by adding $L-1$ to the bit length of $8D(n_0+1)^2$, without forming the shifted integer. Value iteration from zero gives error at most $\gamma^k/(1-\gamma)$ after $k$ sweeps in value or action-value form. For error $1/N$ use $O(1+(1-\gamma)^{-1}\log(2N/(1-\gamma)))$ sweeps. Put the discount, reward means and probabilities over a common denominator, costing at most the sum of the individual bit lengths. Each sweep adds only a polynomial number of denominator bits, and taking maxima preserves the resulting common denominator. Use $N=L$ in the pilot and $N=n_0$ in the fallback.
* In the fresh block compute one log increment per case at the observed row. Deterministic work per interaction thus satisfies (24), including finite preparation, with polynomial memory. For a fixed instance total expected work is $O_M((1+L)\operatorname{polylog}(2+L))$ with precision-query access to rewards, by the cap and exponential checkpoint tail. Constants in this expectation can depend on the gap and the dynamics. For variable-length finite reward encodings any extra reading costs must be added separately. Total computation to termination cannot generally be bounded uniformly in the gap and dynamics.

At a fixed $L$ the fallback may handle almost all the large instances. The first split along every value coordinate in (13) requires $B\ge2^S$. A more generous polynomial budget is possible. The limit in (3) leaves the convergence speed unspecified. This construction gives no polynomial-time static relative approximation guarantee for computing (1) to a requested numerical tolerance.

## 9. A finite linear model with a generative sampler

We give a second construction for [Taupin, Jedra and Proutière, (1)–(3)](https://arxiv.org/pdf/2208.05633v1#page=3). Write the known feature rows as $\phi_i^\top$ with $\|\phi_i\|_2\le1$, and use
$$
 p_i(t)=\phi_i^\top\mu_t,\qquad r_i=\phi_i^\top\theta,\qquad
 \|\theta\|_2\le\sqrt d.
 \tag{25}
$$
The transition restrictions include the probability simplex conditions. In the construction below we take the measure bound accompanying their equation (1) to imply $\|\mu_t\|_2\le\sqrt d$ and $\|\sum_t\mu_t\|_2\le\sqrt d$. Our primary convention bounds the Euclidean norm of the vector of coordinatewise total variations by $\sqrt d$. The two implications also hold for the separate model bounding the sum of the vector norms by $\sqrt d$. Impose the chosen measure bound itself in the tests. These conventional versions are closed constraints expressible by polynomially many bounded equations and inequalities of fixed degree. We give a separate decidable version below that does not need the two norm implications. The entire table of rational features is available. The model class constrains reward means, with the same freedom of marginal reward distributions as in §1.

**Theorem 7 (finite linear input).** With generative access the upper bound (3) holds with (1) over the linear model, $\Omega$ the full simplex and the other statistical assumptions of §1. It holds for the unique-policy alternative convention even with repeated feature rows. The bit bound (24) also includes $d$ and the explicit input size. The main construction uses linear programming and finite arithmetic on polynomial coefficients. It never calls an optimizer over alternative decision processes.

We prove this separately because closing a disjoint-policy constraint by including all weak ties can be incorrect. For example, if the two possible challengers to a given action have identical features, making them both better need not yield a different **unique** optimum. The following argument avoids that relaxation.

### 9.1. A margin available near every unique alternative

Consider any possible alternative with unique policy $\sigma\ne\pi$, and keep its transitions fixed. We first prove there is a computable positive rational $\kappa$ depending only on the input such that for every integer $k\ge1$ there is a model with the same transitions, each mean changed by at most $1/k$, the same optimal policy and all suboptimal action gaps at least $\kappa/k$. Gaps in this assertion are in ordinary, unnormalized values.

The greedy actions of $\sigma$ strictly maximize $\phi_i^\top w$ at their respective states for a common vector $w=\theta+\gamma\sum_t\mu_t V^*(t)$. Let $D_0$ be the product of positive denominators of all feature entries. There is a vector $v$ with $\|v\|_\infty\le1$ satisfying
$$
  (\phi_{s,\sigma(s)}-\phi_{s,a})^\top v\ge
       \xi=\frac{1}{(d+1)!\,(2D_0)^{d+1}}\quad (a\ne\sigma(s)).
 \tag{26}
$$
Indeed maximize a common margin in $[0,1]$ over that cube. A positive value is feasible by scaling $w$. Clear denominators by $D_0$ and apply Cramer's rule to an optimal vertex. Its positive margin has numerator at least one and denominator bounded by the determinant bound in (26). This argument uses no enumeration or computation of $\sigma$.

Put $\tau=\sum_t\mu_t$, so $\phi_i^\top\tau=1$ on every row. Let $a_c=(a_0+b_0)/2$, $v_s^*=\phi_{s,\sigma(s)}^\top v$, and choose
$$
 \alpha=\frac{\min\{b_0-a_0,1-a_c\}}{4(S+1)d},\qquad
 \widetilde\theta=a_c\tau+
        \alpha\left(v-\gamma\sum_t\mu_t v_t^*\right).
 \tag{27}
$$
The parentheses have norm at most $(S+1)d$. Thus the means are strictly interior and the reward parameter satisfies its norm bound. The action values of this component are $a_c/(1-\gamma)+\alpha\phi_i^\top v$, by substitution. Its unique greedy policy is $\sigma$ with gaps at least $\kappa=\alpha\xi$. Mix its reward parameter with the original in proportion $1/k$. By linearity of evaluation for the common policy and fixed dynamics, each gap in the mixture is at least $\kappa/k$. Reward mixtures can be realized by admissible laws and all means change by at most $1/k$. The bit length of $\kappa$ is polynomial. The construction of the learner uses just this bound, without the maximizing vertex or the auxiliary parameter in (27).

### 9.2. Testing a cell without listing policies

Write $D_1=SA(S+1)$. Use cells for **all transition coordinates and reward means** in the unit cube in dimension $D_1$, with $J=2^{\lfloor(\log_2 B)/D_1\rfloor}$. There are at most $B$ cells. For each cell use the product of its row boxes intersected with $\Delta_S\times[a_0,b_0]$. These intersections are the $K_{ci}$ in (5), so no linear restriction has to be imposed on the bets themselves. Discard empty row intersections.

For each cell and $k=1,\ldots,B$ consider the following closed system. The system is used only for a sufficient certificate that the cell is impossible. Require the linear model constraints, all transitions in the given cell and all means within $1/k$ of their cell intervals, still in $[a_0,b_0]$. Add variables $x_s\in[0,1]$ and normalized gaps
$$
 g_{sa}=x_s-(1-\gamma)r_{sa}-\gamma p_{sa}\cdot x\in[0,1].
$$
Require at each state that $\min_a g_{sa}=0$ and
$$
 g_{sa}+g_{sa'}\ge m_k\quad(a\ne a'),\qquad
 \sum_s g_{s,\pi(s)}\ge m_k,\qquad m_k=(1-\gamma)\kappa/k.
 \tag{28}
$$
The sum is imposed once globally. The minimum can be encoded with a chain of pairwise minima. A gate $z=\min(u,v)$ needs $z\le u$, $z\le v$, $(z-u)(z-v)=0$. All variables in these gates are in $[0,1]$. The Bellman equation now holds, the optimum is unique by the pairwise condition and it differs from $\pi$. Conversely any model in the cell with a different unique optimum supplies a solution to **every** one of these relaxed systems by §9.1. This last assertion also applies to the truth whenever the learner's proposal is wrong.

Write all constraints as a single polynomial zero on a cube of dimension $D_2$ polynomial in the input size. Explicitly, use affine changes of coordinates for known bounded intervals. For the sum of norms use nonnegative variables bounded by $d$ with squares equal to the sums of coordinate squares and impose the sum bound by squaring. For the total variation version bound the absolute values by auxiliary nonnegative variables, using both signs and the bound on the sum of squared coordinate totals. Each inequality $f\ge0$ can be replaced by $f=(C y)^2$ with $y\in[0,1]$ and $C$ larger than one plus the sum of the absolute coefficients of $f$ after rescaling. Sum the squares of all equality residuals to obtain $P$. Use identical bounds for each cell and $k$, by bounding their endpoints and $1/k$ by one. The polynomial has bounded total degree and polynomial encoding size, is nonnegative and has a zero precisely for feasibility. For fixed $k$, coefficients are continuous in the cell endpoints. All arithmetic to this point is rational.

### 9.3. Finite exclusion by a Bernstein expansion

A simple way to exclude impossible cells is by the classical box Bernstein bounds, for example [Titi and Garloff, §3.1, (4)–(5)](https://www-home.htwg-konstanz.de/~garloff/reliable-computing-25-pp-024-037.pdf#page=3). Here are the details of the degree budget and limiting use. Let $n$ be the greatest integer with $(n+1)^{D_2}\le B$. If $n$ is below the maximum coordinate degree do nothing. Otherwise compute every tensor Bernstein coefficient at coordinate degree $n$. If for any $k\le B$ **all** coefficients of its $P$ are strictly positive, discard the cell.

To see soundness and completeness in the needed sense, the coefficient at multi-index $j$ of a monomial $x^\ell$ is
$$
 \prod_{\nu=1}^{D_2}\frac{(j_\nu)_{\ell_\nu}}{(n)_{\ell_\nu}},
 \qquad (a)_k=a(a-1)\cdots(a-k+1),\quad (a)_0=1 .
 \tag{29}
$$
Indeed the expectation of this product for independent binomials of sizes $n$ and means $n x_\nu$ equals the monomial, by counting ordered tuples of distinct successes. Bernstein basis weights are the corresponding probabilities. A strictly positive coefficient list implies strict positivity everywhere, so a cell containing a model with different unique optimum is never discarded. For fixed degrees the product differs uniformly from $(j/n)^\ell$ by $O_\ell(1/n)$. In each coordinate couple draws with and without replacement from $n$ objects, $j_\nu$ of them marked. The difference in success probabilities is bounded by the chance of any repeated draw in the with-replacement experiment. Thus for any fixed number of variables and bounded coefficients, the coefficient list approaches the grid values uniformly as $n$ grows.

Consider any convergent sequence of retained, shrinking cells, for a fixed proposal. Fix $k$ and set the cell intervals to their limiting points, keeping the enlargement $1/k$ in the test. If this system had no solution then its nonnegative polynomial would have strictly positive minimum by compactness. Uniform convergence of the polynomials to this limiting polynomial and (29) would force all coefficients strictly positive for large $B$. This contradicts retention, since $k$ is eventually tested and $n$ tends to infinity for fixed input. Consequently the limiting transition rows are feasible exactly and, for each $k$, there are means within $1/k$ of the limiting ones with a different unique optimum. If a solved system has endpoint means not achievable by densities, mix its reward vector arbitrarily slightly towards the constant interior one with parameter $a_c\tau$. This respects the constraints and scales all gaps by a common positive factor. We use this adjustment **after** taking the limit for the given $k$, when only proximity and strictness matter.

### 9.4. Statistical and computational conclusions

Use the unrestricted direction grid $\mathcal U_R$ of §2 with $R=2^{\lfloor(\log_2 B)/(S+2)\rfloor}$ so its size is at most $B$. Its directions are independent of the cell. Use (11) with retained cells and these grid rates. The lower-limit proof of Lemma 3 goes through for positive allocations. Indeed along a finite lower-limit subsequence the limiting row polytopes are singletons in transitions and reward means. For each fixed positive direction use the support maximum argument of Lemma 3. The limiting total cost in (4) is finite on every row before weighting, so limiting dynamics dominate the truth. By §9.3 take a sequence of alternative mean vectors approaching the limit at these **same** transitions. Apply Observation 4 row by row to obtain the reverse-KL upper bounds at the approaching means. In the full interval convention the same observation follows by taking the reference-free law itself and adjusting its mean by a vanishing mixture towards the appropriate endpoint. At an endpoint with finite cost use the point mass and the other endpoint. All the constraints on the means are respected because the adjustments realize the prescribed vector exactly. This proves the lower limit. The upper bound follows from coverage, as in Lemma 3.

Use the algorithm with a uniform row pilot, with no connectivity check, and a simplex design in (14) with floor $w_i\ge 1/(SAB)$. The main block samples independent rows with these probabilities up to dyadic errors of total variation at most $1/L$. For the comparisons above it suffices to round to $\ell_1$ error at most $1/L$, possible by the cumulative construction using $SA$ in place of $A$. For the unrestricted endpoint grid, the absolute slope of the reward factor can reach $1/(b_0-a_0)$. Add $\lceil\log_2(1/(b_0-a_0))\rceil$ bits of reward precision to the budget of §8 for these bets. This is at most the combined endpoint bit length up to a constant. All true conditional log means in a case are bounded by $2\log(2B)$, so stationary mean replacement now costs just the row sampling error times this bound. Use Hoeffding's inequality with the fresh iid observations in place of (17). The positive-comparator argument, length bound, expectation calculation and fallback are otherwise unchanged. If the definition of alternatives allows models with multiple optima disjoint from the truth, their inclusion can only increase $T^*$, so the same upper bound holds for that convention.

The number of cells, values of $k$ and coefficients per polynomial are each at most $B$. Monomial lists for $P$ have polynomial length since the degree is bounded, with rational coefficients of polynomial bit length. The factorial ratios in (29) use fixed-degree products. All of this work satisfies (24) with the additional dependence claimed. No polynomial rate of convergence of this hierarchy in the feature dimension is claimed. In particular the decision to keep an uncertain cell can be extremely conservative.

### 9.5. A slower variant for other parameter restrictions

There is another way to check linear cells, which explains exactly which part depends on the norm conventions. It works for any fixed, explicitly given semialgebraic restrictions on the finite dynamics and means with rational coefficients, with unrestricted marginal reward shapes as above. Include the attainable mean interval with endpoint flags supplied as part of the model if needed. In particular it applies directly to the usual norm constraints in (25). The support of the observed reward law need not be enumerated. This variant can have a much longer initial regime than the explicit construction.

For each cell down to the present resolution, including its dyadic ancestors, express the existence of a model in that closed cell with a different unique optimum by the real polynomial constraints for the model and the normalized Bellman gates. Require a strictly positive margin variable in (28) in place of $m_k$, with no lower bound on it. Existence is a decidable sentence over the reals by effective real quantifier elimination, see [Basu’s survey](https://www.math.purdue.edu/~sbasu/raag_survey2011.pdf#page=1). Use a fixed decision procedure, charging at most $B$ elementary machine steps on each sentence from a fresh start. Ignore every unfinished decision. Discard only upon a proof of infeasibility for the cell or an ancestor. There is no exact answer to a decision problem assumed at unit cost. The bound from §8 follows because even the total simulation budget here is polynomial in $B$ and the input size. This variant concerns feasibility of the model class and strict policy inequalities only. The sampler still solves the empirical linear program with the remaining cells.

For a convergent sequence of shrinking retained cells, at any fixed depth pass to a subsequence with the same ancestor at that depth. Its finite decision computation will have terminated for large $B$, so it must intersect the specified alternative parameter set. Since it also contains the limiting point, taking larger depths produces a sequence of actual alternative parameters approaching that point. For a positive allocation a finite limiting cost implies positivity of the limiting transition coordinates wherever the truth has positive mass. On those finitely many coordinates, nearby alternatives eventually dominate the truth and the transition KL converges. For the reward coordinates use Observation 4. This proves the same lower limit, with coverage immediate. This argument avoids any perturbation assumption for the parameter set. It is important to test ancestors. A step budget growing on a sequence of ever more complicated fine cells alone would not justify this conclusion.

## 10. Boundaries and an explicit approximation estimate

### An allocation-uniform bound for the tabular construction

The preceding statistical argument needed only convergence against positive comparators. In fact the value boxes and the three-coefficient directions admit an error estimate independent of the allocation, the gap and the smallest transition probability.

**Proposition 8.** Use $\pi=\pi_*$ in the tabular model. Put $\Delta_0=(1-\gamma)(b_0-a_0)$, let $0<\eta<1$ and write
$$
 e=\frac{1+\gamma}{2J},\qquad
 \zeta=\frac{2(e+\eta)}{1-\gamma},\qquad
 \rho=\frac{4\zeta}{\Delta_0}.
$$
For $A\ge2$, $R\ge8$ and $\rho<1$, every row distribution $w$ satisfies
$$
 0\le D_M(w)-D_{J,R}(w)
 \le -\log(1-\rho)+\frac{64}{\eta\,\Delta_0 R}.
 \tag{30}
$$
In particular $\eta=R^{-1/2}$ eventually works. The statement compares population objectives. It does not bound the pilot length needed for good empirical estimates.

**Proof.** A strict alternative with finite cost exists. Keep the true dynamics and mix the true rewards heavily with laws having constant low policy means and a high deviating mean, perturbing the latter component generically as in Lemma 3. Thus some case is retained and the upper comparison $D_{J,R}\le D_M$ holds also for zero weights. Take any retained case. In each row enlarge its interval error from $e$ to $e+\eta$, writing $K^+$ for the enlarged polytope and $K$ for the original. Mixing any point of $K$ with any point of $\Delta_S\times[a_0,b_0]$ in proportion $\eta$ gives a point of $K^+$, since the range of the unshifted backup in that row at the center is at most one. Thus $I(K^+)$ is finite by taking a mixture with the true marginals. Also
$$
 h_{K^+}(u,g)\ge\eta(\max_t u(t)+\max_y g(y)).
$$
Take a triple (10) approximating the optimum on $K^+$. Normalize the largest of the two function maxima to one. Then $|\lambda|\le 1/\Delta_0$ by differencing the reward endpoints, and $|\alpha|,|\beta|\le1+1/\Delta_0$. Multiply through by $\Delta_0/4$, so that all coefficients are at most $1/2$ in absolute value, and the support sum on $K^+$ is at least $\eta\Delta_0/4$.

Round the slope to a grid point with error at most $1/R$. Round both intercepts upward to grid points, then add $2/R$ to each. The new coefficients are in $[-1,1]$. Each factor increases by between $1/R$ and $4/R$. They therefore meet the cutoff on $K$, and its support sum is at most the original one on $K^+$ plus $8/R$. The log numerator cannot fall. The log growth loss is at most
$$
 2\log\left(1+\frac{8/R}{\eta\Delta_0/4}\right)
 \le \frac{64}{\eta\Delta_0 R}.
$$
Taking a supremum gives this one-sided approximation to $I(K^+)$ on every row.

Now choose minimizing marginal laws for all the enlarged rows. Under the selected dynamics the actual normalized value of $\pi$ for these means is within $(e+\eta)/(1-\gamma)$ of the box center by contraction. The normalized advantage of the deviating action is therefore at least $-(e+\eta)-(1+\gamma)(e+\eta)/(1-\gamma)=-\zeta$. At the same transitions choose a second component with constant interior policy mean and a deviating mean higher by $(b_0-a_0)/2$. Its normalized advantage is $\Delta_0/2$. Mixing it in proportion $\rho$ makes the advantage strictly positive. Perturb these interior means slightly for uniqueness, then approximate by admissible laws as in Observation 4. For the full reward interval the direct mixture suffices. The limiting cost increase per row is at most $-\log(1-\rho)$. All transition rows dominate the truth because their costs were finite separately. Consequently $D_M(w)$ is at most the weighted sum of the enlarged costs plus this last loss. Apply the grid estimate and take the minimum over cases to prove (30). $\square$

One consequence of (30) is a static **additive** approximation on finite rational inputs with explicitly given reward distributions. Take $0<\varepsilon<1$, $\eta=\varepsilon(1-\gamma)\Delta_0/128$, $J\ge 1/\eta$ and $R\ge 256/(\eta\Delta_0\varepsilon)$. Then $\rho\le\varepsilon/8$, so the two losses total at most $\varepsilon/2$. For the first term use $-\log(1-\rho)\le2\rho$. Evaluate the finite log means to absolute error at most $\varepsilon/4$. The maximum over directions, minimum over cases, weighted averages and maximum over designs change the scalar answer by at most this last tolerance in total. Solve (14) over the known dynamics without a floor. The optimum estimates $D_*$ to error at most $\varepsilon$. With a specified optimal policy or one found by discounted planning, the work is polynomial in $J^S$, $R$, the input size and the precision in bits. This has exponential dependence on the state count. It explains both why the hierarchy converges and why it need not give a practical finite-resolution solver.

### Dependence between reward and next state

The proofs use independence in the validity of the product, corresponding to the additive observation divergence. If the benchmark is instead **defined** as the same sum of marginal divergences while the actual observation at each row may couple these marginals arbitrarily, use the square root of (5). Cauchy–Schwarz bounds its mean by $2\sqrt{(v\cdot u)g(r)}/h_K\le1$. The log growth for any coupling is exactly half the former rate, since the log is additive. All estimates apply with these half scores, giving $2T^*$ for that marginal benchmark. This says nothing about replacing that benchmark by a general coupled joint-law KL.

### When even the support convention changes the question

The universal bounded model uses $[0,1]$. For a smaller **known** support span the same algorithm uses its two endpoints. If one instead asks for a single procedure correct across undeclared supports but charges it the characteristic time of each restricted class with the support known, a constant guarantee can fail.

Take two states, two actions, discount $1/2$ and uniform next state on both states from every row. In both states action one gets the upper endpoint of $[1/2-\varepsilon,1/2+\varepsilon]$ with probability $3/4$ and the lower endpoint otherwise. Action two reverses the probabilities. Use $0<\varepsilon<1/16$. With this reference support known, the characteristic time is bounded uniformly. Rescaling the same two reward atoms to zero and one preserves optimality, all divergences, navigation and the entire two-point model. The rescaled instance is fixed, and its information rate is positive by the uniform allocation argument in §6.

Now allow a different reference support with both old atoms and zero and one. On every row mix the original reward law with weight $4\varepsilon$ of a zero-one law whose probability of one is $1/8$ on action one and $7/8$ on action two. All densities are positive on the new four-point support. The original advantage $\varepsilon$ becomes $(1-4\varepsilon)\varepsilon-3\varepsilon<0$ and the optimal action changes at both states. Each divergence to the wider model is at most $-\log(1-4\varepsilon)$. A rule correct on both models must satisfy the ordinary two-instance testing inequality
$$
 \mathbb E_M\tau_\delta\,[-\log(1-4\varepsilon)]
   \ge \mathrm{kl}(1-\delta,\delta)\qquad (0<\delta<1/2).
$$
Indeed apply data processing to the event of returning the first policy and the stopped likelihood ratio. Here the log increments on true observations are bounded, so finite expected time suffices for summation, and the infinite case is immediate. The required ratio to the support-informed benchmark is unbounded as $\varepsilon\to0$.

### Limits of the results so far

The tabular theorem provides a polynomial-time learner for the pointwise limit in the question. It leaves open a dimension-uniform efficient approximation of the nonconvex information problem and useful rates of approach to the leading constant in large state spaces. The linear result uses an explicitly presented finite table and returns a policy on it. Even writing a full policy can require $S$ symbols for fixed feature dimension. No dimension-only input oracle or succinct output is assumed. The scalar bets, LP allocations and finite certificates are proposed tools for the fixed-confidence question. Minimax regret is a separate problem.

## 11. A test that works before the first grid split

The unmodified tabular algorithm has a severe finite-confidence limitation. When $J=1$, $z$ is identically $1/2$ and (9) contains every row. If $A\ge2$, there is a case and every such case is valid even under a correct proposal. Thus the chance of **any** main acceptance is at most $\delta/2$. We give an explicit repair that keeps the asymptotic coefficient and gives a useful main test before the first split.

### An empirical value test

Continue to use all the safeguards for a failed pilot. Exactly evaluate the proposal in the empirical model, obtaining the normalized vector $z$. Rational linear solving is polynomial in the specified bit budgets. Write
$$
 Z_i=\gamma z_X+(1-\gamma)Y,\quad
 t_i=\gamma\widehat p_i z+(1-\gamma)\widehat r_i,\quad
 g=\min_{s,a\ne\pi(s)}(z_s-t_{sa}),\qquad
 \theta=(1-\gamma)g/2 .
 \tag{31}
$$
Clip rounded empirical rewards to $[0,1]$ so all normalized values are in that interval. Use this test only if $g>0$. Otherwise give it score zero. If $\pi$ is wrong, some row and sign $\sigma\in\{-1,1\}$ satisfy
$$
 \sigma(\mathbb E_M Z_i-t_i)\ge\theta .
 \tag{32}
$$
Indeed if all shifts were smaller in absolute value, the true normalized evaluation would be within $\theta/(1-\gamma)$ of $z$. Each true deviation residual at that evaluation would be at most $-g+\theta+(1+\gamma)\theta/(1-\gamma)=0$. This contradicts a strict deviation.

Use one case for each of the $2SA$ choices in (32). Its bet is one on every other row. On row $i$ the two factors are
$$
 1+\lambda\left[\theta/2-\sigma\gamma(z_X-\widehat p_i z)\right],
 \qquad
 1+\lambda\left[\theta/2-\sigma(1-\gamma)(Y-\widehat r_i)\right],
 \qquad \lambda=\theta/32 .
 \tag{33}
$$
They are positive. Their means sum to at most two under (32), so the product is valid. If instead $|\mathbb E_M Z_i-t_i|\le\theta/2$, its expected log is at least
$$
 \lambda\theta/2-8\lambda^2=\theta^2/128 .
 \tag{34}
$$
Indeed each increment over one has magnitude at most $2\lambda$, and $\log(1+x)\ge x-x^2$ for $|x|\le1/2$. The absolute log of the product is at most one.

Compute the stationary row frequencies $\widehat w^0$ of the fixed pilot rule in the estimated model. Assign this test the score $d_0=\theta^2\min_i\widehat w_i^0/256$ when enabled. Its sampling rule is the fixed pilot rule. When $J>1$, choose the higher of this score and (14) using the pilot only, retaining the empty-case decision in §4. When $J=1$ simply use the empirical value test alone. Skip to the fallback if the selected score is below $1/\lceil L^{1/4}\rceil$. Otherwise substitute the selected score for $\widehat d$ in (15) and use just the selected test and sampler. All rounding and acceptance conventions remain unchanged. The extra computation uses two rational linear solves, $2SA$ cases and precision polynomial in (24). There is no extra type I budget, since the choice precedes all the block observations.

**Proposition 9.** This version satisfies Theorem 1. For the empirical value test there are explicit bounds on the probability of using the fallback before the first split.

**Proof of the pointwise assertion.** For a fixed instance, on good pilots, $g$ eventually exceeds half the true minimum normalized gap. All the shifts in (31) are at most $L^{-1/8}$ in absolute value, and the fixed sampler's true and estimated invariant row masses converge by (18). Thus (34) gives stationary growth at least $d_0$ in every one of the new test's cases for large $L$. Eventually $J>1$, so the selected score is at least the objective in Lemma 6. Equations (19)–(21) apply to the selected test, with the same bound $K$ enlarged to at least one. The deterministic cap is now $O(L^{5/4})$. The pilot failure estimates in §5 are in fact $o(L^{-j})$ for every fixed $j$, by the displayed exponential order there. The cap therefore still costs $o(L)$ on bad pilots. This gives (3).

### A finite bound independent of the first split time

Let $H$ be one plus the largest expected state hitting time under the fixed pilot rule, $\nu$ its smallest stationary row frequency, and $G$ the minimum **normalized** optimal action gap. These quantities and $p_{\min}$ enter the bound only. Put
$$
 u=\min\{p_{\min}/2,\ \nu/(8H),\ (1-\gamma)G/16\},\qquad
 \theta_*=(1-\gamma)G/4,\qquad d_*=\nu\theta_*^2/512.
$$
Consider $J=1$. Assume $m\nu\ge16H$, $1/L\le u/2$, $L\ge d_*^{-4}$, $L d_*\ge8$ and $b\ge32H$. Then the probability of entering the fallback is at most
$$
 \begin{aligned}
 &2SA\exp\!\left[-\frac{m\nu^2}{32(2+4H)^2}\right]
 +2D m\exp\!\left[-\frac{m\nu u^2}{4S^2}\right]\\
 &\qquad +4SA\exp\!\left[-\frac{b d_*}{32(2+4H)^2}\right],
 \qquad D=SA(S+1).
 \end{aligned}
 \tag{35}
$$
For the first term apply (17) with $H$ to row counts, using $x=m\nu/4$. Except on this event all counts are at least $m\nu/2$. For the second term take all row prefixes of those lengths through $m$, with coordinate tolerance $u/(2S)$ in Hoeffding. Allow reward rounding error at most $1/L$. The transition $\ell_1$ errors and mean errors are then at most $u$, with exact supports.

At normalized values the operator perturbation is at most $u$, so the empirical optimal action values are within $u/(1-\gamma)\le G/16$ of the true normalized ones. The approximate greedy computation preserves the true policy, and exact reevaluation gives $g\ge G/2$. Thus $\theta\ge\theta_*$ and the hypotheses of (34) hold. Estimated stationary row masses differ from true ones by at most $2Hu\le\nu/4$ by (18). Hence $d_0\ge d_*$, the cutoff is cleared and the true stationary growth in each case is at least $3d_0/2$ by (34) and $\min_i\widehat w^0_i\le5\nu/4$.

Finally $n d_0\ge\bar b\ge32H$. The initial cost $4H$ in (17) and rounding cost $n/L$ are each at most $n d_0/8$. The remaining margin is at least $n d_0/4$. Using this value of $x$ in (17), $K=1$ and $n d_0^2\ge b d_*$ gives the last term in (35) after a union bound. A score exactly at the threshold is accepted. This completes the proof. $\square$

The bound depends on the uniform sampling rule's navigation properties, which can themselves be poor. It separates the cost of getting a valid main decision from the harder question of how soon the leading information rate becomes accurate. It gives no dimension-uniform onset for the latter. Human review and priority are pending.
