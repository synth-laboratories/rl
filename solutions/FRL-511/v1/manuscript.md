# Robust comparison by two penalized endpoint calculations

Yes. Under the [specified assumptions](../../../questions/FRL-511/v1), both requested guarantees admit polynomial trajectory and arithmetic costs independent of the number of states. Here the learner specifies the required sizes of the independent policy batches before observing them. Their full cost counts. An arbitrary number of supplied samples fixed by someone else need not suffice. For fixed dimension, action count, horizon and number of feedback items, take $0<\epsilon,\xi\le1/16$ and $0<\delta\le1/4$. The procedure in §6 uses at most a constant times
$$
\frac{\log(1/\delta)}{\epsilon^2\xi^2}
$$
up to logarithms of $1/(\epsilon\xi)$. The upper bound holds generally, with explicit dimension factors below. A matching worst-case lower bound in these three parameters already holds on a family with $d=A=4$, $H=1$ and one policy comparison. No matching dimension bound is claimed.

The key to the sample bound is to estimate the **feature vector** of each policy used as a constraint from the same exploratory data that produced it. An accurate numerical optimum for one reward alone does not provide a supporting row applicable at other rewards.

## 1. Geometry and an exact penalty

Represent a reward by $w=(w_1,\ldots,w_H)$ in the product $K$ of unit Euclidean balls. Each trajectory gives the vector of its $H$ features. A policy gives the expected such vector, denoted $m_\pi$ with the environment implicit. Its return is $\langle w,m_\pi\rangle$. Each vector has block norms at most one. Write the target as $\langle a,w\rangle$ for the difference of its two vectors.

Orient every constraint as $\langle b,w\rangle-e\le0$. A trajectory or policy comparison gives a single row with $e=0$. An expert gives the rows $b=m_\pi-m_{\rm expert}$ for all competitors in the same environment and $e=t_i$. Deterministic Markov competitors suffice by finite-horizon backward induction. Include the zero row. Let $g(w)$ be the maximum of all these affine functions and zero. Then $R=\{w\in K:g(w)=0\}$ is compact, convex and nonempty.

For either sign $\sigma=\pm1$, the corresponding endpoint is
$$
B_\sigma=\max_{w\in R}\sigma\langle a,w\rangle
=\max_{w\in K}F_\sigma(w),\quad
F_\sigma(w)=\sigma\langle a,w\rangle-\lambda g(w),\quad
\lambda=4H/\xi .
$$
To see this, let $w_0$ satisfy all actual constraints with slack $\xi$. For $z=g(w)$ the convex combination $(\xi w+z w_0)/(\xi+z)$ is feasible. The signed target lies in $[-2H,2H]$. The objective drops by at most $4Hz/(\xi+z)\le\lambda z$. Feasible points pay zero. The argument also works with no actual constraints by taking any $w_0$. The learner never needs $w_0$.

## 2. Access to a nearly worst row

Set $e_*=\min(\epsilon,1)$, $\tau=e_*/[16(1+\lambda)]$ and let $m$ be the least integer at least $12H(1+\lambda)/e_*$. We run $m^2$ iterations per sign. A stored policy feature mean will be estimated to reward error at most $\tau$ **simultaneously for all** $w\in K$. It suffices that every coordinate error is at most $\tau/(Hd)$, since each reward coefficient is at most one in absolute value. For $D$ batches requested in total it suffices to take
$$
N_{\rm eval}=\left\lceil2 H^2d^2 \tau^{-2}\log(4DHd/\delta)\right\rceil
$$
independent trajectories per supplied batch, by Hoeffding and a union bound. Use $D$ equal to the number of supplied policy occurrences plus the number of distinct environments with expert items. The two designated policies count. Recorded trajectories used as fixed constraints need no estimation. Ceiling and logarithm bounds can be overestimated using integer doublings.

Before optimization collect **one** exploratory batch per environment with experts, with failure allowance $\alpha=\delta/(2D)$. Section 5 shows that on a common event, for any input $w_t$, this batch supplies a competitor policy within $\tau$ of optimal for that reward, with its feature vector estimated to reward error $\tau$ uniformly on $K$ and block norms at most one. The estimates apply to the adaptively selected competitors of both signs throughout the optimization. Union bounds, including the supplied policy estimates, give overall failure probability at most $\delta$.

Use one candidate row per item, using each planner's policy in the expert case. Include zero. Maximize the estimated violation at $w_t$ over these rows. Write $c_t(v)=\langle b_t,v\rangle-e_t$ for the true affine function of the selected row and $\widehat c_t$ for its estimate. A mixture produces a convex combination of admissible rows, so $c_t(v)\le g(v)$ for every $v$. All estimated rows have uniform error at most $2\tau$. The true candidate maximum misses $g(w_t)$ by at most $\tau$. Therefore
$$
c_t(w_t)\ge g(w_t)-5\tau,\qquad
|\widehat c_t(v)-c_t(v)|\le2\tau .
$$
The uniform guarantee in §5 lets this argument apply even when later planner calls depend on the same exploratory batch. At each round only the candidate at the current reward needs to be near-optimal.

## 3. Online linear optimization

Let $\widehat a$ be the difference of the two estimated target means. Define the affine functions
$$
L_t(v)=\sigma\langle\widehat a,v\rangle-\lambda\widehat c_t(v),
\qquad d_t=\nabla L_t.
$$
On the preceding event,
$$
L_t(v)\ge F_\sigma(v)-2(1+\lambda)\tau\quad(\forall v\in K),
\qquad
L_t(w_t)\le F_\sigma(w_t)+(2+7\lambda)\tau .
$$
The two estimates deliberately use different directions. Only the played point needs approximate maximization of the violation.

Start $w_1=0$. Add $\eta d_t$ with $\eta=1/[2(1+\lambda)m]$, then project blockwise onto the unit balls. Each block of $d_t$ has norm at most $2(1+\lambda)$ by the empirical feature bounds. Approximate projection to within $1/m^2$ per block from inside the ball suffices. Indeed each proposed block has norm at most two. For a block outside the unit ball bisect the multiplier on $[0,1]$, testing its squared norm and choosing the feasible endpoint at interval length $1/(2m^2)$.

For any $v\in K$, exact projection does not increase its distance to $v$. The approximate step adds at most $4H/m^2$ to squared distance since each of the two distances to a feasible comparator in a block is at most two. Expanding the square gives
$$
2\eta\langle d_t,v-w_t\rangle
\le \|w_t-v\|^2-\|w_{t+1}-v\|^2+
4\eta^2H(1+\lambda)^2+4H/m^2 .
$$
Telescoping and using $\|v\|^2\le H$ gives average affine regret at most $6H(1+\lambda)/m\le e_*/2$.

Output $\widehat B_\sigma=m^{-2}\sum_t L_t(w_t)$. The lower affine bound applied at a fixed optimizer and the regret estimate give
$\widehat B_\sigma\ge B_\sigma-e_*/2-2(1+\lambda)\tau$. The upper bound gives $\widehat B_\sigma\le B_\sigma+(2+7\lambda)\tau$. Thus both endpoint errors are at most $e_*$.

## 4. Recover the center and radius

The set of target values is the interval $[-B_-,B_+]$. Its minimax center and radius are $(B_+-B_-)/2$ and $I=(B_++B_-)/2$. Use
$$
\widehat x=(\widehat B_+-\widehat B_-)/2,\qquad
\widehat I=\max(0,(\widehat B_++\widehat B_-)/2).
$$
The two errors are each at most $e_*$ by the triangle inequality. Every true target value is within $I+\epsilon$ of the estimated center, including when the true interval is a singleton.

## 5. A reusable exploratory batch

This construction follows the reward-free route suggested in [Appendix E.5](https://proceedings.iclr.cc/paper_files/paper/2026/file/af179b3066cae40d9e57241a75b9db2c-Paper-Conference.pdf#page=33). It uses the optimistic least-squares ideas of [Jin et al.](https://proceedings.mlr.press/v125/jin20a.html) and the reward-free objective of [Wagenmaker et al.](https://proceedings.mlr.press/v162/wagenmaker22b/wagenmaker22b.pdf#page=5). The deliberately conservative constants make the operation count explicit. The only environment access is forward from its specified start.

### Construction and data reuse

Write $j_h=H-h+1$. With $0<\tau\le1$, let
$$
\rho=\frac{\tau}{8Hd},\quad c=\frac{\rho}{16H^2},\quad \ell=\frac{\tau}{4H}.
$$
Choose an integer $M$ between $2^{16}L$ and $2^{18}L$, where
$L=1+d+H+A+\log(4/\alpha)+\log(2/\tau)$. Integer dyadic upper bounds for the logs suffice. Put
$$
N=\lceil M^{20}/\tau^2\rceil,\qquad \beta=M^3,\qquad \zeta=\beta^2/(4c).
$$
For episodes $i=1,\ldots,N+1$ and stage $h$, use the previous episodes' features and next states to define
$$
G_{i,h}=I+\sum_{k<i}\phi_{k,h}\phi_{k,h}^\top,\qquad
\widehat P_{i,h}V(s,a)=\phi(s,a)^\top G_{i,h}^{-1}\sum_{k<i}\phi_{k,h}V(s_{k,h+1}).
$$
Terminal continuation is zero. With indices implicit set
$$
z=\phi^\top G^{-1}\phi,\quad U=c+\zeta z,\quad b=\min(2H,U),\quad f=b/(2H).
$$
In each exploratory episode through $N$, compute the backward recursion
$$
Q_h=\operatorname{clip}_{[0,j_h]}[f+\widehat P_{i,h}V_{h+1}+U],
\qquad V_h=\max_a Q_h .
$$
Play its greedy policy, recomputing action scores at visited states and breaking ties by index. Stage-specific $G$ and $f$ are fixed before the episode.

Index $N+1$ denotes the final dataset. For **any** requested reward $r_h(s,a)=\phi(s,a)^\top w_h$, plan using only this dataset by the backward pass
$$
D_h=\operatorname{clip}_{[-j_h,j_h]}[r_h+\widehat P_{N+1,h}V_{h+1}],\qquad V_h=\max_a D_h .
$$
Use policy $\pi_h(a\mid s)$ proportional to $[\ell+D_h(s,a)-V_h(s)]_+$. Its denominator is at least $\ell$ and it plays only actions within $\ell$ of the maximum. This softening controls the complexity of the subsequent policy evaluation.

For any evaluation reward $\widetilde r$ from the same class compute
$$
W_h(s)=\sum_a\pi_h(a\mid s)
\operatorname{clip}_{[-j_h,j_h]}[\widetilde r_h(s,a)+\widehat P_{N+1,h}W_{h+1}(s,a)] .
$$
Both $V_{H+1}$ and $W_{H+1}$ are zero. The expectation here is a finite sum over actions. This chosen policy needs no further rollouts. For each of the $Hd$ coordinate rewards (single nonzero coefficient one), use $W_1$ at the start to estimate the corresponding coordinate of $m_\pi$.

### One concentration event, including adaptively chosen policies

For deterministic $V$ bounded by $H$ in absolute value let $M_V$ be its vector of integrals against the transition measures. Then $P_hV=\phi^\top M_V$ and $\|M_V\|\le H\sqrt d$ by the specified total variation assumption. Write
$$
S_V=\sum_{k<i}\phi_{k,h}[V(s_{k,h+1})-(P_h V)(s_{k,h},a_{k,h})].
$$
For fixed $v\in\mathbb R^d$, conditional Hoeffding before each transition gives expectation at most one for
$\exp(v^\top S_V/H-v^\top(G-I)v/2)$, since the interval length of $V$ is at most $2H$. Integrate over an independent standard Gaussian $v$ and complete the square. Hence $\exp(\|S_V\|_{G^{-1}}^2/(2H^2))/\sqrt{\det G}$ has expectation at most one. For fixed $(i,h,V)$, except with probability $p$,
$$
\|S_V\|_{G^{-1}}\le H\sqrt{d\log(1+N)+2\log(1/p)}.
$$

Here are details ensuring that data reuse does not change the guarantee. All possible next functions in these three recursions belong to deterministic classes.

- An exploration maximum uses one linear coefficient vector and one quadratic coefficient matrix $\zeta G^{-1}$, with the same quadratic term entering both $f$ and $U$.
- A planning maximum uses one linear vector and clipping.
- An evaluation function is an average of clipped linear scores under the softened policy computed from a second clipped linear vector.

Every input coefficient has absolute value at most $2N^2$. Indeed $\|G^{-1}\|\le1$, regression vectors have norm at most $NH$, and $\zeta=32H^3d M^6/\tau\le N$. At each stage round each entry on a deterministic grid of mesh $N^{-4}$. There are at most $N^8$ choices per entry. Clipping and max are nonexpansive. The first two classes have supremum error at most $(\sqrt d+2d)N^{-4}$. In the last class, if policy scores change by at most $u$, then the unnormalized weights change by at most $2u$ per action. Normalizing changes the probability vector in one-norm by at most $4Au/\ell$, by the triangle inequality and the lower bound on the denominator. Thus the evaluation error is at most $(1+4HA/\ell)\sqrt d\,N^{-4}$. Both estimates are at most $1/N$, including for hypothetical rounded parameters.

There are at most $4N^{8(d^2+2d)}$ net functions per stage, including terminal zero. Union over these, the $H$ stages and $N+1$ indices using total failure $\alpha/2$. Since $\log N\le23M$ one may take $\log(1/p)\le650M^3$ for each fixed inequality. Replacing the net function by its original changes $S_V$ by at most two in Euclidean norm. The identity for the regression error vector is $G^{-1}(S_V-M_V)$. Its prediction therefore satisfies, simultaneously,
$$
|(\widehat P_{i,h}-P_h)V|\le
\left(H\sqrt{d\log(1+N)+1300M^3}+2+H\sqrt d\right)\sqrt z
\le\beta\sqrt z\le U .
$$
The last inequality is $2ab\le a^2+b^2$. This conclusion holds for every queried state and action without enumerating states. The nets occur only in the proof.

### Why the final data cover all relevant decisions

During exploration the true backup $f+P_h V_{h+1}$ lies within the clipping interval. The computed $Q_h$ is above that backup by an amount in $[0,2U]$. Thus the starting estimate dominates the optimal return for that episode's reward $f_i$. Telescoping along that episode's policy gives
$$
\sup_\pi J_\pi(f_i)\le V_1(s_1)
\le3(Hc+\zeta\,\mathbb E_i Z_i),
\qquad Z_i=\sum_h z_{i,h}(s_{i,h},a_{i,h}).
$$
Here $\mathbb E_i$ averages the next rollout under the policy and matrices fixed before episode $i$. The inequalities hold on the confidence event. The conditional expectation uses the original transition law, without conditioning the trajectory on that event.

Since $z\in[0,1]$, $\log(1+z)\ge z/2$ and the determinant lemma give $\sum_i Z_i\le 2Hd\log(1+N)$ pathwise. For $u\in[0,1]$, $e^{-u}\le1-(1-e^{-1})u$. Iterating this inequality gives expectation at most one for $\exp(\sum_i[(1-e^{-1})\mathbb E_i Z_i-Z_i]/H)$. Except with probability $\alpha/2$,
$$
\sum_i \mathbb E_i Z_i\le4Hd\log(1+N)+2H\log(2/\alpha)\le100M^3.
$$
The matrix inverses decrease in positive semidefinite order, so the final reward $f_{N+1}$ is pointwise no larger than any $f_i$. Averaging the preceding bounds,
$$
\sup_\pi J_\pi(b_{N+1})
\le 6H(Hc+100\zeta M^3/N)
\le 3\rho/8 + 19200 H^4 d\tau/M^{11}\le\rho.
$$
This is a uniform statement about the realized final data. It bounds the value of uncertainty under any policy, regardless of whether that policy depends on the data.

### Turning the estimate into a row

In the post-exploration recursions, each clipped score has Bellman residual in absolute value at most $b_{N+1}$, since the true backup lies in $[-j_h,j_h]$. Telescoping the planning recursion along an optimal policy bounds its true return by $V_1+\rho$. Telescoping along the softened policy bounds its true return below by $V_1-\rho-H\ell$. The gap $2\rho+H\ell$ is at most $\tau$. Telescoping the evaluation recursion gives $|W_1-J_\pi(\widetilde r)|\le\rho$.

In particular each estimated feature coordinate has error at most $\rho$. Divide each estimated block by $1+d\rho$ to ensure norm at most one. This adds at most $d\rho$ Euclidean error per block, giving total uniform reward error at most $2Hd\rho\le\tau$. The selected row can now be evaluated at the comparator and at every iterate. This is where estimating the whole feature vector is used.

## 6. Resource accounting and dependence on confidence

The run uses $D$ or fewer supplied mean batches of size $N_{\rm eval}$, at most $D$ exploratory batches of size $N$, and the recorded trajectories in the input. Every later planner or evaluation pass uses matrix inversion, linear algebra, clipping, maxima, and arithmetic on the $A$ actions at a polynomial number of recorded states. Backward passes store coefficient vectors to avoid recursive expansion. The two signs require $2m^2$ iterations with at most one plan and $Hd$ policy evaluations per expert item per iteration. These are all polynomial costs, independent of state count. The proof counts arithmetic and pointwise queries, without a bit-complexity claim.

For linear logarithmic confidence dependence, run the whole algorithm with failure level $1/8$ on independent groups and return coordinatewise medians of an odd number of runs at least $8\log(1/\delta)+1$. Independent repetitions use fresh supplied and exploratory batches. Fixed trajectory constraints remain the same. Hoeffding bounds the probability that at least half fail by $\delta$. Both successful outputs lie in their respective allowed intervals, so a common majority ensures both medians work. Since $\tau^{-1}=16(1+4H/\xi)/e_*$, the dependence on small $\epsilon,\xi$ is inverse quadratic in each, up to logarithms.

## 7. A matching obstruction from one policy comparison

Use one state, one stage, four actions, features $e_1,\ldots,e_4$, and a transition back to the same state. The vector of transition masses has norm two. Let
$$
u=(1,-1,1,-1)/2,\qquad v=(1,-1,-1,1)/2.
$$
These are orthonormal and sum to zero individually. The target policies, uniform on $\{1,3\}$ and $\{2,4\}$ respectively, have difference $u$. Write $p$ for the uniform four-action distribution. The sole feedback says that a designated unknown policy $\nu$ is weakly worse than $p$. Compare the two possible instances
$$
\nu_0=p+\xi u,\qquad \nu_1=p+\xi(u+8\epsilon v).
$$
For $0<\xi\le1/16$, $0<\epsilon\le1/8$ each coordinate is at least $3/16$. The common reward $-u$ is feasible with slack $\xi$. In both instances the minimum target value is $-1$, by Cauchy–Schwarz with equality at $-u$. In instance zero the maximum is zero. In instance one, $w=(3/5)(8\epsilon u-v)$ is feasible and has squared norm at most $18/25$. Its target value is $24\epsilon/5$. Thus the ambiguity radii differ by at least $12\epsilon/5>2\epsilon$.

Accuracy in radius distinguishes the two instances with error at most $\delta$ in each. Only supplied observations from $\nu$ differ. The one-observation relative entropy is bounded by the chi-square divergence,
$$
D(\nu_0\|\nu_1)\le\sum_i\frac{(\nu_{0i}-\nu_{1i})^2}{\nu_{1i}}
\le8(8\xi\epsilon)^2.
$$
All extra rollouts have the same conditional law given the past and actions. The chain rule and binary data processing therefore force any worst-case trajectory cap $n$ to obey
$$
512n\,\xi^2\epsilon^2\ge\operatorname{kl}(1-\delta,\delta)
\ge\tfrac14\log(1/\delta),\qquad 0<\delta\le1/4 .
$$
The last inequality follows from $(1-2\delta)\log((1-\delta)/\delta)$ and $1-\delta\ge\sqrt{\delta}$. Only a small change in a sampled comparison policy was needed to rotate the feasible halfspace. The state dynamics convey no missing information in this example.
