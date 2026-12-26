# What coherence training can guarantee when the map, generator or weights change

[Sections 11 and 12 of Mohri, Schneider and Wu](https://arxiv.org/pdf/2511.08440v2#page=51) asks what happens along a training trajectory, how far rigidity extends beyond polyhedra and what one can learn when the transformation itself is uncertain. We give three answers in finite spaces.

* For the KL and Jensen–Shannon objective, unprojected constant-step stochastic gradient descent converges from every finite initialization in a class of shared logit networks. We derive a support floor for **every sampling path**. It gives a finite time after which the optimization gap stays below the improvement threshold with prescribed confidence.
* For any closed convex feasible set, finite interpolation characterizes all projections under a common generator. A second test gives the **exact open radius of local rigidity** under a uniform Hessian perturbation. It handles collisions of prompt distributions and boundary solutions without assigning a curvature type to the set.
* If at least one of several candidate maps is valid, a finite convex program learns both mixing weights on maps and coherent predictors. We give a sharp test for positive guaranteed improvement, including a tolerance for misspecification. In a three-prompt example every single-map coherent predictor can be worse than the baseline while a mixture strictly improves against every admissible truth.

These are scoped results. The network includes a full-row-rank feature path, with potentially very poor conditioning. The sampled-label version assumes access to normalized point probabilities, draws and orbit averages at selected labels. It analyzes an estimator designed for the population objective, separately from the paper’s empirical fine-tuning procedure. We distinguish uniform first-derivative convergence on the simplex from uniform Hessian control. The joint guarantee is robust prediction under ambiguity about the map. It does not identify which transformation preserves the task.

## 1. The loss and a computable gain margin

There are $n$ prompts of mass $d_i>0$ summing to one, $k\ge 2$ labels, positive baseline rows $p_i$, and unknown probability rows $r_i$. Write
$$
\langle u,v\rangle_D=\sum_i d_i u_i^\top v_i,\quad
K(u,v)=\sum_i d_i\,\mathrm{KL}(u_i\Vert v_i),\quad
I_r(q)=K(r,p)-K(r,q).
$$
A partition into orbits defines the weighted averaging projection $M$. On an orbit $O$ set $D_O=\sum_{j\in O}d_j$, $c_i=d_i/D_O$ and $m_i=(Mq)_i=\sum_{j\in O} c_jq_j$. A coherent truth satisfies $Mr=r$. Let
$$
J(q)=K(q,p)+\lambda K(q,Mq),\qquad
\lambda>0,\quad A=1+\lambda,\quad \rho=\lambda/A .
$$
For an involution with equal weights within each pair this is the paper's KL objective with the usual pairwise JS penalty. Unequal weights use the weighted JS penalty. The formula also applies to larger orbits.

**Proposition 1.** The minimizer $q^\dagger$ over all probability rows is unique and positive. Set
$$
T_i(q)_a=\frac{p_{ia}^{1/A}m_{ia}^{\rho}}{Z_i(q)},\qquad
Z_i(q)=\sum_a p_{ia}^{1/A}m_{ia}^{\rho}.
$$
Then $q^\dagger=T(q^\dagger)$ and $q^\dagger_{ia}\ge p_{ia}c_i^\lambda$. For every coherent $r$,
$$
I_r(q^\dagger)\ \ge\ J(q^\dagger)\ \ge\
b:=\frac{\lambda}{2A}\|(1-M)p\|_D^2 .
$$

**Proof.** With $h(q)=\sum_{ia}d_i q_{ia}\log q_{ia}$ the penalty before weighting by $\lambda$ is $h(q)-h(Mq)$. Its second variation for one orbit and label, suppressing that label, is
$$
\sum_{i\in O}d_i\frac{v_i^2}{q_i}
-\frac{(\sum_{i\in O}d_i v_i)^2}{\sum_{i\in O}d_i q_i}
=\sum_{i\in O} d_i q_i\left(\frac{v_i}{q_i}
-\frac{\sum_{j\in O}d_jv_j}{\sum_{j\in O}d_j q_j}\right)^2 .
$$
Thus $\nabla^2 h\preceq\nabla^2 J\preceq A\nabla^2 h$ in the interior. Both endpoints are attained when there is a nonsingleton orbit, by taking equal positive rows and either a common tangent motion or a nonzero orbit motion of weighted mean zero. If all orbits are singletons the penalty vanishes. Continuity extends convexity to the closed product of simplices. At a boundary candidate the directional derivative of $K(q,p)$ toward uniform rows is minus infinity, while convexity bounds the penalty slope from above by a finite secant. Compactness and strict convexity finish existence and uniqueness.

Up to row constants the weighted gradient is
$$
\ell_{ia}=\log(q_{ia}/p_{ia})+\lambda\log(q_{ia}/m_{ia}).
$$
The derivatives through the mean cancel in the weighted sum. Stationarity makes $\ell_i$ constant, giving the fixed point. Hölder gives $Z_i\le 1$. Using $m_{ia}\ge c_i q_{ia}$ at the fixed point yields the floor. The row constant there is $-A\log Z_i$, so $J(q^\dagger)=-A\sum_i d_i\log Z_i(q^\dagger)$.

For any positive $q$ the exact identity
$$
I_r(T(q))=\rho I_r(Mq)-\sum_i d_i\log Z_i(q)
$$
holds by taking logarithms. Coherence and Jensen give $I_r(Mq)\ge I_r(q)$. Applying the identity at the fixed point proves the first gain bound. For the second, the entropy Hessian dominates the weighted Euclidean metric. Hence $2J(q)\ge \|q-p\|_D^2+\lambda\|(1-M)q\|_D^2$. Split into the range and kernel of $M$ and complete the square on the kernel. The minimum of this quadratic lower bound is $2b$.

**An alternative update in distribution space.** The entropy mirror step with step size $1/A$ is exactly $T$. The two Hessian bounds integrated on line segments give upper and lower first-order remainders $A K(u,q)$ and $K(u,q)$. Put $v=T(q)$ and use
$$
\langle\ell,v-u\rangle_D
=A[K(u,q)-K(u,v)-K(v,q)] .
$$
Adding the comparisons for $v$ and $u=q^\dagger$ gives
$$
J(v)-J(q^\dagger)+A K(q^\dagger,v)\le\lambda K(q^\dagger,q).
$$
In particular the KL term contracts by $\rho$. For an inexact fit $q_{t+1}$ with $\|\log q_{t+1}-\log T(q_t)\|_\infty\le e_t$ we still have
$$
I_r(q_{t+1})\ge \rho I_r(q_t)-\sum_i d_i\log Z_i(q_t)-e_t.
$$
Starting at $p$, an exact first step has strictly positive gain if $Mp\ne p$, by strict Hölder on at least one row. Every later exact step retains positive gain. The fitting error accumulates with weights $\rho^{T-1-t}$. This is a direct loss certificate for that update. The SGD proof below uses different dynamics.

## 2. A trajectory guarantee for ordinary stochastic gradients

Let logits be $z=HW+f_\psi$ with rowwise softmax $q$. Here $H\in\mathbb R^{n\times h}$ is fixed and has smallest row singular value $\sigma=\sqrt{\lambda_{\min}(HH^\top)}>0$. Both $W$ and $\psi$ are freely trained. Rows may share all coordinates of the features and all of $\psi$. Assume $|f_{\psi,ia}|\le B$ and globally bounded first and second derivatives of this twice continuously differentiable branch. For example a finite sum of fixed vector multiples of $\tanh(\psi_j^\top x_i)$ works, as do deeper smooth bounded networks with all trainable coefficients passed through $\tanh$. Full row rank guarantees that every positive table is realizable. It permits strong cross-prompt interference.

Take any fixed finite initialization. At each step draw $i$ with law $d$ conditionally on the past, compute its mean over the current orbit, and use
$$
\bar\ell_i=\sum_a q_{ia}\ell_{ia},\qquad
g_{ia}=q_{ia}(\ell_{ia}-\bar\ell_i),\qquad
G_i=(H_i^\top g_i,\ (\partial_\psi f_{\psi,i})^\top g_i).
$$
Here $H_i^\top g_i$ denotes an outer product. Update both parameter blocks by subtracting $sG_i$. This estimator evaluates the row gradient of the **aggregate** objective in logit space. Differentiating just the sampled KL term through its mean would give a different estimator. By the cancellation in Proposition 1, $\mathbb E[G_i\mid W,\psi]=\nabla J$. Below, norms on parameters are Euclidean, using Frobenius norm for matrices.

**Theorem 2.** For a sufficiently small constant $s>0$ specified below, with $\eta_t=J(q_t)-J(q^\dagger)$, one has
$$
\mathbb E[\eta_t]\le (1-s\mu)^t\eta_0.
$$
The parameters converge almost surely to a finite global minimizer. When $Mp\ne p$, for any $0<\delta<1$ and every integer $T$ satisfying
$$
(1-s\mu)^T J(q_0)<\delta\,\alpha^2 b^2/2
$$
there is probability at least $1-\delta$ that simultaneously for all $t\ge T$ and all coherent $r$,
$$
\eta_t<\tfrac12\alpha^2 I_r(q^\dagger)^2,\qquad I_r(q_t)>0 .
$$
The constants $\mu,\alpha>0$ depend only on the specified data, architecture bounds and initialization. This stronger sufficient threshold implies the catalog inequality with one power of $\alpha$. In [Theorem 6.5 and Remark 6.7](https://arxiv.org/pdf/2511.08440v2) the KL loss Lipschitz bound is $1/\alpha$, which gives two powers when solving the square-root error bound for $\eta$.

### 2.1 A bounded-motion lemma

Consider a sequence $x_t$ in a nonzero finite-dimensional Euclidean space. Every increment has length at most $D$ and is a nonnegative combination of directions in a fixed finite set $U$. For each direction $u$ used at time $t$ require only $\langle x_t,u\rangle\le C'$ with $C'\ge 0$. Then all radii are uniformly bounded over every permitted schedule.

For unit $v$ put
$$
a_v=\min(\{1\}\cup\{\langle v,u\rangle:\ u\in U,\ \langle v,u\rangle>0\}),\qquad
e_v=\frac{a_v}{4\max(1,\max_{u\in U}\|u\|)} .
$$
The empty-direction case is constant. Choose finitely many centers $v$ whose open balls of radii $e_v/2$ cover the unit sphere. Such a cover exists by compactness. For a nonzero $x_t$ with $\|x_t\|>2C'/a_v$ and $\|x_t/\|x_t\|-v\|<e_v$, no $u$ of positive $v$-projection is allowed. Indeed its normalized radial projection would be at least $3a_v/4$. Thus the $v$-projection of the next point cannot increase in this region.

Fix any finite prefix and let $R>0$ be its maximum radius. Choose a small ball containing the direction of a point with radius $R$. Its $v$-projection is at least $R(1-e_v^2/8)$ by the unit-vector distance formula. On the entire prefix every $v$-projection is at most
$$
\max\{\|x_0\|,\ 2C'/a_v+D,\ R(1-e_v^2/2)+D\}.
$$
Indeed the first term starts the induction. From a small radius the second bound holds after the step. From outside the larger ball the third follows by the same distance formula. Inside at large radius use nonincrease. Solving at the record gives the uniform bound
$$
R_0=\max_v\max\left\{
\frac{\|x_0\|+2C'/a_v+D}{1-e_v^2/8},\
\frac{8D}{3e_v^2}\right\}.
$$
This argument is related to the [perceptron cycling theorem](https://arxiv.org/pdf/2609.18342). It uses a per-direction inequality and a bound on the combined step. The finite cover can be very expensive and its guarantee conservative.

### 2.2 Why the logit path is bounded

Write $C=\max_{ia}(-\log p_{ia}-\lambda\log c_i)$ and $D_0=2(A\log k+C)$. We have $\bar\ell_i\ge0$ by the two KL divergences, $\ell_{ia}\le\log q_{ia}+C$ and $\ell_{ia}\ge A\log q_{ia}$. Hence $\|g_i\|_1\le 2\sum_a q_{ia}|\ell_{ia}|\le D_0$. A coordinate with $g_{ia}>0$ must have $q_{ia}\ge e^{-C}$, so $z_{ib}-z_{ia}\le C$ for **every** $b$.

Since $g_i$ sums to zero, transport its positive mass to its negative coordinates. Explicitly use weights $(g_{ia})_+(-g_{ib})_+/\sum_a(g_{ia})_+$ for a nonzero row. The $W$ increment is $s$ times this nonnegative combination of the fixed matrices
$$
u_{iab}=H_i^\top(e_b-e_a)^\top ,
\qquad
\langle W,u_{iab}\rangle_F=(HW)_{ib}-(HW)_{ia}\le C+2B
$$
whenever used. The increment has norm at most $D=D_0\max_i\|H_i\|$ for $s\le1$. Apply the lemma with $x_0=W_0$ and $C'=C+2B$. In particular with $Z=R_0\max_i\|H_i\|+B$,
$$
\alpha_0=e^{-2Z}/k,\qquad
\alpha=\min\{\alpha_0,\min_{ia}p_{ia}c_i^\lambda\}
$$
lower-bound, respectively, all trajectory probabilities and the probabilities on all segments in distribution space joining them to the optimum. No assumption on visited probabilities entered the lemma.

### 2.3 Descent, convergence and simultaneous improvement

Let $B_1$ bound the operator norms of the parameter-to-row-logit Jacobians and $B_2$ bound the Euclidean norms of second directional derivatives of each row logit vector along unit directions. Put
$$
d_{\min}=\min_i d_i,\qquad
L=(A+2D_0)B_1^2+D_0B_2,\quad
K_0=B_1^2/(d_{\min}\sigma^2),\quad
\mu=d_{\min}\sigma^2\alpha_0^2.
$$
For any $0<s\le\min\{1,1/(LK_0),1/(2\mu)\}$ the following estimates apply.

1. **Smoothness.** The Hessian of $J$ in probability space contributes at most $A\sum_i d_i\operatorname{Var}_{q_i}(v_i)\le A\sum_i d_i\|v_i\|^2$ to its second logit derivative along $v$, by Proposition 1 and $q'_{ia}=q_{ia}(v_{ia}-\mathbb E_{q_i}v_i)$. This part is nonnegative. The remaining softmax term equals $\sum_{ia} d_i g_{ia}(v_{ia}-\mathbb E_{q_i}v_i)^2$, bounded in absolute value by $2D_0\sum_i d_i\|v_i\|^2$ since coordinate differences are at most $\sqrt{2}\|v_i\|$. The chain rule through the network gives the global Hessian bound $L$.
2. **Gradient size.** Let $P$ remove row constants by Euclidean centering. The entropy lower Hessian bound and completing a square at $q_t$ give $2\eta_t\le \sum_i d_i\|P\ell_i\|^2$. On centered vectors the softmax Jacobian has smallest eigenvalue at least $\alpha_0$, since $\min_c\sum_a q_{ia}(v_a-c)^2\ge\alpha_0\min_c\sum_a(v_a-c)^2$. Consequently
$$
\|\nabla J\|^2\ge\|H^\top\operatorname{diag}(d)g\|_F^2
\ge \sigma^2 d_{\min}\sum_i d_i\|g_i\|^2\ge 2\mu\eta_t .
$$
3. **Noise.** The same middle bound gives $\mathbb E_t\|G_i\|^2\le B_1^2\sum_i d_i\|g_i\|^2\le K_0\|\nabla J\|^2$. Smooth descent and conditional unbiasedness now give
$$
\mathbb E_t\eta_{t+1}\le\eta_t-(s/2)\|\nabla J\|^2\le (1-s\mu)\eta_t.
$$
Here $\mathbb E_t$ conditions on the history just before sampling. In particular $\mathbb E\|\nabla J\|^2\le 2\mathbb E\eta_t/s$. The expected step lengths are bounded by $\sqrt{2sK_0\mathbb E\eta_t}$, a summable sequence. The total path length is finite almost surely. Continuity and the summability of the expected gaps imply that the limit globally minimizes the objective.

Finally, for $t\ge T$ the nonnegative gap is a supermartingale. Stopping at the first gap at least $\alpha^2b^2/2$ up to any finite horizon and then taking the horizon to infinity bounds the crossing probability by $2\mathbb E\eta_T/(\alpha^2b^2)$. Strong convexity gives $\|q_t-q^\dagger\|_D\le\sqrt{2\eta_t}$, and the gradient norm of $K(r,\cdot)$ in this metric is at most $1/\alpha$ on that segment, uniformly in the truth. The conclusion follows.

**Why assumptions matter.** When $Mp\ne p$, the realizable smooth family $q_\theta=p+\sin^2(\theta)(q^\dagger-p)$ can start and remain at $\theta=0$ under every backpropagated row update. Its Jacobian vanishes there. Positivity, smoothness and realizability alone cannot give the claimed strict improvement.

### 2.4 A sampled-label version with vanishing noise

One can drop the sum over labels in the gradient estimator. Assume access to a draw from $q_i$, a uniform label, normalized probabilities at requested labels for the sampled row and its orbit, baseline probabilities there and gradients of selected logits. These are oracle counts. For an explicit softmax, normalizing or sampling may still require work proportional to the alphabet size.

Suppress $i$. Draw an anchor $h$ from $q$ by rejection until $q_h\ge 1/(2k)$. The acceptance mass $P$ is at least $1/2$. Independently draw $a,b$ with replacement from $u=(q+\mathrm{Unif})/2$. Write $w_j=q_j/u_j$ and use
$
\widehat m=\ell_h+w_b(\ell_b-\ell_h),\qquad
\widehat g=w_a(\ell_a-\widehat m)(e_a-e_h).
$
Replace $g_i$ by $\widehat g$ in the parameter update, treating the sampled coefficient as a scalar multiplier of the gradient of the logit difference. There is no differentiation through this coefficient or the sampling law. This needs at most two anchor draws in expectation, plus the two mixture draws. Rejection terminates almost surely. The bounds below hold for every sequence of accepted draws.

**Corollary 2.1.** Theorem 2 holds for this estimator with the following replacements. Put $U_0=A(\log k+1)+C$. Use
$
C'=C+5U_0+2B,\quad D=12\sqrt{2}U_0\max_i\|H_i\|,\quad
K_0=\frac{52 k B_1^2}{d_{\min}\sigma^2}
$
and recompute $R_0,Z,\alpha_0,\alpha,\mu$ and the step limit. The smoothness constant $L$ is unchanged.

**Proof.** Conditional on $h$, $\widehat m$ has mean $\bar\ell$ and is independent of $a$. Summing over $a$ then gives $\mathbb E[\widehat g\mid h]=g$, because $\sum_j q_j(\ell_j-\bar\ell)=0$.

We have $w_j\le2$, $|\ell_h|\le U_0$, and $w_j|\ell_j|\le 2U_0$. To see the last estimate use $w_j\le 2\min(1,kq_j)$, $|\ell_j|\le A\log(1/q_j)+C$ and $x\log(1/x)\le1$ for $0<x\le1$ when $x=kq_j<1$. Thus $|\widehat m|\le5U_0$ and $|w_a(\ell_a-\widehat m)|\le12U_0$. For a positive coefficient, the donor is $a$, with $\log q_a+C\ge\ell_a>\widehat m\ge-5U_0$. For a negative coefficient, the donor is $h$, whose log probability is at least $-\log(2k)$. Both signs obey the new direction bound, including the bounded branch contribution. The step norm bound follows from $\|e_a-e_h\|\le\sqrt2$.

For the second moment set $r_j'=\ell_j-\bar\ell=g_j/q_j$. With expectations over the indicated label draws,
$
\mathbb E_u w^2\le2,\qquad
\mathbb E_u (wr')^2=\sum_j g_j^2/u_j\le 2k\|g\|^2,\qquad
\mathbb E_h (r_h')^2=\frac1P\sum_{j:q_j\ge1/(2k)}g_j^2/q_j\le4k\|g\|^2 .
$
Now $\widehat m-\bar\ell=(1-w_b)r_h'+w_b r_b'$ and $\mathbb E_u(1-w)^2\le1$. Independence and the two-term square bound give $\mathbb E(\widehat m-\bar\ell)^2\le12k\|g\|^2$. In $w_a^2(\ell_a-\widehat m)^2$ the mixed term after centering has expectation zero. Consequently
$
\mathbb E\|\widehat g\|^2\le 2(2k+2\cdot12k)\|g\|^2=52k\|g\|^2.
$
The parameter second moment and descent follow as before. In particular the extra sampling does not create a residual noise floor. This construction changes the sampled estimator in the paper's Section 10. Our theorem gives no convergence claim for its actual AdamW run. It imposes neither a clipping step nor a projection on the parameters.

## 3. Learning a transformation and predictor under ambiguity

Suppose a finite, nonempty list of transformations induces partitions indexed by $j$. Write $C_j$ for the tables constant on each block of partition $j$, and $M_j$ for the corresponding weighted average. Only one transformation needs to be valid. Allow an average total variation error $\varepsilon\in[0,1]$ and define
$$
U_j=\{r:\ \exists u\in C_j,\ \tfrac12\sum_i d_i\|r_i-u_i\|_1\le\varepsilon\},
\quad U=\bigcup_j U_j,\quad V=\operatorname{conv}U .
$$
All tables in these sets are probability tables. Uniform rows belong to every set. Membership of the unknown truth in $U$ is the substantive assumption.

**Theorem 3.** With unrestricted predictions the optimal guaranteed log-score improvement is
$$
\max_q\min_{r\in U} I_r(q)
=\min_{v\in V}K(v,p)=K(v^*,p),
\qquad q^*=v^* .
$$
For exact validity, $v^*$ can be implemented by drawing a transformation with learned weights and using its learned coherent head, **marginalizing before taking a log**. For general $\varepsilon$, the heads may incur the allowed distortion. The guarantee is strictly positive exactly when $p\notin V$. The critical tolerance at which this fails is computable by bisection on linear feasibility.

**Proof.** A prediction with any zero has worst-case gain minus infinity against uniform rows. For positive $q$, the gain is linear in $r$, so convexification leaves its infimum unchanged. Now apply the KL projection and optimality argument of [Mohri, Schneider and Wu, Section 5](https://arxiv.org/pdf/2511.08440v2) to $V$. Explicitly, the minimizer exists, is unique and is positive by the uniform-row perturbation. Its projection inequality is
$$
\langle r-v^*,\log(v^*/p)\rangle_D\ge0 \quad(r\in V).
$$
Thus its worst gain is at least $K(v^*,p)$. Testing any $q$ at $v^*$ gives the upper bound $K(v^*,p)-K(v^*,q)$, also proving uniqueness.

For a finite implementation, choose nonnegative numbers $w_j$ summing to one and nonnegative arrays $X_j,Y_j$, each with every row sum equal to $w_j$. Require $M_jY_j=Y_j$ and
$$
\tfrac12\sum_i d_i\|(X_j)_i-(Y_j)_i\|_1\le w_j\varepsilon,\qquad
v=\sum_j X_j .
$$
Division by a positive weight recovers a member of $U_j$ and a witness, and a zero weight forces both arrays to vanish. Conversely group a convex combination by map using convexity of $U_j$. This proves the formulation exactly. The constraints are linear after splitting absolute values for fixed tolerance. Minimize $K(v,p)$ on this polytope or test feasibility with $v=p$. Nesting and compactness justify the threshold statement. Identity among the candidate maps makes $V$ the entire space and the value zero.

### 3.1 What a single learned transformation can do

At $\varepsilon=0$ there is a simple evaluation formula for **any** positive proposal $q$, including the result of training on one candidate. Its guarantee is
$$
S(q)=\min_j\sum_{O\text{ of }j}\min_a\sum_{i\in O}d_i\log(q_{ia}/p_{ia}).
$$
Choose each coherent target row at a vertex to prove equality. At general $\varepsilon$ one can use the linear constraints above to minimize the gain exactly. A simpler lower bound is $S(q)-\varepsilon\max_i\operatorname{range}_a\log(q_{ia}/p_{ia})$, by moving mass within each row. This quantifies the bias paid by a proposal without assuming the selected map was valid.

For predictors constrained to be coherent for a **single** selected map, the exact value at any tolerance is
$$
\max_j\min_{v\in V}\big\{K(v,p)-K(v,M_jv)\big\}.
$$
Indeed fix $j$ and first restrict each predicted coordinate to be at least $h$ with $0<h<1/k$. Compact convex minimax interchanges prediction and truth since the gain is concave in the prediction and linear in the truth. For fixed $v$, maximizing the log score over coherent rows gives $M_jv$, by the nonnegativity of orbit KL, with the zero-mass convention. Smoothing that optimizer by mixing weight $kh$ of uniform rows costs at most $-\log(1-kh)$ uniformly in $v$. Let $h\downarrow0$. The maximum of the worst-case score is achieved away from the boundary because the uniform target drives it uniformly to minus infinity as any coordinate vanishes. The inner objective is convex in $v$ since it is a supremum of linear scores.

**Strict separation.** Three equally weighted prompts have binary baseline probabilities $(3/4,9/20,3/4)$. The two possible transformations swap prompts $1,2$ and $2,3$, respectively. Every table in their exact hull satisfies $v_1-v_2+v_3\le 1$. The baseline gives $21/20$, so the mixture value is positive. In fact $p$ stays outside the enlarged hull for $\varepsilon<1/60$ since the displayed functional changes by at most $3\varepsilon$. At $1/60$, $p$ itself is in the hull, by averaging $(1/2,9/20,1)$ and $(1,9/20,1/2)$ with respective coherent witnesses $(1/2,1/2,1)$ and $(1,1/2,1/2)$.

In contrast $v=(3/4,1/2,3/4)$ is already in the exact hull by averaging those witnesses. Test a predictor tied on prompts $1,2$ against $v$. Even the optimal tied response has rows $(5/8,5/8,3/4)$, giving
$$
12 I_v(M_1v)=\log\!\left[(5/6)^3(3/2)(125/132)^2\right]<0 .
$$
Reflection gives the other case. Since the two coherent witnesses average to $v$, a negative score at $v$ forces a negative score at some valid truth. Thus hard map selection can fail even at zero misspecification. Randomizing and then scoring the realized head would also fail this test. The improvement comes from scoring the mixture distribution. The two witnesses also give an identification lower bound. Each admits just one of the two swaps, and the valid swaps differ. Since all available inputs are identical in the two worlds, every label-free rule to name a valid swap has worst-case success at most one half.

## 4. Which projections can one common generator produce?

Use affine simplex coordinates centered at the uniform row, with tangent space $E=\{z:\mathbf1^\top z=0\}$. In this section $p,q$ denote tables in these coordinates. Let $C$ be **any** nonempty closed convex subset of the product of simplices. Use
$$
N_C(q)=\{\xi:\langle\xi,r-q\rangle_D\le0\ \text{for all }r\in C\}
$$
at $q\in C$. One strictly convex differentiable generator $F$ on $E$ is used for every row. The projection $P_F(p)$ minimizes $\sum_i d_i B_F(q_i\Vert p_i)$ on $C$. Its exact parametrization is
$$
q=P_F(p)\quad\Longleftrightarrow\quad
\xi_i=\nabla F(p_i)-\nabla F(q_i),\quad \xi\in N_C(q),\quad q\in C .
$$
This is convex first-order optimality, with strict convexity for uniqueness. The graph of the normal cone can itself be generated by taking $q$ equal to the weighted Euclidean projection of any $z$ onto $C$ and $\xi=z-q$. At a relative-interior point the normal space is the weighted orthogonal complement of the direction of the **actual affine hull** of $C$. At other points the constraint on $\xi$ depends on $q$.

**Theorem 4 (two global tests).** For a candidate $q\in C$ put $\delta_i=p_i-q_i$.

1. Some common positive definite quadratic produces $q$ if and only if there is $\xi\in N_C(q)$ such that $\delta_i\mapsto \xi_i$ respects every linear relation, the matrix $(\langle\delta_i,\xi_j\rangle)_{ij}$ is symmetric and
$$
\sum_{ij} t_i t_j\langle\delta_i,\xi_j\rangle>0
\quad\text{whenever}\quad \sum_i t_i\delta_i\ne0 .
$$
2. Pool the distinct rows of $p$ and $q$ in a set $S$. Some common full-domain smooth strongly convex generator produces $q$ if and only if there are vectors $y_z$ for $z\in S$ such that $(y_{p_i}-y_{q_i})_i\in N_C(q)$ and every simple directed cycle $z_1,\ldots,z_m,z_{m+1}=z_1$ with $m\ge2$ has
$$
\sum_{\ell=1}^m\langle y_{z_\ell},z_{\ell+1}-z_\ell\rangle<0.
$$
This is also exactly the locus for all full-domain differentiable strictly convex generators. For positive $p,q$ the same test works for generators steep at the simplex boundary and differentiable throughout the interior.

**Proof of 1.** Necessity follows from $M\delta_i=\xi_i$ for a positive definite symmetric matrix $M$. Conversely these data define a linear map from $V=\operatorname{span}\{\delta_i\}$ into $E$. Relative to $V\oplus V^\perp$ its blocks are $\binom{A_0}{B_0}$ with $A_0$ symmetric positive definite on $V$. Complete it to
$$
\begin{pmatrix}
A_0 & B_0^\top\\ B_0 & B_0A_0^{-1}B_0^\top+I
\end{pmatrix}.
$$
Completing the square proves positive definiteness. When $V=0$ take the identity. This proves sufficiency by the normal test.

**Proof of 2.** Necessity follows by summing strict supporting-plane inequalities around each cycle. Conversely the finite condition permits a common positive increase in every off-diagonal edge weight $\langle y_z,w-z\rangle$ while all cycles still have nonpositive total. Longest path weights from an extra zero-cost source are finite since cycles can be removed. They give values $f_z$ with $f_w>f_z+\langle y_z,w-z\rangle$ for $w\ne z$. For sufficiently small $\tau>0$ the maximum over $z\in S$ of
$$
f_z+\langle y_z,x-z\rangle+\tfrac{\tau}{2}\|x-z\|^2
$$
agrees near each $z$ with its own quadratic. Convolve with a smooth nonnegative even kernel of mass one supported in a sufficiently small ball. The Hessian lower bound $\tau I$ survives by subtracting a common quadratic. The gradients at the data points remain exactly $y_z$ since the kernel is centered. This gives a full-domain smooth strongly convex Legendre generator. It can also be extended from $E$ to the ambient space by adding a positive quadratic in the orthogonal coordinate. For the interior variant subtract a small multiple of the entropy gradient from the prescribed vectors. All strict cycles persist. Construct the full-domain function and add that multiple of entropy back, using the lower semicontinuous extension on the closed simplex. The normal criterion still suffices by convexity.

**A separation.** For two equally weighted prompts use three labels. Write $a(t)=(t,(1-t)/2,(1-t)/2)$ in probability coordinates. Set $p=(a(1/3),a(7/12))$, $q=(a(1/6),a(5/12))$, and impose the single half-space
$$
u_{11}+w u_{21}\le 1/6+5w/12,\qquad
w=\log(49/25)/\log(5/2).
$$
The projected entropy-gradient differences at $q$ have coefficients $\log(5/2)$ and $\log(49/25)$ along the centered first axis. They form an outward normal. Thus entropy yields $q$, and test 2 also supplies a smooth full-domain realization. The two displacements are identical and nonzero. The only normal with identical components is zero since $w\ne1$. Test 1 excludes every common positive definite quadratic.

## 5. The local rigidity radius on arbitrary convex sets

Fix a twice continuously differentiable $F_0$ on $E$ with $\nabla^2 F_0\succeq m I$, $m>0$. Vary it by a common $C^2$ function $G$ measured by
$$
\|G\|_{(2)}=\sup_{x\in E}\|\nabla^2G(x)\|_{\rm op}.
$$
Affine functions are harmless. We characterize the full image of every open ball $0<R\le m$ in this seminorm. This is a uniform Hessian topology on the full tangent space. Neither a smooth boundary nor a constant active face is required.

For each $q\in C$ form the pooled set $S$ as in Theorem 4. Define $\Delta(q)$ as the infimum of numbers $L>0$ for which there are vectors $h_z$ and scalars $f_z$ satisfying
$$
(\nabla F_0(p_i)-\nabla F_0(q_i)+h_{p_i}-h_{q_i})_i\in N_C(q)
$$
and for every distinct ordered pair $z,w$,
$$
f_w-f_z\ \ge\
\frac12\langle h_z+h_w,w-z\rangle
+\frac{\|h_w-h_z\|^2}{4L}-\frac{L}{4}\|w-z\|^2 . \tag{1}
$$
Use infinity for an empty infimum. For fixed $q,L$ these are convex constraints, with the normal cone supplied by the feasible set. The scalar potentials can equivalently be eliminated by testing for positive cycles as above. Crucially the same variable is used at every occurrence of an identical row.

**Theorem 5.** For every $0<R\le m$,
$$
\{P_{F_0+G}(p):\|G\|_{(2)}<R\}=\{q\in C:\Delta(q)<R\}.
$$
Consequently for **any** proposed property $q\in B$, the largest safe open radius up to $m$ is
$$
\min\left\{m,\ \inf_{q\in C\setminus B}\Delta(q)\right\}.
$$
Zero means failure arbitrarily close. Taking $B$ to be an affine slice, a tie, a face or a singleton tests different notions of rigidity. The outer search over violating points need not be convex or easy.

**Proof.** We use the shifted smooth convex interpolation inequality, related to [Taylor, Hendrickx and Glineur](https://arxiv.org/pdf/1502.05666) and [Azagra, Le Gruyer and Mudarra](https://carlosmu.folk.ntnu.no/FormulaeForC11Extension.pdf). We give the construction because smoothness, exact coincidence of repeated rows and use of an **open** radius matter here.

If a perturbation works choose $\|G\|_{(2)}<L<R$. The function $H=G+L\|\cdot\|^2/2$ is convex and $2L$-smooth. Subtract its tangent at $z$ and take a gradient step of length $1/(2L)$ from $w$ on the nonnegative remainder. The smooth descent inequality yields
$$
H(w)-H(z)-\langle\nabla H(z),w-z\rangle
\ge \|\nabla H(w)-\nabla H(z)\|^2/(4L).
$$
Expanding with $f_z=G(z), h_z=\nabla G(z)$ gives (1). The normal condition holds at the projection.

Conversely choose feasible data at $L<R$ and increase $L$ slightly, still below $R$. Every distinct-pair inequality becomes strict because $\|w-z\|>0$. Write $a_z=f_z+L\|z\|^2/2$, $g_z=h_z+Lz$. The strict inequalities are
$$
a_w>a_z+\langle g_z,w-z\rangle+\|g_w-g_z\|^2/(4L).
$$
The $g_z$ are distinct by summing both directions. On the dual space set
$$
D(y)=\max_{z\in S}\{\langle z,y\rangle-a_z+\|y-g_z\|^2/(4L)\}.
$$
At $g_z$ the unique active quadratic is the one indexed by $z$, by the displayed inequality. The function $D$ is $1/(2L)$-strongly convex. Its conjugate $H$ has gradient given by the unique maximizer of $\langle x,y\rangle-D(y)$. Strong monotonicity of $\partial D$ and Cauchy–Schwarz give Lipschitz constant $2L$ for this maximizer, and the two maximizing inequalities give differentiability of $H$. Near $x=z$ the maximizer equals $g_z+2L(x-z)$ since the same quadratic is active nearby. Thus $H$ is locally quadratic there.

Convolve $H$ with an even smooth probability kernel of sufficiently small support. The result $\widetilde H$ is smooth, convex, $2L$-smooth and has gradient $g_z$ at every $z$. It follows that $G=\widetilde H-L\|\cdot\|^2/2$ has $\|G\|_{(2)}\le L<R$ and exactly the prescribed gradients. Since $F_0+G$ is strongly convex, the normal condition suffices. No interpolation of the artificial values after smoothing is needed. Taking the infimum over violations proves the radius formula.

**One prompt.** For $p\ne q$ the test simplifies to
$$
\Delta(q)=
\frac{\operatorname{dist}(\nabla F_0(p)-\nabla F_0(q),N_C(q))}{\|p-q\|}.
$$
Adding (1) in both directions gives the lower bound. To attain the gradient correction $e$ to a nearest normal, take a symmetric orthogonal reflection carrying $(p-q)/\|p-q\|$ to $e/\|e\|$ and multiply it by $\|e\|/\|p-q\|$. The reflection in the hyperplane perpendicular to the difference of the unit vectors works, or use the identity if they agree. This matrix is the Hessian of a quadratic perturbation. Use the zero matrix for zero correction. Applying the necessity calculation to this perturbation with any larger $L$ gives the reverse bound.

### 5.1 Local rigidity in the source paper's topology

[Theorem 9.12](https://arxiv.org/pdf/2511.08440v2#page=41) uses uniform convergence of the values and gradients on the simplex. The preceding Hessian bound is a stronger control up to affine terms. For the paper's topology there is a complementary exact **yes or no** criterion. It also covers the exposed-face conclusion itself.

Here take any Legendre $F_0$ whose domain contains a fixed open convex neighborhood of the simplex in the ambient label space. Allow **all** Legendre generators with that neighborhood, and let $P_E$ denote projection onto the simplex tangent. Write $\xi_F=(P_E(\nabla F(p_i)-\nabla F(q_i)))_i$ at the projected $q$. Let $\mathcal B$ be any desired property of $(q,\xi_F)$. For example, to keep the entire exposed face inside a set $B$ require every maximizer of $\langle \xi_F,u\rangle_D$ over $u\in C$ to be in $B$. Choosing $B$ to be the face exposed at $F_0$ gives the face inclusion in the paper.

**Theorem 5.1.** In the pooled-row test of Theorem 4, part 2, put $\xi=(y_{p_i}-y_{q_i})_i$. Define
$
\Gamma=\inf\left\{
\max_{z\in S}\|y_z-P_E\nabla F_0(z)\|:
q\in C,\ \xi\in N_C(q),\ \text{all strict cycles hold},\
(q,\xi)\notin\mathcal B
\right\}.
$
The property holds throughout a neighborhood of $F_0$ in the source topology if and only if $\Gamma>0$. This includes infinity. If the feasible set, reference gradient, data and property have semialgebraic descriptions over real algebraic coefficients, the criterion is decidable by real quantifier elimination. There are at most $2n$ distinct nodes. One can enumerate their equality patterns and simple cycles, express the normal cone by quantification over feasible tables and ask for a strictly positive lower bound. This statement gives no polynomial complexity guarantee.

**Proof.** Actual gradients provide the necessary witnesses whenever a nearby projection violates the property. Thus $\Gamma>0$ guarantees local rigidity. For the converse assume violating data with gradient discrepancy at most $\epsilon\downarrow0$. We must realize these data by genuinely nearby generators, even when nodes merge in the limit. Use probability coordinates in the ambient space and lift the prescribed gradients to
$
g_z=\nabla F_0(z)+y_z-P_E\nabla F_0(z).
$
All cycle sums are unchanged since the edges are tangent. Choose $0<\tau,\kappa\le\epsilon$ so the strict cycle sums remain negative after adding $\tau\|w-z\|^2/2+\kappa$ to every distinct-node edge. From each augmented weight subtract $F_0(w)-F_0(z)$, which telescopes on cycles. Convexity bounds each resulting edge above by $\epsilon(D+D^2/2+1)$, where $D$ is the simplex diameter. From a zero-cost source the longest path values $u_z$ therefore lie between zero and $(2n-1)\epsilon(D+D^2/2+1)$.

Fix a compact convex thickening $K$ of the simplex inside the open neighborhood. Extend the base function on $K$ by the supremum $H_0$ of its tangent planes at points of $K$. This finite-valued convex function agrees with $F_0$ there because the slopes are bounded and the touching tangent is included. Take the maximum of the functions
$
H_0(x)+\tau\|x\|^2/2-2\epsilon,\qquad
F_0(z)+u_z+\langle g_z,x-z\rangle+\tau\|x-z\|^2/2
\quad(z\in S).
$
The first is strictly below $F_0$ on the simplex since $\|z\|\le1$. The path inequalities make each node's own quadratic win strictly there over every other patch. The maximum is $\tau$-strongly convex on the full ambient space. On $K$ it differs from $F_0$ by at most a constant times $\epsilon$, uniformly over the nodes, by the supporting-plane inequality and the bound on $u_z$.

Smooth it by a centered positive mollifier with support small enough to preserve every node gradient and add at most $\epsilon$ to the uniform error on a fixed smaller thickening. This is possible separately for each finite instance, however small its patch neighborhoods. The resulting full-domain smooth strongly convex generator realizes the violating projection and the exact reduced normal. Its gradients converge uniformly on the simplex. Indeed for any unit direction, bound its directional derivative between forward and backward secants of length $\sqrt\epsilon$ on the smaller thickening. The value error contributes $O(\sqrt\epsilon)$ and the reference secants converge uniformly by uniform continuity of $\nabla F_0$ there. Taking the supremum over directions proves the claim. Thus $\Gamma=0$ contradicts every proposed neighborhood.

For a restricted family of generators, positivity still suffices. The construction proving necessity uses the rich class just specified. For a single prompt the test specializes to ordinary proximity of an outward normal to the reference gradient difference, subject to strict separation from the baseline when the two nodes differ.

### 5.2 A tie separating the two topologies

Use a unit tangent coordinate on the binary simplex centered at uniform. Five prompts have equal weight, and
$
p=(-.2,-.2,0,.15,.25),\quad q_0=(-.2,-.2,0,.1,.3),\quad
u=(1,0,-1/2,0,0).
$
Take $C=\{q_0+x\mathbf1+t u:0\le x,t\le .01\}$ and the Euclidean generator. The projection is $q_0$, by the normal test. The first two rows are tied exactly when $t=0$.

For a generator with $1-L\le F''\le1+L$ on the simplex and $L\le1/3$, fix $x$ and differentiate the objective in $t$ at zero. After multiplying by five the derivative is at least
$
(1-L)x-\tfrac12(1+L)x\ge0 .
$
Only rows one and three contribute and both start at their baseline values when $x=t=0$. Strict convexity forces $t=0$ at every optimum.

Now for $0<\epsilon<.001$ let $S_{a,b}$ be a smooth nondecreasing function equal to zero up to $a$ and one from $b$ onwards, with $a<b$. Integrate
$
F'_\epsilon(z)=z+2\epsilon S_{0,\epsilon}(z)+7\epsilon S_{.125,.14}(z)
$
with value zero at the origin. These smooth strongly convex generators converge in the paper's topology, also after adding the same orthogonal quadratic to extend them to the ambient space. At the tied candidate $x=\epsilon,t=0$ the five gradient residuals in the orientation $\nabla F(q)-\nabla F(p)$ are
$
(\epsilon,\epsilon,3\epsilon,-.05-6\epsilon,.05+\epsilon).
$
They sum to zero, so this is the unique tied minimizer. Their dot product with $u$ is $-\epsilon/2$. A feasible increase of $t$ strictly improves the objective, breaking the tie. Thus a positive Hessian radius does not imply local rigidity in the source topology.

## 6. What ties and curvature tell us

For fixed $p$, the pair $i,j$ is tied for every common differentiable strictly convex full-domain generator exactly when the locus in Theorem 4, test 2, is contained in the slice $B_{ij}=\{q:q_i=q_j\}$. Equivalently, for each such generator project onto $C\cap B_{ij}$ and test its gradient difference against the normal cone of the **full** $C$. An empty intersection rules out a tie. Theorem 5 gives the local counterpart. A simpler global statement becomes possible when varying the baseline too.

**Theorem 6.** Let $P$ replace rows $i,j$ by their common $d$-weighted average and leave the others alone. Assume $C$ contains a positive table tied on $i,j$. The following are equivalent.

* Every positive tied baseline has a tied Euclidean projection.
* $P(C)\subseteq C$.
* Every positive tied baseline has a tied projection for every generator in Theorem 4, test 2.

For necessity take $y\in C$ and $h=Py$, first positive. If $z$ is the Euclidean projection of $h$, then $Pz=z$ by hypothesis. Orthogonality gives
$$
0\ge\langle h-z,y-z\rangle_D=\|h-z\|_D^2.
$$
Thus $h\in C$. Mix $y$ with the assumed positive tied point and take limits to cover boundary $h$. Conversely averaging two distinct projected rows at a tied baseline strictly reduces the weighted Bregman objective by strict Jensen, contradicting optimality whenever averaging is feasible. Euclidean distance itself belongs to the class. The averaging implication also works for steep generators whenever the objectives are finite at the minimizer and strictly convex on the relevant segment.

### 6.1 How a fixed-baseline tie breaks

In an orthonormal two-dimensional simplex chart centered on uniform rows use two equally weighted prompts, both with baseline $(3/10,0)$. Let $Q_1=\operatorname{diag}(1,1)$, $Q_2=\operatorname{diag}(1,5)$ and require
$$
g(q)=\tfrac14\sum_{i=1}^2 q_i^\top Q_i q_i-1/200\le0.
$$
The Euclidean generator projects both rows to $(1/10,0)$ with equal weighted normals and multiplier $2$. All these points are interior to the probability simplices. Shear the generator by adding $t x_1x_2$ with $|t|<1$. The differentiated stationarity equations for the second coordinates give velocities $(1/5)/3$ and $(1/5)/11$. The tie difference has derivative $8/165$, so its safe radius is zero even though a tie holds at the central generator.

For detail, at a regular smooth convex constraint $g=0$ with positive multiplier $\nu$ and no other active constraints, let $F_t=F_0+tG$ remain strongly convex. In the weighted metric let $n=\nabla_D g(q)$, $A_0=\operatorname{diag}_i\nabla^2 F_0(q_i)+\nu\nabla_D^2 g(q)$. With twice continuously differentiable data and positive definite $A_0$, the implicit function theorem applies to stationarity and the constraint. Indeed the homogeneous block system has $A_0 v+n s=0,\ \langle n,v\rangle_D=0$, forcing $v=0$ and then $s=0$. Nearby solutions retain positive multiplier and are global minimizers by convexity. The derivative satisfies
$$
A_0\dot q+n\dot\nu=(\nabla G(p_i)-\nabla G(q_i))_i,\qquad
\langle n,\dot q\rangle_D=0 .
$$
Taylor expansion of the constraint gives supporting-plane departure
$$
\langle n,q(t)-q\rangle_D=
-\tfrac12 t^2\langle\dot q,\nabla_D^2g(q)\dot q\rangle_D+o(t^2).
$$
For one prompt at a regular KL-ball boundary with positive rows, the constraint Hessian on the simplex tangent is positive definite. If $p\ne q$, a quadratic perturbation can realize any right-hand side by the reflection construction in Section 5. Thus whenever the boundary tangent has positive dimension one may induce nonzero tangent velocity and strict inward departure from the supporting plane. At the other extreme, a residual in the interior of a full-dimensional normal cone stays in that cone for sufficiently small perturbations at the fixed point, forcing local constancy by the normal test.

Zero quadratic curvature alone does not decide local rigidity. Compare $y\ge0$ and $y\ge x^4$ near the origin, with baseline $(0,-a)$, $a>0$ small, in a simplex chart. The Euclidean projections coincide and the second fundamental forms vanish. Add $txy$ to the Euclidean generator. For the quartic the active boundary equation is
$$
x+4x^3(a+x^4)+t(a+5x^4)=0 .
$$
Its solution has $x=-at+o(t)$, $y=a^4t^4+o(t^4)$. For the half-space $y$ stays zero. Both can be intersected with a small closed box around the origin without affecting the local calculations.

## 7. A sharp comparison for restricted coherent truths

The quantifier here is different from the full coherent target set in [Theorems 8.4 and 8.6 of the source](https://arxiv.org/pdf/2511.08440v2#page=32). We ask for a feasible prediction improving weakly for **every feasible target** and **every positive definite quadratic**. Testing all rank-one matrices is equivalent by continuity and spectral decomposition.

For a single prompt with $p\notin C$ and candidate $q\in C$ write $\delta=p-q$. The exact criterion is
$$
C\subseteq\{q+t\delta:t\le 1/2\}.
$$
Indeed testing a target $r$ and $vv^\top$ gives $(v^\top\delta)(2v^\top(r-q)-v^\top\delta)\le0$. If $r-q$ is not parallel to $\delta$, one can prescribe $v^\top\delta=1$ and $v^\top(r-q)=1$ simultaneously, a contradiction. On the line the inequality is exactly $t\le1/2$. Thus a candidate exists precisely when $C$ lies on one ray from $p$, with the nearest endpoint then working. This includes singletons.

Now take a pair with weights $\omega,1-\omega$ strictly between zero and one. Use the weighted mean of the two distinct baseline rows as the origin in the simplex chart. Let $e_1$ point along their difference $\delta$ and put $c=\omega(1-\omega)\|\delta\|^2$. Restrict common predictions and targets to the same compact convex set $C$ missing the origin. A feasible $q$ works if and only if for all $r\in C$,
$$
c e_1e_1^\top+qq^\top+(r-q)q^\top+q(r-q)^\top\succeq0 .
$$
This follows by expanding the weighted baseline squared errors minus the prediction error along every direction. Any vector orthogonal to $e_1,q$ has zero quadratic form, so the matrix must annihilate it. Since $q\ne0$, every $r$ lies in $\operatorname{span}\{e_1,q\}$. In particular with at least four labels no full-dimensional body in the simplex chart admits a solution.

**Proposition 7.** With three labels take an orthonormal basis $e_1,e_2$ and the disk of radius $a>0$ centered at $(y+a)e_2$, $y>0$, wholly within the simplex chart. Some feasible $q$ works if and only if
$$
a\le\sqrt c+c/y .
$$
When it works, $q=ye_2$ suffices.

**Proof.** The set of successful candidates is convex by convexity of each prediction loss, and invariant under reflection in the $e_2$ axis by the matrix test. Hence any success gives an axial success $q=(y+s)e_2$ with $0\le s\le2a$. Write $r=x e_1+(y+t)e_2$, where $0\le t\le 2a$ and $x^2\le 2at-t^2$. The test matrix has entries $c,(y+s)x,(y+s)(y-s+2t)$ in its upper triangle. Since $c>0$, the determinant at the largest $x^2$ gives the exact condition
$$
Q_s(t)=(y+s)t^2+2(c-a(y+s))t+c(y-s)\ge0
\qquad(0\le t\le2a).
$$
For $s=0$ this is $y(t-\sqrt c)^2+2(c+y\sqrt c-ay)t$, nonnegative at or below the stated threshold. Above the threshold take $t=\sqrt c<a$. Then $Q_0(t)<0$ and
$$
Q_s(t)-Q_0(t)=s(t^2-2at-c)\le0 .
$$
No axial candidate can work, completing the proof.

The two dimension conclusions use full-dimensional sets in the higher-dimensional obstruction and a specified disk in the plane. The calculation makes no assertion about all planar bodies or all nonquadratic generators.
