# Stepsize Dependence in Interpolating Quadratic SGD and Two Obstructions for Convex Projection Proofs

*FrontierRL · FRL-809 · Partial result*

*Human technical review is pending. This work makes no priority claim.*

## Abstract

For fixed-stepsize interpolating quadratic SGD, we improve the dimension-independent last-iterate risk bound to $O(R^2/(\eta\delta^2 t))$, where $\delta=2-\beta\eta$ and $R=\|x_1-x^\star\|$. The expected one-step decrease in squared distance has sharp uniform dependence $1/\delta$ in an $O(R^2/t)$ bound. The last-iterate risk has sharp dependence $1/\delta$ for commuting Hessians. A family of noncommuting matching Laplacians on finite trees and a leaf penalty establish a risk lower bound of order $R^2/(\eta\delta^{3/2}t)$ for all $t$ above a threshold of order $\delta^{-3/2}$. For general smooth convex losses, two half-spaces show that the $1/\delta$ in a published displacement lemma is necessary. A separate sequence of half-spaces refutes the extension of the quadratic pathwise deletion-sum estimate. Explicit scalar sequences attain the logarithmic orders allowed by selected multiscale and suffix-regret inequalities. Zhong and Zhou independently established a matching $\Theta(\beta R^2\log^3 T/(T\log\log T))$ risk rate at the greedy step in the dimension-free smooth finite-sum class in December 2026. For any fixed $1/\beta\le\eta<2/\beta$, applying the lower bound to losses of smoothness $1/\eta\le\beta$ gives the same logarithmic obstruction in the larger class. Strictly subgreedy fixed steps $0<\eta<1/\beta$, the convex projection and classification questions, and the exact quadratic risk exponent near the stability threshold remain open in the scopes discussed below. [Schliserman and Koren, §1.1, Theorems 1–2 and Appendix C.1](https://arxiv.org/pdf/2610.25469v1), [Zhong and Zhou, Corollary 2.4](https://arxiv.org/pdf/2611.14811v2#page=4)

## 1. Setup, Notation, and Lean Declaration Map

Let $z_t$ be independent draws from the same law and $x_{t+1}=x_t-\eta\nabla f(x_t;z_t)$, starting at a deterministic $x_1\in\mathbb R^d$. Each $f(\cdot;z)$ is convex, has $\beta$-Lipschitz gradient, and has $\nabla f(x^\star;z)=0$ almost surely. Write $b=\beta\eta\in(0,2)$, $\delta=2-b$, $R=\|x_1-x^\star\|$, $d_t=\mathbb E\|x_t-x^\star\|^2$, $v_t=\mathbb E[F(x_t)-F(x^\star)]$ and $\sigma_t^2=\mathbb E\|\nabla f(x_t;z_t)\|^2$, with $F=\mathbb E_z f(\cdot;z)$. Equivalently, take expectations of centered losses, whose absolute values on the trajectory are bounded by $\beta R^2/2$. The iterate $x_t$ is the output after $t-1$ updates. All limits below keep $\beta$ fixed when discussing $\delta\downarrow0$ and keep $\beta,\eta,R$ fixed when discussing $t\to\infty$ for the scalar example.

For a nonempty closed convex set $C_z$ containing $x^\star$, the loss $f(x;z)=\tfrac12\operatorname{dist}(x,C_z)^2$ has gradient $x-P_{C_z}x$. At $\beta=\eta=1$, SGD therefore gives Euclidean projection. The margin-one classification set $\{w:y_i\langle w,x_i\rangle\ge1\ \forall i\}$ is a polyhedron. Homogeneous half-spaces through the origin are cones and supply the deterministic POCS examples below. Fresh-set risk evaluates a new independent set. Forgetting averages over the sets already sampled. The source's Lemma 13 relates these two half-squared-distance quantities. Classification forgetting measured by the squared hinge has an additional scale. For a sample $(a,y)$ in task $i$ with feasible set $C_i$, Cauchy–Schwarz at $P_{C_i}w$ gives $[1-y\langle w,a\rangle]_+^2\le \|a\|^2\operatorname{dist}(w,C_i)^2$. A task average or maximum therefore needs the corresponding squared feature-norm bound. We do not identify a projection surrogate with an unscaled classification loss. [The projection and forgetting reductions, Appendix A](https://arxiv.org/pdf/2610.25469v1#page=18)

| Result | Lean declarations in namespace `H19_01` | Scope |
| --- | --- | --- |
| A1: upper bounds and optimized constant | `theoremA1_spectral_identity`, `theoremA1_one_step_interpolation`, `theoremA1_eq10_quadratic`, `theoremA1_young_cancellation`, `theoremA1_quadratic_last_iterate`, `corollaryA1_greedy_golden_ratio` | All three finite-support bounds and constant identities. The application to affine forgetting uses the source's Lemma 13. |
| A2: commuting upper bounds, scalar lower | `theoremA2_scalar_upper`, `theoremA2_commuting_upper`, `theoremA2_1d_matching_lower` | The commuting upper bound starts from the common-diagonal coordinate risk formula. Simultaneous diagonalization and identification with the trajectory are given below. |
| A3: tree lower bounds | `theoremA3_tree_hessians_valid`, `theoremA3_part1_distance_decrease`, `theoremA3_part2_supercommuting_risk`, `theoremA3_part2_plateau` | Explicit finite i.i.d. models, Hessian validity, and quantitative bounds. |
| A4: displacement | `theoremA4_halfspace_properties`, `theoremA4_1d_limit_recurrence`, `theoremA4_lemma3_sharpness_2d` | Two-dimensional interpolating instance with positive angle and finite-horizon law, plus its auxiliary recurrence. |
| B0: risk and gradient versus distance decrease | `propositionB0_universal_reduction` | Finite-support smooth convex interpolating SGD. The same pointwise proof gives the expectation inequalities for arbitrary measurable i.i.d. inputs. |
| B2: half-space examples | `theoremB2_halfspace_refutation`, `theoremB2_2d_t2_witness` | Explicit updates for deterministic sequences of unit-normal homogeneous half-spaces. |
| B3: scalar inequalities | `theoremB3_lemma9_sum`, `theoremB3_lemma12_pointwise`, `theoremB3_eq6_discrete`, `theoremB3_multiscale_h_half`, `theoremB3_log_sharpness`, `theoremB3_orabona_optimality` | Finite scalar inequalities, harmonic-sum bounds and the minimum average-risk coefficient. |

## 2. Interpolating Quadratics

### Theorem A1 (Distance decrease, gradient second moment, and risk)

Suppose $f(x;z)-f(x^\star;z)=\tfrac12\langle H_z(x-x^\star),x-x^\star\rangle$ with symmetric $0\preceq H_z\preceq\beta I$. Put $\kappa=(b+\sqrt{b^2+4})/2$. For every $t\ge1$,
$$
d_t-d_{t+1}\le\frac{\kappa R^2}{\delta t},\qquad
\sigma_t^2\le\frac{\beta\kappa R^2}{\eta\delta^2t},\qquad
v_t\le\frac{\kappa R^2}{2\eta\delta^2t}.
$$

**Proof.** Center at $x^\star$ and abbreviate $u_r=x_r-x^\star$, $B_r=I-\eta H_{z_r}$. Since $\mu^2\le(b/\delta)\mu(2-\mu)$ for $\mu\in[0,b]$, diagonalization of a single update gives the pathwise inequality
$$\sum_{r=1}^t\|u_{r+1}-u_r\|^2\le\frac b\delta(\|u_1\|^2-\|u_{t+1}\|^2).$$
The difference between the right and left scalar eigenvalue expressions is $2\mu(b-\mu)/\delta$.

For a fixed sequence of $t$ draws, let $\tilde u_{t+1}^{(r)}$ be the centered final output after omitting update $r$, and set $S_t=\sum_r(\tilde u_{t+1}^{(r)}-u_{t+1})$. The old deletion differences are all updated by $B_t$. The new one is $(I-B_t)u_t$. Thus $S_t=B_t S_{t-1}+(I-B_t)u_t$, with $S_0=0$. For an eigenvalue $\mu$ of $I-B_t$, Cauchy–Schwarz with squared weights $(1-\mu)^2$ and $\mu(2-\mu)$ yields
$$
((1-\mu)s+\mu u)^2\le s^2+\frac{\mu}{2-\mu}u^2
\le s^2+\frac{\mu(2-\mu)}{\delta^2}u^2 .
$$
This includes $\mu=0$ by equality. Summing in an eigenbasis and telescoping yields the source's quadratic Eq. (10), $\|S_t\|^2\le(R^2-\|u_{t+1}\|^2)/\delta^2$. Separately, $\|\tilde u_{t+1}^{(r)}-u_{t+1}\|\le\|u_{r+1}-u_r\|$ since the two trajectories use the same nonexpansive suffix updates.

The shortened sequence has the i.i.d. law of $t-1$ draws for each fixed $r$. Expanding the square in $\sum_r(\|\tilde u_{t+1}^{(r)}\|^2-\|u_{t+1}\|^2)$ and taking expectations therefore gives
$$
t(d_t-d_{t+1})\le \frac{b}{\delta}(R^2-d_{t+1})+
\lambda d_{t+1}+\frac{R^2-d_{t+1}}{\lambda\delta^2}
$$
for $\lambda>0$, by Young's inequality. For $\lambda=\kappa/\delta$, the identity $\kappa^2-b\kappa-1=0$ makes the coefficient of $d_{t+1}$ zero. The bound for $d_t-d_{t+1}$ follows. For the other two claims, $I-B_t^2\succeq\eta\delta H_{z_t}\succeq(\eta\delta/\beta)H_{z_t}^2$, since the spectrum of $H_{z_t}$ lies in $[0,\beta]$. The fresh draw $z_t$ is independent of $u_t$, so the first inequality gives $d_t-d_{t+1}\ge2\eta\delta v_t$ and the second gives $d_t-d_{t+1}\ge(\eta\delta/\beta)\sigma_t^2$. The argument uses pathwise bounded quantities and removal of fixed coordinates from an i.i.d. sequence. These operations also apply to measurable Hessians with an arbitrary sampling law. [Source comparison and deletion identity, Theorem 2 and Appendix C.1](https://arxiv.org/pdf/2610.25469v1)

**Greedy-step corollary.** For $\eta=1/\beta$, $v_t\le(1+\sqrt5)\beta R^2/(4t)$. In normalized row projection with independent probabilities $\pi_i$, $\beta=\eta=1$ and the weighted normalized squared residual is $2v_t$ in expectation. It is at most $(1+\sqrt5)R^2/(2t)$. Affine-set losses are quadratic with Hessian an orthogonal projector. For $k$ projections, Lemma 13 bounds the expected average half-squared distance on the $k$ sampled sets at $x_{k+1}$ by $2v_k+R^2/k$, which gives $(3+\sqrt5)R^2/(2k)$. The source's matching conventions give constants $9$ and $10$ for these respective tasks. [Corollaries 2–3 and Lemma 13](https://arxiv.org/pdf/2610.25469v1#page=18)

### Theorem A2 (Commuting quadratics)

If all Hessians commute, then $v_t\le R^2/(2\eta\delta t)$ for $t\ge1$ and $v_t\le R^2/(2e\eta\delta(t-1))$ for $t\ge2$. For each $\delta\in(0,1]$, the deterministic one-dimensional quadratic $\beta(x-x^\star)^2/2$ with $R>0$ satisfies $v_t>R^2/(2e\eta\delta t)$ at $t=\lceil1/(2\delta)\rceil$.

**Proof.** Commuting real symmetric matrices in finite dimension have a common orthonormal eigenbasis. In coordinate $j$, set $q_j=\mathbb E[1-(1-\eta\lambda_{z,j})^2]\in[0,1]$. Independence multiplies the squared coordinate's mean by $1-q_j$ each step, so the risk contribution is $\tfrac12\mathbb E[\lambda_{z,j}](1-q_j)^{t-1}w_{1,j}^2$. As $q_j\ge\eta\delta\mathbb E\lambda_{z,j}$, maximize $q(1-q)^{t-1}$ on $[0,1]$. Its maximum for $t\ge2$ is $t^{-1}(1-t^{-1})^{t-1}\le1/(e(t-1))\le1/t$. For $t=1$ the maximum is $1$.

The ratio of the scalar risk to the claimed lower bound is $e(2-\delta)\delta t(1-\delta)^{2(t-1)}$. For $\delta>1/2$, $t=1$ and the ratio exceeds $3e/4$. Otherwise write $t=1/(2\delta)+\theta$ for $0\le\theta<1$. The logarithm of the ratio decreases with $\theta$ because its derivative is $\delta/(1/2+\delta\theta)+2\log(1-\delta)<0$. Its value at $\theta=1$ is $g(\delta)=1+\log(1-\delta/2)+\log(1+2\delta)+\delta^{-1}\log(1-\delta)$. The three nonconstant terms are concave, the last by its power series on $[0,1/2]$. The endpoint values are $g(0)=0$ by continuity and $g(1/2)=1-\log(8/3)>0$. The ratio is therefore greater than one.

### Theorem A3 (Tree instances and the stability threshold)

For $0<\delta\le1/16$, there are finite-dimensional interpolating quadratic models with $x^\star=0$ and $R=1$ with the following properties.

1. At $T=1+\lfloor1/(2\delta)\rfloor$, $d_T-d_{T+1}\ge1/(8e^{3/2})\ge1/(16e^{3/2}\delta T)$.
2. Write $L=\lfloor1/\delta\rfloor$. For every $T\ge1+\lceil L/\sqrt\delta\rceil$, there is a model with
   $$v_T\ge\frac{e^{-9}}{8\sqrt{2\pi}}\frac{R^2}{\eta\delta^{3/2}T}.$$
3. For every $1\le T<1+\lceil L/\sqrt\delta\rceil$, there is a model with $v_T\ge(e^{-9}/8)\beta R^2$.

The law is fixed within each run and may depend on the requested horizon. This is a uniform lower bound over instances. Part 1 matches A1 for the distance decrease along the sequence $T\asymp1/\delta$. Parts 2–3 give a lower exponent $3/2$ for a uniform $1/T$ quadratic risk bound as $\delta\downarrow0$. A1 gives an upper exponent $2$; an exponent in that interval remains to be determined. In particular, these bounds give no growth in $T$ relative to $1/T$ at a fixed stepsize.

**Construction.** For $k$ colors, take the rooted tree of depth $L$ whose vertices are words of length at most $L$ with no two consecutive letters equal. An edge from a word to its child has the appended letter's color. Each color's edges are disjoint. On every color-$c$ edge $(u,w)$ put the Hessian block $(\beta/2)(e_u-e_w)(e_u-e_w)^\top$ and sum these blocks to get $H_c$. Its eigenvalues are in $\{0,\beta\}$. Its update matrix has entries $\delta/2$ on the two diagonal positions of a paired edge and $1-\delta/2$ off the diagonal. The update fixes coordinates at unmatched vertices. The initial point is the unit vector at the root. For the long-horizon instance, $H_0$ is $\beta$ times the projection onto all leaves. It fixes internal coordinates in the update and multiplies leaf coordinates by $-(1-\delta)$. These Hessians genuinely need not commute. For $L\ge2$ and distinct $c,c'$, $H_{c'}H_c e_{\varnothing}$ has a nonzero coordinate at the word $(c,c')$, which is absent in $H_cH_{c'}e_{\varnothing}$.

**Distance decrease.** Use depth $L'=\lfloor1/(2\delta)\rfloor$, $k'=2L'$, and uniform colors. For each $c$, add curvature $\beta/2$ at each unmatched leaf to its $H_c$. The matrices still satisfy $0\preceq H_c\preceq\beta I$ and their updates remain entrywise nonnegative. The event that the first $L'$ colors never repeat consecutively has probability $(1-1/k')^{L'-1}\ge e^{-1/2}$. On this event the coordinate at the reached leaf is at least $(1-\delta/2)^{L'}$, by induction along the unique specified path and nonnegativity. At the next step an independent unmatched color has probability at least $1/2$ and shrinks this coordinate by $\delta/2$. Matched blocks and other coordinates are nonexpansive. The expected squared-norm loss is at least
$$e^{-1/2}\frac12(1-\delta^2/4)(1-\delta/2)^{2L'}\ge\frac{1}{8e^{3/2}}.$$
Here $\log(1-u)\ge-u-u^2$ for $0\le u\le1/2$ gives the required power bounds, and $\delta T>1/2$ gives the second lower bound.

**Risk with leaf activation.** Return to unmodified color Hessians and use $k=\lceil2/\delta\rceil$. Let $n=T-1$, $p=L/n$, draw $H_0$ with probability $1-p$, and each color with probability $p/k$. Consider a history whose $L$-th color arrives at update $n-r$, whose first $L$ colors have no consecutive repeat, and whose last $r$ updates never use the last color of that prefix. Before reaching a leaf, all coordinates are nonnegative, since $H_0$ acts as the identity on the region reached at earlier times. At the reached leaf the coordinate at arrival is at least $(1-\delta/2)^L$. After arrival, only $H_0$ can change this coordinate on the event. For $0\le r\le L$, its final square is therefore at least $(1-\delta/2)^{2L}(1-\delta)^{2r}\ge e^{-4}$. The population risk on this event is at least $(1-p)\beta e^{-4}/2$. Its probability for a specified $r$ equals
$$
\binom{n-r-1}{L-1}p^L(1-p)^{n-r-L}(1-1/k)^{L-1}(1-p/k)^r.
$$
The event records the first arrival time and excludes edges incident to that leaf thereafter. The events are disjoint as $r$ varies. This exclusion permits the negative sign in the leaf update, because no other coordinate can cancel the tracked coordinate after arrival.

For $n\ge L/\sqrt\delta$, $p\le\sqrt\delta\le1/4$ and $s=n-r\ge3n/4$ for $r\le L$. The first factor is the negative-binomial mass, equal to $(L/s)\Pr(\operatorname{Bin}(s,p)=L)$. Stirling bounds and $D(q\|p)\le(q-p)^2/[p(1-p)]$ for binary relative entropy bound it below by $e^{-1/6-B}\sqrt L/(\sqrt{2\pi}\,n)$ whenever $sD(L/s\|p)\le B$. Indeed Robbins' remainder is at least $-1/(12L)-1/(12(s-L))\ge-1/6$, and $(L/s)\sqrt{s/(L(s-L))}\ge\sqrt L/n$. Here $sD(L/s\|p)\le pr^2/[s(1-p)]\le16/9<2$. The last two probability factors are at least $e^{-1/2}$ and $7/8$, respectively. Summing over $r=0,\ldots,L$ gives the displayed risk bound, using $L+1\ge1/\delta$, $\sqrt L\ge(3/4)/\sqrt\delta$ and $\beta\ge1/\eta$.

For $2L+1\le T<1+\lceil L/\sqrt\delta\rceil$, the same construction gives $\sqrt\delta<p\le1/2$. Sum instead over $0\le r\le\lfloor\sqrt L/p\rfloor\le L$. In this range $s\ge3n/4$ and $pr^2/[s(1-p)]\le8/3$, so the negative-binomial mass in the window is at least $e^{-17/6}/\sqrt{2\pi}$. The no-repeat probability is at least $e^{-1/2}$ and the avoidance probability is at least $3/4$, by Bernoulli's inequality. These factors, $1-p\ge1/2$ and the squared amplitude bound give a constant greater than $e^{-9}/8$ times $\beta$. For $1\le T\le2L$ the scalar quadratic of A2 has $v_T=(\beta/2)(1-\delta)^{2(T-1)}\ge(\beta/2)e^{-5}$, again by $\log(1-\delta)\ge-\delta-\delta^2$. Multiplying an initial point by $R$ scales all risk and distance expressions by $R^2$. [Robbins' factorial bounds](https://doi.org/10.2307/2308012)

## 3. General Smooth Losses and Convex Projections

### Theorem A4 (Sharp stability factor in the displacement lemma)

For every $\beta>0$, $0<\delta\le1/2$, $\eta=(2-\delta)/\beta$ and $h=\lfloor1/\delta\rfloor$, there is a two-dimensional interpolating squared-half-space instance for which
$$
\mathbb E\|x_{1+h}-x_1\|^2\ge \frac{29}{100}(2-\delta)\frac{\eta h}{\delta}\,[F(x_1)-F(0)] .
$$
Schliserman and Koren's Lemma 3 has upper bound $4\eta h[F(x_1)-F(0)]/\delta$ under interpolation. This construction establishes sharp dependence in that displacement inequality. [Lemma 3, p. 8](https://arxiv.org/pdf/2610.25469v1#page=8)

**Proof.** Use the two equiprobable unit normals $a_\pm=(\pm\cos\theta,\sin\theta)$ with $0<\theta<\pi/4$, losses $f_\pm(x)=(\beta/2)\max(0,\langle a_\pm,x\rangle)^2$, and $x_1=(0,1/\sin\theta)$. The shared minimizer is $0$. The gradient is $\beta\max(0,\langle a_\pm,x\rangle)a_\pm$, Lipschitz by the unit norm and the nonexpansiveness of the positive part. Both initial losses equal $\beta/2$.

Translate coordinates by $x_1$, so the update is continuous in $\theta$ even at $0$ because the offset in each inner product is $1$. At $\theta=0$ the second translated coordinate stays zero. The first starts at $y_1=0$ and updates to $y-(2-\delta)\max(0,y+1)$ or $y+(2-\delta)\max(0,1-y)$, with equal probabilities. After the first update $|y_2|=2-\delta\ge1$. Thereafter one draw leaves $|y|$ unchanged, and the other maps it to $(1-\delta)|y|+(2-\delta)\ge1$. Solving the first moment recursion gives
$$
\mathbb E|y_{1+h}|=\frac{2-\delta}{\delta}\big[1-(1-\delta)(1-\delta/2)^{h-1}\big]
\ge(1-e^{-1/2})\frac{2-\delta}{\delta}.
$$
The last step uses $\delta(h+1)>1$. Jensen's inequality yields a lower bound on $\mathbb E|y_{1+h}|^2$ with squared coefficient $(1-e^{-1/2})^2>29/200$. The proposed right-hand side is at most $(29/200)(2-\delta)^2/\delta^2$ because $h\le1/\delta$. There are $2^h$ sample histories at this fixed horizon. Continuity of the finite sum thus preserves the strict margin for some positive $\theta$.

### Proposition B0 (Pointwise descent controls risk)

For general smooth convex interpolating losses and every $t\ge1$,
$$
v_t\le\frac{d_t-d_{t+1}}{2\eta\min(1,\delta)},\qquad
\sigma_t^2\le\frac{\beta}{\eta\delta}(d_t-d_{t+1}).
$$
For $g=\nabla f(x;z)$, the smooth convex interpolation inequality with $\nabla f(x^\star;z)=0$ gives $\langle g,x-x^\star\rangle\ge f(x;z)-f(x^\star;z)+\|g\|^2/(2\beta)$. The descent lemma at $x-g/\beta$ and minimality of $x^\star$ give $\|g\|^2\le2\beta[f(x;z)-f(x^\star;z)]$. Expanding the squared distance after a step and taking expectations gives $d_t-d_{t+1}\ge2\eta v_t+(\eta/\beta-\eta^2)\sigma_t^2$. For $\beta\eta\le1$ the second term is nonnegative. For $\beta\eta>1$, substitute the upper bound on $\sigma_t^2$ into the term with negative coefficient to get $2\eta\delta v_t$. Combining the two pointwise inequalities gives $\langle g,x-x^\star\rangle\ge\|g\|^2/\beta$, yielding the gradient bound after expansion. [Lemmas 11–12 in the source](https://arxiv.org/pdf/2610.25469v1#page=20)

At the greedy step, a uniform $d_t-d_{t+1}=O(R^2/t)$ result would give a logarithm-free bound for $v_t$, and for projection forgetting via Lemma 13. Zhong and Zhou's risk lower bound rules out this sufficient condition on the full smooth class at that step. It remains a possible route for convex projections. For general fixed $\eta$ the implication holds with the displayed dependence on $\eta$ and $\delta$. [Zhong and Zhou, Theorem 2.3](https://arxiv.org/pdf/2611.14811v2#page=4)

### Theorem B2 (Two failures of pathwise extensions)

Let $C_s=\{x:\langle a_s,x\rangle\le0\}$ be homogeneous half-spaces with unit normals. Their projections are $P_{C_s}x=x-\max(0,\langle a_s,x\rangle)a_s$. For $t=3m$ with $m\ge1$, there is an ordered sequence in $\mathbb R^{m+1}$ with $x^\star=0$ and $\|x_1\|=1$ for which $x_{t+1}=0$ and
$$
\Big\|\sum_{r=1}^{t}(\tilde x_{t+1}^{(r)}-x_{t+1})\Big\|^2=m/4=t/12.
$$
This exceeds the quadratic Eq. (10) right-hand side $1$ when $m\ge5$. Separately, in two dimensions two projections can give an aggregate difference of squared distances $\sum_{r=1}^2(\|\tilde x_3^{(r)}\|^2-\|x_3\|^2)=(1+\sqrt2)/2>1$. These assertions concern specific orderings. The second example refutes a unit bound on the signed sum of changes in squared distance to the solution. The sum of squared norms of the deletion perturbations still obeys its usual unit bound by nonexpansiveness of the suffix and the telescoping projection inequality. [Quadratic Eq. (10), Appendix C.1](https://arxiv.org/pdf/2610.25469v1#page=22)

**Proof.** Start at $x_1=m^{-1/2}\sum_{r=1}^m e_r$. The first $m$ normals are $e_1,\ldots,e_m$, which bring the main trajectory to zero. Omitting initial step $r$ leaves $e_r/\sqrt m$. The next $2m$ normals, in consecutive pairs indexed by $r$, are $(e_r-e_0)/\sqrt2$ and $e_r$. A residual $e_r/\sqrt m$ is untouched by earlier pairs. Its own pair projects it first to $(e_r+e_0)/(2\sqrt m)$ and then to $e_0/(2\sqrt m)$. For every later pair, the first inner product is negative and the second zero, so it stays there. Omitting any of the last $2m$ updates leaves zero. The sum of final perturbations is $\sqrt m\,e_0/2$. The energy sum for this specific family is $1/4$.

For two projections, take $x_1=(1,0)$, $a_1=(1,1)/\sqrt2$ and $a_2=(\cos(3\pi/8),-\sin(3\pi/8))$. Then $x_2=(1/2,-1/2)$ and $\|x_3\|^2=(2-\sqrt2)/8$. The two omission endpoints have squared norms $(2+\sqrt2)/4$ and $1/2$. Substituting gives the claimed energy difference.

The first example loses the quadratic argument's control of the projection sum because deletions originating in different coordinates end in the same direction. A positive-probability realization of these sequences can be obtained under i.i.d. sampling. That probability gives no corresponding growth of the i.i.d. expectation.

### Theorem B3 (Logarithmic orders in selected scalar inequalities)

Let $R>0$, $T\ge2$, $c=3/(\beta\eta)$, $\alpha=\sqrt{3/[2(c^3+6)]}$ and $u_s=c+\log(T/(T+1-s))$. Define the abstract sequences
$$\sigma_s=\frac{\alpha R}{\eta\sqrt T}u_s,\qquad
v_s=\frac{\alpha^2 R^2}{6\eta T}u_s^3\qquad(1\le s\le T).$$
They satisfy the average-risk inequality of Lemma 9, the interpolation form of self-bounding used from Lemma 12, and each suffix-regret inequality (6) from the source paper. They also satisfy a uniform average second-moment bound of $2(c^2+2)\alpha^2R^2/(\eta^2T)$ on each prefix and a squared-lag-difference bound of $4h\alpha^2R^2/(\eta^2T)$ on each permitted subinterval. Yet their terminal values are respectively $\sigma_T^2=\Theta(\log^2(T)/T)$ and $v_T=\Theta(\log^3(T)/T)$, with fixed $\beta,\eta,R$. In particular, bounds of smaller logarithmic order cannot follow from these scalar inequalities alone. [Section 3 and Appendix B](https://arxiv.org/pdf/2610.25469v1#page=6)

**Average and self-bounding.** The estimates $(c+y)^3\le4(c^3+y^3)$ and $\sum_{k=1}^T\log^3(T/k)\le6T$ give $\sum_s v_s\le R^2/\eta<2R^2/(\eta\delta)$. The sum estimate follows from integrating the decreasing function $\log^3(1/x)$ on $(0,1]$. The identity $2\beta v_s=(\beta\eta u_s/3)\sigma_s^2$ gives $\sigma_s^2\le2\beta v_s$ because $u_s\ge c$. The analogous log-square integral is $2$, so the monotonicity of $u_s$ and $(c+y)^2\le2(c^2+y^2)$ bound the average of $\sigma_s^2$ on every prefix as claimed.

**Suffix inequality.** Write $m=T+1-s$, $g(x)=c+\log(T/x)$ and $k=T+1-t$. Canceling a positive factor in (6) reduces it to $\sum_{k=1}^m(g(k)^3-g(m)^3)\le3\sum_{k=1}^m g(k)^2$. The decreasing nonnegative summand is bounded above by its first value plus its integral over $[1,m]$. Integration by parts with the antiderivative $x$ makes the boundary contribution cancel the first value, leaving $3\int_1^m g(x)^2\,dx\le3\sum_{k=1}^m g(k)^2$. This works for $m=1$ as well. If the inequality is required for suffixes that end before $T$, the difference between the summands on its two sides, after the cancellation, is $u_t^3-u_s^3-3u_t^2$. Its sign can change only once from negative to positive because $u_t\ge c>3/2$ and the cubic expression is negative for $u_t\le3$ and strictly increasing for $u_t>3$. Every shorter sum is then bounded by the larger of its first term and the sum ending at $T$, both nonpositive.

**Lag differences.** Changing indices in the full lag sum bounds any restricted lag sum by $\sum_{k=1}^{T-h}\log^2(1+h/k)$, before the common normalization. Terms with $k>h$ contribute at most $h$ by comparison with $h^2\int_h^\infty x^{-2}\,dx$. Terms with $k\le h$ contribute at most $h\int_0^1\log^2(1+1/x)\,dx$. The inequality $\log(1+1/x)\le-\log x+x$ on $(0,1]$ bounds this integral by $2+1/2+1/3<3$. This yields the claimed lag bound. Its consequence in the normalization of combined Lemmas 2–3 is $\sum_{s=r}^{t-h}(\sigma_{s+h}-\sigma_s)^2\le4\beta h v_r/\delta^2$, since $\beta\eta u_r^3/(6\delta^2)\ge 27/(6b^2\delta^2)\ge1$. The scalar construction concerns the resulting lag inequality on second moments. The original geometric lemmas also refer to actual iterates and a coupled trajectory.

**Terminal orders and suffix weights.** At $s=T$, $u_T=c+\log T$. Further,
$$
\sum_{t<T}\frac{u_t^2}{T-t}
=\sum_{m=1}^{T-1}\frac{(c+\log(T/(m+1)))^2}{m}
=\tfrac13\log^3 T+O_c(\log^2 T).
$$
Replacing $m+1$ by $m$ in the logarithm costs $O_c(\log T)$ using $\log(1+1/m)\le1/m$ and summing $1/m^2$. The terms involving $c$ contribute $O_c(\log^2 T)$. Integral comparison bounds the remaining sum against $\int_1^T\log^2(T/x)\,dx/x$, with error $O(\log^2 T)$. Thus the source's harmonic gradient expression in Lemma 5 is of order $\log^3(T)/T$ on this family.

For a bound from a nonnegative linear combination of the average-risk sum and the suffix differences, write $\lambda_0$ for the coefficient of the sum and $\lambda_s$ for the suffix starting at $s<T$. Let $W_t=\sum_{s=0}^t\lambda_s$, and normalize $W_{T-1}=1$ so the coefficient of $v_T$ is one. The coefficient of each earlier $v_t$ is $(T-t+1)W_{t-1}-(T-t)W_t$. Requiring all these coefficients to be nonnegative forces $W_t\le(T-t+1)W_{t-1}/(T-t)$. The product of these factors is $T$, so $\lambda_0\ge1/T$. Equality requires equality at every index, yielding $\lambda_s=1/[(T-s)(T-s+1)]$. This characterizes the unique weights minimizing the coefficient of $\sum_s v_s$ under these constraints. [Orabona's identity as stated in Lemma 10](https://arxiv.org/pdf/2610.25469v1#page=20)

## 4. Finite-Horizon Numerical Observations

The accompanying numerical checks compare a single-trajectory semidefinite relaxation with a branching formulation for two equiprobable component losses. The single-trajectory formulation uses a Gram matrix for mean gradients and noise, martingale orthogonality, and the expectation of pairwise smooth convex interpolation inequalities. It omits joint cross-history interpolation for fixed losses. The binary formulation imposes all pairwise smooth convex interpolation constraints for each of two shared losses on every node in a finite sample tree. It imposes $\|x_1\|^2\le1$, fixes the common minimizer at $0$ and uses the greedy step $\eta=\beta=1$. This formulation uses exact interpolation as a mathematical modeling identity and a floating-point solver for the reported values. [Smooth convex interpolation, Taylor, Hendrickx and Glineur](https://arxiv.org/abs/1502.05666)

| Horizon $T$ | Single-trajectory relaxation | Binary formulation |
| ---: | ---: | ---: |
| 2 | 0.192450 | 0.170144 |
| 3 | — | 0.101503 |
| 4 | 0.112396 | 0.072525 |
| 5 | — | 0.056722 |
| 8 | 0.072522 | — |
| 12 | 0.057389 | — |
| 16 | 0.048906 | — |
| 24 | 0.039272 | — |

The solver flagged possible inaccuracy at $T=24$. In the binary model at $T=3$, one reported dual multiplier on the constraint joining histories $(1)$ and $(0,1)$ for component $1$ was about $0.07054$. A separate deterministic deletion formulation reported aggregate energy differences $1.7063, 1.9746, 2.2391, 2.4896$ at $t=6,8,10,12$. These values, including the dual multiplier, are floating-point observations. The computations supply neither independently checked primal or dual certificates nor any proof of an asymptotic barrier or of the necessity of a class of proof techniques.

## 5. Remaining Questions

Zhong and Zhou's Theorem 2.3 uses actual smooth convex interpolating losses at $\eta=1/\beta$ and an i.i.d. uniform population whose size can grow with the horizon. Together with their Corollary 2.2, it settles the dimension-free time rate at this step. The lower bound also rules out a universal claim covering all admissible fixed stepsizes. More specifically, for any $1/\beta\le\eta<2/\beta$ the lower-bound construction can use smoothness $1/\eta\le\beta$, so it still belongs to the $\beta$-smooth class. This scaling conclusion carries no divergent factor as $\eta$ approaches $2/\beta$. The newer paper uses geometric suffix comparisons to save a factor $\log\log T$ in the source's upper bound. The scalar example in B3 concerns the explicitly listed inequalities of the earlier analysis. [Zhong and Zhou, Theorem 2.1, Corollary 2.2 and Theorem 2.3](https://arxiv.org/pdf/2611.14811v2#page=3)

The lower-bound losses in that work are obtained by smooth convex interpolation. A projection-specific lower bound needs losses of the form $\operatorname{dist}(x,C_z)^2/2$ with a common feasible point. The logarithm question remains open here for general convex POCS and margin-one classification forgetting. Our half-space constructions concern deterministic deletion estimates. Our quadratic lower bound concerns relaxed steps near $2/\beta$, which differ from the exact projection updates at $\eta=1/\beta$.

For uniform stepsize dependence, the quadratic risk exponent lies between $3/2$ and $2$. The lower bound of $3/2$ also applies to the full smooth class. Zhong and Zhou's general upper bound for the uniform finite-sum model retains stability exponent $3$ with a time factor $\log^3 T/(T\log\log T)$. The sharp stability exponent remains open in both classes. [Zhong and Zhou, Theorem 2.1](https://arxiv.org/pdf/2611.14811v2#page=3)

[Summary](summary.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
