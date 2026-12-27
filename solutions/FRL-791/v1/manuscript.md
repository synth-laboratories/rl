# When a curved trap attracts, how long escape takes, and what recovery forgets

An attention head gives three different answers to three superficially similar questions. Discrete stochastic training **can** converge to a curved rank constraint, even when the mean loss repels in a missing direction. Near a particular saddle the typical escape scale in steps can be logarithmic, squared logarithmic with **infinite mean**, or infinite with high probability. And even exact recovery of training predictions and full logit rank need not recover the test predictions of a fresh network.

We give constructive answers to FRL-791. The training laws and test shifts are specified, so that the positive conclusions are falsifiable. There is no assertion of typicality over deep learning workloads. In particular, the rank obstruction from rotations is known. Our interest is in finite updates, attraction, first passage and prediction. We use ordinary matrix products, tied layers, a multiplicative gate and two-key softmax attention. The attention example can be used to predict one-step values. All three phenomena occur for the same parameterization.

## 1. What tangency buys

Use the Euclidean metric, local embedded manifolds without boundary, and smooth losses near the points in question. In [Joudaki et al., Definition 2.1 and Remarks 2.1–2.2](https://arxiv.org/pdf/2510.00304v3#page=3), functional tangency is distribution independent. For a network exposing outputs $f_\theta(x)$ with arbitrary differentiable losses of those outputs, it is equivalent to
$$
 D_\theta f_\theta(x)\,n=0
 \qquad (\theta\in M,\ x\text{ arbitrary},\ n\perp T_\theta M).
$$
Use the chain rule in one direction and vary squared-error labels in the other. It suffices that attainable output derivatives span at each input. Parameter penalties independent of the outputs need separate checks. Tangency gives local flow invariance by uniqueness, extended while the solution stays in the manifold charts without running into an excluded limit point. In a parallel orthonormal normal frame along such a flow, the transverse variation solves
$$
 \dot w=-H_\perp(t)w,\qquad H_\perp=N^\top \nabla^2 L\,N .
$$
Indeed the full variational equation has coefficient $-\nabla^2 L$. Variations from tangent starts stay tangent, so the projected equation closes. The normal-normal frame-derivative term vanishes in this frame.

For an Euler step $-\eta g$ with tangent $g$, a $C^3$ graph over the tangent plane has normal coordinate $\eta^2\mathrm{II}(g,g)/2+O(\eta^3)$ at the corresponding tangent coordinate, with $\mathrm{II}$ the second fundamental form. The step itself has zero normal coordinate there. Thus the leading distance is $\eta^2\|\mathrm{II}(g,g)\|/2$ (the graph slope is $O(\eta)$). Two useful obstructions follow.

* If every sample and every two-sample average preserves the manifold for all small steps, then $\mathrm{II}$ vanishes on the span of sample gradients, by polarization. If the span is the full tangent at every point, a connected manifold is relatively open in an affine space. Indeed the tangent projector has zero derivative along the manifold, as its only potentially nonzero blocks are the second fundamental form and its transpose. Constant tangent spaces give the assertion by integration and the inverse function theorem. Such affine pieces are locally invariant for tangent steps. Neither finite escape nor its absence follows from tangency alone in the rank-deficient span case.
* For standard bias-corrected Adam with $\epsilon>0$ **outside** the square root, assume the attainable gradients contain a neighborhood of zero in each tangent space. Exact first-step invariance from zero moments for all small learning rates requires a tangent space spanned by disjoint signed block indicators. These vectors are constant up to fixed signs on disjoint coordinate sets and vanish elsewhere. Thus a connected example is again relatively open in an affine space.

For the second assertion, the first direction $\psi(g)_i=g_i/(|g_i|+\epsilon)$ must be tangent. In a tangent subspace $T$ choose $x$ outside the finite union of proper kernels of coordinate functionals and their pairwise sums and differences on $T$. Equal nonzero magnitudes of $x$ then occur precisely at coordinates whose restrictions to $T$ agree up to sign. Writing $\psi(tx)$ for small $t>0$ in these blocks gives coefficients $ta/(ta+\epsilon)$ indexed by distinct positive magnitudes $a$. They are linearly independent as functions, by clearing denominators and evaluating at $-\epsilon/a$ one at a time. Testing against $T^\perp$ puts each signed block vector in $T$, and they span it by construction. The zero space is immediate. There are only finitely many such subspaces and the tangent plane varies continuously. Conversely on such affine pieces, moment updates preserve signed equality of first moments, equality of second moments within blocks and zeros outside, from compatible initial moments. This proves local invariance for successive tangent gradients. A spanning set alone does not suffice for the necessity proof.

## 2. A curved surface for Adam

Consider the exposed pair $((ab-1)^2,h_w(x))$. The scalar channel is a product of two scalar linear layers, a fixed subtraction and a square. The body $h_w$ can be deep and trainable. The hyperbola $ab=1$ times the body space is functional and cannot fit a positive first-channel target. With zero gate moments on the surface it is exactly invariant under Adam for every task sequence. It is also locally attracting for an open range of finite-step training laws.

Here is a proof including the moment transient. Use gate loss
$$
 \tfrac{\kappa}{2}(e^2+c_t)^2,\qquad e=ab-1,
$$
with arbitrary additional loss of $h_w$, and $|c_t-1/2|\le\delta$ at **every** step. Fix $0\le\beta_1,\beta_2<1$, learning rate $\alpha>0$ and $\kappa>0$. Write $r=\alpha\kappa/\epsilon$, $\beta=\beta_1$. Assume
$$
 0<r<(1+\beta)/(1-\beta).
$$
All sufficiently near starts to $(1,1)$ with zero moments converge to the surface exponentially for small enough $\delta$. No stochastic independence is needed.

Use corrected first moments divided by $\kappa$, writing their half sum and half difference as $p,s$. At step $t\ge1$ the corrected recurrence mixes old and new with old weight $b_t=\beta(1-\beta^{t-1})/(1-\beta^t)$, and analogously for the second moments with $\beta_2$. New normalized gradients are $2e(e^2+c_t)(b,a)$. With $X=(e,p,s)$ the limiting linear map at $(1,1)$ and $c_t=1/2$ is
$$
 p'=\beta p+(1-\beta)e,\qquad s'=\beta s,\qquad e'=e-2rp'.
$$
Its two-dimensional block has determinant $\beta$ and trace $1+\beta-2r(1-\beta)$. The two Schur inequalities $1+\beta\pm\mathrm{trace}>0$ hold exactly in the stated interval. Hence there is a fixed norm in which this map contracts by some $q<1$ (use the sum of squared norms of all forward iterates as a squared norm).

For clarity, on any prefix staying within $h$ of $(1,1)$ in each coordinate, with $\|X\|\le h$, corrected second moments have square roots at most $C\kappa h$ by convex averaging. Thus each step in the gate is $-r(p'\pm s')$ plus an error at most $Ch\|X\|$ using actual updated moments. Replacing those moments by the displayed linear update costs at most $C(h+\delta+|b_t-\beta|)\|X\|$. Multiplying the two updated parameters gives the same error bound for $e'$ since the step product is $O(\|X\|^2)$. Constants here may depend on fixed hyperparameters. Choose $h,\delta$ small and then a fixed prefix length so the tail contracts by $(1+q)/2$. The prefix has bounded linear growth factors. Consequently the sum of all $\|X\|$ through any such prefix and tail is at most $C_0|e_0|$, including the next state. Each coordinate moves at most $C\|X\|$ per step. Starting sufficiently close closes both bounds by induction. The gates converge, with limiting product one. This curved example uses an inactive gate on the surface. The next two examples permit motion of the curved factors themselves.

## 3. A moving curved trap that a batch can break

Expose $ZZ^\top$ and $Z^\top Z$ for a trainable real $2\times2$ matrix $Z$, using transpose tying as in a linear autoencoder (equivalently, run each tied map on a basis). A rank-one $Z$ cannot realize the identity Gram matrix, with squared Frobenius error at least one. The nonzero rank-one stratum is smooth and curved, locally the graph $Z_{22}=Z_{21}Z_{12}/Z_{11}$ after permuting coordinates. Output gradients sum terms $AZ$ and $ZB$ with symmetric $A,B$, so are always tangent. A step using just one side preserves rank when its multiplier is nonsingular.

We give a switching family with a common open basin. For each example choose a side and $u=(1,t)^\top/\sqrt{1+t^2}$ with $0\le t\le1/4$. On the left take loss
$$
 \tfrac14(\|Z\|_F^2-1)^2+\tfrac12\operatorname{tr}((I-uu^\top)ZZ^\top)
$$
and on the right transpose the argument. With $\eta=1/8$, the step multiplies on the chosen side by $cI+\eta uu^\top$, $c=1-\eta\|Z\|_F^2$. Use the region of nonnegative matrices with
$$
 Z_{2j}\le Z_{1j}/4,\quad Z_{i2}\le Z_{i1}/4,\quad
 z=Z_{11}\ge1/2,\quad \|Z\|_F\le1 .
$$
It has nonempty interior including full-rank points. For a left step each column is a nonnegative combination of itself and $u$, while new rows are nonnegative combinations of the old ones. The row and column cones persist, also for right steps. The norm stays at most one since $s(1+\eta(1-s^2))$ increases to one on $[0,1]$. As $\|Z\|_F^2\le(17/16)^2z^2$,
$$
 z'\ge (c+16\eta/17)z\ge
 (1+16\eta/17-\eta(17/16)^2 z^2)z\ge1/2,
$$
by monotonicity on $[1/2,1]$ and evaluation at $1/2$. Finally
$$
 \frac{|\det Z'|}{(z')^2}
 \le \frac{c(c+\eta)}{(c+16\eta/17)^2}\frac{|\det Z|}{z^2}.
$$
The multiplier is uniformly below one on $7/8\le c\le1$. Changing only the bottom right entry to complete rank one costs $|\det Z|/z$. The attraction is uniform and exponential under **every** sequence of these examples, even adversarial.

This is not motion inside a single affine leaf. At a rank-one point $xy^\top$ in this region, varying $u$ makes $uu^\top x$ trace a nonconstant arc of the circle with diameter $[0,x]$ (double the angle of $u$). Differences span the plane. Allowing both sides gives the whole three-dimensional tangent span. After one left step there are two choices with independent resulting left vectors, and for each the right step gives differences spanning all right vectors. Thus even the two-step reachable set has full affine hull. Averaging the two gradients at $\operatorname{diag}(1,0)$ with the same nonaxial $u$ produces determinant $-\eta^2(u_1u_2)^2/4$ after one step. Functional tangency survives batching, exact invariance does not.

## 4. An ordinary attention head

Let $Q,K$ be $d\times m$ query and key matrices. With query token $e_i$ and two key tokens $e_j,0$, fixed values $1,0$, the readout is
$$
 \sigma(q_i^\top k_j),\qquad \sigma(z)=(1+\exp(-z))^{-1}.
$$
Here $q_i,k_j$ are columns. Use unit temperature, or rescale both matrices by $d^{1/4}$ and the learning rate by $\sqrt d$ for the usual scaled dot product. Values may also be a fixed channel of the context. The head can be embedded in a deeper network as long as these parameters appear only through the query-key product. In the standalone experiment they predict Bernoulli success probabilities from contexts $(i,j)$, equivalently conditional values in a one-step reward problem.

**Functional rank trap.** Let $Z=[Q\ K]$. A differentiable loss through $Q^\top K$ with derivative $G$ there gives the simultaneous step
$$
 Z'=Z\left(I-\eta\begin{pmatrix}0&G\\G^\top&0\end{pmatrix}\right).
$$
Every rank-$r$ stratum is tangent for arbitrary data and downstream losses, invariant for $\eta\|G\|_2<1$, with nonincreasing rank even outside this range. For $0<r<\min(d,2m)$ it is genuinely curved by the block graph $D=CA^{-1}B$ around an invertible minor $A$. For $r<m$ it precludes full logit rank. The rotational obstruction itself has precedent in [Ziyin, Theorem 3](https://raw.githubusercontent.com/mlresearch/v235/main/assets/ziyin24a/ziyin24a.pdf#page=6). Exact rank preservation does not transfer automatically to Adam. For $q=(1,2)^\top$, $k=2q$, derivative one at their dot product, $\epsilon=1$, the first corrected step of length $\alpha$ in Adam's direction yields determinant $-11\alpha/15+2\alpha^2/45$.

**Dynamics on diagonal training contexts.** Visit $(i,i)$, take binary cross-entropy with observed hard or soft label $Y\in[0,1]$ and a simultaneous step $0<\eta\le1/2$. A batch of labels at that context is their mean. Suppress $i$ and count its visits. Set
$$
 u=(q+k)/\sqrt2,\quad v=(q-k)/\sqrt2,\quad
 R=\|u\|,\quad S=\|v\|,\quad z=q^\top k=(R^2-S^2)/2 .
$$
With $g=\sigma(z)-Y$, $\Delta=\sigma(z)-1/2$ and $a_\pm=1\pm\eta(Y-1/2)$,
$$
 u'=(a_+-\eta\Delta)u=(1-\eta g)u,\qquad
 v'=(a_-+\eta\Delta)v=(1+\eta g)v,\qquad
 R'S'=(1-\eta^2g^2)RS .
$$
Both factors are positive. Directions are retained, including their correlations across different columns. These exact formulas will control attraction, passage and transfer.

Suppose a column receives independent identically distributed labels with nonzero variance. Then $RS$ decays exponentially almost surely since its conditional mean contracts by at least the factor $1-\eta^2\operatorname{Var}Y$ in the sense of an upper bound. Use Markov's inequality and Borel–Cantelli with any slightly slower exponential. Put
$$
 \lambda_\pm=\mathbb E\log a_\pm,\qquad
 \lambda_++\lambda_-=\mathbb E\log(1-\eta^2(Y-1/2)^2)<0 .
$$
At the missing pair $q=k=0$ the per-example Hessian has eigenvalues $1/2-Y$ on the plus space and $Y-1/2$ on the minus space. These give the linear step factors. Lyapunov exponents for linearized noisy saddles, including scalar two-factor models, are central to [Ziyin et al.](https://arxiv.org/pdf/2303.13093). We need nonlinear, global and first-passage conclusions.

## 5. Global attraction despite a population saddle

### Strictly stable columns

If **both** exponents are negative, the pair converges to zero almost surely at an exponential rate, from every finite deterministic start. Choose $0<\alpha<1$ small with $A_\pm=\mathbb E a_\pm^\alpha<1$ by differentiation at zero. Write $B_\pm=\mathbb E a_\pm^{\alpha-1}$. The function
$$
 V=R^\alpha/B_++S^\alpha/B_-
$$
satisfies
$$
 \mathbb E[V'\mid R,S]\le
 \max(A_+,A_-)V-\alpha\eta\Delta (R^\alpha-S^\alpha)
 \le\max(A_+,A_-)V .
$$
Use tangent lines for the concave powers **before** adding them. The denominators remove the two different derivative weights. This proves the claim as for $RS$. In particular, for nonzero components, $\log(R_n/R_0)/n\to\lambda_+$ and $\log(S_n/S_0)/n\to\lambda_-$ since the log-factor corrections are bounded by $C(R_n^2+S_n^2)$, now summable. Here and below $C$ denotes finite constants, allowed to change across bounds.

For a mean $p\ge1/2$ of hard labels, with $0<p<1$, $\lambda_-<0$. The dividing point at batch size one is
$$
 p_1=\frac{-\log(1-\eta/2)}{\log(1+\eta/2)-\log(1-\eta/2)}>\tfrac12 .
$$
For batch size $b$ of independent draws and mean label in the update, $\lambda_+(p,b)$ is strictly increasing in $p$ by coupling and has one zero $p_b\in(1/2,1)$. At fixed interior $p$, the exponent strictly increases with $b$ by averaging the $b+1$ leave-one-out means and applying strict Jensen on nonconstant samples. Thus $p_b$ decreases strictly to $1/2$. More precisely, for fixed $\eta$,
$$
 p_b=\tfrac12+\frac{\eta}{8b}+O(b^{-2}).
$$
Indeed the log factor as a function of the label has uniformly bounded first four derivatives. Taylor at $p$ through order three gives
$$
 \lambda_+(p,b)=\log(1+\eta(p-1/2))
 -\frac{\eta^2p(1-p)}{2b(1+\eta(p-1/2))^2}+O(b^{-2})
$$
uniformly, since both the signed third and fourth central moments are $O(b^{-2})$ by expanding the independent centered sum. The root first has deviation $O(1/b)$, yielding the formula on reinsertion. At $1/2<p<p_b$ the **entire mean loss**, at all parameter values, agrees with using the deterministic soft label $p$. Yet that soft-label step expands small plus perturbations until a fixed small threshold, whereas the random iterates converge globally to zero. Even the sequence of unordered sample Hessian spectra at the missing pair is insufficient. Repeating $Y=y>1/2$ and alternating $y,1-y$ give identical spectra there. The second two-step derivative is scalar $1-\eta^2(y-1/2)^2<1$ and gives local attraction.

### The boundary and beyond

Suppose now $\lambda=\lambda_+\ge0$ and $R_0>0$. With nonconstant labels we have
$$
 \log R_n/n\longrightarrow0,\qquad
 \limsup_n(\log S_n)/n<0
$$
almost surely (use $\log 0=-\infty$). When $\lambda>0$, the lower time average of $\min(R_n^2,1)$ is positive. At $\lambda=0$ that average converges to zero and $R_n\to0$ in probability, **but** $\limsup R_n$ is bounded below by a positive constant almost surely.

Here are details. Since $RS\le R_0 S_0$, sufficiently large $R$ implies $z\ge R^2/4$, and an increase in $R$ is then by a factor at most $1+\eta e^{-R^2/4}$. Thus $R_n^2=O(n+1)$ deterministically, and symmetrically for $S_n^2$. Let $Z_n=\sum_{j=1}^n\log a_{+,j}$, $Z_0=0$. Since $\Delta\le R^2/8$ and inverse squares are uniformly Lipschitz on the factor range, $U=R^{-2}$ satisfies
$$
 U'\le a_+^{-2}U+C,\qquad
 U_n\le(U_0+Cn)\exp(2\max_{0\le j\le n}(Z_j-Z_n)).
$$
The maximum is $o(n)$ by the strong law and nonnegative drift (the maximum centered absolute partial sum is $o(n)$). This proves the first limit. Product decay proves the second. Further, for $D_n=Z_n-\log(R_n/R_0)$, there are $C,c>0$ such that
$$
 c\min(R_n^2,1)-CS_n^2\le D_{n+1}-D_n\le C\min(R_n^2,1).
$$
Use the log derivative bounds, $\sigma(R^2/2)-1/2\ge c_0\min(R^2,1)$ and the $1/4$ Lipschitz constant in the omitted $S^2/2$ term. Since $D_n/n\to\lambda$, this proves the time-average claims.

At zero drift,
$$
 \log R_n\le O(\log(n+2))+C\sum_{j\ge0} S_j^2+ Z_n-\max_{0\le j\le n} Z_j .
$$
Apply the lower increment bound from a maximizing time and the deterministic upper bound on $R$. Dividing the last difference by $\sqrt n$ gives convergence in law to $-\nu |N(0,1)|$, $\nu^2=\operatorname{Var}(\log a_+)>0$, by the functional central limit theorem and reflection (or reverse the independent increments). The other terms are $o(\sqrt n)$ almost surely. This implies convergence of $R_n$ to zero in probability.

For the excursions, $\mathbb E a_+^2>1$ by strict Jensen whenever $\lambda\ge0$. For sufficiently small fixed $\rho>0$, while $R<\rho$,
$$
 \mathbb E[R'^2-R^2\mid R,S]\ge c R^2
$$
because $\Delta\le R^2/8$. For $\tau=\inf\{n:R_n\ge\rho\}$ and $R_0<\rho$, summing the stopped inequalities yields
$$
 \mathbb E\sum_{j<\tau} R_j^2\le (1+\eta)^2\rho^2/c.
$$
On nonpassage the upper increment bound would imply $\log R_n\ge Z_n-O(1)$ forever, impossible since $Z_n$ is almost surely unbounded above by positive drift or the oscillation of a centered nondegenerate bounded random walk. Restarting after each deterministic time gives the claimed limsup.

### Assembling a rank saddle in the full head

Take $0<r<m\le d$. At $r$ active columns use independent visits with nonconstant soft labels in a compact interval $[a,b]\subset(1/2,1)$, identically distributed within each column. At the remaining columns use strictly stable laws with mean above $1/2$. For example cycle through contexts and draw independently on each visit. More generally take exogenous schedules with positive limiting visit frequencies. Initial active $u_i$ must be independent as vectors. These conditions allow an open set of full possible matrix rank for $[Q\ K]$ initially.

At each active pair $R$ is bounded below by
$\min(R_0,(1-\eta)\sqrt{2\operatorname{logit}(a)})>0$:
below the unscaled square-root threshold the step cannot decrease it. Thus $S$ is bounded by the product bound, and $R$ is bounded above since it cannot increase for $R^2\ge2\operatorname{logit}(b)+\sup S^2$. Consequently $S$ decays exponentially. Replace every active $v_i$ and every missing pair by zero. These approximants stay in a compact subset of the rank-$r$ stratum for a fixed start, by the fixed independent directions and positive lower bounds. The Frobenius discrepancy decays exponentially almost surely. This gives attraction to a curved functional trap while the active features can keep moving.

At such a base with active $v_i=0$ and all missing pairs zero, the normal block is the orthogonal complement of the active left span tensored with the right kernel of $Z$ (use the block graph). Both plus and minus perturbations at a missing pair into unused left directions are normal. Its mean Hessian has opposite signs there when that context has positive weight. Thus the trap is a saddle in the sense of [Appendix A.5](https://arxiv.org/pdf/2510.00304v3#page=21), including within the strictly attracting case. Perturb just one missing pair in that complement. The exact distance to rank $r$ is $\sqrt{R^2+S^2}$ as long as this quantity is smaller than the least active nonzero singular value, by orthogonality of the blocks and best rank approximation. The active singular values have a uniform positive lower bound along the base path. Choose thresholds small enough to include the one-step overshoot. The same experiment works on switching the labels at the perturbed pair to any of the next regimes.

## 6. Minimum kicks and passage times

Continue in visit time, with independent identically distributed nonconstant labels. First inject a pure plus normal perturbation of length $s$ at a missing pair. Fix a sufficiently small $\rho$, $0<s<\rho$, and write
$$
 h=\log(\rho/s),\quad \tau_s=\inf\{n:R_n\ge\rho\},\quad
 \lambda=\mathbb E\log a_+,\quad \nu^2=\operatorname{Var}(\log a_+).
$$
All passages here are first exits, not guarantees of staying out. In particular, noise in the labels alone cannot create a missing column.

**Positive exponent.** As $s\downarrow0$,
$$
 \mathbb E\tau_s=h/\lambda+O(1),\qquad
 (\tau_s-h/\lambda)/\sqrt h\ \Rightarrow\ N(0,\nu^2/\lambda^3)
 \quad(\lambda>0).
$$

**Critical exponent.** When $\lambda=0$, passage is almost sure with infinite mean for every such $s$, and
$$
 \lim_{s\downarrow0}\mathbb P(\tau_s\le t h^2)=
 2(1-\Phi(1/(\nu\sqrt t)))\qquad (t>0),
$$
where $\Phi$ denotes the standard normal distribution function.

**Finite-budget inversion.** Let $s_T$ be the infimum pure plus length in $(0,\rho]$ giving passage probability at least $\pi\in(0,1)$ by step $T$, counting immediate exit. Then
$$
 \log(\rho/s_T)=
 \begin{cases}
 \lambda T+\nu\sqrt T\,\Phi^{-1}(1-\pi)+o(\sqrt T), &\lambda>0,\\
 \nu\sqrt T\,\Phi^{-1}(1-\pi/2)+o(\sqrt T), &\lambda=0 .
 \end{cases}
$$

**Proof.** Here $S=0$, so $D$ is nonnegative and nondecreasing. The stopped energy bound gives $\mathbb E D_{\tau_s}\le C\rho^2$. Thus, for every $T$ and $w>0$, writing $M_T=\max_{j\le T} Z_j$,
$$
 \mathbb P(M_T\ge h+w)-C\rho^2/w
 \le\mathbb P(\tau_s\le T)\le \mathbb P(M_T\ge h).
$$
On nonpassage a sufficiently large random-walk maximum requires a large accumulated defect. At the stopped time $N=\tau_s\wedge T$, Wald's identity gives $\lambda\mathbb E N=\mathbb E Z_N\le h+\log(1+\eta)+C\rho^2$. This proves integrability for positive drift, and $Z_{\tau_s}\ge h$ gives the lower bound by Wald again. Integrability at zero drift would give $0\ge h$. For positive drift $M_T-Z_T$ is tight by reversal and the finite supremum of a negative-drift random walk. Use the central limit theorem at $T=\lfloor h/\lambda+x\sqrt h\rfloor$ in the sandwich with $w=h^{1/4}$. At criticality use the functional central limit theorem with reflection. The update of $R$ at $S=0$ is increasing below $\rho$ since its derivative is $1-\eta g-\eta R^2\sigma'(z)>0$ there. Hence passage is monotone in $s$. Evaluating the sandwich at the displayed candidate log lengths plus and minus any fixed multiple of $\sqrt T$ proves the inversion by continuity and strict increase of the limiting distribution at the required quantile. No finite-sample continuity of hitting probabilities is needed.

**Critical window.** Allow the label law to depend on $h$, with each row still independent and identically distributed, $h\lambda_h\to\mu$ finite and $\nu_h\to\nu>0$. The same fixed sufficiently small threshold works for all large rows. Then for $t>0$,
$$
 \lim\mathbb P(\tau_s\le th^2)=
 \Phi((\mu t-1)/(\nu\sqrt t))+
 e^{2\mu/\nu^2}\Phi((-\mu t-1)/(\nu\sqrt t)).
$$
Indeed bounded log factors and variance bounded away from zero give $\inf\mathbb E a_+^2>1$ on the tail by uniform strict convexity and vanishing drift. The stopped energy estimate holds even on negative-drift rows without assuming eventual passage, interpreting the sum and defect as limits. The sandwich applies. The centered row sums scaled by $h$ on time scale $h^2$ converge to $\nu$ times Brownian motion by the bounded triangular-array invariance principle. Equivalently use the Lindeberg theorem for independent increments and tightness from the fourth-moment bound $C k^2$ for sums of $k$ centered terms and linear interpolation. The drift adds $\mu t$. For the maximum, integrate over endpoints above one and reflect paths ending below one, weighting the zero-drift endpoint $x$ by $\exp((\mu x-\mu^2t/2)/\nu^2)$. This gives the two terms. In particular one may tune $p$ within order $1/h$ of any of the batch thresholds above.

**Strictly negative exponent.** If $\lambda<0$ and $\mathbb P(a_+>1)>0$, let $\kappa>0$ be the unique positive root of $\mathbb E a_+^\kappa=1$. The pure plus passage probability is bounded on both sides:
$$
 e^{-\kappa(\log(1+\eta)+C\rho^2)}(s/\rho)^\kappa
 \le\mathbb P(\tau_s<\infty)\le(s/\rho)^\kappa .
$$
Conditionally on passage, $\tau_s/h\to1/\mathbb E[a_+^\kappa\log a_+]$ in probability. Indeed strict convexity gives the root with positive derivative. Tilt each draw by $a_+^\kappa$. Under this new law the drift is the positive derivative, so take $\rho$ small for its stopped bound. Summing the likelihood ratios over the disjoint finite hitting times gives
$$
 \mathbb P(\tau_s<\infty)=e^{-\kappa h}
 \mathbb E_{\rm tilt}\exp(-\kappa(Z_{\tau_s}-h)).
$$
The overshoot in log radius is at most $\log(1+\eta)$ and the expected additional defect at most $C\rho^2$ under the tilt. Apply Jensen. The conditional path weights relative to the tilted stopped paths are uniformly bounded by the same estimates, giving the time assertion. If $a_+\le1$ almost surely, pure plus passage is impossible from below. Thus a negative exponent can make a positive length necessary even with unlimited time.

**Mixed directions and noisy kicks.** For $\lambda\ge0$, set $R_0=As$, $S_0=Bs$ with fixed $A>0,B\ge0$, taking both directions normal as above. Stop on total radius $\rho$. Until passage $\lambda_-<0$ gives $\mathbb E(S'^\alpha\mid R,S)\le q S^\alpha$ for some $0<\alpha<1$, $q<1$, by choosing $\rho$ small and using continuity of the moment bound at zero. Thus the expected sum of $S^\alpha$ up through the terminal step is at most $(Bs)^\alpha/(1-q)$ by geometric summation with survival indicators. The positive drift bound on $R^2$ still applies to total stopping, so the cumulative absolute log defect has bounded expectation. Nonpassage is impossible as before. The probability that $S$ ever exceeds $\rho/2$ through passage tends to zero, hence $R$ at passage is at least $\sqrt3\rho/2$ with probability tending to one. The same sandwich up to a tight error in log length gives the two distributional limits for fixed nonnegative drift, since $\log A$ is fixed. Conditioning and bounded convergence extend these distributional conclusions to an independent random kick scaled by $s$ with nonzero plus component almost surely, for instance Gaussian noise in that normal block. This argument does not transfer the expectation statements by weak convergence.

### Critical tails at every kick size

There is a sharper critical result. Keep $\lambda=0$, the law and step fixed and the kick pure plus. For all sufficiently small **fixed** thresholds $\rho$, uniformly in $0<s<\rho$ and integers $n\ge1$,
$$
 \mathbb P_s(\tau_s>n)\asymp\min(1,(1+h)/\sqrt n).
$$
Moreover, set $X_j=\log(\rho/R_j)$ and let $\tau$ abbreviate $\tau_s$. Define
$$
 H(h)=h+\mathbb E_s[D_\tau-X_\tau]\quad (h>0),\qquad H(h)=0\quad (h\le0).
$$
Then, **uniformly** for $h>0$ as $n\to\infty$,
$$
 \mathbb P_s(\tau>n)=(1+o(1))\big[2\Phi(H(h)/(\nu\sqrt n))-1\big].
$$
In particular for fixed $s$ the truncated mean is asymptotic to $2\sqrt{2/\pi}\, H(h)\sqrt n/\nu$ by summing the tails. Harmonic-function corrections and inverse square-root tails have substantial precedent. See [Denisov, Korshunov and Wachtel, Theorem 8.18](https://arxiv.org/pdf/1612.01592#page=252) for a recurrence theorem with fixed-start asymptotics under their hypotheses and [Denisov, Sakhanenko and Wachtel](https://arxiv.org/pdf/1611.00493) for independent increments and moving boundaries. We give a direct argument for this nonlinear recursion with an adapted defect, including the relative approximation over the moving starts needed below.

**Finite estimates.** Write $B=(1+\eta)\rho$, $x=\log(B/r)$ for current radius $r$, and $x'$ for the updated log distance from this cap. Both are nonnegative through stopping. Take $c>0$ with $\mathbb E a_+^2\ge1+2c$, $\rho^2\le4c$. Before stopping, $\mathbb E[(r')^2]\ge(1+c)r^2$, since the squared factor loses at most $r^2/4$ from $a_+^2$. Indeed the factor deficit is at most $r^2/16$ and the sum of the two factors is at most three. Also
$$
 x'-x=-\log a_+ + d,\quad 0\le d\le r^2,\qquad
 x'-x\le1,\quad \mathbb E[(x'-x)^2]\ge \nu^2/2-\rho^4\ge v>0 .
$$
Here $d$ is a single log defect, bounded by the log derivative on $[1/2,1+\eta]$ times the factor deficit. Shrink $\rho$ if necessary.

For $T\ge1$ let $L=T+1$ and $F_L(x)=L^2-(L-x)_+^2$. The function is nonnegative for $x\ge0$ and at most $2Lx$. At $x\le T$ the next step is on the same quadratic piece and the remainder after the linear term is exactly $-(x'-x)^2$. Else use concavity. Thus
$$
 v+\mathbb E F_L(x')\le F_L(x)+v x/T+2Lr^2 .
$$
Sum to $\tau\wedge n$, using $\mathbb E\sum_{j<\tau}R_j^2\le B^2/c$ and $\mathbb E x_{j\wedge\tau}\le x_0+B^2/c$ from centered increments. With $T=\sqrt n$ this gives
$$
 v\mathbb E(\tau\wedge n)
 \le(2L+vn/T)(x_0+B^2/c)
 \le(4+v)\sqrt n(h+10).
$$
This proves the upper tail bound by Markov. For the lower, for every $A\ge0$,
$$
 (A+h)^2\mathbb P(\tau\le n)\le
 \mathbb E(A+Z_{\tau\wedge n})^2=A^2+\nu^2\mathbb E(\tau\wedge n).
$$
Use $Z_\tau\ge h$ and the centered bounded independent increments. For any fixed $b\in(0,1]$, when $h\ge b$ choose $A=\nu^2(4+v)(1+10/b)\sqrt n/v$. This gives $\mathbb P(\tau>n)\ge h/(A+h)$. Choose $b$ small enough that $\mathbb P(\log a_+\le-b)>0$. For $0<h<b$ that first step sends the log distance $X$ to at least $b$. Requiring survival for another $n$ steps proves the uniform lower bound.

**Relative approximation.** By the bounded overshoot and stopped energy estimate, $h\le H(h)\le h+C$. Conditioning on the first step and using the zero drift gives harmonicity $H(h)=\mathbb E_h H(X_1)$ on the positive half-line with killing at zero. Indeed when $X_1\le0$ the terminal correction cancels $X_1$ and on survival the remaining correction is $H(X_1)-X_1$. The same unfavorable first step as above gives $H(h)\ge c_1(1+h)$ for some $c_1>0$.

Consider any sequence $h=h_n>0$. Along subsequences with $h/\sqrt n\to u\in(0,\infty)$ the maximum sandwich proves the formula directly. For $u=\infty$ the probability tends to one by the same upper bound on passage. It remains to treat $h=o(\sqrt n)$, where an absolute error would not suffice.

Fix $a>0$ small and stop $X$ at $\theta$, its first exit from $(0,a\sqrt n)$, taking $n$ large. Write $J$ for exit through the upper end. Then
$$
 \mathbb E_h\theta\le C(a\sqrt n+2)(1+h),\qquad
 \mathbb P_h(J)=\frac{H(h)}{a\sqrt n+O(1)} .
$$
For the first estimate use the same quadratic $F_L$ with $L=a\sqrt n+2$ to $\theta\wedge k$. Now $x=X+\log(1+\eta)\le L-1$ before stopping, so the $v x/T$ term is unnecessary. Drop the nonnegative final value and let $k\to\infty$. For the second, stop the bounded-on-this-interval harmonic martingale and use an upper overshoot at most one together with $H(x)=x+O(1)$ for $x>0$. All constants here are independent of $a,n,h$.

Let $S_n(u)$ denote survival starting at log distance $u>0$. For $0<\delta<1$, by monotone coupling of the radial update and the Markov property,
$$
 \big(\mathbb P_h(J)-\mathbb P_h(\theta>\delta n)\big) S_n(a\sqrt n)
 \le S_n(h)\le
 \mathbb P_h(J) S_{\lfloor(1-\delta)n\rfloor}(a\sqrt n+1)
  +\mathbb P_h(\theta>\delta n).
$$
After multiplication by $\sqrt n/H(h)$ the late-exit term is at most $C(a+2/\sqrt n)/\delta$. First let $n\to\infty$ with $a,\delta$ fixed, using the diffusive-scale formula on both comparison terms. Then let $a\downarrow0$ with $\delta=\sqrt a$. Both bounds give $\sqrt{2/\pi}/\nu$. Subsequence extraction in the compactified ratio $h/\sqrt n$ proves uniformity.

### A sharp allocation law for many missing columns

One consequence is an adaptive scheduling gap in this same learning problem. Take $m$ missing pairs here (the total head width in tokens may be larger). Give them independent streams from the same critical law. Before seeing labels, inject pure plus lengths $0<s_i<\rho$ with $\sum_i s_i^2\le S^2$ for a fixed $S>0$. The goal is that **each** plus norm has hit $\rho$ at least once. Serve one context per visit. One may freeze each pair on hitting. This is a per-column target, independent of the singular values of the other perturbed columns. In enough dimension one can use mutually orthogonal missing directions outside an active span. Treat any active columns as fixed during the experiment.

Put $h_m=\log(\rho\sqrt m/S)$, positive for all large $m$. At each fixed $t>0$, optimizing over initial lengths and allowed schedules, the limiting success probabilities are
$$
 \begin{array}{c|c|c}
 \text{schedule} & \text{total visits, rounded down} & \text{optimal probability in the limit}\\
 \hline
 \text{adaptive} & t\,m^2 h_m^2 & 2(1-\Phi(1/(\nu\sqrt t)))\\
 \text{fixed counts} & t\,m^3 h_m^2 & \exp(-\sqrt{2/\pi}/(\nu\sqrt t)).
 \end{array}
$$
Fixed counts are chosen without seeing the fresh labels. They may be randomized independently of them. Freed visits can be reassigned only in the adaptive protocol. Thus even optimizing how to distribute the initial perturbation does not remove a factor of order $m$ for any fixed target success probability in $(0,1)$. Equal initial lengths attain both limits.

For the adaptive upper bound, reveal the log factors only on visits to pairs still waiting for their first hit. In that order they form a centered independent stream with the given law. One can include unused draws from already successful pairs as auxiliary randomness and extend the productive stream by independent draws after scheduling ends. On success the partial sum at completion is at least
$$
 \sum_i \log(\rho/s_i)\ge m h_m
$$
by nonnegative defects and arithmetic-geometric mean. Hence the random-walk maximum by the budget must exceed or equal this level. Apply the functional central limit theorem. Conversely, serve equal-length pairs to completion in sequence. At any productive prefix before all are done the log-walk total is at most $m h_m+m\log(1+\eta)$ plus the sum of all eventual defects. This follows by summing over completed pairs and the current one. Each pair completes almost surely and the expected sum of defects is $O(m)$, uniformly. With probability tending to one the overhead is less than $m\sqrt{h_m}$. A maximum above the enlarged level forces success. Its limiting probability is the same.

For fixed counts $n_i$, success is the product of the individual probabilities conditional on the design, so consider deterministic designs. Write $K=\sqrt{2/\pi}/\nu$. Equal lengths and equal counts up to rounding give individual failure $(K+o(1))/(m\sqrt t)$ by the relative approximation. For the upper bound take a subsequence of designs with success bounded below by some positive constant, since otherwise there is nothing to show. The sum of failure probabilities is then bounded. Except for at most $m/(\log m)^2$ pairs, $s_i\le S\log m/\sqrt m$, so $h_i\ge h_* =h_m-\log\log m$. Among these, those with $n_i\le h_*^2(\log m)^2$ have failure at least a constant times $1/\log m$ by the uniform finite bound (zero counts have failure one). Discard these $O(\log m)$ pairs as well. For each of the $k=m-o(m)$ remaining pairs, monotonicity and the relative approximation at $h_*$ give failure at least $(K-o(1))h_*/\sqrt{n_i}$ uniformly. If the total budget is $N$, Jensen gives $\sum_{\rm remaining} n_i^{-1/2}\ge k^{3/2}/\sqrt N$. The sum of failures is at least $K/\sqrt t-o(1)$. Bounding the product by the exponential of the negative sum proves the result.

## 7. A general finite-horizon answer when the base orbit moves

Let $F_j$ be smooth updates taking a manifold locally into itself along a fixed base orbit $x_{j+1}=F_j(x_j)$, $0\le j<T$. Let $P_j$ project to the normal space at $x_j$, $J_j=DF_j(x_j)$. For SGD, $J_j=I-\eta_j H_j$ uses the **full sample Hessian**. Because $P_{j+1}J_j(I-P_j)=0$, the linearized transverse transfer is the ordered product of
$$
 A_j=P_{j+1}J_j|_{N_{x_j}M}.
$$
No identification of successive normal spaces by sorting eigenvalues is warranted. For optimizer state dynamics one must specify an invariant lifted manifold and use the state Jacobian.

Add kicks $B_j e_j$ at times $j=0,\ldots,T$ after reaching the respective point, allowing $B_j=0$. Use Euclidean energy $\sum_j\|e_j\|^2\le s^2$. Write $J_{j:i}=J_{j-1}\cdots J_i$, with $J_{i:i}=I$. Let $W_j$ be the row of blocks $J_{j:i}B_i$ for $i\le j$, zero otherwise. Define
$$
 G=\max_j\|W_j\|_2,\quad
 g=\max_j\|P_j W_j\|_2,\quad
 P=\max_j\sum_{i<j}\|J_{j:i+1}\|_2 .
$$
In particular $g^2$ is the maximum top eigenvalue of $P_j W_jW_j^\top P_j$. This gives an energy criterion also for interventions restricted to a subspace or to the initial step.

In balls of a common radius around the finitely many base points let the update Taylor remainder be bounded by $K\|h\|^2$ and the difference between distance to $M$ and $\|P_jh\|$ by $L\|h\|^2$ for a displacement $h$. Such bounds follow locally from two derivatives and the embedded graph. Let $F(s)$ be the largest peak distance over all admissible controls. For $2Gs$ inside the balls and $4KPGs\le1$,
$$
 |F(s)-gs|\le 4G^2(KP+L)s^2.
$$
In fact if earlier displacements are at most $2Gs$, variation of constants bounds the next displacement by $Gs+4KPG^2s^2$. This closes induction and bounds the error from $W_je$ by the second term. Apply the distance estimate pathwise and choose a top right singular vector for the maximizing time to get both sides. For $g>0$ the least energy norm allowing exit to distance $\rho$ is $\rho/g+O(\rho^2)$ at fixed horizon as $\rho\downarrow0$, by bracketing in this inequality. For $g=0$ the response is at most quadratic and may vanish identically. This finite-horizon rule and the long-horizon stochastic laws have different limit orders.

## 8. Which resets match fresh predictions?

Use the very same head after switching to deterministic diagonal targets $\sigma(T_i)$, $1/4\le T_i\le1/2$. Every column is visited infinitely often. After intervention require
$$
 |z_{i,0}|\le1,\qquad R_{i,0} S_{i,0}\le1/2,\qquad R_{i,0}>0.
$$
These conditions allow arbitrarily small nonzero plus kicks from a missing pair, balanced retained columns and independent fresh $q_i,k_i$ uniform on the sphere of radius $1/2$ in $d\ge2$. They hold almost surely for those fresh draws. A common shrink of survivors can enforce the upper bounds. A pure minus start cannot learn the positive target, and a completely missing pair remains missing.

**Learning after intervention.** Dropping the column index, put $D=R^2+S^2=2\sqrt{z^2+(RS)^2}$. Then
$$
 z'=z-\eta g(D-\eta gz),\qquad g=\sigma(z)-\sigma(T).
$$
If $|z|\le1$, then $D\le\sqrt5$ and $(1-\eta/2)D\le D-\eta gz\le(1+\eta/2)D$. The coefficient multiplying $z-T$ in the correction lies between zero and $\eta(1+\eta/2)\sqrt5/4<1$ by the sigmoid slope. This proves monotonic approach without overshooting and preserves the bounds. For $z\le T$ the plus norm cannot decrease. For $z\ge T$, $D\ge2T$. With the positive minimum sigmoid derivative on $[-1,1]$ this gives geometric convergence for each start. More uniformly, below $T/2$ the plus norm grows by at least the fixed factor $1+\eta(\sigma(T)-\sigma(T/2))$ until that level, since it is bounded above by $5^{1/4}$ throughout. Thus the extra delay is $O_\eta(1+\log^+(1/R_0))$ visits before a uniform geometric rate. Summability of $|g|$ gives convergence of the vectors themselves. A nonzero component keeps its direction.

**Test criterion.** Test on any distribution of ordered pairs $i\ne j$ with arbitrary conditional Bernoulli means $y_{ij}$. Use mean squared error of the value prediction, equivalently squared reward error up to the same noise term. Fix deterministic retained starts. Regenerate a set of whole column pairs $(q_i,k_i)$ independently using the fresh distribution. Write
$$
 X_{ij}=\sigma(q_{i,\infty}^\top k_{j,\infty})-1/2,\qquad
 V_{ij}=\mathbb E_{\rm fresh} X_{ij}^2,\qquad
 b_d=5/(16d).
$$
The fresh expectation of $X_{ij}$ is zero by independent rotational symmetry. This also holds after regeneration when **either** endpoint was regenerated. In either situation the second moment is at most $b_d$. To see this, rotate both vectors of a fresh pair together. The distribution is invariant and the training equations equivariant. The endpoint vector has isotropic second moment, independent of the other endpoint. Each squared norm is at most $\sqrt5$. Use $|\sigma(x)-1/2|\le |x|/4$. These calculations hold for any finite deterministic visit counts as well. The limiting risks follow by bounded convergence.

For any recovery law here, even one with correlated initializations subject to the same training bounds, its exact largest excess **expected** limiting risk over the test shifts above is
$$
 \max_{i\ne j}\left(\mathbb E X_{ij}^2-V_{ij}+|\mathbb E X_{ij}|\right).
$$
Expand the squares. The cross term is $(1-2y_{ij})\mathbb E X_{ij}$, and a point mass and an endpoint label attain the maximum. This compares predictions on unseen contexts, even though every diagonal training prediction is asymptotically exact.

**Minimum number of regenerations.** In the protocol allowing only retention or fresh regeneration, first mark all pairs with $R_{i,0}=0$ for mandatory regeneration, assuming the retained candidates satisfy the two upper bounds. Require exact diagonal fit in the limit and uniformly at most $\xi$ excess expected test risk, where $\xi\ge b_d$. On the remaining deterministic candidates put an undirected edge between $i,j$ if for **either** order the retained prediction obeys
$$
 X_{ij}^2+|X_{ij}|-V_{ij}>\xi .
$$
The optimum is precisely the number already marked plus the minimum vertex cover size. An uncovered edge violates the criterion by the exact maximum formula. Any edge incident to a regenerated vertex costs at most $b_d$. Thus retaining even one entire trained column and regenerating the rest gives the requested $o(1)$ comparison as $d\to\infty$, uniformly in the shift and in the number of contexts. The expectation concerns a test distribution chosen without seeing the fresh draws. If marks are required for fit only, the assertion about zero plus norm follows from $z\le0$ forever.

This graph is unrestricted. On $l\ge2$ candidate vertices take unit directions with Gram matrix $I+(1/(2l))A$ for any simple adjacency matrix $A$, positive definite by strict diagonal dominance. Use balanced survivors $q_i=k_i=\sqrt{T_i}\,u_i^*$ with these directions and $T_i=1/2$. All off-edge logits vanish. An edge has logit $1/(4l)$. For sufficiently large $d\ge l$ its fixed positive deviation exceeds $2b_d$, so $\xi=b_d$ realizes exactly the graph. One can append a missing pair to make a rank-$l$ trap and take $d\ge l+1$.

**A persistent gap even with full recovery of rank.** Take two such survivors with inner product $1/2$ between their unit directions, $T_i=1/2$, and one missing pair, $d\ge3$. These survivors can themselves be obtained by training smaller balanced columns with those directions toward the diagonal targets. The missing pair makes a rank-two trap with a normal saddle for the downstream loss. Kick only that pair with a nonzero small balanced plus perturbation outside the survivor span. All three diagonal predictions converge correctly and the limiting logit matrix has rank three, since it is a positive definite Gram matrix. But on $(1,2)$ with true probability $1/2$ the limiting excess is at least
$$
 (\sigma(1/4)-1/2)^2-b_d .
$$
This does not go to zero. Even the test target together with the diagonal targets is realizable by orthogonal directions. The issue is the untrained cross-context geometry, not expressiveness or the probability of leaving a tube. Conversely, if every pair is restarted in a tiny balanced plus direction drawn independently uniformly, the limiting balanced directions and lengths give exactly the fresh prediction law for a balanced isotropic fresh initialization of any admissible positive lengths. By simultaneous rotation the same prediction law holds with one fixed retained balanced direction and the others independently redrawn. This last equality uses that matched balanced reference, distinct from the independent query and key reference in the bound.

## 9. Scope

The results answer existence, dependence and comparison questions. The curvature spectrum alone cannot give the requested universal escape time. The positive theorems quantify what replaces it for a moving orbit at finite horizon and for specific stochastic attention dynamics at long horizons. We do not infer prevalence in a particular benchmark, convergence of a full Transformer under arbitrary training, or a guarantee against a test adversary observing the realized random seed.

The accompanying formal statements treat deterministic identities and inequalities underlying the constructions and bounds. The differential geometry, stochastic limit theorems and their use, architecture interpretation and generalization argument are mathematical arguments in this manuscript. In particular, numerical evidence for a crossing probability cannot certify an almost-sure or infinite-mean claim.
