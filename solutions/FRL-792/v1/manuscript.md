# Which curvature disappears, and what replaces it under policy feedback?

The general monotonicity claim in FRL-792 is false. A nonlinear unit can recover a fast direction on every realization of SGD. Even the curvature of a fixed probe can recover. There is also a regime of genuine pathwise collapse. In that regime a sequence of margin problems, starting with the **frequency exponents** of the training examples, gives the decay of every nonzero Hessian and Gauss–Newton eigenvalue. A direction that falls below the linearized threshold can take much less time to relearn than that calculation suggests.

In RL the relevant linear map transports a residual **through the whole window**. We give exact tests, including target drift, and bounds available before training. Then we design a regularized update and solve a feedback problem for it. For Boltzmann expected backups with $m$ actions the sharp discount boundary for uniform exponential stability is $1/C_m$, where
$$
2C_m\tanh(C_m-\tfrac12\log(m-1))=2,\qquad C_m>1.
$$
At equality even a full-rank critic can have a residual of order $K^{-1/2}$ after $K$ steps. Above it, a two-state example has several self-consistent values. We compute the least uniform exploration needed for a global nonexpansion guarantee in this family. These results concern the stated policy feedback and prediction objective. They do not equate small TD residual with optimal control.

The starting point is [Prakash et al., Definitions 4.4–4.5 and Lemmas 4.6–4.7](https://arxiv.org/pdf/2509.22335v3#page=5). Their [discussion](https://arxiv.org/pdf/2509.22335v3#page=9) distinguishes the empirical causal claim and the open RL extension. We keep three diagnostics separate. They are threshold rank (number above or at a scale), entropy effective rank (exponential of the entropy of normalized singular values), and the dimension of the subspace on which a finite update contracts. Strictly decreasing derivatives are inappropriate for an integer rank. Its changes occur at crossings.

## 1. A fast direction can return

For squared loss with a frozen whitened Jacobian $B$, residuals evolve by $(I-\eta BB^\top)^K$. At attenuation $\gamma\in(0,1)$ and $\eta>0$, the exact fast interval is
$$
(1-\gamma^{1/K})/\eta\le\lambda\le(1+\gamma^{1/K})/\eta.
$$
Under the printed step-size condition $\eta\lambda_{\max}\le1$ in [Assumption C.2](https://arxiv.org/pdf/2509.22335v3#page=17), the paper's lower cutoff describes the same fast modes. Its necessary slow-projection inequality still holds at unrestricted step sizes, where overshoot can invalidate the interpretation of large eigenvalues as fast. Even perfect alignment need not imply small loss in absolute units.

Take the scalar network $f(w)=w^2$, with loss $(f-y)^2/2$. This is also a two-layer tied scalar map on a positive ReLU gate. The exact Hessian is $6w^2-2y$, the GGN is $4w^2$, and an SGD step at $\eta=1/4$ gives $w'=w+(y-w^2)w/2$. Use $K=2,\gamma=25/64$. The lower threshold is $3/2$, the upper $13/2$. Start at $1/2$. Across tasks draw labels supported on $[99/100,101/100]$, possibly with changing laws. Probe labels or their means may vary in the same interval. Initially even the absolute Hessian and the GGN are both below threshold. After the first update $0.68<w'<0.70$. After the second $0.84<w''<0.89$, by bounding the positive product in the update (or by monotonicity in $w,y$ there). Both curvatures now lie strictly in the fast interval. This refutes monotone decay even in expectation and with the same probe.

The time reversal in curvature can also happen in a saturating model. For the sigmoid used below, move a large positive logit down by fitting label zero. Each step with sufficiently small positive length increases both the old label-one GGN and the old label-one Hessian as long as the logit stays above $\log 3$. Hence an explanation of monotonicity needs information about the training stream.

## 2. A pathwise collapse law for nonlinear SGD

Consider a finite collection of nonzero signed inputs $x_i\in\mathbb R^d$, with $x_i^\top x_j\ge0$. A binary label zero on a raw input is represented by negating that input and using label one. Write $z_i=x_i^\top\theta$ and $\sigma(z)=1/(1+e^{-z})$. This is a finite nonlinear model, also a two-key softmax gate with values one and zero. It has moving derivatives. For nonnegative bounded sample weights $b_{in}$ the actual squared-loss updates are
$$
\theta_{n+1}=\theta_n+\eta\sum_i b_{in} x_i\phi(z_{in}),\qquad
\phi(z)=\sigma(z)(1-\sigma(z))^2
       =e^{-2z}(1+e^{-z})^{-3}.
$$
Weights can encode single examples, minibatches, task strengths and replay. Group the updates into tasks of any fixed length $K$. We impose the following law on the realized path, with no discrepancy rate.
$$
B_i(n)=\sum_{0\le j<n} b_{ij}\sim p_i n^{a_i},\qquad p_i>0,\quad 0<a_i\le1. \tag{1}
$$
For example, if the sums of the conditional means have these equivalents almost surely, then (1) holds almost surely. Indeed, for a row let $A_n$ be the predictable cumulative mean to step $n$ exclusive. The centered increments divided by $1+A_{n+1}$ are martingale differences. The sum of their conditional variances is at most the weight bound times $\sum (A_{n+1}-A_n)/(1+A_{n+1})^2$, where the sum is at most one, by decreasing-function integration. Martingale convergence and Kronecker's lemma give the assertion. This allows feedback in sampling, periodic task changes, and independent task draws with rare-type probabilities proportional to $n^{a_i-1}$ (use task indices with a corresponding change of constants). No independence between rows is needed.

**Monotonicity.** Fix diagnostic weights $c_i>0$. The GGN and Hessian for the diagnostic loss are sums of $c_i x_i x_i^\top$ times, respectively,
$$
g(z)=s^2(1-s)^2,\qquad h(z)=s(3s-1)(1-s)^2,\qquad s=\sigma(z).
$$
All logits are nondecreasing. From $z\ge\log 3$ onwards both functions are positive and decreasing. Indeed $dh/ds=(1-s)(-12s^2+9s-1)$ there and $dg/ds=2s(1-s)(1-2s)$. All logits eventually enter that region. In fact with $v_i=e^{2z_i}$,
$$
v_i(n+1)-v_i(n)\ge 2\eta\|x_i\|^2(1+e^{-z_i(0)})^{-3} b_{in}
$$
by $e^u\ge1+u$. Thus $e^{-2z_i}=O(n^{-a_i})$. From entry, both matrices decrease in Loewner order and every positive threshold rank eventually vanishes. This holds from the beginning for warm starts in that region, at any fixed step size. For the GGN the same nonzero eigenvalues occur on the example side by the singular value decomposition. Matrix order on that side is not required.

The assertion concerns a common probe or a common population objective sampled by SGD. With arbitrary changing task weights, even a fixed positive curvature can be rescaled across a threshold. Bounded task weights still give eventual collapse. Under a uniform positive lower bound as well, all the eigenvalue orders below transfer by comparison. Converging positive weights preserve the formulas with their limits. Exact monotonicity also holds across changing tasks whenever the weighted scalar coefficients themselves are nonincreasing.

### 2.1 The sequence of margin problems

Write $L_1(t)=\log t$, $L_{j+1}(t)=\log L_j(t)$ for sufficiently large $t$. Starting with the original rows, compute
$$
w_1=\arg\min_w \tfrac12\|w\|^2\quad\text{subject to}\quad x_i^\top w\ge a_i.
$$
Keep the active rows admitting positive weight in **some** nonnegative dual representation of $w_1$ on the active set. Call these the strong rows of this level. Project the other active rows onto the orthogonal complement of the strong span, discarding all slack rows. If any projected rows remain, solve the same problem in that complement with all right sides one, and continue. Embed $w_j$ in the original space. The procedure terminates in $J\le d$ levels.

**Trajectory theorem.** For some finite vector $b$,
$$
2\theta_n=\sum_{j=1}^J w_j L_j(n)+b+o(1). \tag{2}
$$
In particular this gives multiplicative constants even for degeneracies. A component of $b$ outside the strong spans can depend on the whole path. This result uses a nonnegative Gram for the initial SGD, with arbitrary Gram signs allowed after projection.

The margin mechanism and iterated logarithms have precedents. Compare [Soudry et al., Theorem 13](https://www.jmlr.org/papers/volume19/18-188/18-188.pdf#page=26) for batch GD with a bounded remainder and [Nacson et al., Theorem 2](https://proceedings.mlr.press/v89/nacson19a/nacson19a.pdf#page=5) for SGD on almost all data under their sampling assumptions. We need a pathwise version with unequal visit powers, slowly converging empirical frequencies, and a convergent remainder. Here is a proof.

**Step A. Synchronizing the rows.** Use a separate continuous clock $u$ for each row. On the interval $[B_i(j),B_i(j+1))$ set $f_i(u)=2\eta\phi(z_{ij})$, skipping empty intervals. Then $2\theta_n=2\theta_0+\sum_i x_i\int_0^{B_i(n)} f_i(u)\,du$. For $u$ large, $f_i(u)=O(1/u)$ by the self-increment estimate. Define
$$
U(t)=2\theta_0+\sum_i x_i\int_0^{p_i t^{a_i}} f_i(u)\,du .
$$
Changing the integration limit by relative $o(1)$ costs $o(1)$. Hence $U(n)-2\theta_n=o(1)$ and $U(t')-U(t)=o(1)$ if $t'/t\to1$ and $t\to\infty$. The index $j$ at clock reading $p_i t^{a_i}$ satisfies $j/t\to1$ by the two bracketing bounds in (1). Thus $2z_{ij}=x_i^\top U(t)+o(1)$, including across long gaps in individual rows. With $s=\log t$, $v(s)=U(e^s)$ is locally absolutely continuous on the tail and satisfies almost everywhere
$$
v'(s)=\sum_i k_i(s)x_i e^{a_i s-x_i^\top v(s)},\qquad
k_i(s)\longrightarrow k_i=2\eta p_i a_i>0. \tag{3}
$$
Here and below coefficient limits may ignore a null set. The exponentials are bounded by the self-increment estimate. There is no accumulated additive time-change error in (3). We have changed paths by $o(1)$ and obtained an exact equation with multiplicative coefficients.

**Step B. One level of (3).** Use any finite strictly separable rows, positive right sides and converging positive coefficients, with the exponentials bounded. Initial separability follows by summing the input rows. Let $w$ be the minimum-norm feasible vector, $A$ its active set and $S$ the strong rows. By the finite convex quadratic optimality conditions, $w=\sum_{i\in S}\lambda_i x_i$ with all $\lambda_i>0$, averaging representations if necessary. Write $D=\operatorname{span}\{x_i:i\in S\}$ and $P$ for projection onto $D^\perp$. If $R=A\setminus S$ is nonempty, $y_i=P x_i$ for $i\in R$ are strictly separable. Otherwise zero lies in their convex hull by strict separation, giving a nonzero nonnegative combination of weak rows in $D$. Adding a small positive multiple of that combination to the representation and compensating on $S$ contradicts maximality. In particular $D$ has positive dimension and every recursive call reduces the ambient dimension.

Set $h=v-sw$. Consider
$$
F(h)=w^\top h+\sum_{i\in A} k_i e^{-x_i^\top h}.
$$
On $D$ the strong part $F_S$ (including the linear term) is strictly convex and coercive. It is a sum of $\lambda_i u+k_i e^{-u}$ with $u=x_i^\top h$, each bounded below and divergent at either end, and the rows span $D$. Write $d$ for its unique minimizer on $D$. Then $\inf F=F_S(d)$, by sending the weak logits to infinity along a separator in $D^\perp$.

First $h=o(s)$. Along the path the active coefficient errors in $h'=-\nabla F(h)+\text{errors}$ are $o(1)$ by bounded exponentials. In the radial derivative $h^\top h'$, convexity bounds the main term by $F(0)-\inf F$. A slack term is bounded above by
$$
k_i(s)e^{-(x_i^\top w-a_i)s}\sup_{u\in\mathbb R}ue^{-u},
$$
since the supremum is $1/e$. Thus $(\|h\|^2/2)'\le C+o(1)\|h\|$. For any $\epsilon>0$ start late enough to bound the final coefficient by $\epsilon$. At a running maximum $M$ of $\|h\|$ up to time $s$ this gives $M^2\le C_\epsilon+2Cs+2\epsilon s M$. Divide by $s^2$ and let $\epsilon$ decrease to zero. All slack terms in $h'$ now decay exponentially.

Next $F(h)\to\inf F$. Along any sequence tending to infinity with $\nabla F(h)\to0$, projection onto a separator forces every weak exponential to vanish. The strong gradient therefore tends to zero. On $D$, directions with norm one from $d$ have strictly positive outward derivative at any fixed radius, uniformly by compactness, and the radial derivative is nondecreasing beyond. So $(I-P)h\to d$ on this sequence. This proves that on the path above any positive gap from the infimum, the gradient norm is eventually bounded away from zero. There $F'\le-\|\nabla F\|^2+o(1)\|\nabla F\|$ is eventually bounded above by a strictly negative constant. Absolute continuity gives entry below every such level and excludes subsequent upward crossings. Thus $(I-P)h\to d$ on the whole path and the weak exponentials vanish.

**Step C. Restarting at a logarithmic scale.** The projected equation for $P h$ contains the weak terms plus an exponentially small slack vector $r(s)$. Set $g(s)=P h(s)+\int_s^\infty r(u)\,du$. The correction tends to zero and cancels the slack derivative. If there are no weak rows, $g$ is constant. Otherwise
$$
g'=\sum_{i\in R}\ell_i(s)y_i e^{-y_i^\top g},
\qquad \ell_i(s)\to \ell_i=k_i e^{-x_i^\top d}>0.
$$
The new Gram need not be nonnegative. To recover a bound let $E(g)=\sum_{i\in R}\ell_i e^{-y_i^\top g}$. Strict separation and finiteness give $cE\le\|\nabla E\|\le C E$ for positive constants. Since $g'=-\nabla E+o(E)$, eventually $E'\le-c^2 E^2/2$. Integration gives $E=O(1/s)$. Passing to $\log s$ gives exactly (3) with unit right sides and bounded exponentials. Induction now proves (2), including convergence of the remainder. Each strong constant is specified by the corresponding $d$. The terminal complement constant includes earlier motion.

### 2.2 From the trajectory to the individual eigenvalues

Set $\mu_{ij}=x_i^\top w_j$ and define
$$
r_i(n)=\exp\left(-\sum_{j=1}^J\mu_{ij} L_j(n)\right).
$$
The first power is $n^{-\mu_{i1}}$ with $\mu_{i1}\ge a_i>0$. Later powers of iterated logs can have either sign. The GGN row multiplier including the probe weight is $(1+o(1))c_i e^{-x_i^\top b} r_i(n)$ and the Hessian one is asymptotically twice that. The following rule gives **all** positive eigenvalues, in decreasing order.

Group identical exponent tuples and visit them in lexicographic order. For each group, project its rows onto the complement of the span of all preceding groups, obtaining $\tilde x_i$. Emit the positive eigenvalues of
$$
\sum_{i\ \mathrm{in\ group}} c_i e^{-x_i^\top b}\tilde x_i\tilde x_i^\top
$$
times the group's common $r_i(n)$, with relative $o(1)$ errors, and double these equivalents for the Hessian. Fill the rest with exact zeros.

To prove the rule, split off the entire preceding span for any given group. If nonempty, its leading principal block $A$ dominates a constant times the preceding scale on that span by finite spanning. Both the cross block $B$ and the new diagonal block $D_0$ have norm $O(r_i)$. Block elimination gives a congruence to $\operatorname{diag}(A,D_0-B^\top A^{-1}B)$ by a map $I+o(1)$ because $\|A^{-1}B\|=o(1)$. Its singular values tend uniformly to one, so min–max changes each eigenvalue of these positive semidefinite matrices by relative $o(1)$ (and preserves zeros). The Schur correction is $o(r_i)$. Division of the second block by $r_i$ yields the displayed limit. With empty preceding span the same limit is direct. The count equals each successive span increment.

For an eigenvalue equivalent $A_0 r_i(n)$ with $A_0>0$, the first late crossing below $\epsilon$ is asymptotic as $\epsilon\downarrow0$ to the large solution of $A_0 r_i(t)=\epsilon$. Indeed dilating $t$ by $1\pm c$ for $0<c<1$ changes the equivalent by a limiting factor $(1\pm c)^{-\mu_{i1}}$, bracketing the crossing. The same reasoning applies at task boundaries after rescaling time. For growing adaptation budget $K_n$, a frozen GGN mode is fast eventually if $\liminf \eta K_n A_0 r_i(n)>-\log\gamma$, and slow if the limsup is strictly less. This follows from the exact interval and $\lambda\to0$.

For example take $x_1=(1,0), x_2=(1,1)$ with unit visit powers. Then $w_1=(1,0)$ and $w_2=(0,1)$. The scales are $1/n$ and $1/(n\log n)$. With visit powers $a_1=1,a_2<1$ the second row is slack. Both scales are now $1/n$, because its second coordinate converges to a finite limit. With $x_2=(u,1)$, $u>1$, and unit powers the second scale is $n^{-u}$. If all active rows are independent and strong, put them into a row matrix $X_A$. Then for $i\in A$,
$$
e^{-x_i^\top b}=\frac{[(X_A X_A^\top)^{-1} a_A]_i}{2\eta p_i a_i},
$$
by the strong gradient equation. The erasure of threshold rank need not affect normalized entropy rank much. Orthogonal equal-norm rows visited with identical weights from equal logits keep a flat spectrum on their span while its scale disappears.

### 2.3 Actual nonlinear adaptation

Reverse the target on one signed input $x_i$ to zero, training on it alone from time $n$ with the same fixed $\eta$. Count steps to any fixed finite logit threshold $z_*$ from above, equivalently a fixed loss threshold in $(0,1/2)$. With $a=\eta\|x_i\|^2$ the logit step is $z'=z-a\sigma(z)^2(1-\sigma(z))$. Then
$$
T_n\sim\frac{e^{z_i(n)}}{a}\sim\frac{e^{x_i^\top b/2}}{a\sqrt{r_i(n)}} .
$$
Indeed $e^z-e^{z'}\to a$ as $z\to\infty$ by the derivative of the exponential at zero. Above an arbitrarily large fixed threshold the decrement is within any prescribed small relative error of $a$. Below that threshold and above $z_*$ the logit decrement has a positive minimum by compactness. Telescoping proves the formula. The one-row GGN is of order $r_i(n)$, so a frozen predictor would give a budget of order $1/r_i(n)$ for fixed relative attenuation. Both budgets diverge. The discrepancy comes entirely from the change in the derivative along the adaptation path.

## 3. A window test for bootstrapped semi-gradients

Work on a finite set of state-action coordinates. Let $q_k=F(\theta_k)$, $J_k=F'(\theta_k)$ (the chosen update derivative at a kink), $D_k$ a diagonal matrix of nonnegative weights, and
$$
\delta_k=q_k-T_k(q_k),\qquad
\Delta\theta_k=-\eta_k M_k J_k^\top D_k\delta_k+e_k .
$$
The step stops the target gradient. A positive definite preconditioner is allowed, as are singular update restrictions. $D_k$ can be the occupancy of the current policy, its importance-weighted version, a replay distribution or a sample mask. For instance
$$
T_k(q)(s,a)=r_k(s,a)+\beta\sum_{s'}P_k(s'|s,a)
  \sum_{a'}\pi_k(a'|s',q)q(s',a'),\qquad 0\le\beta<1 .
$$
The dependence on the current critic inside the policy is included. Additional actor state, lagged networks and external model information are held fixed inside a step and can change with the entire history between steps. More generally $T_k$ can be any target map. The term $e_k$ includes sample innovation, auxiliary updates and constraint corrections. No independence is needed in the pathwise test.

Let $\bar J_k$ transport the actual parameter increment to the prediction increment, and $\bar A_k$ transport the latter through $I-T_k$ **at fixed index**. Use segment averages of derivatives for smooth maps or exact divided differences. For a nonzero increment $v$ with output change $u$, $uv^\top/\|v\|^2$ is always a possible secant. For zero increments choose a local derivative when available. Specify the choice when reporting spectra. At a kink a secant need not equal the update derivative. The following identities are exact:
$$
\begin{aligned}
R_k&=I-\eta_k\bar A_k\bar J_k M_k J_k^\top D_k,\\
b_k&=\bar A_k\bar J_k e_k+
            T_k(q_{k+1})-T_{k+1}(q_{k+1}),\\
\delta_{k+1}&=R_k\delta_k+b_k. \tag{4}
\end{aligned}
$$
They follow by adding and subtracting the old target at the new prediction. In particular one cannot use the derivative of the frozen-policy target in place of the derivative of the full feedback map and discard the difference. The occupancy is evaluated at the actual iterate. These operators act on the residual along a single trajectory. Differentiating the trajectory with respect to its initial state would be a different operation.

### 3.1 Exact projection and drift

Write $\Phi_{j:i}=R_{j-1}\cdots R_i$ with empty product $I$. For initial metric factor $W_0$ invertible, arbitrary terminal factor $W_K$, and $x=W_0\delta_0$, put
$$
L=W_K\Phi_{K:0}W_0^{-1},\qquad
b=W_K\sum_{i=0}^{K-1}\Phi_{K:i+1}b_i.
$$
We may start with identity and end with the square root of an endogenous occupancy, including zeros. For certification of all coordinates choose a full-support terminal metric. In a compact positive-singular-value decomposition $L=\sum_j s_j u_j v_j^\top$, set $x_j=v_j^\top x$, $b_j^*=u_j^\top b$ and $b_\perp$ the component outside the range. The exact condition for terminal half squared weighted residual at most $\upsilon$ is
$$
\|b_\perp\|^2+\sum_j s_j^2(x_j+b_j^*/s_j)^2\le2\upsilon . \tag{5}
$$
This follows from unrolling (4) and Pythagoras. The slow subspace is spanned by the right vectors with $s_j>\gamma$ and fast is the entire complement, including the kernel. If $P_S,P_F$ are these projectors and $r=\sqrt{2\upsilon}$, success requires
$$
\gamma\|P_S x\|\le r+\|b\|,\qquad
\|P_F x\|^2\ge \|x\|^2-(r+\|b\|)^2/\gamma^2 .
$$
Use (5) to retain cancellations. Arbitrary drift rules out a universal positive alignment constant. Already with a constant prediction and a one-state self-loop, changing the reward can set the terminal residual arbitrarily. In the supervised frozen case, (5) gives the exact interval in Section 1. Eigenvalues of a single semi-gradient matrix can mislead even without drift. With $F=I$, $M=I$, $\eta D=I$, both states going to state one and discount $4/5$, one step transports by $(4/5)P$. Its spectral radius is $4/5$ and it expands the first basis vector to norm $4\sqrt2/5$. Uniform replay is allowed. Even the $K$-step norm is $\sqrt2(4/5)^K$.

Here are two ways to make the result prospective.

* For specified linear factors, allow block disturbances $b_i=\bar b_i+E_i z_i$ with joint energy $\sum\|z_i\|^2\le\rho^2$. Form $y=Lx+\bar b$ using the nominal shifts, and $B$ by concatenating $W_K\Phi_{K:i+1}E_i$. The maximum and minimum terminal norms are respectively
$$
\max_{\|u\|\le1}(u^\top y+\rho\|B^\top u\|),\qquad
\max_{\|u\|\le1}(u^\top y-\rho\|B^\top u\|). \tag{6}
$$
The first follows by duality of the norm. For the second every support expression is a lower bound. If the closest point of $y+B\{z:\|z\|\le\rho\}$ is nonzero, take its unit direction and use the variational inequality for projection onto a convex set. For zero take $u=0$. Thus $BB^\top$ measures the directions in which drift can change the verdict. Exact extrema require the whole energy ball to be admissible. An enclosing ball gives safe bounds even for correlated changes.
* For nonlinear feedback use nominal factors $R_i^0,b_i^0$ and certified error bounds $\|R_i-R_i^0\|\le d_i,\ \|b_i-b_i^0\|\le f_i$ in Euclidean operator and vector norm. From the known initial residual compute $\hat\delta_{i+1}=R_i^0\hat\delta_i+b_i^0$ and
$$
a_0=0,\qquad a_{i+1}=(\|R_i^0\|+d_i)a_i+d_i\|\hat\delta_i\|+f_i .
$$
Subtracting the two recursions gives $\|\delta_i-\hat\delta_i\|\le a_i$ by induction. Use (5) on the nominal path with terminal radius increased by $\|W_K\|a_K$ for necessity, decreased by it for sufficiency (a negative sufficient radius certifies nothing). Here the terminal metric is specified in advance or its change must be budgeted as another factor. To obtain the bounds one can certify suprema on reachable tubes. For example start with a parameter ball of radius zero about $\theta_0$ and increase its radius by $\eta_i\sup\|M_i\|\sup\|J_i\|\sup\|D_i\|(\|\hat\delta_i\|+a_i)+\sup\|e_i\|$. The update derivative and weights use the old ball. Segment derivatives use the enlarged ball and a convex prediction enclosure. A Jacobian with Lipschitz constant $H$ differs from the center value by at most $H$ times the radius, also after averaging. Bound a product difference by telescoping one changed factor at a time, using upper norms for the others. Include every allowable actor and environment update in the target-drift supremum. This scheme can be loose. It has no dependence on a future realized residual.

For example with a linear readout and constant reward, fixed $J=M=D=I$ in matching dimensions, $\eta=1$ and a constant linear target derivative perturbed in operator norm by at most $d$ at every input, use $d_i=d$ and $f_i=0$ if the target map is unchanged between steps. A nominal norm $\lambda$ gives the upper bound $(\lambda+d)^K\|\delta_0\|$. Below we obtain a sharp nonlinear alternative which needs neither local tubes nor knowledge of the future factors.

## 4. Repairing the directions the update needs

The [L2-ER algorithm](https://arxiv.org/pdf/2509.22335v3#page=27) uses weight decay and a periodic effective-rank reward on activations. Entropy of a normalized spectrum is blind to scale. Even maximal feature entropy for a square readout design $\epsilon I$ leaves the output Gram $\epsilon^2 I$. With $\beta=0$ and unit update length on that Gram, finite-window attenuation tends to one. A weight norm upper bound alone allows this example too. This is a limit on the diagnostic as a certificate, with no implication of failure on the paper's experiments.

Here is an explicit alternative. We allow a linear readout on an arbitrary nonlinear feature proposal $H$ with one row per state-action pair, and auxiliary feature columns $Z$ on those coordinates. The latter can be represented by a finite lookup layer. The construction uses model-wide linear algebra. Choose a subspace $U$ of desired prediction increments, orthogonal projector $\Pi$, and a scale $\sigma_0>0$. Require every $u\in U$ to admit a readout increment $v$ with
$$
[H\ Z]v=u,\qquad \|v\|\le\|u\|/\sigma_0.
$$
For $A=[H\ Z]$ this is equivalent to $AA^\top\succeq\sigma_0^2\Pi$. Indeed take the support functions of the image of the unit ball and of the radius-$\sigma_0$ ball in $U$. Dominance of support functions is equivalent to containment by separation. In particular $U$ can be smaller than the ambient space.

**Minimum repair.** Set $D_*=\sigma_0^2\Pi-HH^\top$. Use
$$
ZZ^\top=(D_*)_+ ,
$$
the positive spectral part, with exactly as many columns as positive eigenvalues. This simultaneously minimizes the number of added channels and squared Frobenius cost $\|Z\|_F^2$ with $H$ fixed. A feasible $ZZ^\top$ must dominate $D_*$ on its positive eigenspace and is positive semidefinite everywhere. Restriction gives the rank lower bound, and tracing in an eigenbasis gives the cost lower bound. Equality in trace forces the matrix to vanish on the complementary subspace (zero quadratic form for a positive matrix), and forces zero trace excess in the positive block, hence this unique added Gram. The comparison class matters. We do not optimize over changes to $H$ or over other architectures.

Include the current $q$ in $U$ when replacing the features, and re-encode it by $A^\dagger q$ after the repair. For a fixed design already representing $q$ this is unnecessary. Choose the other required directions to include the coordinate axes selected for this step. On these coordinates take $0\le\lambda_{ki}\le1$, zero elsewhere, and $L_k=\operatorname{diag}(\lambda_{ki})$. The semi-gradient step in the readout is
$$
\Delta v=-A^\top(AA^\top)^\dagger L_k\delta_k .
$$
It has norm at most $\|L_k\delta_k\|/\sigma_0$ by minimality of the pseudoinverse solution. It is the minimum-norm preconditioned step $-(A^\top A)^\dagger A^\top L_k\delta_k$ by SVD, and it gives exactly
$$
q_{k+1}=q_k-L_k\delta_k . \tag{7}
$$
Thus occupancy can enter directly as step weights, or can select updates with positive weights corrected by importance factors where samples exist. Expected full updates use all targets. A sampled target instead adds a prediction disturbance. If $U$ is the whole space, the frozen squared-error readout GGN has all its example-side eigenvalues at least $\sigma_0^2\min_i D_{ki}$ after weighting by $D_k$. For a partial repair it is the ability to move in the indicated directions that is guaranteed. An unrepaired rank-deficient $H$ can already suffice in some windows. There is no inference that all hidden Hessians stay full rank. This construction extends the preconditioning idea of [Gauss–Newton TD](https://arxiv.org/pdf/2302.13087#page=1) by imposing an explicit interpolation budget and analyzing the resulting feedback law.

For later use let $\omega$ be an increasing continuous modulus, $\omega(0)=0$, with $\|T_k(q)-T_k(p)\|_\infty\le\beta\omega(\|q-p\|_\infty)$. For synchronous $L_k=\alpha I$, $0<\alpha\le1$, add a prediction error $e$ to (7) of norm at most $\epsilon_k$ in sup norm. Let $\nu_k$ bound the target-map change at the new point and put $r_k=\|\delta_k\|_\infty$. Direct subtraction gives
$$
r_{k+1}\le (1-\alpha)r_k+\epsilon_k+\beta\omega(\alpha r_k+\epsilon_k)+\nu_k. \tag{8}
$$
For a fixed point $q_k^*$ of the current map, the tracking error $t_k=\|q_k-q_k^*\|_\infty$ satisfies
$$
t_{k+1}\le(1-\alpha)t_k+\alpha\beta\omega(t_k)+\epsilon_k+\|q_{k+1}^*-q_k^*\|_\infty.
$$
These estimates already include change of the policy caused by changing $q$. With $W$ the square root of a probability occupancy, $\|W\delta\|_2\le\|\delta\|_\infty$, so a bound at most $\sqrt{2\upsilon}$ suffices in the test of Section 3.

For asynchronous steps suppose $\beta\omega(t)\le t$, a window of $B$ steps begins at error $t$, and every coordinate has $1-\prod_k(1-\lambda_{ki})\ge\zeta>0$ over the window. For a fixed map, exact steps and a common fixed point, the errors never increase in sup norm. Unroll each coordinate's convex averages using target errors bounded by $\beta\omega(t)$. The window ends at error at most
$$
(1-\zeta)t+\zeta\beta\omega(t). \tag{9}
$$
For changing maps and errors add the sum of prediction errors and fixed-point moves over the window. To see this, let $d_j$ be that partial sum before step $j$. The sup error is at most $t+d_j$. For a subadditive modulus as below, the target error is at most $\beta\omega(t)+d_j$. Subtract $d_j$ in each coordinate bound and repeat the argument. It suffices that the coverage inequality hold along the realized path. Even singular per-step Grams can be used with coordinate repairs. Zero coverage cannot generally suffice, as an unvisited independent self-loop with arbitrary initial error shows.

For example, if at each step the conditional probability that a given coordinate receives weight at least $\zeta$ is at least $p>0$, the probability of any coverage failure in $N$ specified disjoint windows is at most $N d_q(1-p)^B$ for $d_q$ coordinates by iterated conditioning and a union bound. With generative access, conditional on a selected coordinate and the past, use $l$ independent target samples of range length at most $R$ there. Over $K$ steps with at most $d_q$ batches each, Hoeffding and a union bound give simultaneous prediction errors at most $R\sqrt{\log(2K d_q/\xi)/(2l)}$ except with probability $\xi\in(0,1)$. This illustration needs bounded sample ranges and the stated conditional sampling. A moving-policy single trajectory is not automatically such a sampler.

## 5. A sharp limit imposed by Boltzmann feedback

We now solve the modulus problem in (8)–(9) for a nonlinear endogenous policy. With $m\ge2$ actions, let $g(q)=\sum_i q_i e^{q_i}/\sum_i e^{q_i}$, the expected value under the unit-inverse-temperature Boltzmann policy. Use $T(q)=r+\beta P g(q)$ with $g$ applied state by state, arbitrary stochastic transition rows and finite rewards. This is unregularized policy evaluation at the policy selected by $q$ itself. There is no entropy bonus in the reward. Known pathologies and alternatives include [Asadi and Littman](https://proceedings.mlr.press/v70/asadi17a/asadi17a.pdf#page=2), [Song et al.](https://proceedings.mlr.press/v97/song19c/song19c.pdf) and [Pan et al.](https://www.ijcai.org/proceedings/2020/0276.pdf). We keep the original expectation and ask for the exact worst case.

### 5.1 The finite-radius modulus

Define
$$
p(z)=\frac{e^z}{e^z+m-1},\qquad
h(z)=2p(z)-1+2z p(z)(1-p(z)).
$$
Let $z_m$ be the unique solution above $\log(m-1)$ of $z(2p(z)-1)=2$. For $t>0$ the exact sup-norm modulus is
$$
\omega_m(t)=\sup_{\|q'-q\|_\infty\le t}|g(q')-g(q)|
  =\frac12\max_{d\in\mathbb R}\int_{d-t}^{d+t}h(z)\,dz. \tag{10}
$$
It is increasing, subadditive, and strictly concave on the positive half-line, with $\omega_m(0)=0$. Its sharp Lipschitz constant is
$$
C_m=h(z_m)=z_m/2>1,\qquad
\omega_m(t)=C_m t-c_m t^3+o(t^3),\qquad c_m=-h''(z_m)/6>0 .
$$
For any fixed inverse temperature $\kappa>0$ replace the modulus by $\omega_m(\kappa t)/\kappa$. Thus this global slope is independent of positive temperature. The case of the uniform policy is separate.

**Proof.** Interchange the two endpoints if needed to maximize a signed increase. Holding all but one input fixed, the sign of the derivative in that coordinate $v$ is the sign of $1+v-g$. Multiplication by the denominator gives $e^v+\sum_{j\ne i}(1+v-q_j)e^{q_j}$, strictly increasing. A maximum in the coordinate occurs at an endpoint. Thus an optimum over the box at a fixed $q$ is attained by changing a subset by $+t$, and the rest by $-t$.

Let $p$ be the initial mass on the increasing subset, and $p'$ its mass after the change. For a nontrivial split the log odds increase by $2t$. Conditional probabilities within each side are unchanged. If $d_0$ is the difference of their old conditional means, the gain is
$$
t(2p'-1)+(p'-p)d_0,\qquad
d_0\le\log\frac{p}{1-p}+\log(m-1). \tag{11}
$$
Indeed the means differ by log odds minus the first conditional entropy plus the second. Since $p'>p$, the largest gain for that mass is achieved with one increasing coordinate and the rest equal. The conditional mean bound is then an equality. This reduces the path to a high-designated coordinate and $m-1$ identical others, with initial gap $d-t$ and final gap $d+t$. Its directional derivative for a unit increase of the first and unit decrease of the others is $h$ at the current gap, proving (10) once the gain beats the trivial gain $t$.

In fact $h(z)>1$ iff $z p(z)>1$. On that interval,
$$
h'(z)=2p(z)(1-p(z))(2-z(2p(z)-1)).
$$
Thus $h$ increases then decreases with just one maximum there, at $z_m$. The root condition gives $h(z_m)=z_m/2$, $z_m>2$, and $h''(z_m)<0$. The two tails of $h$ tend to $-1$ and $1$ respectively. For each length $2t$ there is a unique interval of that length cut out by a superlevel set at height $\lambda(t)\in(1,C_m)$. Its length varies continuously and strictly from zero to infinity as the level decreases. It maximizes the integral, since the integrand is larger on it than off it, and beats $t$ after division by two. Its endpoints have equal height and nonzero derivatives for $t>0$. Differentiating (10) therefore gives $\omega_m'(t)=\lambda(t)$, strictly decreasing. Subadditivity also follows by splitting the segment. As $t\downarrow0$ the center is $z_m+O(t^2)$ by equality of endpoint heights, Taylor expansion and $h''(z_m)\ne0$. Integration about the maximum gives the claimed cubic coefficient. Finally $\omega_m(t)/t\to1$ at infinity by the derivative limit.

A short independent slope certificate is useful. Put $C=C_m$ and $b=m-1$, so $(C-1)e^{2C}=b(C+1)$. For $0<p<1$ set $y=p(C-1)/((1-p)(C+1))$. Then $\log(bp/(1-p))=2C+\log y$. Substitution gives
$$
C-\left[2p-1+2p(1-p)\log\frac{bp}{1-p}\right]
=\frac{(2Cp-C-1)^2}{C+1}+2p(1-p)(y-1-\log y).
$$
Both terms are nonnegative and vanish at $p=(C+1)/(2C)$. This way of proving the sharp slope requires no optimization over gap intervals.

### 5.2 What is attainable over a whole window

For synchronous (7) at step fraction $\alpha\in(0,1]$ the exact worst *pairwise* distance after $K$ steps with common, possibly time-varying MDPs and initial distance $t$ is the $K$-fold iterate of
$$
f(t)=(1-\alpha)t+\alpha\beta\omega_m(t).
$$
The upper bound follows by subtraction. For the matching construction take two states. The first action stays and all others switch states. Set $v=(1,-1,\ldots,-1)$ in action space. At the first state the two prediction rows are $a\pm tv/2$ with $a$ having first-to-other gap the maximizing center in (10), and at the second state interchange them. The differences in expected values are $\pm\omega_m(t)$. The next differences are precisely $\pm f(t)v$. The two runs have the same midpoint in each row after averaging over runs, with both states giving the same midpoint vector. A common reward row can set this next midpoint to any desired vector since it enters with coefficient $\alpha>0$. Prescribe in advance the maximizing centers along the scalar recursion. This achieves equality at every step. A bounded horizon uses finite rewards. The initial distance zero is immediate.

There is also a sharp **local differential** interpretation of the transported operator. At the symmetric center with gap $z_m$, the derivative of $T$ on the state-antisymmetric pattern $(v,-v)$ is multiplication by $\beta C_m$. Use the stay/switch transitions above or interchange them for $-\beta C_m$. Thus in the synchronous full-step residual transport $R=DT$ at a fixed point (take the derivative secant and exact interpolation), even a perfect readout need not make this pattern fast. One can realize the center by choosing $r=q-\beta P g(q)$. At the positive critical sign, the residual derivative $I-DT$ kills this pattern, so one must not infer the nonlinear residual rate from the local mode alone.

### 5.3 Fixed maps, moving targets and sharp critical rates

Suppose $\beta C_m\le1$. For every fixed MDP the value equation has one solution. Indeed, $\beta\omega_m(t)<t$ for $t>0$, and $T$ preserves a closed ball about zero of radius $\|r\|_\infty/(1-\beta)$. Existence follows by continuity and Brouwer, uniqueness by the strict inequality. Synchronous exact iterates of (7) converge by comparison with $f$ (a positive limiting distance would violate the strict inequality). Equation (9) gives the same conclusion under uniform window coverage. Below the boundary this gives geometric convergence, with sharp uniform synchronous pairwise rate $1-\alpha+\alpha\beta C_m$ by (10) and the construction above. At equality no smaller uniform geometric rate is possible. Here
$$
t-\beta\omega_m(t)\sim\beta c_m t^3 .
$$
The error of a stationary prediction is controlled even at criticality since $\|q-Tq\|_\infty\ge t-\beta\omega_m(t)$ for $t=\|q-q^*\|_\infty$, by the reverse triangle inequality. The same modulus controls fixed-point movement from a change in target map bounded at the old solution. Thus residual and map perturbations of size $\epsilon$ give $O(\epsilon^{1/3})$ value uncertainty at criticality.

For a fixed target map with exact full steps ($\nu_k=\epsilon_k=0$), the residual satisfies $r_{k+1}\le\beta\omega_m(r_k)$ by (8). At equality the worst rate from bounded starts is $O(K^{-1/2})$, also valid for tracking distance, and (9) gives it in covered windows. In fact iteration of an increasing positive map $u\mapsto u-a u^3+o(u^3)$ with $a>0$ converging to zero gives $u_k\sim(2ak)^{-1/2}$ by differencing reciprocal squares and taking averages. For fixed relaxed $\alpha>0$ the residual bound in (8) has cubic coefficient $\beta c_m\alpha^3$ and the distance bound has coefficient $\alpha\beta c_m$. With full steps and bounded additive budget $b$ on the right of $r_{k+1}\le\beta\omega_m(r_k)+b$, the limiting upper bound is the unique root of $u-\beta\omega_m(u)=b$, hence asymptotic to $(b/(\beta c_m))^{1/3}$ as $b\downarrow0$. This follows by monotone iteration since the gap increases from zero to infinity. One can take $b=(1+\beta C_m)\sup\epsilon_k+\sup\nu_k$.

**Static witnesses.** Use the two states above and choose a common reward row $a=(z_m,0,\ldots,0)$. Consider predictions $a+M\mathbf 1\pm Dv$ at the two states. Put
$$
G(D)=\tfrac12[g(a+Dv)+g(a-Dv)],\qquad
H(D)=\tfrac12[g(a+Dv)-g(a-Dv)] .
$$
Translation equivariance gives the exact full-step recursion
$$
M'=\beta(M+G(D)),\qquad D'=\pm\beta H(D).
$$
The plus sign uses the original transitions, the minus sign the interchanged transitions. Here $H$ is odd, $H(D)=C_mD-4c_mD^3+o(D^3)$ by integrating $h$ over the centered gap interval of radius $2D$, and $H(D)=O(1)$ as $D\to+\infty$ because both expected values grow as $D+O(1)$.

At $\beta C_m>1$, continuity gives a positive root $D=\beta H(D)$. Take $M=\beta G(D)/(1-\beta)$. With the positive sign we obtain at least three fixed points, using also $-D$ and zero with the respective means. With the negative sign there is a nontrivial two-cycle. This rules out a universal stability guarantee for the unmodified feedback above the threshold even with exact interpolation.

At equality and small $D_0>0$, the minus witness has alternating sign and $|D_k|\sim(8\beta c_m k)^{-1/2}$. The residual norm dominates $|D_{k+1}-D_k|$, so the full-step $K^{-1/2}$ bound is sharp on a single stationary instance. With the plus sign and $M=\beta G(D)/(1-\beta)$, the residual is $D-\beta H(D)\sim4\beta c_m D^3$ whereas distance from the fixed point is at least $D$. Adding the antisymmetric reward perturbation $\pm (D-\beta H(D))v$ at the two states makes this an exact solution. This proves sharpness of the cube-root sensitivity. For the negative witness, choose that perturbation with magnitude $D-\beta H(D)$ and alternating sign so the prediction flips exactly between $D$ and $-D$. Each map change has norm $2(D-\beta H(D))$, the mean stays fixed, and the residual norm is $2D$. This proves the cube-root order for moving targets as well. Even a single self-loop with all action predictions equal and common rewards alternating between $-c$ and $c$, with $c>0$, can sustain nonvanishing residuals. Start at $c/(1+\beta)$ with reward $-c$. Full exact steps alternate between the two signed values of that magnitude, with residual norm $2c/(1+\beta)$. All these examples use the feedback policy in the target. Full-step expected updates can use full-support replay or normalized positive occupancies. The resulting occupancy can change throughout training.

### 5.4 How much exploration removes the expansion?

Mix the Boltzmann policy with the uniform policy at weight $\rho\in[0,1]$, **including in the target**. Thus $g_\rho=(1-\rho)g+\rho\,\operatorname{mean}$. Its sharp global sup-norm Lipschitz constant is
$$
L_m(\rho)=1+\max\left(0,\max_{1\le j<m}
 [(1-\rho)(C_{j+1}-1)-2\rho j/m]\right). \tag{12}
$$
For $0<\beta<1$ the least $\rho$ making all these Bellman maps nonexpansive is
$$
\rho_*=\max_{1\le j<m}
 \frac{(C_{j+1}-1/\beta)_+}{C_{j+1}-1+2j/m}.
$$
If $\beta=0$ none is required. Strict discount contraction is equivalent to $\beta L_m(\rho)<1$ for a uniform bound strictly below one. Equality still gives convergence and uniqueness for fixed maps and exact synchronous (7). Above one there need not be uniqueness. The policy modification may change the value. The modified backup estimates the value of the mixed policy.

For the proof, the induced slope of a scalar map in sup norm is the supremum of directional derivatives on sign vectors by linear programming and segment integration. Consider $j$ minus signs, all others plus. The derivative of $g$ is $2p-1+2p(1-p)d_0$ by differentiating the conditional split, with $p$ the mass on plus signs. Bound $d_0$ by log odds plus $\log j$ as in (11). The supremum is $C_{j+1}$, approached by concentrating the plus mass on a single entry, using uniform minus mass and optimal odds. This is achieved in the limit with finite entries tending down on the unused plus positions. The uniform expectation adds derivative $1-2j/m$. The constant sign choices complete (12), and substitution gives $\rho_*$.

For the lower bound after bootstrapping, a deterministic transition can read any chosen row. If $\beta L_m(\rho)>1$, take a finite row $a$ and a sign vector $v$ with both signs and directional derivative greater than $1/\beta$. Let plus actions stay and minus actions switch. Repeat the symmetric construction with $g_\rho$. The odd difference $H(D)$ has slope greater than $1/\beta$ at zero and $|H(D)|\le D+\|a\|_\infty$. Thus a positive root exists just as before. At equality the Lipschitz inequality for $\beta g_\rho$ is strict for every distinct pair. Otherwise along their segment the signed scalar change would have to be affine with maximal slope at every point. Analyticity extends this equality along the entire line, contradicting $|g_\rho(a+t v)|\le\|a\|_\infty+|t|\|v\|_\infty$ since $1/\beta>1$. In finite dimensions the Bellman map then strictly decreases every positive distance. Existence follows by the same ball argument, and convergence follows by taking a convergent subsequence of the bounded orbit if its distance to the unique solution has a positive limit. Continuity and strict decrease contradict such a limit.

## 6. Scope

The first claim in the question admits a counterexample even with bounded stochastic labels. The positive trajectory result specifies a mechanism for collapse with compatible labels and different visitation powers. It does not assert that arbitrary nonlinear continual training has this geometry. Equations (4)–(6) apply beyond that mechanism. They distinguish endogenous change, explicit target drift and the initial residual's position relative to the finite-window singular vectors. Equations (7)–(12) give one attainable regularization and feedback theory. The minimum repair is relative to a specified interpolation tolerance and fixed feature proposal. The discount and exploration boundaries concern Boltzmann expected backups over all finite rewards and transition kernels. Neither a full-rank readout nor a small bootstrapped residual alone guarantees good behavior in every policy class.
