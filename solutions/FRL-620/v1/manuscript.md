# Local perturbations and global cost convergence for full-order LQG

A controller can be close to instability even on a bounded-cost set. Its state coordinates can diverge along a single similarity orbit. In continuous time it can also have poles escaping to infinity. These are distinct obstructions to using a local landscape theorem as a global convergence proof.

We give a direct policy-gradient method that allows arbitrarily small fixed perturbation radii in specified controller charts. It needs the controller matrices, the cost (with unstable queries rejected) and its ordinary first derivative. All accepted iterates stabilize. From any stabilizing initial controller the incumbent excess cost is at most $C e^{-\sigma N}$ after $N$ oracle operations. Here and throughout the result is for each fixed problem and initial cost bound. Our key step is to find neighborhoods with a linear convergence rate arbitrarily close to *every* optimal realization, including nonminimal ones. We identify where the constants enter. They can be very large. There is no assertion of polynomial dependence on dimension.

The method includes a change of controller state basis, short trial runs of ordinary gradient descent and an acceptance test. It does not require an initially minimal controller. It does require exact costs and gradients. Vanilla gradient descent from **every** stabilizing initialization is impossible, as is already clear from known suboptimal stationary points.

## 1. Problem, oracle and results

In discrete time write $x^+=Ax+Bu+w$, $y=Cx+v$, with controller
$$
 \xi^+=D\xi+Ey,\qquad u=G\xi .
$$
In continuous time the two left sides with superscript $+$ mean time derivatives, using the usual white-noise interpretation. Both states have dimension $n\ge1$. Inputs and measurements have dimensions $m,p\ge1$. We use real matrices, independent noises of positive definite intensities $W,V$, and stationary quadratic cost for $Q\succeq0,R\succ0$. We assume $(Q^{1/2},A)$ detectable. This includes positive definite state cost. We take the controllable and observable plant setting of the question. We always require **internal** stability. The controller is strictly proper, so in discrete time its action uses observations strictly before the current one.

For $K=(D,E,G)$ put
$$
 F=\begin{pmatrix}A&BG\\ EC&D\end{pmatrix},\quad
 L=\operatorname{diag}(I,E),\quad M=\operatorname{diag}(Q^{1/2},R^{1/2}G),
 \qquad H_K(z)=M(zI-F)^{-1}L\operatorname{diag}(W^{1/2},V^{1/2}).
 \tag{1}
$$
Write $J(K)=\|H_K\|_2^2$ if $F$ is stable, and $+\infty$ otherwise. The norm squares and sums the impulse response entries over positive integer lags, or integrates their squares over positive time. Stability means strictly inside the unit disk, or strictly in the left half-plane. This cost is rational and analytic on the open stabilizing set, by the finite Lyapunov equations. Denote the infimum over stabilizing full-order controllers by $J_*$.

Our oracle returns the extended cost and, on stabilizers when requested, the gradient in the entries of $D,E,G$. Rejecting a trial by a stability test is equivalent. The method never asks to run an unstable policy on a physical system. A stability test is a substantive assumption for evaluating proposals. No plant matrices, separation gains, lifts of the synthesis problem or higher derivatives are used by the algorithm.

**Theorem 1.** Fix any stabilizing $K_0$ and any radius $\rho>0$. The deterministic perturbed policy-gradient method in §2 returns stabilizing incumbents of nonincreasing cost. There exist $C<\infty$ and $\sigma>0$ such that
$$
  J(K_N)-J_*\le C e^{-\sigma N}.
 \tag{2}
$$
The constants may be taken uniform over starting controllers with a fixed finite bound on initial cost, for a fixed problem and radius. Thus $O(1+\log(1/\epsilon))$ oracle operations suffice for excess cost $\epsilon\in(0,1]$. Equation (18) below and the ensuing count give a non-asymptotic bound in terms of local descent and covering data. No regularity assumption on the optimal realization is needed.

Here $K_N$ denotes the last accepted incumbent after $N$ oracle operations, with partially completed searches allowed. Cost convergence is the conclusion. Changing representations can prevent convergence of the controller matrices. Section 7 gives a random alternative.

**Context.** [Zheng, Tang and Li, v1, §6, page 35](https://arxiv.org/pdf/2102.04393v1#page=35) raise gradient convergence and saddle escape in continuous time. The frozen question includes discrete time. [Zheng and Tang, Theorem 3.2](https://arxiv.org/pdf/2609.32875#page=7) already prove that continuous-time full-order LQG has no suboptimal local minimum. We use this distinction carefully. The argument below includes a first-variation proof of the landscape fact for both time conventions. The main algorithmic step is to make a local search argument valid uniformly on a bounded-cost set in spite of escaping sequences.

[Kraisler and Mesbahi, Assumption 5.1 and Theorem 5.2](https://arxiv.org/pdf/2403.17157#page=4) establish a local linear rate on the quotient assuming a minimal optimum whose Hessian kernel consists precisely of infinitesimal changes of state basis. [Zheng, Tang and Li, Example 7](https://arxiv.org/pdf/2102.04393v1#page=27) give an example from Yousuff and Skelton with no minimal full-order optimum. [Keivan and coauthors](https://doi.org/10.23919/ACC60939.2024.10644427) treat a first-order example with a controllable parameterization. [Zheng, Sun, Fazel and Li](https://arxiv.org/abs/2204.00912) use changes of realization in a saddle-escape procedure. Our search uses ordinary gradient trials in the original controller entries after the initial perturbation. The local linear bound below also allows an optimal transfer of **smaller** order than the plant. The proof changes the realization of such a transfer while keeping its cost exactly fixed. None of these realization choices is needed as an input to the algorithm.

## 2. The search

Use the Euclidean norm of all entries in a triple. Pick a fixed dense sequence $b_1,b_2,\ldots$ in the open radius-$\rho$ ball of triples with $b_1=0$. One implementation lists rational vectors in the open unit ball by increasing common denominator and multiplies by $\rho$. Neither the radius nor this sequence changes with target accuracy.

### Choosing coordinates for one round

The following representation step uses **only the controller**. In discrete time start with $(Z,U,Y)=(D,E,G)$. In continuous time start with
$$
 Z=(aI-D)^{-1},\qquad U=ZE,\qquad Y=G .
 \tag{3}
$$
Try $a=1,2,\ldots$, skipping singular inverses. In both cases form
$$
 \lambda=\left(1+\sum_{j=0}^{n-1}\|YZ^j\|_F^2\right)^{-1},
 \quad P=\sum_{j=0}^{n-1}Z^j(UU^\top+\lambda I)(Z^j)^\top .
 \tag{4}
$$
Take $P=SS^\top$ by Cholesky and replace the triple by
$$
 c=(S^{-1}ZS,S^{-1}U,YS).
 \tag{5}
$$
In continuous time accept the first chart with $\|c\|\le a$. Section 4 proves a uniform bound on the number of attempts. In discrete time there is only one chart. Decoding an arbitrary triple $(Z,U,Y)$ in the continuous chart gives
$$
 D=aI-Z^{-1},\qquad E=Z^{-1}U,\qquad G=Y .
 \tag{6}
$$
A singular triple here is rejected. Discrete decoding is the identity. The center decodes to the original controller in a new basis, so its cost and closed-loop poles are unchanged.

### One trial, one round and the schedule

A trial starts by decoding $c+b_i$. Reject infeasible proposals. From a stabilizer perform $L$ gradient attempts, initially with $\eta=1$. Propose $K'=K-\eta\nabla J(K)$ in the **ordinary decoded controller entries**. If
$$
 J(K')\le J(K)-(\eta/2)\|\nabla J(K)\|^2 ,
 \tag{7}
$$
move to $K'$ and keep the step. Otherwise stay put and halve the step. Return the last controller of the trial. The chart is used to launch the trial, never in the gradient recursion.

A round of size $h$ uses the first $h$ proposals, all about the same center. Keep the incumbent or a strictly better trial result, taking the best cost and breaking ties by the earliest index. Within a trial we allow costs above the incumbent. The acceptance test compares completed trials. Recompute the center only at a new round.

Use stages $s=1,2,\ldots$. At stage $s$, for each $h=1,\ldots,s$, run $h$ rounds of size $h$, with $L=2^{s-h}$ attempts per trial. One may count at most $1+2L$ calls per trial plus the initial cost call. An infeasible trial can be charged one call even when rejected by matrix arithmetic. Total calls in a stage are at most
$$
 3\sum_{h=1}^s h^2 2^{s-h}\le 18\cdot 2^s .
 \tag{8}
$$
The count is of cost, feasibility and gradient queries in exact arithmetic. It excludes bit complexity. The stages grow so that for each fixed finite list there are eventually long runs from every point on that list. A dense list is needed only at a **fixed** spatial resolution depending on the problem. Greater final accuracy is obtained by longer gradient runs.

The policy itself stays in the original full-order state-space representation. The rational change (3) is a local coordinate chart on that same space. Small chart moves need not be uniformly small in unscaled matrix entries, particularly for very fast continuous-time poles. The algorithm makes no global uniform draw over controllers.

## 3. Local minima and first variations

**Lemma 2.** In either time convention every stabilizing full-order local minimum is globally optimal.

We first treat a controller that is unreachable or unobservable as a realization of its own transfer. This part works at any positive order. A state similarity preserves local minimality. If the controller is unreachable, take a basis separating the reachable part, of order $q$, from a nonempty hidden part. The nominal controller has the form
$$
 \xi^+=D_0\xi+E_0 y+L_1\zeta,\qquad
 u=G_0\xi+L_2\zeta,\qquad \zeta^+=T\zeta .
$$
If the controller is unobservable, choose the unobservable part last. Now it has
$$
 \xi^+=D_0\xi+E_0 y,\qquad
 u=G_0\xi,\qquad \zeta^+=T\zeta+R_1\xi+R_2 y .
$$
Both the remaining feedback loop and $T$ are stable by triangularity. The cost equals that of the remaining controller, called the core. Empty core matrices are allowed. In the first case one can vary $L_1,L_2,T$ in an open neighborhood with cost unchanged. In the second one can vary $R_1,R_2,T$ in the same way. All such sufficiently nearby points are still local minima.

For the core, allow an additive first-order injection into $(\xi^+,u)$ computed by a stable strictly proper linear filter of $(\xi,y)$. Write $\mathcal D(H)$ for the derivative of cost when this injection is multiplied by a scalar at zero, for filter $H$. Stability is open and the impulse response derivative is that obtained by applying $H$ to the **nominal** signals and propagating the result through the core loop. Thus $\mathcal D$ is linear. Also allow a constant block from $\xi$ to $u$.

Set $L'=[L_1^\top,L_2^\top]^\top$, $R'=[R_1,R_2]$. In the first form turn on the missing input to the hidden part by $t R'$. In the second form turn on the missing output by $t L'$. Differentiation at $t=0$ gives
$$
 \mathcal D\big(L'(zI-T)^{-1}R'\big)=0 .
 \tag{9}
$$
One coupling is arbitrary and the other varies on an open set. The expression is linear in each coupling, so both may be arbitrary. For fixed couplings it is rational in the entries of $T$ by the Lyapunov equations, with no singularity when $T$ is stable. Vanishing on an open set thus gives vanishing for all stable $T$. Selecting $T=\tau I$ and one hidden coordinate proves (9) for every matrix unit times $(z-\tau)^{-1}$, for all stable real $\tau$.

Here are details extending (9) to any stable strictly proper real rational filter. Between the nominal input and output, the first transfer variation is a product of the filter with the closed-loop maps into and out of its ports. These maps are stable proper, with possible constant terms, so the cost derivative is continuous for the impulse-response square norm of the filter, by convolution with integrable kernels and the Cauchy–Schwarz inequality. In discrete time the responses $(1,\tau,\tau^2,\ldots)$ span a dense subspace as $\tau$ runs over $(-1,1)$, by uniqueness of power series. In continuous time a function $f$ in $L^2(0,\infty)$ orthogonal to $e^{-jt}$ for all integers $j\ge1$ gives $f(-\log x)$ orthogonal to all polynomials on $[0,1]$ under $dx$. The latter is square integrable and hence zero. This proves density here as well. The extra constant block is covered by stationarity in $G_0$.

For clarity, a single such variation compares the core to **any** stabilizing competitor $(D',E',G')$. Feed $(\xi,y)$ to the auxiliary filter
$$
 b^+=Ab+BG'\zeta-BG_0\xi,\qquad
 \zeta^+=D'\zeta+E'(Cb+y).
$$
Its state matrix is the competitor's stable loop. Use the injection
$$
 \binom{-E_0 Cb}{G'\zeta-G_0\xi}.
 \tag{10}
$$
This is of the allowed form. Under the same exogenous inputs, $b$ is the competitor's plant state minus the nominal one, and $\zeta$ is its controller state. In the linearized core loop the variations of the plant and controller states are $b$ and zero, respectively. Substitution checks both identities from zero initial states. Hence the first transfer variation is exactly $H_{K'}-H_{\rm core}$. Its inner product with $H_{\rm core}$ vanishes by (9)–(10). Expanding the square proves
$$
 J(K')-J(K)=\|H_{K'}-H_{\rm core}\|_2^2\ge0 .
 \tag{11}
$$
This proof uses a comparison system only to certify a local minimum. The search never computes (10).

### Minimal controllers

We give the matrix argument for the strictly proper timing, including the discrete calculation. Let $X$ be the covariance Gramian for (1) and $Y_0$ its cost Gramian. Write $P=X_{22}$ and $S=(Y_0)_{22}$. Both are positive definite at a reachable and observable controller. Indeed a left eigenvector of $F$ annihilating all noise inputs has plant component zero because $W\succ0$. Its other component would witness unreachability of $(D,E)$. A right eigenvector invisible at the cost output has $G\xi=0$, so its plant component is an invisible eigenvector of $A$ if nonzero. When $Q$ is singular, detectability alone excludes that last possibility only for nonstable eigenvalues. For the asserted definiteness of $S$, one can argue directly: starting with plant zero and controller state $\xi$, zero cost output for all time implies zero control, hence identically zero plant, and then $G$ sees no part of the autonomous trajectory of $D$ from $\xi$. Observability forces $\xi=0$.

Define
$$
 L_x=X_{12}P^{-1},\quad N_y=-S^{-1}(Y_0)_{21},\quad
 \Sigma=X_{11}-L_x P L_x^\top,\qquad
 \Pi=(Y_0)_{11}-N_y^\top S N_y .
$$
The Schur complements are positive semidefinite. Put $Z_0=Y_0 F X$ in discrete time and $Z_0=Y_0 X$ in continuous time. Differentiating the Lyapunov equation, pairing it with the cost Gramian and setting the three derivatives to zero gives
$$
 (Z_0)_{22}=0,\qquad (Z_0)_{21}C^\top+S E V=0,\qquad
 B^\top (Z_0)_{12}+RG P=0.
 \tag{12}
$$
For example the terms from the state matrix variation are twice the Frobenius pairing of $Z_0$ with $\delta F$, and the noise and output variations give the last summands.

In discrete time put $T=A L_x+BG$. The first equation says $D+EC L_x=N_y T$. Using
$X=\operatorname{diag}(\Sigma,0)+[L_x;I]P[L_x;I]^\top$
in the other two gives
$$
 k=A\Sigma C^\top(V+C\Sigma C^\top)^{-1},\quad
 f=-(R+B^\top\Pi B)^{-1}B^\top\Pi A,\qquad
 E=N_y k,\qquad G=fL_x .
$$
Here vertical stacking is denoted by $[\,\cdot\,;\,\cdot\,]$. In particular $F[L_x;I]=[I;N_y]T$. The covariance equation gives
$$
 X_{12}=(TPT^\top+A\Sigma C^\top k^\top)N_y^\top,\quad
 P=N_y(TPT^\top+k(C\Sigma C^\top+V)k^\top)N_y^\top.
$$
Thus $P=N_y X_{12}$ and $N_y L_x=I$. Both are square.

In continuous time the first equation of (12) directly gives $N_y L_x=I$. The other equations give $E=N_y k,\ G=fL_x$, now with
$k=\Sigma C^\top V^{-1},\ f=-R^{-1}B^\top\Pi$.
In either case use $L_x\xi$ as the controller state, so $L_x=N_y=I$ in the new coordinates. The controller becomes
$$
 \hat x^+=A\hat x+Bu+k(y-C\hat x),\qquad u=f\hat x.
 \tag{13}
$$
In continuous time the state matrix identity follows by subtracting the 22 block of the covariance equation from the 12 block. The noise terms cancel by $\Sigma C^\top=kV$, leaving $(A+Bf-kC-D)P=0$. In discrete time it is the first equation of (12) as expanded above.

To verify optimality, $A-kC$ and $A+Bf$ are stable by triangularizing the loop in the error and estimate coordinates. In the cost Gramian the hidden correction vanishes on $[I;I]$, since $N_y=I$. Restricting the cost equation to states $[x;x]$ yields the Lyapunov equation with cost matrix $Q+f^\top R f$, dynamics $A+Bf$ and solution $\Pi$. Completing squares gives, for any stabilizing competitor with stationary plant and action $(x,u)$,
$$
 J=\operatorname{tr}(\Pi W)+
 \mathbb E\, (u-fx)^\top R_0 (u-fx),
 \quad R_0=\begin{cases}R+B^\top\Pi B&\text{discrete},\\R&\text{continuous}.\end{cases}
 \tag{14}
$$
Indeed the cross coefficient is canceled by $R_0 f=-B^\top\Pi A$ or $R f=-B^\top\Pi$, respectively. The stationary change of the quadratic with matrix $\Pi$ is zero, including the noise contribution $\operatorname{tr}(\Pi W)$.

Run the estimator in (13) with the competitor's actual input. Its error $e=x-\hat x$ obeys $e^+=(A-kC)e+w-kv$, with the same covariance $\Sigma$ as before. The joint state of the estimate and the competitor controller obeys the competitor's stable loop driven by $[k;E'](Ce+v)$. Its cross covariance with $e$ is zero: the forcing in the cross equation vanishes by $(A-kC)\Sigma C^\top-kV=0$ in discrete time or $\Sigma C^\top-kV=0$ in continuous time, and the homogeneous cross equation has only the zero solution by stability. Therefore the square in (14) splits into a fixed error cost and the square with $u-f\hat x$. Equation (13) attains the minimum. This proves Lemma 2.

### A check on the unperturbed claim

Consider a unit scalar plant with $B=C=Q=R=W=V=1$ and stable $A$ equal to $1/2$ in discrete time or $-1$ in continuous time. Take $E=G=0$ and stable $D$. Changing $D$ or only one of $E,G$ leaves the cost unchanged, so the gradient is zero. Take $D=0$ in discrete time and $D=-1$ in continuous time. Change to $E=t$, $G=-t$. This applies negative feedback of size $t^2$ through the kernel $(z-D)^{-1}$. At zero gain the first change per unit of $t^2$ in the plant transfer from $w$ is $-(z-A)^{-2}(z-D)^{-1}$. Its impulse response has strictly negative inner product with the baseline $(z-A)^{-1}$, as seen from the nonnegative impulse responses and overlap at positive lags. The other transfers have zero baseline. Small nonzero $t$ thus lowers the cost, proving strict suboptimality of a stationary initializer.

## 4. Bounding the chart centers

**Lemma 3.** For each finite cost bound $J_0$, all the centers of policies with cost at most $J_0$ lie in a bounded set and use only finitely many charts. The assertion includes controllers with unreachable or unobservable states.

Write $\mathcal K(z)=G(zI-D)^{-1}E$. Let $U_v(z),X_v(z)$ be the closed-loop transfers from unweighted measurement noise to the control and the plant state. The $H^2$ norm of $U_v$ is uniformly bounded by (1), $R\succ0$ and $V\succ0$. Cauchy–Schwarz applied to the impulse response gives a bound
$$
 \|U_v(z)\| \le C_0
 \begin{cases}
 (|z|^2-1)^{-1/2} & |z|>1\quad\text{in discrete time},\\
 (2\operatorname{Re}z)^{-1/2} & \operatorname{Re}z>0\quad\text{in continuous time}.
 \end{cases}
 \tag{15}
$$
In particular this holds with $C_0=\sqrt{J_0/(\lambda_{\min}(R)\lambda_{\min}(V))}$. At large $|z|$ the plant identity gives $X_v=(zI-A)^{-1}B U_v$. In the exterior of a sufficiently large disk in discrete time, or sufficiently far to the right in continuous time, the measured output response $I+CX_v$ has inverse norm at most two. Moreover,
$$
 \det(I+CX_v)=\frac{\det(zI-A)\det(zI-D)}{\det(zI-F)},\qquad
 \mathcal K=U_v(I+CX_v)^{-1}.
$$
Both identities hold as rational functions by feedback substitution and the determinant formula for a block matrix. Thus $D$ has no eigenvalue in the indicated region, including poles hidden from the transfer, and $\mathcal K$ is uniformly small there.

In discrete time all eigenvalues of $Z=D$ are bounded and the first $n$ coefficients $YZ^jU$ of the Laurent expansion at infinity are bounded by the circle integral on a fixed sufficiently large circle. In continuous time take all integers $a$ sufficiently far inside the right-hand region so that the closed unit disk about $a$ lies inside it. Then $Z$ has eigenvalues of modulus at most one. In (3)
$$
 \mathcal K(z)=Y(I+(z-a)Z)^{-1}U .
 \tag{16}
$$
The same coefficient bound follows from Cauchy's formula on that disk since $(-1)^jYZ^j U$ are the Taylor coefficients. All these bounds are uniform for the indicated $a$.

To check the basis change, abbreviate $T_0=[U,\sqrt\lambda I]$. Then $P=\sum_{j<n}Z^jT_0T_0^\top (Z^j)^\top$ is positive definite. It gives $\|S^{-1}U\|_{\mathrm{op}}\le1$ and
$$
 \|YS\|_F^2=\sum_{j<n}\|YZ^j U\|_F^2+\lambda\sum_{j<n}\|YZ^j\|_F^2
 \le 1+\sum_{j<n}\|YZ^j U\|_F^2 .
$$
If $Z^n=\sum_{j<n}c_j Z^j$ by Cayley–Hamilton, the eigenvalue bound controls every $c_j$. Applying Cauchy–Schwarz to the last term of $ZPZ^\top$ gives $ZPZ^\top\preceq(1+\sum c_j^2)P$. This controls $S^{-1}ZS$. In continuous time every sufficiently large $a$ now passes the norm test, and earlier accepted charts already have the requisite bound. This proves Lemma 3.

## 5. Repairing a limit of stable controllers

Take a sequence of centers in one chart, $c_i=(Z_i,U_i,Y_i)\to c=(Z,U,Y)$, with costs converging to $j\le J_0$. Stability of the limit is **not** assumed.

**Lemma 4.** Arbitrarily close to $c$ in the same chart there are decodable internally stabilizing triples of cost at most $j$.

First consider the formal controller transfer at the limit, given by the usual resolvent in discrete time and (16) in continuous time. In the latter case the denominator determinant in (16) takes the value one at $a$. Along the positive real axis for all sufficiently large $z$ the controller transfers converge pointwise to this rational expression. The bounds from (15) imply the limit tends to zero. Thus in both cases the limit transfer is strictly proper.

In continuous time split $Z$ into an invertible block and a nilpotent block $Z_0$, working in a fixed real basis. The nilpotent block contributes a polynomial in $z-a$, while the invertible block contributes a strictly proper transfer. The polynomial is identically zero. In the corresponding blocks this says $Y_{\rm nil}Z_0^r U_{\rm nil}=0$ for all $r\ge0$. Replace $Z_0$ by $Z_0+tI$ for $t>0$. All these products remain zero by the binomial identity, and the decoded hidden poles are $a-1/t$, stable for small $t$. The transfer is unchanged. Empty blocks cause no problem.

We must also control the finite closed-loop poles. In discrete time the limiting loop has no eigenvalues strictly outside the closed unit disk by continuity. In continuous time consider the determinant of
$$
 \begin{pmatrix}
 zI-A&-BY\\
 -UC&I+(z-a)Z
 \end{pmatrix}.
$$
It is the locally uniform limit of polynomials nonvanishing in the open right half-plane, since the bottom block row at each $i$ comes from multiplying the decoded loop pencil by $Z_i$. The limit polynomial is not identically zero. For sufficiently large positive $z$ both $I+(z-a)Z$ and $zI-A-B\mathcal K(z)C$ are invertible. By the zero-free limit theorem the determinant has no zeros in that open half-plane. The nilpotent repair just described multiplies the determinant by $(1+t(z-a))^{\dim Z_0}$, by taking the Schur complement and using the zero polynomial transfer. Consequently every finite pole after repair is in the closed stable region, allowing boundary poles.

The transfer from the exogenous inputs to the cost outputs, computed with the limit controller, has finite square norm at most $\sqrt j$. To see this, take the weak limit of a subsequence of impulse responses in the Hilbert space of (1). Point evaluations of their transforms on the stable analytic domain are continuous linear maps by the same calculation as (15). At all sufficiently large positive real $z$ the rational feedback formula converges to that for the limit transfer, so these are the values of the weak limit. To be explicit about boundary poles, the formal rational response has a causal impulse response growing at most polynomially, by the preceding pole analysis. Uniqueness of power series in discrete time and uniqueness of the Laplace transform in continuous time identify this response with the weak limit. A nonzero pole on the stability boundary is impossible for such a square-integrable response. For example a pole approached radially or horizontally from the analytic domain would grow at least inversely in distance, contradicting the square-root bound in (15) applied to the weak limit. Weak lower semicontinuity gives the claimed norm bound.

Finally use the reachable and observable decomposition of the resulting ordinary controller. Separate the unreachable quotient, then the unobservable subspace inside the reachable part. The loop is block triangular after reordering, with the minimal controller loop as the central block and the two discarded diagonal blocks hidden. The central loop must be strictly stable. If it had a boundary eigenvalue, the noise and cost ports cannot hide it. A left eigenvector annihilating the input would contradict reachability of the core as in §3. A right eigenvector invisible to the cost would have $G\xi=0$ and $Q^{1/2}x=0$, hence $Ax=zx$. Detectability gives $x=0$ and observability of the core forces $\xi=0$. The reachability and observability eigenvector tests therefore put that eigenvalue in the transfer poles, which was just ruled out.

Move the hidden diagonal blocks slightly into the stable region, multiplying by $1-\delta$ in discrete time or subtracting $\delta I$ in continuous time. Keep all other blocks fixed. This leaves the transfer unchanged and makes the entire loop internally stable. The operation is arbitrarily small in a fixed basis. In continuous time, for each fixed nilpotent repair, (3) is continuous in a neighborhood of the repaired realization. Choose the last perturbation small enough there before decreasing $t$. Transform back to the original basis. This gives the claim without any condition-number bound on the decompositions.

Lemmas 3–4 also give attainment of $J_*$ by taking a minimizing sequence and passing to one chart and a convergent subsequence. For a limit pair $(c,j)$ with $j>J_*$, Lemmas 2 and 4 give a **strictly** better stable point arbitrarily close to $c$. Indeed, if the repair has cost $j$, use the absence of a suboptimal local minimum and the openness of decoding there.

## 6. From local descent to a global rate

**Lemma 5.** Arbitrarily close to any optimal stabilizing controller there is an optimal stabilizing controller with the following property. From every seed in a neighborhood of this latter point, $L$ attempts of (7) give excess cost at most $A_0 e^{-\alpha L}$, with $A_0<\infty,\alpha>0$ independent of the seed.

The distinction between an optimum and a nearby optimum matters. A completely unused mode can give a Hessian that misses transverse variation of the cost. We arrange for each hidden mode to be seen from at least one side, and separate its poles from those of the other blocks.

### Cost is squared distance in the closed-loop responses

For any optimum $K$ and stabilizing competitor $K'$, (11) holds with $H_K$ in place of $H_{\rm core}$. This was already shown for a nonminimal optimum. For a minimal optimum use (13)–(14) and run the two systems with the same noises. The two estimator errors agree. Write $b$ for the plant state difference, also the estimate difference, and $r=u'-f\hat x'$ for the competitor residual using its estimate. Then
$$
 b^+=(A+Bf)b+Br,\qquad u'-u=fb+r .
$$
The cost difference by (14) is $\mathbb E\,r^\top R_0 r$. Apply the same square completion to the difference dynamics, which have no additive white noise. The squared output distance $\mathbb E[b^\top Qb+(fb+r)^\top R(fb+r)]$ equals this same quantity. This proves the assertion, including the absence of a direct measurement term in discrete time.

For a stabilizing realization write $\mathcal K(z)=G(zI-D)^{-1}E$ and $P(z)=C(zI-A)^{-1}B$. The cost Hessian at an optimum acts on a direction by the quadratic form $2\|\delta H_K\|_2^2$. Indeed the response is differentiable in impulse-response norm on the stabilizing set. One can differentiate the powers or exponentials in a small neighborhood with a common exponential decay bound, introducing at most a linear factor in the lag. Such a bound follows from a strict Lyapunov inequality at the center, which persists nearby. The variation of the measurement-noise to control block is
$$
 R^{1/2}(I-\mathcal K P)^{-1}(\delta\mathcal K)
      (I-P\mathcal K)^{-1} V^{1/2}.
$$
This follows from the feedback identity as a rational function. Both inverse factors exist near infinity, even if the plant or controller separately has unstable poles. Positive definiteness of $R,V$ shows that a zero Hessian direction requires $\delta\mathcal K=0$.

### Choosing the hidden poles

Let $\mathcal R,\mathcal U$ be the reachable and unobservable subspaces of the controller and let $q$ be the minimal order of $\mathcal K$. Take the invariant flag
$$
 0\ \subseteq\ \mathcal U\ \subseteq\ \mathcal R+\mathcal U\
   \subseteq\ \mathbb R^n .
$$
Choose any basis adapted to it, naming the consecutive diagonal blocks $h,c,o$. The middle quotient is reachable and observable, since it is the image of $\mathcal R$ modulo $\mathcal R\cap\mathcal U$. Its dimension is $q$. The matrices have the form
$$
 D=\begin{pmatrix}D_h&*&*\\0&D_c&*\\0&0&D_o\end{pmatrix},\qquad
 E=\begin{pmatrix}E_h\\E_c\\0\end{pmatrix},\qquad
 G=\begin{pmatrix}0&G_c&G_o\end{pmatrix}.
$$
The transfer is exactly that of the middle triple. The closed loop is block triangular after grouping the plant with $c$, so $D_h,D_o$ are stable. A zero-dimensional block is simply omitted throughout this argument.

Perturb $D_h,D_o$ by arbitrarily little so that each has simple spectrum over the complex numbers and the three spectra are pairwise disjoint. The excluded discriminants and resultants are nonzero polynomials in the free entries, as seen by choosing distinct real diagonal values outside the core spectrum. Stability persists. A fixed upper triangular similarity with identity diagonal now makes $D$ block diagonal. This follows by solving the successive Sylvester equations for the two neighboring blocks and then the corner block. The triangular input and output zeroes are preserved and the middle triple is unchanged. In these new coordinates, perturb $E_h,G_o$ to make $(D_h,E_h)$ reachable and $(G_o,D_o)$ observable. The excluded sets come from annihilating one of the finitely many left or right eigenvectors, respectively. Real perturbations suffice. These changes preserve the transfer and internal stability exactly. Pull them back by the fixed similarity. Since its norm is finite after the pole perturbation, the second change in the original entries can be as small as desired. This constructs the claimed nearby optimum.

### A full set of coordinates near the new optimum

Work first in the block diagonal basis. For the middle triple let $\mathcal T$ be the linear space of variations
$$
 (X D_c-D_c X,\ X E_c,\ -G_c X).
$$
The map from $X$ is injective by reachability. Choose any linear complement $\mathcal M$ to $\mathcal T$ in the space of middle triples. We use the following local variables:

1. Keep the dynamics block diagonal and vary the middle triple by an element of $\mathcal M$. Allow $G_h$ and $E_o$ to vary from zero. Call these three variables together $w$.
2. Allow $D_h,E_h,D_o,G_o$ to vary freely near their chosen values. Apply a state similarity by $I+Z$, where $Z$ has arbitrary off-diagonal and $cc$ blocks, and zero $hh,oo$ blocks. Use $(D,E,G)\mapsto(SDS^{-1},SE,GS^{-1})$ for similarity by $S$. Call all the variables in this second step $u$.

These form smooth coordinates by the inverse function theorem. In the differential, the off-diagonal dynamics determine all the off-diagonal blocks of $Z$ uniquely by disjoint spectra. Subtract their effects. The middle triple then determines $Z_{cc}$ and the middle variation uniquely by the direct sum above. The remaining variables are read directly from the remaining blocks. This also proves the claim after composing with the fixed return to the original basis. For $w=0$ and all nearby $u$, the closed-loop cost is still $J_*$.

To see that the cost Hessian in $w$ is positive definite at the center, suppose its quadratic form vanishes. At that point
$$
 0=\delta\mathcal K =
 (\delta G_h)(zI-D_h)^{-1}E_h+\delta\mathcal K_c
       +G_o(zI-D_o)^{-1}(\delta E_o).
$$
These three strictly proper rational terms have disjoint possible pole sets. Thus each is zero, by principal parts and decay at infinity. Reachability and observability give $\delta G_h=0,\delta E_o=0$.

For the core, vanishing of $\delta\mathcal K_c$ implies membership of the variation in $\mathcal T$. In fact all $\delta(G_cD_c^jE_c)$ vanish. Define $X$ on reachable vectors by
$X D_c^i E_c v=\delta(D_c^i E_c)v$ and extend linearly. For any finite relation $\sum_iD_c^iE_cv_i=0$, differentiate $\sum_iG_cD_c^{j+i}E_cv_i$ for each $j\ge0$. The terms differentiating $G_cD_c^j$ cancel by the relation, so the proposed image of the relation is unobservable and hence zero. This proves well-definedness. Applying the definition with $i=0$, then at consecutive powers, and finally using the vanishing Markov parameter variations yields
$\delta E_c=XE_c,\ \delta D_c=XD_c-D_cX,\ \delta G_c=-G_cX$.
The variation belongs to $\mathcal M$ as well, so is zero. This proves positive definiteness in the stated coordinates.

### A local linear rate for ordinary steps

On a sufficiently small product neighborhood the Hessian in $w$ has a uniform strictly positive lower bound. For fixed $u$ the objective in $w$ is strongly convex there, with minimum at zero. The strong convexity inequality at $w$ compared to zero gives $\|\nabla_w J\|^2\ge 2\mu (J-J_*)$ for the lower bound $\mu$. If $w$ has no components, the cost is locally constant. The derivative of the coordinate map back to the original entries is locally bounded. Thus for some $c>0$, in the original entries, writing $v=J-J_*$,
$$
 \|\nabla J\|\ge c\sqrt v .
 \tag{17}
$$
In particular the change of coordinates used in this proof need never be applied by a gradient trial.

For completeness consider a closed ball of radius $r>0$ of stabilizers around this optimum on which (17) holds, the Hessian norm is at most $M_0\ge1$, and $v\le1$. Decrease $c$ so $c\le1$. Start within distance $r/4$ and with $4\sqrt{v_0}/c<r/4$. For an accepted step of length $\ell$ from $v>0$, concavity of the square root and (7) give
$$
 \sqrt v-\sqrt{v'}\ge (v-v')/(2\sqrt v)\ge c\ell/4 .
$$
Only the current point needs to satisfy (17), so even a first putative exit is covered. Zero gap gives zero gradient. The total length bound keeps accepted points within the half-radius ball. For step parameter $\eta\le 1/M_0$, the proposed segment stays in the larger ball by the Hessian bound and the zero gradient at the center. The descent lemma then ensures acceptance. Thus at most $s_0=\lceil\log_2 M_0\rceil$ attempts fail and $\eta\ge1/(2M_0)$. Each accepted step multiplies the gap by at most $1-c^2/(4M_0)$. This proves Lemma 5 with $\alpha=c^2/(4M_0)$ and $A_0=\exp(\alpha s_0)$. The finite-length argument is a special case of the analytic descent method of [Absil, Mahony and Andrews](https://sites.uclouvain.be/absil/Publi/Convergence_SIOPT/13-60526.pdf#page=3).

### A finite set of useful proposals

Work on the compact closure of all pairs (center, cost) for $J\le J_0$, with the finitely many chart labels kept separate. Lemma 3 gives compactness. Given a pair $(c_1,j)$:

1. If $j>J_*$, §§3–5 give an interior offset whose decoded cost is strictly below $j$. By continuity, the same offset and a small open ball around it work for all nearby pairs with a common strictly positive drop. Gradient attempts can only help.
2. If $j=J_*$, Lemma 4 supplies a feasible optimum strictly inside the perturbation ball. Lemma 5 then supplies one with a local linear rate still inside that ball. Indeed (3) and (6) are mutually inverse continuous maps on the open domains of the fixed chart, including in a neighborhood of the first repaired optimum. For all pairs near this pair and offsets in a suitable open ball the decoded seeds obey the local bound uniformly in $L$.

Take a finite subcover. In each offset ball choose one dense sequence member. Take $h_0$ at least one and at least their largest index, $\Delta>0$ no larger than any of the strict drops, $A_0\ge1$ at least all local prefactors and $\alpha>0$ at most all local exponents. Empty collections of constraints can use the constant one. A round using the first $h\ge h_0$ offsets either reduces the cost by at least $\Delta$ or gives the local bound. This uses the best-trial rule, even if the incumbent itself wins.

Enlarge $h_0$ so $h_0\Delta>J_0-J_*$. At stage $s\ge h_0$ the block $h=h_0$ cannot consist entirely of strict drops, and later accepted costs never increase. Consequently
$$
 J_{\rm end}(s)-J_*\le A_0\exp(-\alpha\, 2^{s-h_0}).
 \tag{18}
$$
By (8), through stage $s$ we need at most $1+36\cdot 2^s$ calls. For $\epsilon>0$ this gives the sufficient bound
$$
 1+72\cdot 2^{h_0}\max\{1,\alpha^{-1}\log(A_0/\epsilon)\}.
$$
Indeed one may round the maximum up to the next integer power of two and use that for $2^{s-h_0}$. For an arbitrary budget $N\ge 1+36\cdot 2^{h_0}$, take $s$ such that $1+36\cdot 2^s\le N<1+72\cdot 2^s$. The gap is at most $A_0\exp(-\sigma (N-1))$ for $\sigma=\alpha/(72\cdot 2^{h_0})$. Thus (2) holds for every $N$ with
$$
 C=\max\{ A_0 e^\sigma,\ (J_0-J_*)\exp(\sigma(1+36\cdot 2^{h_0}))\}.
$$
This proves Theorem 1. The proof uses a finite cover. The search needs none of the resulting constants or the optimal cost. This is a complexity bound, and gives no stopping certificate computed from observed costs alone. The factor $2^{h_0}$ can be expensive even in small dimension if the useful offset neighborhoods are small.

## 7. One random perturbation between gradient runs

The dense schedule can be replaced by a simple randomized version. Fix a trial length $L\ge1$. At each round draw one uniform offset in the radius-$\rho$ chart ball, perform the trial of §2, and accept only a strict improvement. Use independent draws. The finite cover in §6 gives constants $p>0$, $\Delta>0$, $A_0\ge1$ and $\alpha>0$ independent of $L$. Here $p$ may be taken as the minimum volume fraction of the finitely many useful offset balls. For each current incumbent, at least this fraction of the proposals gives a strict drop of size $\Delta$ or reaches the local bound.

Put $k=1+\lfloor(J_0-J_*)/\Delta\rfloor$. After $r$ rounds,
$$
 \Pr\{J_{\rm best}-J_*>A_0 e^{-\alpha L}\}
 \le \Pr\{\operatorname{Bin}(r,p)<k\}.
 \tag{19}
$$
Indeed at every round before hitting the target, the conditional probability of a useful move is at least $p$. Count all moves after hitting as useful. These counts dominate independent Bernoulli successes, for instance by thinning conditional successes using fresh uniforms. Before a hit $k$ successes would contradict the total available cost decrease. This proves (19). It suffices to take $rp\ge\max\{2k,8\log(1/\delta)\}$ for failure probability at most $\delta$, by the binomial lower-tail inequality. Each round uses at most $1+2L$ calls. As an anytime variant use $s$ rounds of length $2^s$ at stage $s$. The tail probabilities are summable, so costs converge almost surely even without any constants as inputs.

## 8. A failure of plain gradient descent from minimal initial controllers

One might hope to avoid the issue with a zero controller by insisting on a minimal initialization. There is an obstruction in every dimension.

**Theorem 6.** In both time conventions there are controllable, observable single-input single-output systems of every order $n\ge1$ with a family of **minimal**, stabilizing and nonstationary initial controllers for which every stabilizing sequence of ordinary gradient steps has cost bounded away from $J_*$. This holds with any scalar step sizes. The family lies on a symmetry subspace. This does not give a positive-measure basin in the full parameter space.

Take diagonal $A$ with distinct $a_i\in(0,1)$ in discrete time or $a_i<0$ in continuous time. Take $B$ a column with every entry nonzero and $C=B^\top$, and use identity cost and noise weights. Vandermonde rank gives controllability and observability. The transformation
$$
 (D,E,G)\longmapsto(D^\top,G^\top,E^\top)
$$
transposes the entire transfer (1). It is an orthogonal involution preserving stability and cost. The gradient therefore commutes with it. Its fixed subspace $D=D^\top$, $G=E^\top$ is preserved by every scalar step and also by gradient flow for as long as it exists and stabilizes.

Write $P(z)=(zI-A)^{-1}$ and $T$ for the plant-to-plant block of the resolvent of $F$. At a fixed-subspace controller $F$ is symmetric. For real $z>1$ in discrete time, or $z>0$ in continuous time, $zI-F$ is positive definite. Its inverse has top block $T(z)\succeq P(z)$ by the Schur complement. In discrete time the impulse-response inner product of $(z-a_i)^{-1}$ with a scalar strictly proper stable response $H$ is $H(1/a_i)/a_i$ by summing the series. In continuous time it is $H(-a_i)$ by Laplace integration. These positive evaluations give $\langle P,T-P\rangle\ge0$. The other blocks add nonnegative squared norms, hence
$$
 J(K)\ge \|P\|_2^2=:J_{\rm open}.
 \tag{20}
$$

There are better controllers. Use a single stable mode $d_0=0$ in discrete time or $-1$ in continuous time, with transfer $-s/(z-d_0)$ for small positive $s$, padding unused stable modes. The first transfer change per unit $s$ in the plant block at zero is $-PBB^\top P/(z-d_0)$. Its diagonal entries are strictly negative at the evaluation points above. The other blocks have zero baseline and vary by $O(s)$ in impulse-response norm. These derivative assertions also follow by keeping the input coupling fixed and varying the output linearly, starting at a triangular stable loop. Thus $J_*<J_{\rm open}$.

Finally take $D$ diagonal with distinct stable real poles and $E$ a sufficiently small column with all entries nonzero, $G=E^\top$. This gives a minimal controller and stability by openness. By Lemma 2's minimal stationary argument it cannot be stationary, in view of (20). Every stabilizing iterate obeys the same lower bound. The negative result concerns the Euclidean gradient in those entries. A change of basis can break the symmetry, as can a perturbation off the subspace.

### Scalar constants

Here is an exact instance of Theorem 6. Take the unit scalar plant in §3, write $d=D$ and $g=EG$, and keep the full three entries as optimization variables. In the coordinates $(x,u)$ the dynamics use the matrix with rows $(A,1),(g,d)$ and noise intensity $\operatorname{diag}(1,g^2)$. This covariance calculation is valid even for $G=0$ by multiplying the controller equation by $G$. The original loop has the same trace and determinant. Write $J=J_{\rm open}+g\,p(d,g)/s(d,g)$. The following expressions follow by solving the three scalar covariance equations, with $J$ the sum of the two diagonal entries.

The continuous formula below is the scalar cost of [Zheng, Tang and Li, Example 5](https://arxiv.org/pdf/2102.04393v1#page=23), rearranged to expose the sign of the excess over the open-loop cost. In continuous time $A=-1,\ J_{\rm open}=1/2$, and
$$
 s=2(1-d)(-d-g),\quad p=-dg-d-g^2+3g=(1+g)(-d-g)+4g .
$$
In discrete time $A=1/2,\ J_{\rm open}=4/3$, and
$$
 \begin{aligned}
 s&=3(2+2g-d)(1-2g-d)(3+3d-2g),\\
 p&=16-16d^2+63dg-110g^2+98g\\
  &=169g(3-4g)/9+(d+1-2g/3)(16(1-2g/3-d)+63g).
 \end{aligned}
$$
The factors of $s$ are positive by the quadratic stability test in each convention. In discrete time the last two factors force $3-4g>0$. These formulas thus certify $J\ge J_{\rm open}$ whenever $g\ge0$.

At $d=0$ in discrete time and $d=-1$ in continuous time take $E=G=1/4$. Both loops stabilize. The derivatives with respect to $g$ are $13886080/7491169$ and $3017/7200$ respectively, so these minimal initial controllers have nonzero gradients. At $G=-1/4$ with the other entries unchanged the loops also stabilize. Their costs are $17597/13500$ and $8513/17408$ respectively, at least $1/100$ below the respective open-loop costs. Ordinary scalar-step descent preserves $E=G$, and therefore every stabilizing iterate stays at least $1/100$ above the corresponding competitor.
