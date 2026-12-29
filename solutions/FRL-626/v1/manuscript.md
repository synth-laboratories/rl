# Sharp stability limits for single-timescale policy gradients

## 1. Question, quantifiers and conclusions

Consider the discrete-time infinite-horizon zero-sum linear quadratic game in FRL-626. Use negative feedback gains and the undiscounted sum with initial second moment positive definite. A feasible start here means a jointly Schur-stable pair whose minimizing policy has finite worst-case inner cost. All games below have positive definite costs for state and control and positive definite disturbance penalty, with a unique stabilizing saddle. The main example even has nonzero scalar input coefficients on both sides and a strict attenuation margin at the initial minimizing policy.

A step is simultaneous unless an order is specified. In an alternating step the second player recomputes its gradient at the intermediate pair. That pair has to be stable too, since the second gradient is for the infinite-horizon game. Both players use the identical nonnegative scalar, including in the alternating experiments.

**Answer.** No schedule fixed for the problem works from every feasible start, under any of these three update conventions. In fact a single scalar game defeats even schedules that select the order at each time independently of the start. For simultaneous updates the obstruction is much stronger. There is a fixed feasible start from which **every** choice of steps, even with full knowledge of the trajectory and the game, either loses stability at a finite step or stays separated from the saddle forever. Any nonsummable sequence loses stability. A stable trajectory need not cycle. It can use up only a finite amount of gradient time.

Here is what sharpens this negative answer.

* In the scalar example the continuous simultaneous flow escapes in finite time. The maximal safe cumulative step has cubic order in the starting spectral margin. The analogous order for the simultaneous natural gradient is quadratic. Both orders are attained up to constants. This behavior persists on an open set.
* On this **same** scalar game there is a controller-first rule, allowed to adapt the common step to the start and the iterates, that reaches a geometrically convergent phase from **every** feasible start. It uses exact scalar line searches and full problem information. For the difficult starts there is a sharp intermediate stability threshold. Keeping at least half the margin at the controller substep is possible. Requiring any fixed larger fraction makes rescue impossible for sufficiently small initial margin. Some other starts force any successful controller-first rule to pass through an infinite worst-case inner cost, even though all realized pairs can remain stable.
* A second example rules out even adaptive disturbance-first steps. Reversing that order admits a rescue. For a spectral approximation degree $d$ defined in §6, the largest possible minimum margin over a successful controller-first trajectory scales as $x^{3^d}$ for initial margin $x$. Switching orders saves one level in that exponent. The obstruction persists at fixed accuracy under sufficiently small nonzero disturbance coupling.

The universal fixed-schedule question and the simultaneous formula in the catalogue are thus settled by these examples if the arguments hold. A general theorem on the existence of fully adaptive controller-first line searches for arbitrary games is a different question. The positive construction here is for the displayed scalar game only.

**Source scope.** Zhang, Yang and Başar, *Policy Optimization Provably Converges to Nash Equilibria in Zero-Sum Linear Quadratic Games*, arXiv:1906.00729v1, give nested-loop results on pp. 10–11 with an inner controller minimization and a projected maximizer update. The explicit motivation for analyzing GDA is on p. 30, and the simultaneous formulas are in Algorithm 5 on p. 52. The any-feasible-start quantifier and the alternating variant are from the catalogue. The counterexamples do not contradict the nested results, which impose different initial and iterative restrictions. The strict definiteness conditions at the saddle in Assumption 2.1 on p. 5 hold here. In particular, the catalogue does not require the running state cost after fixing the initial disturbance gain to be positive.

## 2. A scalar game with two active players

Use $A=0$, $B=1$, $C=c=1/2$, $Q=R_u=1$, $R_v=100$, initial mean zero and variance one. Write $k=K$, $z=-cL$, $w=R_v/c^2=400$, and
$$
s=z-k,\quad X=1-s,\quad Y=1+s,\quad D=XY,\quad
N=1+k^2-wz^2,\qquad P=N/D.
$$
The stability test is $|s|<1$. The geometric series gives cost $P$. For the original Euclidean gradients the updates subtract $\eta U$ from $k$ and $\eta V$ from $z$, with arguments dictated by the order and
$$
 U=P_k=2(kD-sN)/D^2,\qquad
 V=-c^2 P_z=2c^2(wzD-sN)/D^2.                                      \tag{1}
$$
The factor $c^2$ is necessary for a shared step in the original coordinates.

The pair $(0,0)$ is a strict saddle by comparison against unilateral stable deviations, since $P(k,0)\ge1$ and $P(0,z)\le1$, strictly off zero. Every stable saddle must be stationary. At stationarity $k=wz=sP$. If $z\ne0$, then $s=(1-w)z$ and $N=1+w(w-1)z^2>0$, impossible. The value matrix is $1$ by the zero dynamics without inputs, the disturbance slack is $100-c^2>0$, and $Q-L^{*\top}R_vL^*=1$. The zero controller bounds the return against arbitrary disturbance sequences by the initial state square on every finite prefix. Against zero disturbance the cost is at least this square in the infinite horizon.

Write $a$ for the unique positive root of
$$
 u(z)=wz^2-(1-z)^2-1=0,\qquad b=1-a.
$$
Then $.068<a<.069$. A stable controller against zero disturbance with finite worst-case over stable feedback disturbances has exactly $|k|\le b$. Indeed at the nearer endpoint of the interval $k-1<z<k+1$ the numerator tends to $1+k^2-w(1-|k|)^2$. Positivity gives infinite supremum, negativity makes both limits negative infinite, and zero gives a removable singularity there. The other endpoint is harmless. For $|k|\ge1$, the controller already fails against zero disturbance. In this article finite worst-case cost includes testing that disturbance.

Even the arbitrary-input interpretation is valid on $|k|\le b$. For $r=|k|>0$ and $p=(1+k^2)/(1-r)$,
$$
 (1+k^2)x^2-w y^2+p(-kx+y)^2\le p x^2
$$
by weighted Cauchy applied to $-kx+y$ with weights $r,1-r$ and $w\ge p/(1-r)$. Here $y=cv$. At $k=0$ take $p=1$. Summing gives a uniform finite-horizon upper bound. The strict version $|k|<b$ includes the starts used in the impossibility results.

## 3. Escape with a single active scalar mode

Start at $k=0$, $z=1-x$, $0<x\le1/100$. On the strip
$$
 |k|\le .02,\qquad 0<X\le .01,
$$
one has $.97\le z\le1.02$, $370<-N<420$, $1.99X\le D\le2X$. Consequently
$$
 180<X^2 U<214,\qquad 45<X^2 V<55,\qquad
 125<X^2(U-V)<169.                                                   \tag{2}
$$

**Uniform schedules.** At the first positive step of any fixed schedule, take $x$ sufficiently small. In a simultaneous step $X$ decreases by $\eta(U-V)$, and in a controller substep it decreases by $\eta U$. Either makes $X\le0$. A disturbance substep increases it by $\eta V$, making $X\ge2$. The identically zero schedule fails to converge. The same start can defeat all three choices of order at that step. This is a statement about schedules uniform over starts.

**Even adaptive simultaneous steps.** A stable step consumes $d=\eta(U-V)$ of $X$. Both coordinates move down, by at most $1.5d$ each. Thus on every stable prefix their total changes separately are at most $1.5(x-X)$, which closes the strip induction. No such trajectory approaches the origin. On each stable step
$$
 X^3-(X-d)^3\ge dX^2\ge125\eta.
$$
Hence the sum of all steps on any stable prefix is at most $x^3/125$. Conversely the choice $d=X/2$ gives stability forever and spends at least $x^3/338$ at the very first step. It converges to a point on the excluded boundary. A sufficiently small positive summable schedule can even stop short of that boundary. For example, while $X\ge x/2$ the decrement is at most $676\eta/x^2$, so total step less than $x^3/1352$ suffices by induction. Thus the failure for arbitrary steps need not take the form of a cycle or a finite unstable update.

For continuous simultaneous gradient flow the same displacement estimate follows by integration. The derivative of $X^3$ lies between $-507$ and $-375$. Continuation on compact subsets of the strip away from $X=0$ gives a finite maximal time between $x^3/507$ and $x^3/375$, with $X\to0$ and finite limits of both coordinates. In fact as $x\downarrow0$, $X^2(U-V)$ tends uniformly along these trajectories to $(1-c^2)(w-1)/2$, giving escape time asymptotic to $2x^3/[3(1-c^2)(w-1)]$.

The natural gradients of Algorithm 5 multiply both velocities by $D$, the inverse scalar state occupancy. They trace the same oriented paths in continuous time and the same available rays at each discrete iterate. Replacing (2) by $248<X D(U-V)<338$ gives the identical argument with $X^2$ as the budget function, hence sharp quadratic order in both discrete and continuous time. This statement concerns simultaneous natural steps only.

**Robustness.** To see that the mechanism is open, allow small perturbations of all scalar coefficients, including $A$, and use $s=A-Bk-CL$. Write $J=m(q+r k^2-hL^2)/D$ with $m>0$ the initial second moment. For the simultaneous field $(-J_k,J_L)$,
$$
 D^2\dot s=2m\big[(Brk+ChL)D+(C^2-B^2)s(q+rk^2-hL^2)\big].
$$
At the indicated boundary point the right side is strictly positive. The field components multiplied by $D^2$ stay bounded, so the same displacement and budget argument works with changed constants on a small closed neighborhood, taking $s$ near $1$ and the starting $k$ near zero. Strict attenuation persists by
$h(1-|A-Bk|)^2>C^2(q+rk^2)$ and the same weighted inequality as in §2.

For completeness, the perturbed saddle persists uniquely. At any stable stationary point, writing $p=J/m$ and $g=B^2/r-C^2/h>0$, one has
$$
 rk=Bsp,\quad hL=-Csp,\quad A=s(1+gp),\quad
 p=q+s^2p(1+gp).
$$
Equivalently $p(1-As)=q$, so $p>0$ for $|A|<1$. Then $p=q+A^2p/(1+gp)$ has exactly one positive solution by strict contraction on the nonnegative ray. It gives stable $s$, and $h-C^2p>0$ persists by continuity. Expanding
$q+rk^2-hL^2+s^2p-p$ around these gains cancels both linear terms and gives strict unilateral curvature of the proper signs. Dividing by $D$ proves the saddle inequalities. This also locates the saddle away from the escape region.

## 4. Reversing the order can save the very same starts

The rest of the scalar analysis uses ordinary Euclidean gradients, controller first. Let $k'=k-\eta U(k,z)$ be its first substep. The full update is $(k',z-\eta V(k',z))$. Denote the spectral margin by $m(s)=1-|s|$. Say a step retains fraction $\rho$ at the intermediate pair if
$$
 m(z-k')\ge\rho\,m(z-k).
$$
This guard concerns the first substep within the current iteration.

**Necessary depletion.** Fix $\rho>c$. For $k=0$, $z=1-x$ and all sufficiently small $x>0$, no stable controller-first rule retaining this fraction at every step converges to the saddle. Indeed where $k$ and $X$ are small and $X>0$, $U$ and $V$ are positive. Write $d=\eta U$ and $X'=X-d$. The guard gives $X'\ge\rho X$, so
$$
 \frac{V(k',z)}{U(k,z)}
 =\frac{X'^2 V(k',z)}{X^2U(k,z)}\frac{X^2}{X'^2}
 \le \lambda<1.
$$
For $c<\rho\le1$ choose any $\lambda$ strictly between $c^2/\rho^2$ and $1$ and shrink the neighborhood. The scaled fields extend continuously there with limits $c^2(w-1)/2$ and $(w-1)/2$, and $|k'-k|\le X$. The case $\rho>1$ forbids even the first substep. The full decrement of $X$ is at least $(1-\lambda)d$. Therefore total $d$ is at most $x/(1-\lambda)$, closing the induction in the chosen neighborhood. This works for rules with arbitrary memory.

**Sufficiency at equality.** We construct a successful rule retaining at least $c=1/2$ on every iteration from all these starts. First we prove a local convergence fact with a large explicit region. Then we give a finite procedure to enter it. All the searches below use one shared step for the pair of updates, with no nested optimization over the opponent's policy.

### 4.1. A family of contracting rectangles

Suppose $|k|<b$, $|z|<a$. Choose $.9<K<b$ large enough that
$$
 |k|<K,\qquad |z|<Z=\sqrt{(1+K^2)/w}<a,\qquad K+Z<1.
$$
This is possible by taking $K\uparrow b$. On the closed rectangle $[-K,K]\times[-Z,Z]$ the field points strictly inward along the corresponding faces. At $k=K$, $s<0$ and $N\ge0$, hence $U>0$. At $z=Z$ we have $N\le0$. If $s\ge0$ then $V>0$. Otherwise $|s|\le K-Z<.87$, $wZ>26$ and $|N|\le1$, giving $V>0$ again. Negation gives the other two faces.

For $W=k^2+z^2/c^2$, the first-order decrease is controlled by
$$
 \frac{D^2}2(kU+zV/c^2)
 =(k^2+wz^2)D+(k^2-z^2)N.                                           \tag{3}
$$
This dominates a strictly positive constant times $W$ throughout the rectangle. If the mixed term is nonnegative, use $D\ge1-(K+Z)^2$. If $N<0$ and $k^2>z^2$, then $-N\le K^2-k^2$ and
$$
 D-(K^2-k^2)\ge 1-(K+Z)^2>0.
$$
If $N>0$ and $k^2<z^2$, use $|s|\le2Z<.14$ and $wD-N>300$. These cover all signs.

A sufficiently small constant step works everywhere on the rectangle, including its boundary. The first update maps it into itself by the face signs and a uniform derivative bound making $k\mapsto k-\eta U(k,z)$ increasing. Apply the same argument to the second coordinate at $k'$. Since the fields are Lipschitz on it and vanish at zero, substituting $k'$ into $V$ changes the full Euler step by $O(\eta^2\sqrt W)$. Thus (3) gives $W_+\le(1-\nu\eta)W$ for some $\nu>0$ and all sufficiently small positive steps. Shrink the step so the maximum controller displacement is at most $(1-c)(1-K-Z)$, ensuring the guard. This argument gives geometric convergence of the actual iterates, with constants allowed to depend on the rectangle.

### 4.2. A path from the boundary

Use $v(z)=u(z)-4z$. Partial fractions and (1) give
$$
 U(k,z)=\frac{u(z)}{2X^2}-\frac{v(z)}{2Y^2},\qquad
 V(k,z)=c^2\left[U(k,z)+\frac{2(wz-k)}{D}\right].                    \tag{4}
$$
Start with $-b\le k\le b$, $z\ge a$ and $|s|<1$. First consider $U>0$. This includes all $k\le0$ since then $s>0$ and $u\ge0$, $v<u$.

Test the displacement $d=(1-c)X$ corresponding to $\eta=d/U$, so $k'=k-d=z-1+cX>-b$, $X'=cX$, $Y'=2-cX$. The whole test segment from $0$ to $d$ preserves intermediate stability with the guard. At its endpoint
$$
 V(k',z)-U(k,z)
 =\frac{v(z)}2\left(\frac1{Y^2}-\frac{c^2}{Y'^2}\right)
 +\frac{2c^2(wz-k')}{X'Y'}>0.                                      \tag{5}
$$
Indeed the parenthesis is nonnegative, $v\ge-4z$, $Y\ge 2a>.136$, and $k'\le b<15z$. The first term is at least $-109z$ and the second exceeds $192z$.

If $z>a$ and the test would lower $z$ to or past $a$, shorten the step by continuity so it lands exactly at $a$. Otherwise take the test step. When $z$ stays above $a$, it decreases by more than $d$, $X$ increases, and the final pair is stable because $z_+>a$, $k'\le b$ and $X_+\ge X'>0$. The same endpoint stability holds when the shortened step reaches $a$. There can only be finitely many full tests in succession, since each such $d$ is at least $(1-c)$ times the initial $X$ of the succession. For $k\le0$, the sign condition persists.

At $z=a$ we have $U=2a/Y^2>0$, also at every stable intermediate pair with this fixed $z$. The same test decreases $z$ by at least
$$
 \frac{(1-c)c(wa-k')}{U}>a,
$$
since $X'Y'\le 2cX$, $Y>.136$, $U<8$, and $wa-k'>26$. Shorten to land at zero. The first-coordinate result satisfies $-b<k'<b$, so §4.1 finishes. Only the pairs actually chosen have to be stable. Evaluating the test displacement uses the field at the stable intermediate pair and requires no evaluation at an unstable final pair.

This completes the sharp half-margin result for the starts of §3. In particular the proof at equality uses the lower-order terms in (5). The limiting ratio of the leading singular coefficients alone would not prove it.

## 5. Global controller-first recovery in this game

Here is how to handle the remaining feasible starts. By simultaneous sign reversal take $z\ge0$. If $0\le z<a$ and $|k|=b$, a small positive step takes $|k|$ strictly below $b$ while keeping $|z|<a$. This follows from $N>0$, $|k|>z$ and (1). Otherwise §4.1 already handles $z<a$. For $z\ge a$ repeat §4.2 while $U>0$. Each test decreases $k$ and keeps it strictly above $-b$. Therefore it remains only to handle $U\le0$, $z\ge a$, $|k|\le b$. By (4) we must have $s<0$ and $v(z)>0$, so $k>z>0$.

If $U=0$, the controller stays fixed and $V>0$ by (4). Choose the step to set $z$ to zero, then proceed as above. If $U<0$, move $k'$ continuously upward from $k$ towards $1+z$. The step is $\eta=(k'-k)/(-U)$. As $k'\uparrow1+z$, (4) gives $V(k',z)\to-\infty$. Thus $z-\eta V(k',z)-k'$ reaches $.99$ at some strictly intermediate choice. All first substeps in the search are stable. This gives a new pair with
$$
 0<k'<1+z<2,\qquad z_+=k'+.99.
$$
The recovery in this paragraph need not obey the half-margin guard.

We next translate along the line $s=.99$ until $k\le0$. While $0<k<2$, $z=k+.99$, one has $U>0$ and $V(k,z)<U(k,z)$. Indeed $-N=wz^2-1-k^2>390z^2$, so (1) gives
$$
 V/U\le c^2\left(1+\frac{wzD}{s(-N)}\right)<.27.
$$
At displacement $d=(1-c)X$ the opposite strict inequality holds by (5). Its proof still applies because $Y=1.99$, $k'\le k<z$, $v>0$. Choose $0<d<(1-c)X$ with $V(k-d,z)=U(k,z)$ and use $\eta=d/U(k,z)$. This subtracts exactly $d$ from both coordinates, keeping $s=.99$. By continuity and compactness for $0\le k\le2$ the strict inequality at $d=0$ excludes roots uniformly near zero. Thus only finitely many translations are needed. At crossing, $-.005<k\le0$ and $z>.98$. Now §4.2 runs to completion. The rule uses only finite scalar searches for roots of continuous rational functions, followed by one fixed shared step. Such searches can be specified, for example, by the first root in the selected interval. We make no finite-precision complexity claim.

**Why intermediate worst-case feasibility matters.** For $k=b$ and $z=1/2$ the controller field $U$ is strictly negative by (1). The pair is strictly stable. In a small closed rectangle about it $-U$ is bounded below by some $\alpha>0$ and $|V|$ is bounded by $M$. Start at $(b-e,1/2)$ with $e>0$ small. Any controller-first trajectory keeping $|k|\le b$ can spend at most $e/\alpha$ in this rectangle, since its $k$ is increasing there. It cannot leave through the other faces. At each update the intermediate $k'$ stays between $b-e$ and $b$, hence the cumulative $z$ displacement is at most $Me/\alpha$, smaller than the initial distance to the horizontal faces. This proves the assertion by induction. The box is separated from the saddle. From these strictly feasible starts, every successful controller-first trajectory must therefore lose the finite worst-case property at some iteration. Joint stability alone is the requirement in the question.

## 6. How much stability must a successful line search sacrifice?

There is a more severe obstruction than a constant fraction. In the next family a polynomial approximation problem gives the exact exponent. The following result also separates all three update conventions with fully adaptive steps.

Take one state, $A=0$, $B=1$, $C=0$, $Q=R_u=1$, initial variance one, and disturbance penalty $S>0$ symmetric. Write $\ell=L$, $Z(\ell)=\ell^\top S\ell$, and in this section put
$$
 x=1-k,\qquad D=1-k^2,\qquad P=(1+k^2-Z)/D.
$$
The saddle is uniquely $(0,0)$ by first maximizing at $\ell=0$ and minimizing the remaining function. Every $|k|<1$ has finite worst-case cost, even against arbitrary disturbances. Here the disturbance enters the cost only. A coupled extension is proved below.

Fix $\ell_0$ with $Z_0=Z(\ell_0)>2$ and start at $k_0=1-x_0$ with $0<x_0\le 1/10$. Let $\lambda_j$ be the distinct active eigenvalues of $S$ with weights $w_j=\lambda_j\|\Pi_j\ell_0\|^2>0$, using orthogonal spectral projections. Define
$$
 r_i=\min_{\deg p\le i,\ p(0)=1}\sum_j w_j p(\lambda_j)^2,\qquad
 d=\min\{i:r_i\le 2\}.                                               \tag{6}
$$
These are finite least-squares minima, $1\le d\le$ the number of active eigenvalues. Equality at $2$ counts as success.

For a stable trajectory converging to the saddle, measure its smallest spectral margin by the infimum of $1-|k|$ over all iterates and intermediate pairs, including initialization. Also measure its worst retained fraction by the infimum of the new margin divided by the old at every controller update. Optimize either measure by supremum over all successful rules with the indicated order. Constants below may depend on $S,\ell_0$, while $x_0\downarrow0$.

**Stability law.**

* Controller first admits successful rules. The optimal smallest margin is $\Theta(x_0^{3^d})$, and the optimal worst retained fraction is $\Theta(x_0^{2\cdot3^{d-1}})$.
* Allowing the order to change adaptively between rounds, even allowing simultaneous steps, replaces $d$ by $d-1$ in both exponents. For zero required contractions the answers are $x_0$ and $1$.
* Pure disturbance first succeeds without margin loss for $d=1$ and fails from all sufficiently small $x_0$ for $d\ge2$. Pure simultaneous fails for every $d\ge1$ for all sufficiently small $x_0$ depending on $S,\ell_0$. Here and below failure means no choice of steps gives both stability and convergence.

The lower bounds hold even with arbitrary access to the game and all iterates. They charge no cost for discovering the steps. In particular, an exact-arithmetic possibility of convergence can conceal an extreme stability requirement.

### 6.1. Necessary contractions

Each disturbance step has $\ell_+=(I-\alpha S)\ell$, and each controller step is
$$
 k_+=k+\frac{2\eta k(Z_{\rm used}-2)}{D^2},\qquad
 \alpha=\frac{2\eta}{D_{\rm used}}.                                  \tag{7}
$$
Here $Z_{\rm used}=Z_+$ for disturbance first and $Z$ otherwise. Also $D_{\rm used}=D_+=1-k_+^2$ for controller first and $D$ otherwise. Use the unmodified cost gradient. These expressions are exact even for widely varying steps.

Fix $g>0$ with $2+g<r_{d-1}$. A successful trajectory has a first round ending at $Z_+\le2+g$. Up to that round, excluding it only if it is disturbance first, $k$ is nondecreasing and at least $.9$. With $\Delta=k_+-k=x-x_+$, these rounds obey
$$
 \alpha\le C_0\Delta x^2/x_+,\qquad C_0=4/(.9g).                     \tag{8}
$$
Indeed $Z_{\rm used}-2>g$, $D\le2x$ and $D_{\rm used}\ge x_+$. For simultaneous and disturbance-first rounds one has the stronger $\alpha\le C_0\Delta x$.

Choose $e>0$ small enough that $de\lambda_{\max}<1$ and
$(1-de\lambda_{\max})^2r_{d-1}>2+g$. Partition all rounds through the crossing into consecutive segments, ending each segment as soon as its sum of $\alpha$ reaches $e$. There must be at least $d$ completed segments. Otherwise remove the last step of every completed segment. The remaining steps have total $\alpha<de$. On each eigenspace their product is at least $1-de\lambda_{\max}$, by the elementary product bound for factors in $[0,1]$. The removed steps give a polynomial of degree at most $d-1$ with constant term one. All these factors commute even when selected adaptively. Equation (6) now contradicts the crossing.

For any completed segment covered by (8), denote its starting and ending margins by $u,v$ and its worst retained fraction by $\rho$. Summing (8) in two ways gives
$$
 e v\le C_0 u^3,\qquad e\rho\le C_0 u^2.                            \tag{9}
$$
In the first bound use $v\le x_+$ at each step, and in the second use $\rho\le x_+/x$. Both use $\sum\Delta\le u$. At least $d$ such segments are available for controller first and at least $d-1$ when the order can change. Iterating (9) proves both claimed upper bounds on achievable safety. For pure simultaneous or pure disturbance first the stronger estimate makes even one such completed segment impossible when $C_0 x_0^2<e$. This proves both impossibilities. For each of them the same argument bounds total step length on every stable prefix before crossing, because $2\eta\le\alpha$.

### 6.2. Matching constructions

There is an optimal polynomial in (6) at $d$ factoring as $\prod_{i=1}^d(1-\alpha_i t)$ with all $\alpha_i>0$. To see this, take a real minimizer of degree necessarily $d$. A negative real root gives a factor strictly larger than one on the spectrum, so removing it does not increase the objective. A conjugate pair of factors with reciprocal roots $a\pm ib$ gives $(1-at)^2+b^2t^2$ on the real axis. Replace it by $(1-at)^2$ when $a>0$ and by one otherwise. These changes cannot increase the objective. Dropping any degree would contradict $r_{d-1}>2$. This proves the factorization claim including the case of zero residual.

Apply these factors in any one fixed order. Every proper prefix leaves $Z\ge r_{d-1}>2$. To realize a fixed $\alpha_i>0$ controller first, choose the displacement $\Delta\in(0,x)$ solving
$$
 \alpha_i=\frac{\Delta D^2}{k(Z-2)(1-(k+\Delta)^2)},\qquad
 \eta=\frac{\Delta D^2}{2k(Z-2)}.                                    \tag{10}
$$
The right side for $\alpha_i$ increases continuously from zero to infinity. At $\Delta=x/2$ it tends to zero with $x$, so for small $x$ the solution has $\Delta\ge x/2$. Consequently $x_+=\Theta(x^3)$, with constants fixed by the prefix. After $d$ such rounds $Z\le2$. If $Z=2$, the controller stays fixed while a small positive disturbance factor makes $Z<2$. Now one controller-first step with $\eta=D^2/[2(2-Z)]$ sets $k$ to zero. Its subsequent disturbance update is finite. With $k=0$ any constant $0<\eta<1/\lambda_{\max}$ (using the full spectrum here) contracts the disturbance to zero. The margin never decreases after the prescribed factors. This attains both orders.

For a choice of orders use (10) only for the first $d-1$ factors. Along the final factor vary $\alpha$ from zero to $\alpha_d$ until $Z_+=2$. Execute that round disturbance first with $\eta=\alpha D/2$, so the controller stays still. This construction also works with no preceding factors when $d=1$. Continuing disturbance first, use a sufficiently small fixed $\eta>0$ such that $2\eta\lambda_{\max}<D$ and $4\eta<D^2$ at this point. Then the disturbance contracts, $0\le k_+\le k$, and $D$ never decreases. The contraction is uniform because $D\le1$. Thus $Z\to0$, and eventually $k$ contracts geometrically too. No further margin is lost.

**Natural gradients.** In this scalar family simultaneous multiplication by inverse occupancy at each gradient evaluation makes $\alpha=2\eta$ in every order and changes the controller denominator $D^2$ to $D$. The stronger estimate of §6.1 now holds for all rounds before crossing, except possibly the final disturbance-first round. Thus even controller-first adaptive natural gradients fail for $d\ge1$, and all orders, including arbitrary switching, fail for $d\ge2$, in each case for all sufficiently small $x_0$ depending on $S,\ell_0$. The construction attaining the Euclidean bound uses the singular amplification at the second evaluation.

### 6.3. Arbitrarily high degree with bounded initial penalty

For every $m\ge2$, take $m$ distinct eigenvalues
$$
 \lambda_j=1+\frac{m^2-1}{2}\left(1-\cos\frac{j\pi}{m-1}\right),
 \qquad 0\le j<m .
$$
Let $h_j$ be the Lagrange interpolation coefficients for evaluating a degree at most $m-1$ polynomial at zero from these nodes, and $H=\sum_j|h_j|$. Their signs are $(-1)^j$. The Chebyshev polynomial $T_{m-1}(1-2(t-1)/(m^2-1))$ takes exactly these signs on the nodes. By interpolation,
$$
 H=\cosh\left((m-1)\log\frac{m+1}{m-1}\right)<4 .
$$
Indeed $T_n(\cos\theta)=\cos(n\theta)$ and $T_n(\cosh t)=\cosh(nt)$ follow from the same recurrence, and the argument of the hyperbolic cosine is at most $2$. Set $w_j=1024|h_j|/H$ by selecting the corresponding components of $\ell_0$. Then $Z_0=1024$, $\|\ell_0\|\le32$ and $\operatorname{cond}(S)=m^2$. Weighted Cauchy on $1=\sum h_j p(\lambda_j)$ gives $r_{m-1}\ge1024/H^2>64$. Hence $d=m$.

The estimates can be made uniform enough to distinguish this from a fixed-dimension limit. In §6.1 take $g=6$, $e=1/(4m^3)$, so $C_0/e<4m^3$. Then every successful controller-first path reaches margin at most
$$
 (4m^3)^{(3^m-1)/2} x_0^{3^m}.
$$
For instance $x_0=1/(8m^2)$ suffices to force a margin below $2^{-3^m}$. The input parameters depend on $m$, with no claim about bit complexity of specifying arbitrary real entries. For an elementary two-coordinate example take $S=\operatorname{diag}(1,2)$ and $\ell_0=(10,10)^\top$. Here $r_1=\min_\alpha 100[(1-\alpha)^2+2(1-2\alpha)^2]=200/9$, so the controller-first margin has order $x_0^9$ and the best retained fraction has order $x_0^6$.

### 6.4. Nonzero disturbance dynamics

The exponent calculation used $C=0$ to isolate the mechanism. Here are two ways to specify its scope.

First, the exact obstruction survives in a game with another, coupled mode. Take the independent direct sum with the scalar game in §2, identity initial covariance, and block diagonal initial gains with zero gains in the added block. Block diagonal policies are preserved because flipping the signs of the added state and its two inputs leaves cost unchanged and negates the off-block gains. Differentiating that symmetry forces zero off-block gradients. The new mode stays at its saddle. The joint saddle is uniquely zero even allowing off-block deviations. To see this more generally for $A=0$ in these examples, $K=L=0$ is a strict saddle by summing the one-step inequalities with value matrix $I$, using $R_v-C^\top C>0$. At a stationary stable pair let $F=-BK-CL$ and let $P$ solve the closed-loop value equation. Differentiation gives $R_u K=B^\top PF$ and $R_v L=-C^\top PF$. Indeed differentiating the Lyapunov equation gives the gradient factors $2(R_uK-B^\top PF)$ and $-2(R_vL+C^\top PF)$ multiplied on the right by $\sum_{i\ge0}F^i(F^\top)^i$, which is invertible. Substitution then gives $K^\top R_uK-L^\top R_vL=-F^\top PF$, so $P=I$. Since $I+BR_u^{-1}B^\top-CR_v^{-1}C^\top$ is positive definite, $F=0$. The direct-sum initial controller has finite worst-case cost by the separate input bounds in the two independent modes, even for arbitrary coupled disturbance sequences.

Second, for controller first the absolute margin law survives up to constants in **one state with all disturbance channels active**, in the following order of limits. Fix $S,\ell_0$, then fix sufficiently small $x_0$. For every sufficiently small nonzero row $C$ the best achievable minimum margin is between $c_1x_0^{3^d}$ and $c_2x_0^{3^d}$, for positive constants independent of $x_0,C$. How small the coupling has to be may depend on $x_0$. One can take all entries nonzero in the eigenbasis of $S$. The saddle argument above applies. The starting controller has finite worst-case cost by the weighted estimate in §2 with $y=Cv$, since $(1+k_0^2)\|C\|^2<x_0^2\lambda_{\min}(S)$ for sufficiently small coupling.

For the lower bound on achievable safety use the finite controller-first construction through the update to $k=0$, followed by finitely many small steps taking it into a small ball about zero. This finite path persists with at least half its minimum margin by continuity. In a fixed small ball a sufficiently small fixed positive shared step contracts uniformly. Indeed the linearization of the descent-ascent field at zero for $C=0$ is $\operatorname{diag}(-4,-2S)$, and the Euler map with alternating evaluation has derivative of norm less than one there for small fixed step. Continuity of the derivative gives the claim on a common ball for small coupling. This proves the lower bound.

For the upper bound fix $g>0$ small enough to run §6.1 with threshold $2+2g$. Let $M x_0^{3^d}$ be its upper bound on the minimum margin through that crossing at zero coupling. Put $\tau=4M x_0^{3^d}$, taking $x_0$ sufficiently small. Suppose a perturbed controller-first trajectory converges while retaining absolute margin at least $\tau$. Stop at the first $Z_+\le 2+g$. We justify a uniform finite bound on **total step** up to this point, even though the number of rounds can be arbitrarily large.

Write $s=-k-C\ell$, $N=1+k^2-Z$, $D=1-s^2$. The fields used for ascent of $\ell$ and descent of $k$ are
$$
 -2(S\ell D+C^\top sN)/D^2,\qquad 2(sN-kD)/D^2.
$$
Choose a small $\beta>0$ depending on $g,\tau$. While $\|C\|\|\ell\|\le\beta$, $k\ge.9$, and the margin is at least $\tau$, we have $k\le1+\beta-\tau$. The controller velocity is at least $g$ for $Z>2+g$. In fact its numerator before multiplication by two is $k(Z-2)$ at $s=-k$, and its perturbation is bounded by $B\beta(1+Z)$ for an absolute $B$ when $\beta<.1$. Take $\beta$ small enough and use $D\le1$. Thus the controller is increasing, with the same upper bound at the intermediate evaluation, and total step is at most $2/g$. At that evaluation the disturbance field has norm bounded by $B_1(1+\|\ell\|)$, with $B_1$ depending only on $S,\tau$ for $\|C\|\le1$. Here $\|C\| Z\le\|S\|\beta\|\ell\|$. Iterating gives $1+\|\ell\|\le(1+\|\ell_0\|)\exp(2B_1/g)$ including the last disturbance update. Choosing $\|C\|$ smaller if necessary makes the bootstrap bound strict at every evaluation.

Run the zero-coupling trajectory with precisely this list of steps. For small enough $\|C\|$ it stays uniformly close through the stopped round. Explicitly, on a compact neighborhood of the bounded evaluation points with margin at least $\tau/2$, gradients are uniformly Lipschitz in policies and coupling. Each half-step increases a discrepancy $E$ to at most $(1+B_2\eta)E+B_2\eta\|C\|$ while in this neighborhood. Since the sum over half-steps is at most $4/g$, induction gives $E\le(\exp(4B_2/g)-1)\|C\|$, keeping the comparison inside the neighborhood, after shrinking $\|C\|$. This argument uses no continuity of the rule that chose the list. The comparison has margin at least $\tau/2$ and final penalty at most $2+2g$, contradicting §6.1. This proves the stated uniform constants in the specified order of limits. We do not infer the same exponent for fixed nonzero coupling as $x_0$ tends to zero.

## 7. Interpretation

For the original simultaneous policy gradient the answer is negative already with strict disturbance attenuation and scalar actions. Shortening a common step cannot turn an outward pointing field into an inward one. Alternating gradients are different because one evaluation occurs at a new state occupancy. This can make a successful step possible, and also make its required stability margin extremely small. The polynomial degree in (6) records a spectral approximation requirement, not the difficulty of solving the saddle equations. In that family the equilibrium itself is known exactly before taking any step.

These are mathematical proposals. Human review and priority assessment remain pending. The supporting code checks identities, exact examples and individual steps. It cannot verify infinite-time conclusions by enumeration.
