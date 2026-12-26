# Target-network stability and clipped projected Bellman dynamics

This note gives a partial answer to FrontierRL question FRL-828. It characterizes the ridge stability sets for two exact fixed-behavior policy-evaluation models and gives a sufficient condition for the unconstrained control ODE. It also gives counterexamples to uniqueness and convergence of the clipped projected Bellman iteration, together with sufficient convergence conditions for exact and sampled linear updates. The broader neural DQN question is discussed in [the literature review](review/literature.md).

## 1. Ridge stability for linear target-network models

Let $\Phi\in\mathbb R^{N\times K}$ have full column rank, $D\succ0$ be the diagonal stationary weights of a fixed ergodic behavior chain, and $P_\pi$ be the transition matrix under a fixed target policy. Use either states for importance-weighted value evaluation or state-action pairs for Q-evaluation. In the state formulation require $\pi(a\mid s)>0\Rightarrow\pi_b(a\mid s)>0$, and let $R(s)$ denote the mean immediate reward averaged over target actions and successors. This section concerns the discounted case. For $\gamma\in(0,1)$ and $\eta\ge0$, define
$$
C=\Phi^\top D\Phi,\quad B=\gamma\Phi^\top D P_\pi\Phi,\quad A=C-B,\quad
C_\eta=C+\eta I,\quad M_\eta=C_\eta^{-1}B.
$$
Write $W=\operatorname{range}(\Phi)$, $\Pi_D=\Phi C^{-1}\Phi^\top D$ and $b=\Phi^\top D R$ for the projected reward vector.

The stationary drift of the unprojected fast update is $b+B\theta-C_\eta w$. At a frozen target $\theta$ it has equilibrium $w_\eta^*(\theta)=C_\eta^{-1}b+M_\eta\theta$. This yields three distinct models.

- In the two-timescale Polyak limit the slow ODE is $\dot\theta=(M_\eta-I)\theta+C_\eta^{-1}b$.
- Exact fitting followed by a hard copy gives $\theta_{t+1}=M_\eta\theta_t+C_\eta^{-1}b$.
- A finite ratio $\zeta>0$ of target to online step sizes gives a coupled mean ODE with affine term $(b,0)^\top$ and Jacobian
  $$
  J(\eta,\zeta)=
  \begin{bmatrix}-C_\eta&B\\ \zeta I&-\zeta I\end{bmatrix}.
  $$
  Its characteristic polynomial is
  $$
  \det(zI-J)=\det\!\left[z^2I+z(C_\eta+\zeta I)+\zeta(A+\eta I)\right].
  \tag{1.1}
  $$
  The Schur complement proves the equality away from $z=-\zeta$, and polynomial identity extends it to all $z$.

The equations describe population dynamics. Zhang, Yao and Whiteson's Algorithm 1 includes two Euclidean ball projections. A common equilibrium $w=\theta$ strictly inside both balls allows local analysis with inactive projections. A global result also needs control of clipping along trajectories. Their Algorithm 3 additionally allows the stationary behavior weights to depend on $\theta$. An implementation with a finite number of hard-target SGD steps likewise need not equal the exact fitted map. [Zhang, Yao and Whiteson, Algorithms 1 and 3, Eq. (8), and §7](https://arxiv.org/pdf/2101.08862v10)

### Theorem 1. Evaluation stability sets

Define
$$
\mathcal S_{\rm H}
=\{\eta\ge0:\max_{\lambda\in\sigma(M_\eta)}\operatorname{Re}\lambda<1\},\qquad
\mathcal S_{\rm S}=\{\eta\ge0:\rho(M_\eta)<1\}.
$$
These are exactly the ridges giving global exponential stability of the reduced Polyak ODE and global geometric convergence to a unique equilibrium of the exact hard-copy map, respectively. The distinction between a unique globally stable point and mere convergence of individual orbits matters at the boundary. For example, a scalar exact map with slope $1$ and zero intercept fixes every input.

The infimum $\eta_{\inf}^\bullet=\inf\mathcal S_\bullet$ and tail threshold
$$
\eta_{\rm tail}^\bullet
=\inf\{a\ge0:(a,\infty)\subseteq\mathcal S_\bullet\}
$$
may differ. Each set contains a tail and is relatively open in $[0,\infty)$. Thus $\eta_{\inf}^\bullet$ may be zero even when zero is excluded. Since $\mathcal S_{\rm S}\subseteq\mathcal S_{\rm H}$, the two hard-copy thresholds are at least their Polyak counterparts.

At $\eta=0$, the change of basis $\Phi\mapsto\Phi G$ sends $M_0$ to $G^{-1}M_0G$. Equivalently $M_0$ represents $\gamma\Pi_D P_\pi|_W$ in the basis $\Phi$. On the full ambient space, $\gamma\Pi_D P_\pi$ adds zero eigenvalues when $K<N$, which leaves both strict stability tests unchanged. If $P_\pi W\subseteq W$, then $P_\pi\Phi=\Phi\Lambda$ and $M_0=\gamma\Lambda$, so $\rho(M_0)\le\gamma<1$ and both dynamics are stable at zero ridge. At positive ridge, an arbitrary change of basis need not preserve the penalty $\eta I$.

For any fixed $\eta$ the exact finite-$\zeta$ mean-ODE test is Hurwitz stability of (1.1). As $\zeta\downarrow0$, $K$ roots tend to the negative eigenvalues of $-C_\eta$. On the slow scale $z=\zeta u$, the characteristic determinant divided by $\zeta^K$ tends locally uniformly to $\det(u C_\eta+A+\eta I)=\det(C_\eta)\det(uI-(M_\eta-I))$. Root counts on disjoint small contours follow from Rouché's theorem. Thus $\max\operatorname{Re}\sigma(M_\eta)<1$ ensures coupled stability for every sufficiently small $\zeta>0$. A real part strictly greater than $1$ gives instability for every sufficiently small $\zeta>0$. Equality can yield either outcome. A real eigenvalue $1$ forces a zero root in (1.1). For a stable equality example, use
$$
P_\pi=\begin{bmatrix}0&1&0\\0&0&1\\1&0&0\end{bmatrix},\quad
d=(1/2,49/100,1/100),\quad
\Phi=\begin{bmatrix}0&1\\2/5&1\\3&0\end{bmatrix},\quad\gamma=6415/8328.
$$
An ergodic behavior mixture is obtained by taking probability $1/200$ on $P_\pi$ and using a second action whose state-$s$ row is $(d-\tfrac1{200}P_\pi(s,\cdot))/(1-\tfrac1{200})$. Every row of the resulting behavior kernel is $d$. Here $M_0$ has eigenvalues $1\pm i\sqrt{986149}/2776$. The four Hurwitz minors of (1.1) have positive leading terms of orders $1,1,\zeta^2,\zeta^4$ as $\zeta\downarrow0$. The leading coefficients are $724/625,\ 232223/1562500,\ 144351642305003/5644171875000000,\ 182637908148640905622501/434949818430000000000000000$.

**Semialgebraic tests.** For $\mathcal S_{\rm H}$, apply the strict Routh–Hurwitz test to $p_\eta(z)=\det[zC_\eta+A+\eta I]$, whose leading coefficient is positive. For $\mathcal S_{\rm S}$, apply it to
$$
q_\eta(z)=\det[z(C_\eta+B)+(C_\eta-B)]
$$
with the additional condition $\det(C_\eta+B)>0$. The Cayley transform $w=(1+z)/(1-z)$ takes the open left half-plane to the open unit disk. The value $w=-1$ corresponds to a drop in polynomial degree. In the stable case, $\det(C_\eta+B)>0$ follows from $\det C_\eta>0$ and $\det(I+M_\eta)>0$, since real eigenvalues are greater than $-1$ and complex eigenvalues occur in conjugate pairs. All signs depend on finitely many polynomial inequalities in $\eta$. Since $M_\eta\to0$ as $\eta\to\infty$, each stability set is a finite union of relative open intervals with an unbounded component.

The real crossings satisfy
$$
1\in\sigma(M_\eta)\iff-\eta\in\sigma(C-B),\qquad
-1\in\sigma(M_\eta)\iff-\eta\in\sigma(C+B).
$$
In particular every negative real eigenvalue $\mu$ of $C-B$ gives the lower bound $\eta_{\rm tail}^{\rm H}\ge-\mu$. A boundary can also occur through complex eigenvalues.

**Symmetric case and sufficient bounds.** For $B=B^\top$, $M_\eta$ is similar to $C_\eta^{-1/2}BC_\eta^{-1/2}$. The reduced Polyak criterion becomes $C_\eta-B\succ0$, and the hard-copy criterion becomes $C_\eta\pm B\succ0$. The infimum and tail thresholds therefore coincide. They are
$$
\eta_{\inf}^{\rm H}=\max(0,-\lambda_{\min}(C-B)),\qquad
\eta_{\inf}^{\rm S}=\max(0,-\lambda_{\min}(C-B),-\lambda_{\min}(C+B)).
$$
Where $C_\eta-B\succ0$, every $\zeta>0$ yields a Hurwitz coupled ODE. Indeed, multiplying the pencil by a unit complex eigenvector and its adjoint gives a scalar monic quadratic with strictly positive coefficients in both lower degrees. For arbitrary $B$, let $S=(A+A^\top)/2$. Then
$$
C_\eta(M_\eta-I)+(M_\eta-I)^\top C_\eta=-2(S+\eta I).
\tag{1.2}
$$
Consequently $S+\eta I\succ0$ suffices for reduced Polyak stability, and $\eta_{\rm tail}^{\rm H}\le\max(0,-\lambda_{\min}(S))$. The estimate $\rho(M_\eta)\le \sigma_{\max}(B)/(\lambda_{\min}(C)+\eta)$ gives $\eta_{\rm tail}^{\rm S}\le\max(0,\sigma_{\max}(B)-\lambda_{\min}(C))$.

**Fixed-behavior control.** Let $H$ be the Bellman optimality operator. For fixed $D$ the unprojected slow control field is
$$
F(\theta)=C_\eta^{-1}\Phi^\top D H(\Phi\theta)-\theta.
$$
Set $A_\pi=\Phi^\top D(I-\gamma P_\pi)\Phi$. Suppose the symmetric parts of $A_\pi+\eta I$ are uniformly positive definite over deterministic policies, with common smallest-eigenvalue lower bound $m>0$. This includes $\eta=0$ when the symmetric parts of the $A_\pi$ already share a positive lower bound. The segment identity in §2 gives
$$
(\theta_1-\theta_2)^\top C_\eta(F(\theta_1)-F(\theta_2))
\le -m\|\theta_1-\theta_2\|_2^2 .
\tag{1.3}
$$
It implies uniqueness of an equilibrium. With $\theta_2=0$, it gives a strictly inward field on a sufficiently large $C_\eta$-ellipsoid. For an explicit Brouwer argument, map the ellipsoid to itself by Euclidean projection of $\theta+hF(\theta)$ for any $h>0$. At a boundary fixed point, $F(\theta)$ would be a nonnegative multiple of the outward normal $C_\eta\theta$, contradicting strict inwardness. An interior fixed point therefore has $F(\theta)=0$. Taking that equilibrium as $\theta_2$ in (1.3) gives exponential decay in $\|\cdot\|_{C_\eta}$ at rate at least $m/\lambda_{\max}(C_\eta)$. This is a sufficient common quadratic certificate. A general necessary-and-sufficient control criterion or a transfer to the particular stochastic recursions with changing behavior or active projections requires further analysis.

### Evaluation and control examples

**1A. Positive ridge can be required.** Take two states and two actions that lead deterministically to the second and first states respectively, independent of the current state. The target always picks the first action, the behavior is uniform, $\Phi=(1,2)^\top$, and $\gamma=9/10$. Importance-weighted state evaluation has $D=I/2,\ C=5/2,\ B=27/10$. Both exact stability sets are $(1/5,\infty)$. At zero ridge the coupled pencil is $z^2+(5/2+\zeta)z-\zeta/5$, with one positive real root for every $\zeta>0$. This is a two-state example of the type studied in Tsitsiklis and Van Roy. [Tsitsiklis and Van Roy, 1997](https://people.eecs.berkeley.edu/~pabbeel/cs287-fa09/readings/TsitsiklisVanRoy-1997.pdf)

For the analogous untruncated control obstruction, use Chen, Clarke and Maguluri's Example 4.1 with order $(s_1,a_1),(s_1,a_2),(s_2,a_1),(s_2,a_2)$. Action $a_i$ selects $s_i$ with certainty, behavior is uniform, and we use the scaled feature and reward vector $\Phi=R=(1/4,1/2,1/2,1)^\top$ and $\gamma=9/10$. On the positive cone greedy actions are $a_2$, and $C=25/64,\ B_+=27/64$. The negative cone chooses $a_1$, giving $B_-=15\gamma/64$. Since the intercept $C_\eta^{-1}\Phi^\top D R$ is positive, the reduced unprojected ODE and exact untruncated fitted iteration grow from zero when $\eta\le1/32$. At equality the positive-cone drift is constant and the exact map has slope $1$. For $\eta>1/32$ the two scalar fitted slopes lie in $[0,1)$, which gives a single global attracting fixed point for both exact models. The all-positive cone also exhibits instability at $\eta=0$ in the coupled finite-ratio ODE: its linear part is cooperative with a positive eigenvalue, and the nonnegative orthant is forward invariant. The positive left eigenvector has strictly positive inner product with the reward forcing, giving exponential growth from zero. [Chen, Clarke and Maguluri, Example 4.1](https://arxiv.org/pdf/2203.02628v2#page=9)

**1B. Polyak and exact hard copies can differ.** Let $a_1$ swap the two states and $a_2$ move to the second state. The target chooses $a_1$, the behavior chooses it with probability $1/9$, and $\Phi=(3,-1)^\top$, $\gamma=9/10$. Then $d=(1/10,9/10)$, $C=9/5$ and $B=-27/10$. At zero ridge the reduced Polyak eigenvalue is $-5/2$, and the coupled ODE is stable for every $\zeta>0$. The exact hard-copy multiplier is $-3/2$, giving oscillatory divergence from any nonequilibrium initial condition at zero ridge. Its stability set is $(9/10,\infty)$.

**1C. Baird's mean ODE.** Use the $7\times8$ state features $X$ in Zhang, Yao and Whiteson's Appendix D.2. The upper six rows are $(2I_6,0,\mathbf1_6)$ and the last is $(0^\top,1,2)$. The behavior visits the states uniformly, and the target always goes to state 7. With $C=X^\top X/7$, $B=\gamma X^\top(\mathbf1_7 e_7^\top)X/7$, and $\eta>0$, the only nonzero eigenvalue of $M_\eta$ is
$$
\lambda_{\rm Baird}(\eta,\gamma)=\frac{\gamma(119\eta+26)}{(7\eta+2)(7\eta+13)}.
\tag{1.4}
$$
For example, decompose the feature space using the orthonormal basis $U=(\mathbf1_6/\sqrt6,e_7,e_8)$, with the first vector padded by two zeros. On its orthogonal complement $C=(4/7)I$ and $B=0$. On the span of $U$, $B$ is rank one, and the determinant of $B-\lambda(C+\eta I)$ restricted to this span is $-\eta\lambda^2(49\eta^2\lambda+105\eta\lambda+26\lambda-119\gamma\eta-26\gamma)/49$.

At $\eta=0$, $\ker X$ is spanned by $(1,1,1,1,1,1,4,-2)^\top$ and $W=\mathbb R^7$. Restricted to $(\ker X)^\perp$, the fitted map has the same spectrum as $\gamma P_\pi$. Thus for $\gamma=99/100$ the reduced ODE and exact hard-copy model on the identifiable subspace are stable on
$$
[0,\eta_-)\cup(\eta_+,\infty),\qquad
\eta_\pm=\frac{183\pm\sqrt{23089}}{1400}.
$$
The excluded interval contains $\eta=1/10$, where (1.4) equals $4169/4110>1$. In the full coupled ODE at $\eta=0$, the online component in $\ker X$ is constant and its target component tracks it.

At $\eta=0$, the restriction of (1.1) to the span of $U$ has determinant $z(z+\zeta)^2p(z)/49$, with
$$
p(z)=49z^3+(49\zeta+105)z^2+((105-119\gamma)\zeta+26)z+26(1-\gamma)\zeta .
$$
The other five feature modes give factors $(z+4/7)(z+\zeta)$ each. The cubic Routh–Hurwitz difference is
$$
7[(735-833\gamma)\zeta^2+(1575-1603\gamma)\zeta+390].
$$
At $\gamma=99/100$, positivity is equivalent to $2989\zeta^2+399\zeta-13000<0$. Because the leading, quadratic and constant coefficients of the cubic are strictly positive, a positive difference entails positivity of the linear coefficient as well. At
$$
\zeta_{\rm crit}=\frac{-399+\sqrt{155587201}}{5978}\approx2.0198
$$
the cubic factors as $(49z+c_2)(z^2+c_0/c_2)$, where $c_2,c_0$ are its quadratic and constant coefficients. The conjugate pair meets the imaginary axis at this value. This is a spectral stability boundary of the linear model. It puts the experiment's ratio $\beta/\alpha=1$ on the stable side of the corresponding mean ODE. The sampled constant-step-size dynamics, the positive-ridge traces and the control experiments involve additional mechanisms. [Zhang, Yao and Whiteson, Figure 1(b) and Appendix D.2](https://arxiv.org/pdf/2101.08862v10)

For a separate state-action evaluation calculation with the Appendix D.2 feature matrix, fix the target on the solid action and retain the fixed behavior policy. In the feature blocks for solid and dashed actions, $C_\eta$ is block diagonal, with solid block $C/7+\eta I$. The bootstrapped features use only the solid action, so $B$ is block lower triangular with solid block $B_{\rm value}/7$ and zero dashed diagonal block. The exact nonzero fitted eigenvalue is therefore (1.4) at $7\eta$, and the unstable ridge interval scales by $1/7$. Figure 1(c)–(d) uses greedy control with the same features.


**1D. Disconnected stability with full rank.** In the two-state construction of 1A choose $a_1$ in the behavior with probability $1/10$, giving $D=\operatorname{diag}(9/10,1/10)$, and use $\Phi=\left[\begin{smallmatrix}1&0\\2&1/2\end{smallmatrix}\right]$. The feature determinant is $1/2$, the Gram determinant is $9/400$, and $B$ has rank one. The nonzero eigenvalue of $M_\eta$ is
$$
\lambda(\eta)=\frac{9(890\eta+9)}{10(400\eta^2+530\eta+9)}.
\tag{1.5}
$$
It is $9/10$ at $\eta=0$ and $147/110$ at $\eta=1/10$. Both exact stability sets equal
$$
\left[0,\frac{271-\sqrt{72001}}{800}\right)
\cup
\left(\frac{271+\sqrt{72001}}{800},\infty\right).
$$
The positive endpoints are marginal, with eigenvalue $1$. They are distinct from the strictly unstable interval between them.

## 2. The clipped projected Bellman equation

Use a finite state-action space, rewards $R\in[0,1]^N$, $\gamma\in(0,1)$, and $r=(1-\gamma)^{-1}$. Assume that the fixed behavior policy has full action support and induces an irreducible, aperiodic state chain. Its stationary state-action weights are the diagonal of $D$. Require full-column-rank $\Phi$ with rows of $\ell_1$-norm at most one. Write $B_r=[-r,r]^N$, $\operatorname{clip}_r$ for coordinatewise truncation, and
$$
T_r(Q)=\operatorname{clip}_r(\Pi_D H(Q)).
$$
The Bellman operator $H$ maps $B_r$ into itself and fixes $Q^\star\in[0,r]^N$. The continuous map $T_r:B_r\to B_r$ has a fixed point by Brouwer. This is Eq. (17) of Chen, Clarke and Maguluri. Their Algorithm 1 instead approximates $T_r$ with a reset stochastic inner loop and hard copies. Its value iterate is $\hat Q_t=\operatorname{clip}_r(\Phi\hat\theta_t)$. [Chen, Clarke and Maguluri, Algorithm 1 and Appendix D.1](https://arxiv.org/pdf/2203.02628v2)

**Segment identity.** For any two values $Q,Q'$, subdivide the segment from $Q'$ to $Q$ at the finitely many isolated roots of pairwise action-value differences at each state. A greedy deterministic policy $\pi_j$ can be fixed on each open subsegment, and it attains the maximum at the endpoints by continuity. Telescoping the segment increments gives
$$
H(Q)-H(Q')=\sum_j a_j\,\gamma P_{\pi_j}(Q-Q'),\qquad a_j>0,\quad \sum_j a_j=1
\tag{2.1}
$$
with $a_j$ the lengths of the normalized subsegments. [Lee, Lemma 3.3](https://arxiv.org/pdf/2606.02645#page=7) gives the equivalent stochastic-policy representation. Coordinate clipping is 1-Lipschitz under every positive weighted $\ell_p$ norm.

### 2A. Multiple stable fixed points and a realizable example

Use two states and two actions, $\gamma=9/10$, state kernel $P=\left[\begin{smallmatrix}9/10&1/10\\1/2&1/2\end{smallmatrix}\right]$ for both actions, and behavior probabilities $(1/20,19/20)$ in the first state and $(1/2,1/2)$ in the second. Then the state chain is irreducible and aperiodic, its stationary distribution is $(5/6,1/6)$, and state-action weights are $d=(1/24,19/24,1/12,1/12)$. Take
$$
\Phi=(1,1/4,-1/4,-1/4)^\top,\qquad R=(1/100,1/100,1,1)^\top.
$$
The Gram coefficient is $c=13/128$. Every fixed point corresponds to a scalar root of $f(\theta)=\theta$, where
$$
f(\theta)=c^{-1}\Phi^\top D H(\operatorname{clip}_{10}(\theta\Phi)).
$$
Indeed if $Q=T_r(Q)$, choose $\theta=c^{-1}\Phi^\top D H(Q)$. Then $Q=\operatorname{clip}_{10}(\theta\Phi)$ and $f(\theta)=\theta$. Conversely every scalar root gives such a fixed point.

For $-40\le\theta\le0$, the maxima at the two states are $\theta/4,-\theta/4$, including when the first coordinate clips at $-10$. For $0\le\theta\le10$ they are $\theta,-\theta/4$. For $10\le\theta\le40$ they are $10,-\theta/4$. Thus $f$ equals $138\theta/325-29/75$, $447\theta/260-29/75$, and $16453/975-9\theta/1300$ on these pieces, respectively, and is constant beyond $\pm40$, with $f(-40)>-40$ and $f(40)<40$. Hence all three scalar roots are
$$
-377/561,\qquad 1508/2805,\qquad 65812/3927.
$$
The first and third attract locally with slopes $138/325$ and $-9/1300$ and select opposite actions at $s_1$. The middle root is unstable because its slope is $447/260>1$. Local attraction and instability carry over to values because every orbit enters the clipped feature image after one step, the scalar extraction map is continuous and locally Lipschitz, and at each root there is a locally unclipped coordinate with nonzero feature. All rewards are strictly positive.

For a separate example with realizability, use the features and transitions of control witness 1A with $R\equiv0$. Then $Q^\star=0\in W$. The scalar map has slope $27/125$ and intercept $216/25$ on $[10,20]$. It fixes $540/49$, producing a locally stable value fixed point $Q_+=(135/49,270/49,270/49,10)^\top$ with $\|Q_+-Q^\star\|_\infty=10$, the largest possible distance from zero in the box. The exact orbit initialized at zero stays zero in this zero-reward example.

### 2B. A unique fixed point, an attracting cycle, and stochastic nonconvergence

Take one state with a deterministic self-loop under two actions. Draw actions with the fixed behavior probabilities $1/25,24/25$. Let $\Phi=(1,-1/5)^\top$, $R=(1/2,1/20)^\top$, and $\gamma=9/10$. This is an irreducible, aperiodic state chain, both actions have positive probability, the feature has full column rank and normalized rows, and rewards lie in $(0,1]$. Its Gram coefficient is $49/625$. For input $Q=(q_1,q_2)^\top$, the output has form $\operatorname{clip}_{10}(\Phi\theta)$ with $\theta=13/98-(171/98)\max(q_1,q_2)$. On the clipped feature image the exact scalar update is
$$
f(\theta)=
\begin{cases}
-1697/98,&\theta\le-50\ \text{or}\ \theta\ge10,\\
13/98+171\theta/490,&-50\le\theta\le0,\\
13/98-171\theta/98,&0\le\theta\le10.
\end{cases}
\tag{2.2}
$$
It exceeds $\theta$ for $\theta\le0$, lies below $\theta$ for $\theta\ge10$, and has exactly one crossing on $(0,10)$, at $\bar\theta=13/269$. Therefore the unique value fixed point is $\bar Q=(13/269,-13/1345)^\top$. The optimal value $Q^\star=(5,91/20)^\top$ is outside $W$.

Let $J=[-949/9604,0]$ and $K_+=[13/171,13/98]$. Direct substitution gives $f(K_+)=J$, $f(J)\subset K_+$, and $f(0)=13/98$. The second iterate is affine on each interval with multiplier $-29241/48020$. Solving the two linear equations gives the attracting period-two orbit
$$
\theta_A=-4745/77261,\qquad \theta_B=8593/77261,\qquad f(\theta_A)=\theta_B,\quad f(\theta_B)=\theta_A .
$$
From zero the parity subsequences converge geometrically at rate $29241/48020$ per two outer iterations. The orbit lies in the interior of the box in value space, with alternating greedy actions, and $\|T_r^t(0)-\bar Q\|_\infty\ge1274/45999$ for $t\ge1$.

The same basin statement holds for every scalar initialization outside the preimages of $\bar\theta$. Negative iterates enter $[0,13/98]$ in finitely many steps, because their affine branch has positive intercept and slope less than one, and the plateau first maps into that branch. A positive input above $13/98$ maps to a negative value. Values in $(0,13/171)$ move away from $\bar\theta$ by a factor $171/98$ at each step while they stay in this interval, and on leaving enter $J\cup K_+$. The constant plateau value $-1697/98$ reaches $K_+$ in five more steps by (2.2). Consequently none of the preimages of $\bar\theta$ contains a plateau interval, and their union is countable. For arbitrary $Q_0\in B_{10}$, the preimage under $13/98-(171/98)\max(q_1,q_2)$ of this countable set is null and meager, since each level set lies in two coordinate lines.

**Fixed stochastic schedule.** For Algorithm 1, take a fixed positive step size $\alpha$ within the bound in its Theorem 3.1 and a fixed positive inner length $K\ge t_\alpha+1$. In each block the paper resets $\theta_{t,0}=0$ and samples each action afresh at the sole state. The upper bound ensures $0<\alpha\phi(a)^2<1$ for each action $a$. Conditional on the entire block choosing $a$, its terminal scalar parameter is exactly
$$
\theta_{t,K}=\frac{R(a)+\gamma\max_j\hat Q_t(a_j)}{\phi(a)}
                 [1-(1-\alpha\phi(a)^2)^K].
\tag{2.3}
$$
Since the two features have opposite signs, $\max_j\hat Q_t(a_j)\ge0$. Thus on every all-$a_1$ block the new scalar parameter is at least $\frac12[1-(1-\alpha)^K]>0$, whereas on every all-$a_2$ block it is at most $-\frac14[1-(1-\alpha/25)^K]<0$. These two block events recur almost surely, by independence across the disjoint blocks and their constant positive probabilities. Their signs and uniform separation are preserved in the first clipped value coordinate. Consequently the stochastic value iterates almost surely fail to converge. This is an infinite run of the published update with fixed $\alpha,K$. The recurrence argument uses fixed block probabilities. It gives no conclusion for an arbitrary schedule with increasing $K$ or decreasing $\alpha$.

**Increasingly accurate stochastic schedule.** Nonconvergence can also occur when the one-step population fitting error tends to zero. Use $I_-=[-3/25,-3/200]$, $I_+=[9/100,7/50]$. Equation (2.2) sends each interval into the interior of the other, and $f(0)\in\operatorname{int} I_+$. In all three cases the distance to the destination boundary exceeds $10^{-4}$. At outer step $t$, choose the within-block constant $\alpha_t\downarrow0$ and integer $K_t\uparrow\infty$ so that the conditional expectation of $|\theta_{t,K_t}-f(\hat\theta_t)|$ is at most $b_t2^{-t-3}$, where $b_t=10^{-4}2^{-t}$. The uniform inner bound described below before clipping, applied with a frozen target and conditioned on the start of the block, allows this choice. Markov's inequality and the union bound give probability at least $3/4$ that every scalar fitting error is at most $b_t$. On that event the iterates alternate between $I_+,I_-$. Since $f^2$ is an affine contraction on each interval and the two-step perturbations tend to zero, their two parity subsequences tend to $\theta_B,\theta_A$. This example uses a varying schedule and makes no assertion about every choice of $\alpha_t,K_t$.

### 3. Sufficient conditions for uniqueness and convergence

Let $\|\cdot\|_{v,p}=\|(\cdot)/v\|_p$ with positive coordinate weights $v$ and $1\le p\le\infty$. Denote its induced operator norm by the same symbol. If
$$
\kappa=\max_{\pi\ \mathrm{deterministic}}\gamma\|\Pi_D P_\pi\|_{v,p}<1,
\tag{3.1}
$$
then (2.1), the triangle inequality and coordinatewise nonexpansiveness give $\|T_r(Q)-T_r(Q')\|_{v,p}\le\kappa\|Q-Q'\|_{v,p}$. Banach's theorem gives a unique $\bar Q$, with $\|T_r^t(Q)-\bar Q\|_{v,p}\le\kappa^t\|Q-\bar Q\|_{v,p}$. Subtract $Q^\star$ and use $T_r(Q^\star)=\operatorname{clip}_r(\Pi_D Q^\star)$ to obtain
$$
\|\bar Q-Q^\star\|_{v,p}\le
\frac{\|\operatorname{clip}_r(\Pi_D Q^\star)-Q^\star\|_{v,p}}{1-\kappa}
\le\frac{\|\Pi_D Q^\star-Q^\star\|_{v,p}}{1-\kappa}.
\tag{3.2}
$$
In particular, realizability $Q^\star\in W$, together with (3.1), suffices for zero fixed-point bias even when $H(W)\nsubseteq W$.

**Sampled algorithm under (3.1).** For $e_t=\|\hat Q_{t+1}-T_r(\hat Q_t)\|_{v,p}$, the pathwise bound
$$
\|\hat Q_T-\bar Q\|_{v,p}\le \kappa^T\|\hat Q_0-\bar Q\|_{v,p}
+\sum_{t=0}^{T-1}\kappa^{T-1-t} e_t
\tag{3.3}
$$
holds for any sequence of approximate updates. Write $\lambda=\lambda_{\min}(C)>0$, $t_\alpha$ for the state-chain total-variation mixing time to tolerance $\alpha$, and $c_{v,p}=\|\mathbf1\|_{v,p}$. Use zero reset and a frozen target within each block. We impose
$$
\alpha(t_\alpha+1)\le\frac{\lambda(1-\gamma)^2}{130},
\qquad K\ge t_\alpha+1 .
$$
This verifies the step-size condition of Theorem B.1(4) used in Appendix B.2. Indeed, a transition triple $(S_k,A_k,S_{k+1})$ mixes to tolerance $\alpha$ in at most $t_\alpha+1$ steps, by starting from the successor and appending the action and successor kernel. The drift parameter is $\lambda$ and the two growth constants are bounded by $1$ and $1/(1-\gamma)$. The restriction on $\alpha$ alone in Theorem 3.1 does not uniformly imply the product condition. For example, take a symmetric two-state chain with one action, flip probability $u\in(0,1/2)$ and a single constant feature equal to one. Then $\lambda=1$ but the state distance at step $k$ is $(1-2u)^k/2$. The required time diverges at fixed small tolerance as $u$ decreases to zero. We use the stronger product condition throughout the applications of (3.4). Under this condition, Appendix B.2 Eq. (16) bounds the squared parameter error before clipping. Its constants are uniform in the starting state and the frozen target since all target values are clipped. Conditioning on the block start, applying Jensen, the row normalization and clipping gives
$$
\mathbb E[e_t\mid\mathcal F_t]\le
c_{v,p}\left[
\frac{2(1-\lambda\alpha)^{(K-t_\alpha-1)/2}}{\sqrt\lambda(1-\gamma)}
+\frac{24\sqrt{\alpha(t_\alpha+1)}}{\lambda(1-\gamma)}
\right].
\tag{3.4}
$$
Here $\mathcal F_t$ includes the block's start state and target. For a desired expected error $\varepsilon$ and fixed problem constants, choose $T=O(\log(1/\varepsilon))$, $\alpha$ of order $\varepsilon^2/\log(1/\varepsilon)$ with a sufficiently small constant, and $K=t_\alpha+1+O(\alpha^{-1}\log(1/\varepsilon))$ with a sufficiently large constant. Equations (3.3)–(3.4) give $\mathbb E\|\hat Q_T-\bar Q\|_{v,p}\le\varepsilon$ in $\widetilde O(\varepsilon^{-2})$ samples. The error is measured to $\bar Q$. Equation (3.2) separately bounds its distance to $Q^\star$. For fixed $\alpha,K$, (3.4) gives a remaining fitting-error bound even as $T$ grows. Increasing $K$ alone eliminates the transient term in (3.4), while the step-size term remains. An increasingly accurate schedule sends both terms to zero.

For one continuing trajectory, choose a deterministic per-block schedule $\alpha_t\downarrow0,\ K_t\uparrow\infty$ making the right side of (3.4) at most $2^{-2(t+1)}$. Both the product condition and the prescribed accuracy are feasible since $t_\alpha=O(\log(1/\alpha))$ for this fixed finite ergodic chain. Markov's inequality and Borel–Cantelli give $e_t\le2^{-(t+1)}$ eventually almost surely. For a bounded sequence of disturbances tending to zero, the geometrically weighted sum in (3.3) tends to zero, by splitting at any sufficiently late step and then sending $T$ to infinity. Thus $\hat Q_T\to\bar Q$ almost surely along this single continuing scheduled run. [Chen, Clarke and Maguluri, Algorithm 1 and Appendix B.2–B.3](https://arxiv.org/pdf/2203.02628v2)

**Scope of the uniform approximation error.** Without (3.1), any fixed point $\bar Q\in B_r$ still satisfies
$$
\|\bar Q-Q^\star\|_\infty
\le\frac{\|T_r(\bar Q)-H(\bar Q)\|_\infty}{1-\gamma}
\le\frac{\|\Pi_D H(\bar Q)-H(\bar Q)\|_\infty}{1-\gamma},
\tag{3.5}
$$
by the contraction of $H$ and clipping, since $H(\bar Q)\in B_r$. The residual in (3.5) is bounded by a supremum over $\operatorname{clip}_r(W)$ or $B_r$. Chen, Clarke and Maguluri define $E_{\rm approx}$ over $W\cap B_r$ in §3, then in Appendix B.1 apply it at clipped iterates. The substitution is immediate when those iterates lie in $W$. A clipped iterate need not lie in $W$, as 2A's zero-reward example illustrates. The same recursion with the supremum over $\operatorname{clip}_r(W)$ or $B_r$ is valid. The contraction-to-$\bar Q$ bound (3.3) applies independently of this choice of approximation domain. [Chen, Clarke and Maguluri, §3, Appendix B.1 and Appendix D.1](https://arxiv.org/pdf/2203.02628v2)

**Order-preserving regime.** If $\Pi_D$ is entrywise nonnegative, $T_r$ is continuous and order-preserving. Iteration from $-r\mathbf1$ increases to the least fixed point and iteration from $r\mathbf1$ decreases to the greatest. This follows by bounding the two monotone sequences, passing to limits, and comparing with any fixed point. If the two limits agree, every exact orbit converges by coordinatewise squeezing. Also $T_r(0)\ge0$, so from zero the exact iteration increases to a fixed point even if there are others.

For a single nonnegative feature with $b=\Phi^\top D R>0$, the scalar map $f(\theta)=(\Phi^\top D\Phi)^{-1}\Phi^\top D H(\operatorname{clip}_r(\Phi\theta))$ is concave and nondecreasing on $[0,\infty)$. In fact the next-state maximum there is $\min(\theta\max_a\phi(s,a),r)$. Because $f(0)>0$, $f(\theta)/\theta$ is strictly decreasing on $(0,\infty)$ by concavity. Continuity and boundedness of $f$ give a unique positive crossing. For $\theta\le0$, $f(\theta)\ge f(0)+s_-\theta$, where $s_-=\gamma(\Phi^\top D\Phi)^{-1}\Phi^\top D P_{\pi_{\min}}\Phi$ and $\pi_{\min}(s)\in\arg\min_a\phi(s,a)$. If $s_-<1$, the lower bound exceeds $\theta$, proving global uniqueness. For Example 4.1 the negative-branch slope is $3\gamma/5$. The $3\gamma/4$ intermediate expression in Appendix C.3 is inconsistent with the displayed dot product and the final $3\gamma/5$ coefficient implicit in Lemma 4.1. Scaling the features and rewards as in 1A preserves the slope and gives a version under the standing reward and feature bounds. [Chen, Clarke and Maguluri, Example 4.1, Lemma 4.1 and Appendix C.3](https://arxiv.org/pdf/2203.02628v2)

**2C. Error and norm examples.** With one action per state, take $P=\left[\begin{smallmatrix}1/2&1/2\\1&0\end{smallmatrix}\right]$, $d=(2/3,1/3)$, $R=(1,1/2)^\top$, $\gamma=1/2$, and $\Phi=(1,7/9)^\top$. Then $Q^\star=(9/5,7/5)^\top\in W$ and $\gamma\|\Pi_DP\|_\infty=225/422<1$. Equation (3.2) gives zero bias, while the point $Q=-2\Phi\in W\cap B_2$ already gives $\|T_r(Q)-H(Q)\|_\infty/(1-\gamma)=190/211$. Thus the single-point bound can be strictly smaller than the uniform error bound. For a separate three-state example take $P=\mathbf1\mathbf1^\top/3,\ D=I/3,\ \gamma=9/10$, and $\Phi=(1/5,1/5,1)^\top$. The induced norms of $\gamma\Pi_D P$ in unweighted $\ell_\infty$, stationary $D$-norm, and $\Phi$-weighted $\ell_\infty$ are $7/6,\ 7/10,\ 49/90$, respectively. The latter two certify (3.1). More generally, $\Pi_D$ is $D$-nonexpansive, so $\max_\pi\gamma\|P_\pi\|_D<1$ also suffices for (3.1).

## 4. Neural DQN scope

The linear results distinguish optimal-value realizability from Bellman completeness and give a precise setting in which realizability and a contraction suffice. The maximal-bias example is realizable. The period-two example has a different reward and feature choice and is nonrealizable. These examples leave the general neural SGD question to separate analysis. Existing results already give finite-sample, gradient-based neural DQN guarantees in restricted settings, including close initialization, structured networks and controlled exploration. See the primary-source comparisons in [the literature review](review/literature.md).

[Summary](summary.md) · [Verification scope](review/scope.md) · [Worked exercise](exercise.md)
