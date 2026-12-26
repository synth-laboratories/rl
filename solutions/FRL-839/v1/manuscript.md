# The exact exploration cost of adaptive LQR

Consider a fully observed linear system with unknown transition and input matrices. A controller that knows the matrices would feed the state back through a fixed gain. How much more does it cost to learn that gain from the trajectory being controlled?

There is a useful way to measure the experiment performed by a controller. Fit one fixed feedback matrix to its actions by least squares, allowing the fit to use the entire trajectory. The energy in the residuals is an unavoidable part of regret. The same residuals determine how well one can distinguish an error in the input matrix from an error in the transition matrix. Accounting for these two roles together gives a sharp constant.

## 1. Model and headline results

We study the state-feedback part of [Tsiamis, Ziemann, Matni and Pappas, Open Problem 4](https://arxiv.org/pdf/2209.05423v2#page=25), with the terminal cost in [FRL-839](../../../questions/FRL-839/v1/). The system and cost are
$$
x_{t+1}=Ax_t+Bu_t+w_t,\qquad
\sum_{t=0}^{T-1}(x_t^\top Qx_t+u_t^\top R u_t)+x_T^\top P x_T .
$$
Here $x_t\in\mathbb R^d$, $u_t\in\mathbb R^m$, $d,m\ge1$, $x_0$ is fixed, $(A,B)$ is stabilizable, $Q,R\succ0$ are known, and $w_t$ are independent $N(0,W)$ with $W\succ0$. We use full-rank process noise as in the tutorial's standard formulation. The experiment observes states and actions. It does not observe parameter-dependent advice, including the optimal value or terminal matrix. All causal, possibly randomized, measurable policies are allowed. There is no amplitude constraint. The horizon is known. We take expected cost minus the optimal expected cost, denoted by $\mathcal R_T(\pi,\theta)$ at $\theta=(A,B)$.

Use the stabilizing Riccati solution $P$, and put
$$
H=R+B^\top PB,\qquad K=-H^{-1}B^\top PA,\qquad F=A+BK,\qquad
X=W+FXF^\top .
$$
The last equation defines the stationary covariance under optimal feedback. Define the two quantities
$$
C=W^{1/2}PF X^{1/2},\qquad g=\|C\|_F .
\tag{1}
$$
Square roots of positive matrices are symmetric. Matrix norms with subscript $F$ are Frobenius norms. An operator norm between matrix spaces uses their Frobenius inner products unless stated otherwise.

The local minimax regret $V_T(\theta,r)$ is the infimum over policies of the supremum of $\mathcal R_T$ on the closed Frobenius ball of radius $r$ about the pair $\theta$. Thus the two squared matrix distances add. Both matrices are unrestricted locally. Policies in this definition can know the center, radius and $W$. For each fixed center, all sufficiently small balls are stabilizable. All asymptotics are for a fixed center, fixed dimensions and fixed positive definite matrices. Threshold horizons may depend on them. Constants multiplying the leading expressions in the theorems are universal.

**Theorem 1 (sharp local constant).** Suppose $r=r_T>0$ tends to zero.

* At $A\ne0$, if $r^2\sqrt T\to\infty$, then
$$
V_T(\theta,r)=(2+o(1))\,m g\sqrt T.
\tag{2}
$$
* At $A=0$, if $r^3\sqrt T\to\infty$, let
$$
S=(Q^{-1}+BR^{-1}B^\top)^{-1},\qquad
h=\|W^{1/2}S\|_{\rm op}\,\|W^{1/2}\|_{\rm op}.
$$
Then
$$
V_T(\theta,r)=(2+o(1))\,m h r\sqrt T .
\tag{3}
$$

For example $r=T^{-1/8}$ works simultaneously for both cases. In (2) no invertibility or minimum singular value assumption on $F$ is needed. Even if only one state direction contributes to $C$, all $m$ input directions enter. Equation (3) describes regret on a shrinking **ball** at a plant whose own optimal action is always zero.

**Theorem 2 (one policy without a nominal model).** There is a single horizon-dependent policy using only $d,m,Q,R,T$ and the observed trajectory, with no known stabilizer, center, radius or noise covariance, such that for every fixed compact subset of stabilizable plants, uniformly on that subset,
$$
\mathcal R_T(\pi,\theta)\ \le\
2m\sqrt T\, g(\theta)
+ O\left((T^{1/3}+T^{5/12}\sqrt{g(\theta)})\,(\log T)^c\right).
\tag{4}
$$
The hidden constant and finite exponent $c$ may depend on the compact set and fixed problem data. In particular the same policy attains (2), and (3) at $r=T^{-\alpha}$ for every $0<\alpha<1/6$. For (3) with arbitrarily slow divergence of $r^3\sqrt T$ we also give a local policy. This provides an explicit choice of a function of the center and horizon alone for the survey's “some shrinking neighborhood” quantifier, by substituting $T^{-1/8}$ in (2)–(3).

**Theorem 3 (shape and timing).** The energy of an efficient experiment concentrates in the metric $H$. In physical input coordinates, a residual design proportional to $I_m$ has sharp local cost equal to (2) or (3) times
$$
\frac{\sqrt{\operatorname{tr}H\ \operatorname{tr}H^{-1}}}{m}.
\tag{5}
$$
This is one exactly when $H$ is scalar and can be arbitrarily large even for two inputs. Independent Gaussian probes with a suitable covariance attain both optima. An efficient policy for the unrestricted problem must accumulate its residual information before every fixed positive fraction of the horizon, in the precise local sense of §6. Continuing to inject nonnegligible fresh white noise late in the horizon precludes the sharp constant even when $H$ is scalar. We specify the classes carefully because changing gains can create additional information beyond the nominal input noise.

**Theorem 4 (every radius).** There is a single explicit design formula $\mathcal L_T+\mathcal I_T$ given in §8 such that, for every positive $r_T\to0$, eventually
$$
\tfrac1{40}(\mathcal L_T+\mathcal I_T)
\ \le\ V_T(\theta,r_T)\ \le\
3(\mathcal L_T+\mathcal I_T).
\tag{6}
$$
It involves ordinary finite-dimensional matrix optimization and a one-dimensional integral. It has no recursive dependence on adaptive controllers. This extension describes the transitions at $T^{-1/4}$ and $T^{-1/6}$, much smaller radii and the cost of estimating what is visible under nominal feedback. An expression independent of $r$ cannot be comparable at **every** shrinking radius.

Theorem 1 gives a leading equivalent. Theorem 4 gives bounds up to constants, including in transition regimes. Theorem 5 in §8 describes the limiting coefficients there using two Gaussian estimation experiments. These are statements for all sufficiently large finite horizons in the local sense above. They do not give a uniform burn-in over plants approaching a loss of stabilizability, and do not address a partially observed state or rank-deficient process noise.

## 2. Identities and earlier work

The Riccati and stationarity identities are
$$
P=Q+K^\top R K+F^\top P F,\qquad RK+B^\top PF=0.
$$
Subtracting the optimal cost $x_0^\top P x_0+T\operatorname{tr}(PW)$ and completing the square gives exactly
$$
\mathcal R_T(\pi,\theta)=
\mathbb E_\theta\sum_{t<T}\|H^{1/2}(u_t-K x_t)\|^2.
\tag{7}
$$
Indeed the difference of successive expected state potentials contributes
$(Ax_t+Bu_t)^\top P(Ax_t+Bu_t)-x_t^\top P x_t+\operatorname{tr}(PW)$ conditional on the state and action. Finite regret ensures the second moments used here. This representation is standard, see [Ziemann and Sandberg, Remark 2.1](https://arxiv.org/pdf/2201.01680v4#page=10). We count the action at time zero.

Write $\dot F_0=\dot A+\dot B K$ for the change in the dynamics with the gain **held fixed**. Differentiation gives
$$
\begin{aligned}
\dot P-F^\top\dot P F &= \dot F_0^\top PF + F^\top P\dot F_0,\\
H\dot K &= -\dot B^\top P F - B^\top(\dot P F+P\dot F_0).
\end{aligned}
\tag{8}
$$
In the first equation the coefficients of $\dot K$ vanish by stationarity. For a Schur matrix $F$, $Y\mapsto Y-F^\top Y F$ is invertible by its convergent series. As $H\succ0$, the implicit function theorem gives smooth local solutions and the first derivative above. Nearby solutions remain stabilizing and coincide with the optimal pair by the square identity and uniqueness. The same argument gives smoothness of $X$ and the positive square roots used below. In particular
$$
\dot F_0=0\quad\Longrightarrow\quad
\dot K=-H^{-1}\dot B^\top PF .
\tag{9}
$$
These are precisely the directions invisible under nominal optimal feedback.

The inverse formula $F=(I+BR^{-1}B^\top P)^{-1}A$ shows that $g=0$ exactly when $A=0$. At $A=0$, $K=0$, $P=Q$ and $X=W$. In a neighborhood of such a center, writing $B'$ for the input matrix at the nearby plant and allowing $B'$ to vary, one has
$$
P=Q+O(\|A\|_F^2),\quad X=W+O(\|A\|_F^2),\quad
PF=(Q^{-1}+B'R^{-1}B'^\top)^{-1}A+O(\|A\|_F^3).
\tag{10}
$$
This follows from the two identities and $K,F=O(\|A\|_F)$. Therefore the maximum of $g$ over the ball is $rh+O(r^2)$. The norm of $D\mapsto W^{1/2}S D W^{1/2}$ on the Frobenius space is the product of the two operator norms, attained at a rank-one matrix made from singular vectors. In (10) and later estimates a bare matrix big-O may use the Frobenius norm.

### What is being sharpened?

* The invisible directions, (9), and perturbing controls to estimate them are central to [Simchowitz and Foster, Lemma 2.1 and Theorems 1–2](https://arxiv.org/pdf/2001.09576v4#page=8). Their dimension and horizon result permits system-dependent factors. [Wang and Janson](https://feicheng-wang.github.io/2023cdcLQRregret.pdf#page=1) obtain the square-root rate in probability without the earlier logarithmic loss.
* [Ziemann and Sandberg, Theorem 4.1](https://arxiv.org/pdf/2201.01680v4#page=16) derive local information lower bounds using controller derivatives and van Trees inequalities. [Wagenmaker, Simchowitz and Jamieson](https://arxiv.org/pdf/2102.05214v2#page=8) develop task-weighted local estimation and experiment design, including for LQR, with a separate exploration budget and subsequent decision. Here each control used for identification incurs the actual online regret.
* [Liu, Theorem 1](https://arxiv.org/pdf/2609.37063v1#page=7) characterizes the power or logarithm of the horizon for structured models at radius proportional to $T^{-1/4}$, allowing constants depending on the nominal instance. The change of behavior between $A=0$ and $A\ne0$ at that radius is consistent with this classification. [Liu, Proposition 1](https://arxiv.org/pdf/2609.37063v1#page=9) also gives arbitrary-radius bounds. In particular the upper bound in the identifiable case already contains the logarithmic and quartic terms, and the nonidentifiable lower bound includes the transition between $Tr^2$ and $\sqrt T$, up to instance-dependent factors and additive constants. Our formulas concern an unrestricted pair of matrices and the coefficients as functions of the plant.

The argument below uses the **observed residual Gram matrix** twice on the very same sample path. This yields a lower bound which adds the cost of learning to the cost of estimation, retaining both leading constants. It also makes the timing of the experiments testable via prefixes.

### A stability estimate used throughout

On a compact neighborhood of a fixed stabilizable plant, the optimal closed loops have uniformly summable powers, by continuity and finite coverings. Locally one can also choose a single positive quadratic norm in which all nearby closed loops contract, by solving the strict Lyapunov inequality at the center. This remains true with nearby fixed feedback gains. Any use of a compact set below can be reduced to finitely many such neighborhoods.

Write $e_t=u_t-Kx_t$ at the true plant and couple with the optimal trajectory $x_t^\circ$ using the same noise and initial state. The difference is the stable convolution of $Be_t$ with the powers of $F$, so
$$
\sum_{t\le T}\|x_t-x_t^\circ\|^2\le c_0\sum_{t<T}\|e_t\|^2.
\tag{11}
$$
Here and in intermediate estimates $c_0,c_1,\ldots$ may depend on the fixed problem. Equation (11) follows by Cauchy–Schwarz with weights $\|F^j B\|_{\rm op}$ and summation. On a segment of length $l$, the optimal state Gram divided by $l$ differs from $X$ in mean square by $O(1/l)$ uniformly in the segment start. The means and transient covariances decay geometrically and the cross-covariances are bounded by $c_0\gamma^{|i-j|}$ for some $\gamma<1$. Expanding the fourth moments of a Gaussian gives the claimed bound entry by entry. In particular the same statement holds in the coordinates $X^{-1/2}x$ with limit $I$.

## 3. A lower bound that charges both parts of regret

### Local coordinates and a diffuse experiment

For (2) take the center as a base plant. For (3) take a base plant with the original $B$ and
$A_c=(1-\eta)rD_0$ where $\|D_0\|_F=1$ attains the norm in (10). Here $\eta\downarrow0$ sufficiently slowly. For this section, **undecorated** $K,H,F,X,C,g$ refer to the base. Use subscripts $\theta$ for a perturbed plant. Write
$$
E=g\sqrt T,\quad z_t=X^{-1/2}x_t,\quad
v_t=H^{1/2}(u_t-Kx_t).
$$
In either case $E\to\infty$, $r\sqrt E\to\infty$, $E=O(\sqrt T)$ and $\sqrt T/E^{3/2}\to0$. At the moving base, $g\sim rh$.

Use coordinates $L\in\mathbb R^{d\times d}$, $M\in\mathbb R^{d\times m}$ for the parameter change
$$
\delta B=W^{1/2}M H^{1/2},\qquad
\delta A=W^{1/2}L X^{-1/2}-\delta B K .
$$
After subtracting $Fx_t+BH^{-1/2}v_t$ from $x_{t+1}$ and whitening by $W^{-1/2}$, the observation is $Lz_t+Mv_t+\xi_t$ with independent standard normal innovations. Give the entries of $L,M$ independent centered normal priors of respective standard deviations $T^{-3/8},a/\sqrt E$ where $a\to\infty$ very slowly. Let $\mathcal A$ be the event
$\|L\|_F\le aT^{-3/8}$, $\|M\|_F\le a^2/\sqrt E$.
Choose $a\le\log T$ so slowly that $a^k$ times each of
$$
(r\sqrt E)^{-1},\qquad \sqrt T/E^{3/2},\qquad T^{-1/24}
$$
tends to zero for every fixed $k$. Such a choice follows e.g. by taking the logarithm of one plus the minimum reciprocal, using $rh\sqrt T$ for $E$ at the moving base, then taking $\eta=1/a$ there. The event $\mathcal A$ places the parameter inside the ball and has complement of probability $O(\exp(-c_0 a^2))$. We use the full Gaussian law to compute posteriors. No regret bound, optimal controller or stability is required outside $\mathcal A$. Finite-horizon observations and finite-valued policies are defined there as well.

The true scaled target and its linearization satisfy on $\mathcal A$
$$
Y=\sqrt{T/E}\, H^{1/2}(K_\theta-K)X^{1/2},
\qquad Y_0=-\sqrt{T/E}\, M^\top C,\qquad
\|Y-Y_0\|_F=o(1).
\tag{12}
$$
In fact (8)–(9) give an error bounded by a constant times
$\sqrt{T/E}(a T^{-3/8}+a^4/E)$. Both targets are $O(a^2)$ there. Under the full law $Y_0$ has $L^p$ norm bounded by a constant times $a$ for every fixed finite $p$, with the constant allowed to depend on $p$.

### A path identity and a posterior identity

Fix any finite set of fractions $0<s\le1$ including 1. At fraction $s$ use the matrices $Z,V$ with columns $z_t,v_t$ up to, but excluding, $\lfloor sT\rfloor$. Denote the orthogonal projector onto the row space of $Z$ by $\Pi_Z$ and define
$$
S_s=V(I-\Pi_Z)V^\top/E,\qquad
\widehat Y_s=\sqrt{T/E}\ VZ^\top(ZZ^\top)^{-1}.
$$
Use a pseudoinverse if needed. Projection removes nominal feedback, so $E S_s$ is also the physical action residual Gram conjugated by $H^{1/2}$. The residual Grams increase in positive semidefinite order, by fitting each scalar linear combination of outputs. Least squares gives pathwise
$$
\frac1E\sum_{t<\lfloor sT\rfloor}\|H^{1/2}(u_t-K_\theta x_t)\|^2
=\operatorname{tr}S_s+
\|(\widehat Y_s-Y)(ZZ^\top/T)^{1/2}\|_F^2 .
\tag{13}
$$
We use (13) on $\mathcal A$ where $H_\theta=(1+o(1))H$ in the sense of two-sided matrix inequalities.

Include all policy random seeds in the observed history $\mathcal F_s$, together with the states through $x_{\lfloor sT\rfloor}$. Conditional densities of successive observations multiply. For a fixed realization of the history the regressors are fixed in this likelihood, even for a history-dependent policy. The posterior for each row of $(L,M)$ is Gaussian with precision the sum of its prior precision and the joint regressor Gram. Rows are conditionally independent. Taking the Schur complement gives the marginal precision for each row of $M$,
$$
\Lambda_s=E a^{-2} I+VV^\top-
VZ^\top(ZZ^\top+T^{3/4}I)^{-1}ZV^\top .
$$
Consequently with $\mu_s=\mathbb E[Y_0\mid\mathcal F_s]$,
$$
p_s:=\mathbb E[\|Y_0-\mu_s\|_F^2\mid\mathcal F_s]
=(T/E)\|C\|_F^2\operatorname{tr}\Lambda_s^{-1}
=\operatorname{tr}(\Lambda_s/E)^{-1}.
\tag{14}
$$
In particular $p_s\le ma^2$. This is an exact finite-sample calculation. It does not invoke an asymptotic efficiency principle for adaptive experiments.

### Removing the exceptional paths

Write $R_*$ for the worst expected regret in the ball. It suffices to treat sequences with $R_*/E$ bounded, by passing to subsequences. There is a common event $\mathcal G\subset\mathcal A$ on which, for all the chosen fractions,
$$
ZZ^\top/T=s I+o(1),\qquad \|V\|_F^2/E\le a^{20},
\qquad \Pr(\mathcal G^c)=O(a^{-20}).
$$
Indeed, on $\mathcal A$ the actual loss sum in (7) exceeds $a^{20} E/10$ with joint probability $O(a^{-20})$ by Markov's inequality. Impose the complementary bound. Also impose that the optimal state Grams divided by $T$ are within $a^{-1}$ of $s X_\theta$ at each prefix, which costs $O(a^2/T)$ by §2. The normalized Frobenius distance between the actual and optimal state sequences is then $O(a^{10}\sqrt{E/T})$ by (11), and $X_\theta-X=o(1)$. This proves the first assertion. The second follows by the triangle inequality with (12), since $V$ is the sum of the actual errors in base coordinates and $\sqrt{E/T}\, Y Z$.

On $\mathcal G$ one has
$$
S_s+a^{-2}I\ \preceq\ \Lambda_s/E\ \preceq\ S_s+\rho_T I,\qquad
\rho_T=a^{-2}+O(a^{20}T^{-1/4})\ \longrightarrow\ 0 .
\tag{15}
$$
This follows by diagonalizing $ZZ^\top$ and using that its minimum eigenvalue is at least $sT/2$. The ridge correction to the projector has norm at most $2T^{-1/4}/s$.

Project $\widehat Y_s$ in Frobenius norm onto the closed ball of radius $a^3$ and call the result $J_s$. On $\mathcal G$ this can only reduce its Euclidean error against $Y$. On $\mathcal G^c$ the **unconditional** contribution to $\mathbb E\|J_s-Y_0\|_F^2$ is $o(1)$ by the clipping radius, Cauchy–Schwarz and the fourth moment of $Y_0$. Equations (7) and (13) bound the mean square of the unprojected errors against $Y$ on $\mathcal G$ by $O(1/s)$. Thus replacing $Y$ by $Y_0$ in the clipped error costs $o(1)$ there by (12). Denote expectation with indicator of $\mathcal G$ by $\mathbb E_{\mathcal G}$. At the full horizon we obtain
$$
\frac{R_*}{E}
\ \ge\ \mathbb E_{\mathcal G}\operatorname{tr} S_1+
\mathbb E p_1+\mathbb E\|J_1-\mu_1\|_F^2-o(1).
\tag{16}
$$
Indeed we integrate the actual loss only on $\mathcal G$, extend the clipped error to the full law and apply the conditional mean identity there. The conditioning in (14) never includes $\mathcal G$.

For $x\ge0$ one has $x+1/(x+\rho_T)\ge2-\rho_T$. Apply this to the eigenvalues of $S_1$ using (15). This proves the lower halves of (2) and (3). If $R_*/E\to2m$, then
$$
\mathbb E_{\mathcal G}\|S_1-I\|_F\to0,\quad
\mathbb E p_1\to m,\quad
\mathbb E\|J_1-\mu_1\|_F^2\to0 .
\tag{17}
$$
For the first assertion the expected sum on $\mathcal G$ of $(x+\rho_T-1)^2/(x+\rho_T)$ tends to zero, so use Cauchy–Schwarz and the bounded expected trace. Now (15) and the tangent bound $1/y\ge2-y$ give $\liminf\mathbb E p_1\ge m$, and (16) forces the two remaining conclusions. The use of both unknown matrices matters. Setting $L=0$ a priori would replace residual energy in (15) by raw energy, including information already paid for by the fitted gain.

## 4. Matching local designs

In §§4–6 write $g_*=g(\theta_*)$ at a nonzero center $A_*\ne0$ and $g_*=rh$ at a zero center. Use $E_*=g_*\sqrt T$ for design. In both cases $E/E_*\to1$ for the base used in §3. A star on a matrix denotes the center and ordinary matrices here refer to the true plant. We give two ways to realize any fixed positive definite physical design $D\in\mathbb R^{m\times m}$. The resulting regret is, uniformly in the ball,
$$
E_*\left[\operatorname{tr}(H_*D)
+\frac{g^2}{g_*^2}\operatorname{tr}(H_*^{-1}D^{-1})+o(1)\right].
\tag{18}
$$
There is no dependence on the unknown plant in the choice of design.

### Estimation and transient costs

We record some elementary estimates. In this section bounds stated in moments hold in every fixed finite $L^p$, uniformly for large $T$, with constants allowed to depend on $p$.

1. With a fixed feedback $K_p$ close to $K_*$ and bounded initial moments, states under this gain have bounded moments. The same holds if independent Gaussian input perturbations of bounded covariance are added. This follows by summing the stable impulse response. On a block of $n$ steps without probes, regress $x_{t+1}$ on $x_t$ to estimate $F_p=A+BK_p$. Use $A_*+B_*K_p$ if the state Gram has minimum eigenvalue below $n\lambda_{\min}(W)/2$. The error is $O(n^{-1/2})$ in moments. Indeed the noise-state cross sum has norm $O(\sqrt n)$ in moments by the scalar martingale moment inequality applied entrywise (or by expanding even moments with conditional Gaussian increments). The Gram differs from $n$ times the stationary covariance by $O(\sqrt n)$ in moments. To see this, write $U_t=x_tx_t^\top-X_p$ where $X_p$ is stationary. Then $U_{t+1}-F_p U_t F_p^\top$ is a martingale difference with bounded moments. Sum and invert the Lyapunov map, retaining bounded endpoint terms. The floor event thus has probability $O(n^{-k})$ for every fixed $k$. These arguments work for a gain chosen from the past at block start. Projecting an estimate onto a known closed convex neighborhood containing its true value preserves the error order.
2. If a fixed final gain $\widehat K$ in this neighborhood is used for $l$ steps from an initial state $y$, conditional on that gain and state the sum of expected state outer products is $l X_{\widehat K}+O(1+\|y\|^2)$ by the geometric series. Here $X_{\widehat K}$ uses the true dynamics. Its difference from $X$ is $O(\|\widehat K-K\|_F)$. Thus an error of order $\sqrt{E_*/T}$ in moments and starting state of order $O(1+\sqrt{E_*})$ give final regret
$$
l\,\mathbb E\|H^{1/2}(\widehat K-K)X^{1/2}\|_F^2 +o(E_*).
\tag{19}
$$
Hölder's inequality controls the possible dependence on the starting state.

All local policies may use a sufficiently small fixed closed gain ball about $K_*$ and a fixed parameter neighborhood where the maps in §2 have bounded derivatives and their gains lie in this ball. Use $K_*$ if an estimate leaves the parameter neighborhood. Later Taylor expansions with these fixed cutoffs remain valid in moments. Indeed in each application the pre-cutoff errors have all moments of polynomially vanishing order, so the exceptional probability is smaller than every inverse power of $T$ by taking high moments. Projection onto the gain ball has the same property for estimates that concentrate in its interior.

### Choosing a pilot

The purpose of the pilot is to get a gain $K_p$ and an estimate $\widehat F_p$ of the dynamics at **that** gain. We need
$$
n=o(T),\quad n\gg T/E_*,\quad
\|\widehat F_p-F_p\|_F=O(n^{-1/2}),\quad
n\,\|\!K_p-K\|_F^2=o(E_*)
\tag{20}
$$
in moments, with pilot regret $o(E_*)$. In particular $\|\!K_p-K\|_F=o(E_*/\sqrt T)$.

* For $A_*\ne0$ use $K_p=K_*$ for $n=\lceil\sqrt T/r\rceil$ steps. The gain error is $O(r)$.
* For $A_*=0$ first use zero controls for $\lceil\sqrt T\rceil$ steps to estimate $A$. This costs $O(\sqrt T\, r^2)$ in expected regret. With $B_*$ and that estimate compute $K_p$, and use it for $n=\lceil\sqrt T/r^2\rceil$ steps. Its error is $O(T^{-1/4}+r^2)$ in moments, since $K(0,B')=0$ for every $B'$ and hence the derivative in $B'$ is $O(r)$ at the true $A$. This block costs $O(r^{-2}+\sqrt T\,r^2)=o(E_*)$ under $r^3\sqrt T\to\infty$.

In each case estimate $\widehat F_p$ on the $n$ steps with gain $K_p$. This proves (20).

### Pulses or white noise, followed by a fixed gain

Add probes $b_t$ to the pilot feedback, so $u_t=K_p x_t+b_t$. One choice uses $m$ consecutive actions with probes $\sqrt{E_*}D^{1/2}e_j$ in basis order. Regress $x_{t+1}-\widehat F_p x_t$ on these probes for $\widehat B$. Collect the pulse noises in columns. Then
$$
\widehat B-B=E_*^{-1/2} W^{1/2} N D^{-1/2}+O(n^{-1/2})
\tag{21}
$$
in moments, with $N$ a $d\times m$ standard normal matrix. Indeed the pulse states have moment norms $O(1+\sqrt{E_*})$. The $m$ actions cost $E_*\operatorname{tr}(HD)+o(E_*)$ by (20) and Cauchy–Schwarz.

Alternatively take a fresh block of $n$ probes $b_t=\sqrt{E_*/n}D^{1/2}\zeta_t$, with $\zeta_t$ independent standard Gaussian inputs. They have bounded covariance. Use the same regression with a fallback to $B_*$ if the sample covariance $U=n^{-1}\sum\zeta_t\zeta_t^\top$ has minimum eigenvalue below $1/2$. Its deviation from $I$ is $O(n^{-1/2})$ in moments, so fallback has superpolynomially small probability. Conditional on the probes, the noise term has the form
$E_*^{-1/2}W^{1/2}N U^{-1/2}D^{-1/2}$ with standard normal $N$, by orthonormalizing the probe rows. On the accepted event the difference from the leading term in (21) has order $O((nE_*)^{-1/2})$. The extra term due to $\widehat F_p-F_p$ has this order as well because $\sum x_t\zeta_t^\top$ is $O(\sqrt n)$ in moments by martingale differences. Thus (21) holds, extending $N$ across fallback by the same orthonormalization almost surely. The probe block again costs $E_*\operatorname{tr}(HD)+o(E_*)$ by (20).

Take $\widehat A=\widehat F_p-\widehat B K_p$. Use the optimal gain for the estimates, with the fixed cutoff above, from then on. The visible change at $K$ is
$\widehat F_p-F_p+(\widehat B-B)(K-K_p)$.
By (8)–(9) the gain error is
$$
\widehat K-K
=-E_*^{-1/2}H^{-1}D^{-1/2}N^\top W^{1/2}PF
+o(\sqrt{E_*/T})
\tag{22}
$$
in moments. Specifically the remainder is of order
$n^{-1/2}+E_*^{-1}+\|K_p-K\|_{L^{2p}}/\sqrt{E_*}$ in $L^p$, which suffices by (20) and $\sqrt T/E_*^{3/2}\to0$. Since $\mathbb E[N^\top CC^\top N]=g^2 I$, equations (19) and (22) give (18). Taking $D=H_*^{-1}$ proves Theorem 1.

For both implementations, the physical residual Gram divided by $E_*$ converges in probability to $D$, uniformly on the ball. Here is a verification relevant to Theorem 3. Subtract the final feedback from **all** the actions. The remaining sequence differs from the probes, padded with zeros, by a sequence of energy $o(E_*)$ in expectation. For the pilot and probe blocks this follows by (20), (22), and their combined state energy of order $O(n+E_*)$ in moments. For the preliminary zero block use the cost bound above and (22). There is no residual after the switch. The probe Gram divided by $E_*$ tends to $D$. Projection of the probes on all state rows removes $o(E_*)$ energy, since the full state Gram has minimum eigenvalue of order at least $T$ with probability tending to one by (11), and the state energy during probing is $o(T)$ in probability. Indeed the squared norm of the cross Gram is at most the product of those two block energies. This proves the claim using nonexpansiveness of projection.

## 5. Removing prior knowledge of the plant

We prove (4). In this section $\widetilde O$ allows a fixed power of $\log T$ with constants uniform on the specified compact set. No compact-set information is supplied to the policy. We describe the large-horizon procedure, with zero actions if the fixed block lengths do not fit. All time-limited loops stop at $T$.

### A bounded search for the initial estimate

Enumerate rational gains in a fixed order with zero first. Let $n_0=\lceil T^{1/3}\rceil$, $n_1=\lceil T^{2/3}\rceil$. For each candidate $K_j$ run $u_t=K_j x_t+\zeta_t$ with independent standard normal inputs. Abandon the candidate at the first next state exceeding
$$
(\log T)(\|x_{\rm start}\|+\log T)
$$
in norm, where $x_{\rm start}$ is the state at the beginning of its trial. Stop searching at the first $n_0$-step trial with no breach. Regress $x_{t+1}$ on $(x_t,u_t)$ in that trial to estimate $A,B$ and use the residual covariance for $W$. Compute the pilot gain $K_p$ from these estimates and plug all estimates into $g,H$ to get $\bar g,\bar H$.

Run $n_1$ steps under $K_p$ with no probes to estimate $F_p$ by ordinary least squares. Then apply the $m$-pulse procedure of §4 with
$$
q=\sqrt T\max(\bar g,T^{-1/6}),\qquad D=\bar H^{-1}
$$
in place of $E_*,D$. Use its final estimate and fixed gain for the remaining steps.

The following safety conventions are part of this policy. Switch permanently to the backup below if a required fit, stabilizing Riccati solve or definiteness test fails, if there is insufficient time after a trial, if a state or a gain norm exceeds $T$, or if the planned additive input has norm exceeding $T$. Test before applying the action, using the backup at the current state on failure. This bounds the ordinary command by $T(1+\|x_t\|)$, allowing a single state overshoot.

The backup starts the enumeration afresh without additive inputs. Use a gain until the first state of norm exceeding $T(\|x_{\rm start}\|+T)$ in that trial and then advance. Replace gains of norm exceeding $T$ by zero in this backup. On the compact set there is a finite $j_*$ such that for every plant one of the first $j_*$ gains is uniformly stabilizing at that plant, with common geometric-series bounds. Indeed each plant admits a rational stabilizing gain on an open neighborhood, and a finite subcover suffices. Thus, for large $T$, if all process noises have norm at most $T$, the backup makes at most $j_*$ trials. Each breach including its one-step overshoot enlarges the state by at most a polynomial factor in $T$ relative to $1+\|x_{\rm start}\|$. The same is true of any entry state to the backup. Total loss in (7) is therefore polynomially bounded on this event, including for arbitrarily bad estimates.

On the complementary event the bound on all commands gives total loss bounded by
$(c_0 T)^{c_1 T}(1+\max_t\|w_t\|)^2$. Its contribution to expected loss is negligible by Cauchy–Schwarz and the $O(T\exp(-c_2 T^2))$ tail. As a result we can discard events of superpolynomially small probability when upper bounding the actual cost. Here and below this means $O(T^{-k})$ for every fixed $k$.

### High-probability estimates with stopped trials

Except on an event of superpolynomially small probability all process and input noises have norm at most $\log T$. On this event the first uniformly stabilizing candidate cannot breach its threshold for large $T$, by the geometric-series bound. Induction over at most $j_*$ trials gives polylogarithmic bounds on all search states and inputs, including the single overshoot of a failed trial. The search has regret $\widetilde O(T^{1/3})$ on this event in the pathwise sum (7).

We give details of the regression guarantees since the successful trial could use an unstable gain. For a fixed deterministic start time and candidate among the first $j_*$, consider continuing that gain for all $n_0$ steps, regardless of test outcomes, from the actual state at the start. Use fresh noises from the same independent arrays indexed by clock time. For each step after the first, conditional on the history just before $w_{t-1}$ and $\zeta_t$, the joint regressor is Gaussian with random mean and covariance
$$
\begin{pmatrix}I&0\\K_j&I\end{pmatrix}
\begin{pmatrix}W&0\\0&I\end{pmatrix}
\begin{pmatrix}I&K_j^\top\\0&I\end{pmatrix}.
$$
The conditioning includes $\zeta_{t-1}$ and all earlier regressors. The minimum eigenvalue is bounded below uniformly. Along any fixed unit direction the absolute projection exceeds a fixed positive threshold with conditional probability bounded below, by the uniform density bound. Applying the bounded-difference martingale inequality to the indicators minus their conditional means gives a lower bound $c_0 n_0$ on that directional Gram except with exponentially small probability. Take a $T^{-2}$ net of the sphere of polynomial cardinality. On a successful trial under the polylogarithmic bounds, the Gram has operator norm at most $n_0$ times a polylogarithm, so the same bound with a smaller constant holds for its minimum eigenvalue.

For each entry of the cross sum of regressors with $w_t$, truncate the regressor to zero when it exceeds the deterministic polylogarithmic envelope just proved. This is predictable before $w_t$. Conditional Gaussian exponential moments give a bound of $\sqrt{n_0}$ times that envelope times $\log T$ outside a superpolynomially small event, with a fixed multiplier for the noise scale. The empirical process-noise covariance differs from $W$ by $\widetilde O(n_0^{-1/2})$ by Gaussian square concentration on coordinates and their pairwise sums. Union bound over the polynomially many deterministic starts and candidates. The actual successful block agrees with one of these continuations. The regression error is $\widetilde O(n_0^{-1/2})$, and the residual covariance differs from the empirical noise covariance by a cross-Gram times inverse Gram times transposed cross-Gram divided by $n_0$, of order $\widetilde O(1/n_0)$.

By smoothness, $K_p-K,\bar H-H,\bar g-g$ are all $\widetilde O(T^{-1/6})$ on this good event. For $g$ only Lipschitz continuity is needed. The pilot is then uniformly stable and the state bound remains polylogarithmic. Conditional on its start, the same Gram argument for states alone and the same predictable truncation give $\widehat F_p-F_p=\widetilde O(T^{-1/3})$. This block costs $\widetilde O(T^{1/3})$ in the pathwise sum. None of these high-probability events requires an assumption on the tail behavior of an uncontrolled unstable plant.

### Retaining the leading expectation

Put $q_0=\sqrt T g$. On the preceding event,
$$
T^{1/3}\le q\le c_0\sqrt T,\quad |q-q_0|=\widetilde O(T^{1/3}),\qquad
q+q_0^2/q=2q_0+\widetilde O(T^{1/3}).
\tag{23}
$$
Impose the logarithmic noise bound through the pulse block. The states in that block have norm $\widetilde O(\sqrt q)$ and the pathwise loss is $mq+\widetilde O(T^{1/3})$, including the error in $D$ and the pilot-feedback cross term. The estimated $B$ has error $q^{-1/2}W^{1/2}N D^{-1/2}+\widetilde O(T^{-1/3})$. Both the visible error and the square of the parameter error are $\widetilde O(T^{-1/3})$. The final gain therefore satisfies
$$
\widehat K-K=-q^{-1/2}H^{-1}D^{-1/2}N^\top W^{1/2}PF
+\widetilde O(T^{-1/3}).
$$
The displayed leading term has norm $\widetilde O(T^{-1/4}\sqrt g+T^{-1/3})$, since $g/\sqrt q\le T^{-1/2}(\sqrt q+|q-q_0|/\sqrt q)$ and (23) holds. In particular the gain is uniformly stabilizing on the good event up to the switch. All tests of the wrapper are inactive there and remain inactive when later noises also satisfy the logarithmic bound.

To integrate the final loss, conditional on the history at the switch on this good prefix, use the expected cost of running the fixed gain **without** the wrapper over all future noises. Nonnegativity bounds its contribution on the good continuations, and the actual bad continuations were already controlled. The transient in (19) is bounded by a polylogarithm times $(1+q)(T^{-1/2}g+T^{-2/3})$. Replacing the stationary covariance by $X$ costs at most $T$ times a constant times the cube of the gain error. Squaring the expansion above, all these errors and the cross term fit within
$\widetilde O(T^{1/3}+T^{5/12}\sqrt g)$.
For the leading square, conditional on the history before the pulses we can again drop the restriction on pulse noises by nonnegativity. The standardized matrix $N$ has independent standard normal entries under this conditioning. Its contribution is at most
$$
(q_0^2/q)\operatorname{tr}(H^{-1}D^{-1})
=m q_0^2/q+\widetilde O(T^{1/3}).
$$
Combining with the pulse charge and (23) pointwise on good pre-pulse histories proves (4). For $A_*=0$ and $r=T^{-\alpha}$, (10) gives $g\le rh+O(r^2)$, and each remainder in (4) is $o(r\sqrt T)$ for $\alpha<1/6$. This proves the policy assertion.

## 6. Which experiments attain the constant?

### Shape

Let $U$ be the full action matrix and $\Pi$ the orthogonal projection onto the row space of the full state matrix (the $T$ states used for decisions). Define the physical residual design
$$
D_T=U(I-\Pi)U^\top/E_*.
$$
Call an experimental sequence isotropic in residuals if its distance from the ray $\{b I_m:b\ge0\}$ tends to zero in probability uniformly in the local ball. This definition allows random scale and arbitrary adaptation. It includes the scalar white-noise block of §4. Under the prior of §3 it then follows that $S_1$ approaches the ray through $H_*$ in probability. Equation (16) gives
$$
\liminf R_*/E_* \ \ge\
\inf_{b>0}\left(b\operatorname{tr}H_*+b^{-1}\operatorname{tr}H_*^{-1}\right)
=2\sqrt{\operatorname{tr}H_*\,\operatorname{tr}H_*^{-1}}.
\tag{24}
$$
For precision, restrict to $\mathcal G$ and to a distance from the ray going to zero slowly enough to have probability tending to one. If $\operatorname{tr}S_1$ is bounded then $D_T$ is bounded and $S_1=(E_*/E)H^{1/2}D_T H^{1/2}$ has limit points on that ray. If a limit is singular the inverse bound in (15) diverges. For unbounded traces take the trace term itself. This compactness argument proves the pointwise lower limit on those events and hence (24). The minimizing scalar $b=\sqrt{\operatorname{tr}H_*^{-1}/\operatorname{tr}H_*}$ is achieved by (18). Cauchy–Schwarz on the eigenvalues gives (5). For example $d=1,m=2,A_*=1/2,B_*=0,Q=W=1,R=\operatorname{diag}(1,L)$ gives factor $(1+L)/(2\sqrt L)$.

### Allowing other experiments alongside white noise

There is also a sharp answer when only part of the experiment is constrained. Suppose
$$
u_t=f_t+\sqrt{\lambda_t}\,\zeta_t
$$
where $f_t\in\mathbb R^m$ and $\lambda_t\ge0$ are both chosen before the independent fresh standard normal vector $\zeta_t$. Allow any dependence on observed history, including $x_t$, and on independent randomness. Require uniformly in the local ball, in probability,
$$
\max_t \lambda_t/E_*\to0,\qquad
\sum_t \lambda_t/E_*\ge b-o(1)
$$
for a fixed $b\ge0$. For this class the sharp coefficient of $E_*$ is
$$
\sum_{i=1}^m (d_i+1/d_i),\qquad
d_i=\max(1,b\ell_i),\quad \ell_i=\lambda_i(H_*).
\tag{25}
$$
Thus a small white component can coexist with the unrestricted optimum. For a specified nontrivial white component there is a threshold. The formula includes a strict loss whenever $b\lambda_{\max}(H_*)>1$.

To prove it, assume $R_*=O(E_*)$. Conditional centering in (7) implies
$\sum\mathbb E(\|f_t-Kx_t\|^2+\lambda_t)=O(E_*)$ uniformly, with $K$ the true gain. Denote the matrices of these mean deviations, white inputs and states by $U_0,N_b,Z_x$. We have in probability, uniformly,
$$
\begin{aligned}
N_b N_b^\top&=(\textstyle\sum\lambda_t) I+o(E_*),\\
N_b U_0^\top&=o(E_*),\qquad N_b Z_x^\top=o(\sqrt{T E_*}).
\end{aligned}
$$
Indeed these centered sums are martingales entrywise. The sums of conditional second moments divided by the squared scales are bounded by a constant times $\max_t\lambda_t/E_*$ times
$(\sum\lambda_t+\|U_0\|_F^2)/E_*+\|Z_x\|_F^2/T$, which is tight before multiplication by the vanishing maximum, by (11). Stop before any increment making the normalized variance sum exceed $\epsilon$, use the second-moment inequality and then send $\epsilon$ to zero. Since $Z_x Z_x^\top/T$ approaches the true positive definite covariance, projection removes $o(E_*)$ white energy and the projected cross terms remain $o(E_*)$. It follows that
$$
D_T= U_0(I-\Pi)U_0^\top/E_*+I\sum\lambda_t/E_*+o(1).
$$
Thus in the compactness argument of (24) each limiting scaled $S_1$ dominates $b H_*$. Eigenvalue monotonicity and scalar minimization of $x+1/x$ give (25). For the upper bound diagonalize $H_*$ and use physical design $D$ with entries $d_i/\ell_i$ in this basis. In the white block of §4 generate its probes as the sum of independent Gaussians with covariances $(E_*/n)(D-bI)$ and $(E_*/n)bI$. The former is drawn as part of $f_t$ before the latter. The same regression uses their sum. This proves (25). It also explains why an unrestricted choice of $f_t$ with arbitrarily little added white noise cannot by itself define a strict penalty.

### Timing

Suppose $R_*/E_*\to2m$. For each fixed $s>0$ up to 1 we claim
$$
S_s\ \longrightarrow\ I
\quad\text{in probability under the local law of §3}.
\tag{26}
$$
This holds also under that law restricted and renormalized to $\mathcal A$. It asserts a necessary property under local alternatives, without claiming that every single plant must be equally difficult.

Here are the details. For $0<s<b\le1$ split the prefix $b$ at $s$. The squared-error minimum for each block is no larger than its error at the joint fit. On $\mathcal G$ the excess due to having one joint fit satisfies
$$
\operatorname{tr}(S_b-S_s)\ \ge\
\left(\frac{sb}{b-s}-o(1)\right)
\|\widehat Y_b-\widehat Y_s\|_F^2 .
\tag{27}
$$
Indeed set $A_1,A_2$ equal to the two state Grams in $z$ coordinates divided by $T$. If $J'$ is the second block fit, the normal equations give
$(J'-\widehat Y_b)A_2=(\widehat Y_b-\widehat Y_s)A_1$.
The two excess errors sum to the quadratic form with right weight
$A_1+A_1 A_2^{-1}A_1$ on $\widehat Y_b-\widehat Y_s$. It tends to $(s+s^2/(b-s))I$. The separate second-block residual is nonnegative. This proves (27).

For a fixed finite chain of fractions use the same $\mathcal G$ throughout. Put $d_s=m-\mathbb E_{\mathcal G}\operatorname{tr}S_s$. By (17) and monotonicity $d_s\ge-o(1)$. We show backwards that $d_b=o(1)$ implies $d_s=o(1)$ whenever $s>b/(1+b)$. First, $J_b-\mu_1\to0$ in mean square. For $b=1$ this is (17). For $b<1$ use (27) between $b$ and 1 and the fact that the common clipping is nonexpansive, with negligible complement by the $a^3$ bound. By conditional orthogonality,
$$
\begin{aligned}
\mathbb E\|\mu_1-J_s\|_F^2
&=\mathbb E\|Y_0-J_s\|_F^2-\mathbb E p_1\\
&\ge\mathbb E p_s-\mathbb E p_1\ \ge\ d_s-o(1),
\end{aligned}
$$
using (15), the inverse tangent and (17). This mean square is bounded by §3. Thus $\mathbb E\|J_b-J_s\|_F^2\ge d_s-o(1)$. Applying (27) once more, with clipping,
$$
d_s+o(1)\ \ge\ (sb/(b-s)-o(1))\, d_s .
$$
The multiplier is strictly above one under the stated condition. This proves the induction step. From 1 we can reach any fixed $s>0$ by increasing the reciprocal in finitely many steps each smaller than 1. Monotonicity and (17) now give (26) as well as $\mathbb E_{\mathcal G}\|S_s-I\|_F=o(1)$.

There is a direct implication for white exploration. Let $\widehat K_s$ be the unscaled least-squares fit of actions on states in the prefix. On $\mathcal G$,
$$
\frac1E\sum_{t\ge\lfloor sT\rfloor}^{T-1}
\|H^{1/2}(u_t-\widehat K_s x_t)\|^2
=\operatorname{tr}(S_1-S_s)+
\|(\widehat Y_s-\widehat Y_1)(Z_1 Z_1^\top/T)^{1/2}\|_F^2
$$
where $Z_1$ denotes all state columns in $z$ coordinates. This is the error at the prefix fit on the whole sample minus its prefix residual. For $s<1$ the right side tends to zero in probability by (27) and the preceding result.

Suppose a policy adds a fresh independent conditionally Gaussian perturbation at time $t$ with predictable physical covariance $D_t$, allowing an arbitrary predictable mean including the current state. Then necessarily
$$
\sum_{t\ge\lfloor sT\rfloor}^{T-1}\operatorname{tr}D_t/E_*
\ \longrightarrow\ 0
\quad\text{in probability under the same alternatives}.
\tag{28}
$$
To see this use the sequential filtration, revealing the perturbations as drawn, rather than the enlarged sigma fields used to compute posteriors. The prefix fit is available on this tail. For the tail errors $e'_t=u_t-\widehat K_s x_t$, completing the Gaussian square bounds the conditional Laplace transform of $\|e'_t\|^2/E_*$ at $\lambda>0$ by
$\det(I+2\lambda D_t/E_*)^{-1/2}$. The noncentral exponential factor is at most one, including for singular covariance by continuity. Multiplying by the square root of that determinant at each step yields a nonnegative product of conditional mean at most one per factor. Thus the probability that the normalized error sum is at most $\delta$ while the normalized covariance trace sum is at least $c>0$ is bounded by
$e^{\lambda\delta}/\sqrt{1+2\lambda c}$,
since the product of determinants dominates one plus the sum of all the nonnegative eigenvalue increments. Let $T\to\infty$, $\delta\downarrow0$ and then $\lambda\to\infty$. This proves (28). At $A_*\ne0$ it rules out the sharp constant for the usual standard deviation proportional to $(t+1)^{-1/4}$ at every step with any fixed positive multiplier, even with arbitrary adaptive feedback. The same reasoning excludes approach along any subsequence for that schedule.

Equations (24)–(28) prove Theorem 3. As a check on normalization, for a physical mean-zero input added to a fixed feedback at the true gain, the charge in (7) is the squared **$H$-norm**. An unweighted squared perturbation as in [the survey's (40)](https://arxiv.org/pdf/2209.05423v2#page=20) requires a corresponding normalization of the perturbation to agree with completion of squares.

## 7. A design calculation for smaller neighborhoods

We turn to Theorem 4. Unscaled matrices in §§7–11 refer to the fixed center unless otherwise indicated. We use Euclidean coordinates for all matrix spaces and write an adjoint as a transpose. Define the following positive operator for positive semidefinite $P_0,J$ of the same dimension,
$$
\mathcal C(P_0,J)=P_0^{1/2}(I+P_0^{1/2}J P_0^{1/2})^{-1}P_0^{1/2}.
$$
This equals $(P_0^{-1}+J)^{-1}$ on the support of $P_0$ with $J$ compressed there, extended by zero elsewhere. $P_0$ will allocate squared radius and is unrelated to the Riccati matrix $P$. Write
$$
\mathcal P_r=\{P_0\succeq0:\operatorname{tr}P_0\le r^2\},\qquad
\Phi(G,P_0,J)=\operatorname{tr}G\mathcal C(P_0,J)G^\top .
$$
Use $\mathcal P_r$ on the parameter space of the map $G$. Suppose $M_i$ are linear observation maps, $G$ is a target map, and $w_i>0$. The following identity will let us use one linear estimator per observation without knowing the direction of the parameter:
$$
\begin{aligned}
&\inf_{L_i}\sup_{\|v\|\le r}
\sum_i w_i\left(\|(G-L_i M_i)v\|^2+\|L_i\|_F^2\right)\\
&\hspace{12mm}=\max_{P_0\in\mathcal P_r}
\sum_i w_i\,\Phi(G,P_0,M_i^\top M_i).
\end{aligned}
\tag{29}
$$
On the left, the matrices $L_i$ need not act on observations of the same dimension. The loss is the mean square for separate linear fits with identity noise covariances. Cross-correlations do not matter. To verify (29), replace $vv^\top$ by $P_0$ in the quadratic form. This leaves the supremum unchanged by the spectral theorem. The function is affine in $P_0$, convex and coercive in the estimators. Minimax interchange (Sion's theorem) applies by compactness on the covariance side. At fixed $P_0$ complete squares to get $L_i=GP_0M_i^\top(I+M_iP_0M_i^\top)^{-1}$ and use the matrix inversion identity. In particular $\Phi$ is continuous, concave in $P_0$ as an infimum of affine functions, and decreasing and convex in the information matrix $J$ by order reversal and convexity of inversion. The latter convexity also follows by writing $y^\top A^{-1} y$ as the supremum over $z$ of $2y^\top z-z^\top A z$. Derivatives in $J$ use $d\mathcal C=-\mathcal C(dJ)\mathcal C$, including for singular $P_0$.

Here is a useful consequence when $J_D$ depends linearly on a physical design $D\succeq0$ and is positive semidefinite for each such design. Let
$$
I(G)=\min_{D\succeq0}\max_{P_0\in\mathcal P_r}
\left\{\operatorname{tr}HD+T\,\Phi(G,P_0,J_D)\right\}.
\tag{30}
$$
The minimum exists by coercivity, and minimax interchange gives a saddle $(D_0,P_0)$ by continuity and compactness of $\mathcal P_r$. With $\Sigma=\mathcal C(P_0,J_{D_0})$,
$$
T\operatorname{tr}G\Sigma G^\top\ \ge\ I(G)/2,\qquad
T\operatorname{tr}G\Sigma J_D\Sigma G^\top\ \le\ \operatorname{tr}HD
\quad(D\succeq0).
\tag{31}
$$
Indeed the second inequality is the one-sided derivative along $+D$ at the minimizing design for this $P_0$. It is an equality at $D_0$ by varying scale, also when $D_0=0$. Since $\Sigma J_{D_0}\Sigma\preceq\Sigma$ this implies the first inequality. This way of converting a saddle into a smaller covariance $\Sigma$ will allow compactly supported alternatives.

## 8. Formula for every shrinking radius

Split the space of parameter increments into the invisible subspace of (9) and its orthogonal complement $\mathcal V$. Put $L_0=(I_m+KK^\top)^{-1/2}$. The map
$$
v\longmapsto (-vL_0 K,vL_0),\qquad v\in\mathbb R^{d\times m},
$$
is an isometric parametrization of the invisible subspace. For $u=(a_u,b_u)\in\mathcal V$ define
$$
M u=W^{-1/2}(a_u+b_u K)X^{1/2},\quad
J=M^\top M,\quad
G_{\rm v}u=H^{1/2}\dot K[u]X^{1/2}.
$$
Here $M$ is invertible between $\mathcal V$ and the $d\times d$ matrices by the kernel description. The subscript $\mathrm v$ denotes **visible**. The natural information cost is
$$
\mathcal L_T=\max_{P_0\in\mathcal P_r}
\int_0^T\Phi(G_{\rm v},P_0,t J)\,dt .
\tag{32}
$$
For $D\succeq0$ of size $m\times m$ use the observation and information on invisible coordinates
$$
M_D v=W^{-1/2}vL_0 D^{1/2},\qquad J_D=M_D^\top M_D .
$$
This $J_D$ is linear in $D$ as a quadratic form. The cost of learning by additional excitation is
$$
\begin{aligned}
A\ne0:\qquad&
Gv=-H^{-1/2}L_0 v^\top PF X^{1/2},\quad \mathcal I_T=I(G),\\
A=0:\qquad&
G_U v=-r H^{-1/2}v^\top S U W^{1/2},\quad
\mathcal I_T=\max_{\|U\|_F\le1} I(G_U).
\end{aligned}
\tag{33}
$$
Here $Gv$ means application of $G$ to $v$ and $S$ is from (3). At a zero center $L_0=I$. The maximization over $U$ is **outside** the design optimization. The controller will be able to learn the required orientation when it matters. Continuity and the bound $\operatorname{tr}HD_0\le T r^2\|G\|_{\rm op}^2$ from $D=0$ give existence of all optima.

### Size of the two contributions

The following comparisons organize the proof. Use $\asymp_*$ only for auxiliary comparisons with constants allowed to depend on the fixed problem. Final comparisons to (32)–(33) will have numerical constants.

* When $T r^2$ is bounded, $\mathcal L_T\asymp_* Tr^2$ if $G_{\rm v}\ne0$, and $\mathcal L_T=0$ otherwise. For $T r^2\to\infty$ and $G_{\rm v}\ne0$,
$$
\mathcal L_T\sim c_{\rm v}\log(T r^2),\qquad
c_{\rm v}=\operatorname{tr}G_{\rm v}J^{-1}G_{\rm v}^\top .
\tag{34}
$$
Indeed bound $P_0$ above by $r^2 I$ and try $r^2 I/\dim\mathcal V$ for a lower bound. The covariance is increasing in $P_0$ by inverse order or (29)'s completion of squares. In the eigenbasis of $J$ each integral with $P_0=c r^2 I$ gives $\log(1+c r^2 T\lambda)/\lambda$. At $A=0$, (8) gives $c_{\rm v}=d\|H^{-1/2}B^\top Q W^{1/2}\|_F^2$, since $\mathcal V$ then consists of $A$ alone.
* Put $a_r=1$ at $A\ne0$ and $a_r=r$ at $A=0$. Write $z=T r^2 a_r^2$ and $\beta=r^2 a_r\sqrt T$. If $\beta$ is bounded, $\mathcal I_T\asymp_* z$. In fact the largest target norm in (33) is $a_r$ times a fixed positive number. The zero design gives the upper bound. For a target attaining this norm, a minimizing $D$ has $\|D\|_{\rm op}=O(z)$. Try $P_0=r^2 vv^\top$ along a unit maximizing direction of the target. The zero-design squared error is divided by $1+r^2 v^\top J_D v=1+O(\beta^2)$. If $\beta\to0$ this proves in particular
$$
\mathcal I_T=(1+o(1))\,Tr^2\max_G\|G\|_{\rm op}^2
\tag{35}
$$
where $\max_G$ uses (33).
* If $\beta\to\infty$, then $\mathcal I_T\sim2m E_*$, with $E_*$ as in §4. To see this, for each target use $g'=g$ in the first case of (33) and $g'=r\|W^{1/2}S U W^{1/2}\|_F$ in the second. For $D\succ0$,
$$
\operatorname{tr}G J_D^{-1}G^\top
=(g')^2\operatorname{tr}(H^{-1}D^{-1}).
\tag{36}
$$
Indeed apply $G M_D^{-1}$ to a standard normal matrix and take its second moment. For $g'>0$ the choice $D=g'\sqrt T\,H^{-1}$ gives upper bound $2m g'\sqrt T$ by dropping prior precision. A zero target costs zero. For a lower bound use $P_0=r^2 I/(dm)$, so its precision is dominated by $J_{c_0 r^{-2}I}$ for some fixed $c_0$. Apply (36) with $D+c_0 r^{-2}I$ and then minimize. This gives at least $2m g'\sqrt T-c_0r^{-2}\operatorname{tr}H$ by the eigenvalue inequality in §3. Maximize $g'$ and observe that $r^2 E_*\to\infty$.

### A more precise result at the transitions

We will prove Theorem 4 by establishing local limits. Besides the explicit bounds, these identify the limiting statistical decision problems when ordinary matrix inversion is insufficient for an exact coefficient. Use
$$
p=Tr^2,\qquad z=Tr^2 a_r^2,\qquad \beta=r\sqrt z.
$$
Write $G^0=G$ for the first line of (33), $G^0=0$ at $A=0$, and
$G^1_U=G_U/r$ in that second case. Thus $G^1_U$ has no radius dependence. Define $b_*=\max_{\|U\|_F\le1}\|G^1_U\|_{\rm op}^2$ at $A=0$.

Two Gaussian values will be useful.

1. For $p_0\in[0,\infty)$ put
$$
\mathcal B(p_0)=
\sup_\nu\int_0^1
\mathbb E_\nu\left\|
Y-\mathbb E_\nu[Y\mid\sqrt{s p_0}\,M u+\xi]
\right\|_F^2\,ds,\qquad
Y=G_{\rm v}u+G^0 v .
\tag{37}
$$
Here $\nu$ ranges over probability laws on $\|u\|^2+\|v\|^2\le1$ and $\xi$ has independent standard normal entries, independent of the unknowns. Each integrand uses just one Gaussian observation at the indicated precision. There is no optimization over feedback trajectories.
2. For a linear target $G'$ on $d\times m$ matrices let $\mathcal D_\gamma(G',\rho)$ be the following sequential Gaussian design value. The unknown $v$ has $\|v\|_F\le\rho$. Choose $b_i\in\mathbb R^m$ and observe
$$
y_i=\gamma W^{-1/2}v L_0 b_i+\xi_i
\tag{38}
$$
with fresh independent standard normal vectors. A design can use functions of all previous observations and independent randomization. It ends with an estimate $J'$ and has risk
$$
\mathbb E_v\left[\sum_i b_i^\top H b_i+\|J'-G'v\|_F^2\right].
$$
Take the infimum of the worst risk over designs with any finite deterministic cap on the number of measurements and any finite deterministic cap on total energy. Both caps may vary in the infimum. Stopping is allowed by padding with zeros. The estimate may always be projected to the ball of radius $\rho\|G'\|_{\rm op}$. This auxiliary problem has no states, stability constraints, dynamical system or feedback-cost coupling. Adaptive design is retained. We do not claim it is in general solved by a deterministic covariance.

**Theorem 5 (limiting coefficients).** Along any sequence with the indicated limits the following hold.

* If $p\to p_0<\infty$ and $(A,B)\ne(0,0)$, then $V_T/p\to\mathcal B(p_0)$. In particular $\mathcal B(0)=\|[G_{\rm v},G^0]\|_{\rm op}^2$.
* If $p\to\infty$, $A\ne0$ and $\beta\to\gamma<\infty$, then $V_T/z\to\mathcal D_\gamma(G^0,1)$. At $\gamma=0$ this is $\|G^0\|_{\rm op}^2$.
* If $A=0$ and $\beta\to\gamma\in(0,\infty)$, then
$$
\frac{V_T}{z}\longrightarrow
\sup_{\|U\|_F\le1}
\mathcal D_\gamma\left(G^1_U,\sqrt{1-\|U\|_F^2}\right).
\tag{39}
$$
* If $A=0$ and $\beta\to0$, with either $p\to\infty$ or $B=0$, then
$$
V_T=(1+o(1))\left[c_{\rm v}\log(1+p)+\tfrac14 z b_*\right].
\tag{40}
$$

Together with Theorem 1 this covers every radius by subsequences. In (40) the factor $1/4$ is a consequence of sharing a **single** squared radius between two matrices. The logarithmic term and the static term add even when they have comparable size. In the nondegenerate case $A\ne0$, moving from $p\asymp1$ through $\beta\asymp1$ distinguishes learning a combination of the matrices for free from learning the other directions by costly actions.

We first prove the limits (§§9–12), then compare the Gaussian values to the explicit matrix formula (§13).

## 9. The passive Gaussian limit

Assume $p\to p_0<\infty$ and the center is not the zero pair. Use normalized parameters $(u,v)$ in the unit ball of (37), meaning that the increment in the plant is $r[u+(-vL_0K,vL_0)]$. The normalized gain change $H^{1/2}(K_\theta-K)X^{1/2}/r$ differs from $Y$ in (37) by $O(r)$ uniformly. The actual feedback cost weights differ relatively by $o(1)$ from those at the center.

### Lower bound

Playing the center feedback has worst regret $O(p)$ by smoothness and local stability. Consider any policies of worst regret $O(p)$ and any **finite** prior on the normalized ball. Partition the horizon into $k$ consecutive blocks with endpoints $\lfloor sT\rfloor$ at multiples of $1/k$, $k$ fixed. On each block project the actions on the state rows as in (13), using the center and scaling gains by $1/r$, and clip the resulting normalized fit to a fixed ball containing all normalized gain changes. Denote it by $J_s$ at the right endpoint $s$. Uniformly in the parameter the within-block state Gram in $z_t=X^{-1/2}x_t$ coordinates divided by block length converges in probability to $I$ by (11) and §2. Hence
$$
R_*/p\ \ge\ k^{-1}\sum_{s=1/k,\ldots,1}\mathbb E\|J_s-Y\|_F^2-o(1),
\tag{41}
$$
using the smallest eigenvalue on the good event and bounded clipped errors on its complement. This remains true when $p\to0$ since we clip **after** scaling. Each estimator may use information through the block endpoint.

Compute prefix likelihood ratios relative to the law at the center. In whitened innovations their predictable mean shifts are
$$
r\left[(M u)z_t+W^{-1/2}(b_u+vL_0)(u_t-Kx_t)\right].
$$
Under the center law the second term, including $r$, has expected summed squared norm $O(r^2p)=o(1)$. Its stochastic integral against the innovations goes to zero in mean square, and its quadratic cross term goes to zero in probability. By (11) the same applies when replacing $z_t$ in the first term by its optimal counterpart. The quadratic sums converge to $s p_0\|M u\|_F^2$. The score matrix
$$
T^{-1/2}\sum_{t<\lfloor sT\rfloor}W^{-1/2}w_t (X^{-1/2}x_t^\circ)^\top
$$
converges in law to a standard normal matrix times $\sqrt s$. Indeed all scalar projections are martingale sums with conditional variance converging to the claimed variance by the state Gram law. The sum of fourth moments is $O(1/T)$ by Gaussian moment bounds, so the martingale central limit theorem applies. Thus at each endpoint the joint likelihood ratios for the finitely many parameters converge to those for observing $\sqrt{s p_0}M u+\xi$ relative to standard normal noise. No convergence of a policy as a function is used.

Each ratio is nonnegative with mean one, and so is its limit, which implies uniform integrability by truncation. For an observation with likelihoods $l_i$ and prior weights $a_i$, the minimum weighted error integrated against the reference law has integrand
$\min_J\sum_i a_i l_i\|J-Y_i\|_F^2$. This is continuous in the likelihoods and bounded by a constant times their sum since $J$ can be restricted to a fixed ball. Its expectation therefore converges. Replacing each risk in (41) by this lower bound gives the right-endpoint sum for (37). The integrand in (37) is nonincreasing in $s$ by adding noise to simulate a lower precision, and bounded by $\|[G_{\rm v},G^0]\|_{\rm op}^2$. Let $k\to\infty$. Finite priors suffice in the supremum. In fact the Bayes risk is continuous under weak convergence of priors on the compact ball. At each observation the numerator and denominator integrals of the posterior mean converge, and the observation densities have a common integrable Gaussian envelope with bounded shifts. Use dominated convergence also in $s$.

### Upper bound

Consider the same partition with **left** endpoints, including zero. In the Gaussian model at each of these times allow a separate bounded continuous estimator of $Y$, taking values in the closed ball of radius $\|[G_{\rm v},G^0]\|_{\rm op}$. The infimum of worst average squared risk equals the supremum of the corresponding left sums of Bayes risks. Indeed apply minimax interchange to priors (compact convex in the weak topology) and tuples of these estimators (convex in the uniform norm). Risk is continuous affine in the prior and continuous convex in the estimators. For each prior the posterior means are bounded continuous by the Gaussian formula. At time zero a constant estimate suffices. The left-sum value exceeds (37) by at most $\|[G_{\rm v},G^0]\|_{\rm op}^2/k$.

Implement near-minimizing estimators on the actual plant. At a positive left endpoint $s$ with $l=\lfloor sT\rfloor$ supply the statistic
$$
l^{-1/2}\sum_{t<l} W^{-1/2}(x_{t+1}-Ax_t-Bu_t)z_t^\top .
$$
Use gain $K+rH^{-1/2}J X^{-1/2}$ for the next block, with $J$ the estimate. All gains are within $O(r)$ of $K$ and share a contracting norm for the true plant, so the states have uniformly bounded moments. The statistic converges in distribution to the indicated Gaussian observation along every convergent sequence of normalized parameters. To check this, the actual innovation term has the same martingale limit as above since the normalized state Gram converges by (11) and squared deviations from optimal feedback have expectation $O(p)$ in total. The drift term is $\sqrt l\,r(M u)$ times the normalized Gram, plus $O(\sqrt l\, r^2)$ in mean from the feedback perturbation. This proves the assertion. Within-block normalized Grams converge also in mean by bounded moments. Therefore (7) divided by $p$ converges along these sequences to the corresponding average risks, using bounded continuous estimators. Compactness proves the required uniform upper bound. First send the estimation tolerance to zero and then $k\to\infty$. This proves the first limit. At zero precision a symmetric pair along a maximizing direction and the zero estimate give the stated value.

## 10. The cost of learning an invisible direction

We next prove the lower bounds for the limits involving (38). In these limits $z\to\infty$ and $\beta\to\gamma<\infty$. For $A=0$ in this section take $\gamma>0$.

The value $\mathcal D_\gamma(G',\rho)$ is continuous in its three arguments on bounded sets with $\rho,\gamma\ge0$. To see this, write $v=\rho v_0$ with $\|v_0\|_F\le1$, so the two changing maps have coefficients $\gamma\rho$ and $\rho G'$. The zero estimate bounds the value on a bounded set. Near-optimal designs thus have uniformly bounded expected input cost at every $v_0$. Stop before exceeding a deterministic energy cap $D_{\rm cap}$ and return zero there. This adds at most a constant divided by $D_{\rm cap}$ to worst risk by Markov's inequality. With this cap, the relative entropy between two experiments at the same $v_0$ and for the same design is at most $c_0 D_{\rm cap}|\gamma\rho-\tilde\gamma\tilde\rho|^2$, by adding the conditional Gaussian divergences. Clip terminal estimates to a common bounded ball. The risk changes uniformly little by the total variation bound from relative entropy and by continuity of the targets. Applying the argument in both directions then increasing the cap proves continuity. These observations also apply to a fixed bounded design used at a nearby parameter outside its original ball. At $\gamma=0$ the risk is $\rho^2\|G'\|_{\rm op}^2$ by the symmetric pair argument.

### Embedding the alternatives

At $A\ne0$ take the base plant to be the center, $\rho=1$ and $G'=G^0$. At $A=0$ fix $\|U\|_F<1$ and take the base $(rU,B)$, $\rho=\sqrt{1-\|U\|_F^2}$ and $G'=G^1_U$. Use a subscript $c$ for base quantities. For fixed $\rho'<\rho$ consider any $\|v\|_F\le\rho'$ and a random nuisance $L$ with independent centered Gaussian entries of standard deviation $\tau=z^{1/4}/\sqrt T$. Relative to the base set
$$
\delta B=r v L_0,\qquad
\delta A=-r v L_0 K_c+ W^{1/2} L X_c^{-1/2}.
\tag{42}
$$
Here $L_0$ always uses the original center. With probability tending to one $\|L\|_F\le z^{1/8}\tau=o(r a_r)$. Denote this event by $\mathcal A'$. There the plant lies inside the original ball. At $A\ne0$ this follows from isometry, and at $A=0$ the term involving $K_c$ is $O(r^2)$ so the squared radius used is at most $r^2(\|U\|_F^2+\rho'^2+o(1))$.

Uniformly there,
$$
Y_\theta:=\frac{H^{1/2}(K_\theta-K_c)X^{1/2}}{r a_r}=G'v+o(1).
\tag{43}
$$
At $A\ne0$ this is (9). At $A=0$ use (9) at the base and (10). The remainder along the invisible perturbation is $O(r^3)$: the change of the transition matrix along that perturbation is $O(r^2)$, the mixed second derivatives are bounded, and the second derivative of the gain in the input matrix alone is $O(r)$ since $K(0,B')=0$ identically. The nuisance change costs $o(r^2)$ by smoothness. Using center weights in (43) changes the normalized result by $o(1)$.

### Sequential residuals simulate the whole controller

Let $h_t=u_t-K_c x_t$, $z_t=X_c^{-1/2}x_t$, and $y_t=W^{-1/2}(x_{t+1}-F_c x_t-Bh_t)$. Under (42) we have
$y_t=L z_t+r W^{-1/2}vL_0 h_t+\xi_t$.
We can simulate the **marginal** process at any unknown $v$ using just queries (38) with coefficient $\beta$. Denote the matrices of the past columns of $h_t,z_t,y_t$ by $V,Z,Y_{\rm obs}$ and put
$$
A_t=\tau^{-2} I+ZZ^\top,\quad
a_t=Z^\top A_t^{-1}z_t,\quad
d_t=1+z_t^\top A_t^{-1}z_t .
$$
Given the simulated trajectory the policy chooses its action. Submit
$$
b_t=\frac{h_t-V a_t}{\sqrt{z d_t}}.
\tag{44}
$$
If the answer is $y'_t$, set $y_t=Y_{\rm obs}a_t+\sqrt{d_t}\, y'_t$ and reconstruct the next state. In fact at fixed $v$ the posterior for each row of $L$ has covariance $A_t^{-1}$ and mean given by the corresponding row of
$(Y_{\rm obs}-r W^{-1/2}v L_0 V) Z^\top A_t^{-1}$. This follows by the same likelihood calculation as (14). Its predictive distribution is exactly the simulated one, using $\beta=r\sqrt z$. No nuisance value or hidden parameter is needed by this simulator.

There is an exact account of the cost. Now take $V,Z$ over the entire trajectory. Then
$$
z\sum_{t<T} b_t b_t^\top
=VV^\top-VZ^\top(\tau^{-2}I+ZZ^\top)^{-1}ZV^\top.
\tag{45}
$$
For each output direction the right side is the minimum squared prediction error plus $\tau^{-2}$ times the squared coefficient norm. Adding one observation increases that minimum by the squared prediction error at the old minimizer divided by $d_t$, by completing the square with the updated normal matrix (or the rank-one inverse identity). This proves (45) in every direction. In particular a controller's ability to choose an action using the same state it must control has been preserved.

### Comparing costs under the marginal law

We can restrict attention to $R_*=O(z)$ in this lower bound. On $\mathcal A'$ equations (7), (11), (43) imply
$$
\mathbb E_{\mathcal A'}\|V\|_F^2=O(z),\qquad
\mathbb E_{\mathcal A'}\sum_{t<T}\|x_t\|^2=O(T).
$$
The second bound follows first from (11) since $z=o(T)$, and the first then follows by adding the gain shift. Let $\mathcal G'$ be $\mathcal A'$ together with a state Gram within a vanishing tolerance of $X$ after dividing by $T$. The tolerance can be chosen so the failure probability tends to zero uniformly in $v$, by (11) and §2. On this event the excess of the right side of (45) over $V(I-\Pi_Z)V^\top$ is positive semidefinite with norm at most $c_0\|V\|_F^2/(\tau^2 T)$ by diagonalizing $ZZ^\top$. Thus in expected cost divided by $z$ this discrepancy is $o(1)$.

Fit $h_t$ on the states after simulation. Multiply the fitted matrix on the left by $H^{1/2}$ and on the right by $X^{1/2}/(r a_r)$, then project to a fixed ball containing all $Y_\theta$ on $\mathcal A'$ and all $G'v$. Use this for $J'$. Since $T(r a_r)^2=z$, the least-squares decomposition (13) with these coordinates gives
$$
\mathbb E_{\mathcal G'}
\left[\sum b_t^\top H b_t+\|J'-G'v\|_F^2\right]
\le R_*/z+o(1).
\tag{46}
$$
Indeed $X^{-1/2}x_t$ gives the same row space as $Z$. Its sample covariance tends to identity on $\mathcal G'$. Clipping reduces Euclidean error against the true scaled gain, and (43) gives the replacement by $G'v$.

To implement a valid bounded design, stop before the total query cost would exceed a fixed $D_{\rm cap}$ and output zero on stopping. Couple with the untruncated simulation. On $\mathcal G'$ this increases expected risk by at most $O(1/D_{\rm cap})$ by (46), since the terminal loss on stopping is bounded. Off $\mathcal G'$ the truncated cost is bounded by $D_{\rm cap}$ plus a fixed constant. This argument uses $\mathcal G'$ only in the analysis, and covers even unstable realizations outside the ball. The number of queries is bounded by $T$. Taking the supremum over $v$, passing to the limit, and then sending $D_{\rm cap}\to\infty$ and $\rho'\uparrow\rho$ gives
$$
\liminf R_*/z\ \ge\ \mathcal D_\gamma(G',\rho).
$$
For the zero center maximize over $U$. The excluded boundary has zero value. This proves the required lower bounds.

## 11. Implementing the Gaussian decisions

### Additional measurements in a short block

We describe a common construction. Only the cases with $z\to\infty$ and bounded $\beta$ use additional measurements here. Suppose a pilot gain $K_p$ has been chosen together with estimates $\widehat F_p$ of $A_\theta+B_\theta K_p$ and $B_{\rm ref}$ of a reference input matrix $B_{\rm ref}^0$ such that
$$
\begin{gathered}
B_\theta=B_{\rm ref}^0+r v L_0,\qquad
\sqrt z\,\big(\|\widehat F_p-(A_\theta+B_\theta K_p)\|_F
+\|B_{\rm ref}-B_{\rm ref}^0\|_F\big)=o(1),\\
K_p-K_\theta=o(1)
\end{gathered}
\tag{47}
$$
in moments. Suppose also that initial state moments are bounded, gains stay in the stable neighborhood and the normalized target is bounded. Implement a fixed finite design (38) at precision $\gamma$ with bounded energy and bounded output by issuing $u_t=K_p x_t+\sqrt z\, b_i$ for each query. Return to the design the observation
$$
W^{-1/2}(x_{t+1}-\widehat F_p x_t-\sqrt z\,B_{\rm ref} b_i).
$$
The states in this block have moment norms $O(1+\sqrt z)$. The conditional means differ from (38) by
$$
W^{-1/2}
\big((F_{p,\theta}-\widehat F_p)x_t+
\sqrt z (B_{\rm ref}^0-B_{\rm ref})b_i+
(\beta-\gamma)v L_0 b_i\big),
$$
where $F_{p,\theta}=A_\theta+B_\theta K_p$. The expected sum of squared differences tends to zero by (47) and Hölder. Thus the joint law including the pilot and returned observations is within vanishing total variation of using the ideal design with that pilot. Indeed apply the chain rule for relative entropy conditional on the pilot data and own random seeds, followed by Pinsker's inequality. After fixing the pilot, each real state can be reconstructed from the returned observations. This argument permits discontinuous decisions. It works unchanged when choosing among a **fixed finite** list of designs at the end of the pilot.

The pulse costs divided by $z$ differ in expectation from $\sum b_i^\top H b_i$ by $o(1)$ by (47). A final gain with error $O(r a_r)$ in moments and initial state $O(1+\sqrt z)$ has cost divided by $z$ equal to the expected squared normalized weighted gain error plus $o(1)$ if used for $T-o(T)$ steps. This follows from the proof of (19), using $z=o(T)$. The fixed gain projection of §4 ensures stability. We will only need upper bounds, so projection can be in the metric $\|H^{1/2}(\cdot)X^{1/2}\|_F$ onto a fixed ball containing all true gains. It cannot increase weighted error. Estimate shifts from (38) are bounded, so convergence in total variation suffices for the ideal-design terms.

### Nonzero transition matrix

Take $p\to\infty$, $\beta\to\gamma<\infty$, $A\ne0$. Then $z=p$. Use gain $K_p=K$ for $n=\lceil T/\sqrt p\rceil$ steps, costing $O(n r^2)=o(p)$, and regress for $\widehat F_p$ as in §4. The error $O(n^{-1/2})$ is $o(r)$ in moments. With the normalized decomposition of §9, the true pilot dynamics equal $F+r(a_u+b_u K)$. Invert the visible map to get
$$
\widehat u=M^{-1}\left(W^{-1/2}(\widehat F_p-F) X^{1/2}/r\right)
$$
projected to the unit ball. Its error is $o(1)$ in moments. Take
$B_{\rm ref}=B+r b_{\widehat u}$ and $B_{\rm ref}^0=B+r b_u$. Equation (47) follows since $r\sqrt z$ is bounded. Implement any near-optimal design for $\mathcal D_\gamma(G^0,1)$, ignoring the possible reduction in available radius from $u$. Use the gain
$$
K+r H^{-1/2}(G_{\rm v}\widehat u+J')X^{-1/2}.
$$
By the uniform derivative expansion its normalized squared estimation cost is at most $\mathbb E\|J'-G^0 v\|_F^2+o(1)$. Since $\|v\|_F\le1$, send the design tolerance to zero. This proves the upper bound for the second limit of Theorem 5.

### Learning the orientation at a zero transition matrix

Now set $A=0$, $p\to\infty$, $\beta$ bounded. Write $A_\theta=rU$, $B_\theta=B+r v$, with $\|U\|_F^2+\|v\|_F^2\le1$. Put
$$
D_*=\log(1+p)+z,\qquad n=\lceil T/\sqrt{D_*}\rceil.
$$
Then $n=o(T)$, $n r^2\to\infty$, $n r^4=o(D_*)$ and $T/n=o(D_*)$. We use two blocks of length $n$ to learn the orientation and the dynamics under a good pilot. For $B=0$ and $\beta\to0$ a simpler policy will be used below. Otherwise $D_*$ is comparable to the asserted coefficient times its scale, with constants allowed to depend on the fixed instance and limit.

Control with gains of size at most $c_0 r$ in the weighted norm used after (47), choosing $c_0$ large enough to include all true gains. All closed loops then have norm $O(r)$. Start with zero until $l_0=\lceil r^{-2}\rceil$. In the first block, update at lengths $l_j=\lceil\lambda^j l_0\rceil$ for a fixed $\lambda>1$, ending at $n$ (truncate the last interval). At an update with $l$ past samples estimate
$$
\widetilde A_l=l^{-1}\sum_{t<l}(x_{t+1}-B u_t)x_t^\top W^{-1}.
$$
Use gain $-H^{-1}B^\top Q\widetilde A_l$ projected to the stated ball. Also use this rule at $l=n$ to choose $K_p$ for the second block. In the case $B=0$ the rule just gives zero.

For clarity we verify the coefficient of the logarithm. All states have bounded moments, and
$$
\begin{aligned}
l^{-1}\sum_{t<l}x_tx_t^\top&=W+O(r^2+l^{-1/2}),\\
\widetilde A_l-A_\theta&=l^{-1}\sum_{t<l}w_t x_t^\top W^{-1}
+O(r^2+r l^{-1/2})
\end{aligned}
\tag{48}
$$
in moments. For the first identity, conditional on the past through the preceding action the conditional second moment is $W$ plus a term of size $O(r^2\|x_{t-1}\|^2)$. Apply the martingale moment bound to the centered outer products and include $x_0$. The second identity uses this estimate, $\|A_\theta\|_F\le r$, and the error $(B_\theta-B)u_t$ of order $r^2$ in moments. The squared weighted gain error contributed by the leading noise term has expectation
$$
\frac{\|H^{-1/2}B^\top QW^{1/2}\|_F^2}{l^2}
\sum_{t<l}\mathbb E\|W^{-1/2}x_t\|^2
=\frac{c_{\rm v}}l+O((r^2+l^{-1})/l)
$$
by martingale orthogonality and the same conditional second moment in expectation. The approximation to the true gain from (8) has remainder $O(r^2)$. Projection reduces weighted error. For any $\epsilon>0$, its expected square at an update is therefore at most
$(1+\epsilon+o(1))c_{\rm v}/l+O_\epsilon(r^4+r^2/l+l^{-2})$.
In moments the gain error is $O(r^2+l^{-1/2})$.

A holding interval of length $l'$ multiplies the squared error bound by $(1+o(1))l'$ by (7) and the stationary covariance estimate, up to a transient $O(r^4+1/l)$ by §4 and the moment bound. The initial interval costs $O(1)$. Summing the geometric intervals uses
$\sum l'/l\le(\lambda-1)\log(n/l_0)/\log\lambda+O_\lambda(1)$.
The second block costs $O(1+n r^4)$. Thus for fixed $\lambda,\epsilon$ the combined cost is bounded above by
$$
(1+\epsilon)\frac{\lambda-1}{\log\lambda}c_{\rm v}\log(1+p)+o(D_*).
\tag{49}
$$
The possibly smaller $\log(n/l_0)$ has only been enlarged. At positive limiting $\beta$ this whole cost is $o(z)$.

At the end of the second block use §4 to estimate $F_{p,\theta}$ and put
$$
\widehat A=\widehat F_p-B K_p,\qquad
\widehat U=\operatorname{proj}_{\|\cdot\|_F\le1}(\widehat A/r).
$$
Use a fixed local cutoff if needed when computing a gain at $(\widehat A,B)$. We have
$\widehat A=A_\theta+r v K_p+O(n^{-1/2})$, so $\widehat U=U+o(1)$ in moments. Crucially,
$$
H^{1/2}\left(K_\theta-K(\widehat A,B)\right)W^{1/2}
=r^2 G^1_U v+O(r^3+n^{-1/2})
\tag{50}
$$
in moments. For the proof first replace $\widehat A$ by $A'=A_\theta+r v K_p$, at cost $O(n^{-1/2})$ by smoothness. The gain $K'=K(A',B)$ differs from $K_p$ by $O(r^2+n^{-1/2})$ by (48), the $O(r)$ size of the derivative in $B$ and the change in $A$. The actual increment $(-r v K_p,r v)$ from $(A',B)$ differs from an invisible perturbation there by $O(r(r^2+n^{-1/2}))$. Use the same second derivative bounds as in (43) and $P'F'=r S U+O(r^2)$ from (10). This proves (50). The fixed cutoff contributes less than any polynomial error by the moment bound and $n$ at least of order $\sqrt T$.

For $\beta\to\gamma>0$, $z$ grows at order $T^{1/3}$, $n^{-1/2}=o(r^2)$ and (47) holds with $B_{\rm ref}=B_{\rm ref}^0=B$. Choose a near-optimal design for the orientation estimated from $\widehat U$ and then use the gain
$$
K(\widehat A,B)+r^2 H^{-1/2}J' W^{-1/2}.
$$
Here is a precise finite selection rule. For each candidate $U_0$ in the closed unit ball take a design with risk within $\epsilon$ of the Gaussian value at that orientation and radius $\sqrt{1-\|U_0\|_F^2}$. For this fixed bounded design its worst risk over the corresponding $v$-ball is continuous in the orientation by the argument in §10. It costs at most the supremum in (39) plus $2\epsilon$ throughout a relative neighborhood of $U_0$. Take a finite subcover of neighborhoods shrunk to half their radii, and choose the first containing $\widehat U$. With probability tending to one uniformly, $U$ belongs to the corresponding unshrunk neighborhood. In the ideal experiment conditional on the pilot the chosen risk bound therefore applies except on an event of vanishing probability and bounded loss. Use (47), (49), (50) and let $\epsilon\downarrow0$. This proves the upper bound in (39).

For $\beta\to0$, $B\ne0$ and $p\to\infty$ use no probes after the pilot and use $K(\widehat A,B)$. The squared error of the remainder in (50) multiplied by $T$ is $O(\beta^2+T/n)=o(D_*)$. Since
$$
\|G^1_U v\|_F^2\le b_*\|U\|_F^2\|v\|_F^2\le b_*/4 ,
$$
the stationary cost of this last phase is at most $z b_*/4+o(D_*)$ by Cauchy–Schwarz, and its transient is negligible by §4. Take $\lambda\downarrow1$ and $\epsilon\downarrow0$ in (49). This is the upper bound of (40).

If $A=B=0$ and $\beta\to0$, use zero actions throughout, even if $p$ stays bounded. Direct expansion gives $H^{1/2}K_\theta W^{1/2}=r^2 G^1_U v+O(r^3)$ uniformly. The zero feedback has covariance $W+O(r^2)$ in stationarity and bounded transient. Its worst cost is at most $z(b_*/4+o(1))$, including when $z\to0$.

## 12. Why the two costs in (40) add

Suppose $A=0$ and $\beta\to0$. If $B\ne0$ take $p\to\infty$. We can assume $R_*=O(D_*)$ for $B\ne0$ and $R_*=O(z)$ otherwise. In particular $r^2 R_*\to0$ because $\beta^2=Tr^6\to0$ implies $r^2\log T\to0$. We construct one prior for an early lower bound on estimation and a late lower bound on an effectively hidden sign.

Choose unit matrices $U_0,v_0$ such that $\|G^1_{U_0} v_0\|_F^2=b_*$. For fixed $0<\eta<1/10$ put $a=(1-\eta)/\sqrt2$ and let $A'$ vary within $\eta r/4$ of $ar U_0$. Take an independent uniform sign $\sigma$ and use plants
$$
A_\theta=A'-\sigma ar v_0 K(A',B),\qquad
B_\theta=B+\sigma ar v_0 .
\tag{51}
$$
They are in the ball for large $T$, since $(a+\eta/4)^2+a^2<1$ and the correction in $A$ is $O(r^2)$. The normalized gain shift from $K(A',B)$, in the original center weights and divided by $r^2$, is
$\sigma a G^1_{A'/r}v_0+O(r)$ by (9)–(10), as in (43).

### Late portion

For fixed $A'$ the relative entropy between the full history laws of the two signs is
$$
2a^2r^2\,\mathbb E_+\sum_{t<T}
\|W^{-1/2}v_0(u_t-K(A',B)x_t)\|^2
\ \le\ c_0 r^2(R_*+Tr^4)=o(1).
\tag{52}
$$
This follows by adding conditional Gaussian divergences and using (7), (11) and the gain shift bound. It is uniform over the support. Hence even revealing $A'$ leaves the sign asymptotically indistinguishable.

For $B=0$ take the entire horizon as the late portion. For $B\ne0$ take all steps after $N=\lfloor T/\log(1+p)\rfloor$, so its length is $T(1-o(1))$. The normalized late state Gram converges in probability to $W$ uniformly by (11). Fit one gain on this portion, subtract $K(A',B)$, weight and scale by $1/r^2$, and clip to a fixed ball containing the two normalized shifts. As in (41) the expected cost of this portion averaged over signs is bounded below by $z$ times the mean squared error of this fit against $\sigma a G^1_{A'/r}v_0$, up to $o(z)$. Boundedness allows replacement of the negative-sign law by the positive-sign law in this risk, by (52). The average of the two squared errors at a common observation is at least the squared norm of either target. This proves a lower bound
$$
z\left(a^4 b_*-O(\eta)-o(1)\right)
\tag{53}
$$
uniformly in $A'$. It already suffices for $B=0$ and for $B\ne0$ along any subsequence on which $\log(1+p)=o(z)$.

### Early portion

For $B\ne0$ it remains, by taking subsequences, to consider $z=O(\log(1+p))$. We use the following form of the Bayesian information inequality. For a smooth prior density vanishing at its rectangular boundary, likelihood score information $\mathcal J$ averaged over the prior, prior information $\mathcal J_0$, and a smooth target $f$ with average derivative $F_0$, every bounded estimator $\widehat f$ satisfies
$$
\mathbb E\|\widehat f-f\|^2
\ \ge\ \operatorname{tr}F_0(\mathcal J_0+\mathcal J)^{-1} F_0^\top .
\tag{54}
$$
Indeed integrate the error times the joint score by parts to get $F_0$. The joint score has second moment $\mathcal J_0+\mathcal J$ by conditional centering. Use nonnegativity of the residual covariance when predicting the error by $F_0(\mathcal J_0+\mathcal J)^{-1}$ times the score. For the finite causal Gaussian experiments here one may condition on random seeds. At fixed histories the density is differentiable in the parameter and its score increments are martingale differences. Finite integrated second moments of the score, verified below, give absolute integrability of the integration-by-parts terms, so no differentiation of the policy is involved. We use product densities $\delta^{-1}\cos^2(\pi x/(2\delta))$ on centered intervals $[-\delta,\delta]$, with scalar information $\pi^2/\delta^2$, by direct integration.

Choose the independent entry densities for $A'$ centered at $ar U_0$ with half-width $\eta r/(4d)$. Give the estimator the sign for the early bound. At fixed sign the target is $f=H^{1/2}K_\theta W^{1/2}$ in (51). Its average derivative in $A'$ is $G_{\rm v}+o(1)$ by smoothness and (8), identifying $\mathcal V$ with increments in $A$. The prior information is $O_\eta(r^{-2})$. The likelihood information through $x_t$ in a direction $D$ is
$$
\mathbb E\sum_{i<t}
\left\|W^{-1/2}
\left(D-\sigma ar v_0\,D_A K(A',B)[D]\right)x_i\right\|^2 .
$$
For $t\ge t_0=\lceil r^{-2}\log(1+p)\rceil$ this is finite and equals $t(J+o(1))$ as a quadratic form, uniformly up to $T$. Indeed (11) and Cauchy–Schwarz bound the change of the mean normalized state Gram from the optimal one by $O(\sqrt{R_*/t}+R_*/t)$, which vanishes uniformly. The optimal Gram mean differs from $W$ by $O(r^2+1/t)$, and the derivative correction is $O(r)$. Thus (54) gives the lower bound $(c_{\rm v}-o(1))/t$ for estimation at such endpoints.

Fix $\lambda>1$ and $0<\delta<1$. Use disjoint full intervals with endpoints $\lfloor \lambda^j t_0\rfloor$ up to $N$. Write $l$ for the length of a block and $t$ for its right endpoint. Fit a gain on this block, weight by $H^{1/2}$ and $W^{1/2}$ and clip to a ball of radius $c_0 r$ containing all $f$. With probability at least
$1-O_\delta((1+R_*)/l)$ the whitened state Gram divided by $l$ dominates $(1-\delta)I$. This follows by the mean-square estimate of §2 for the optimal trajectory, (11), and Markov's inequality for the squared state difference divided by $l$. On this event the block loss dominates $l(1-\delta)(1-o(1))$ times the squared estimation error, as in (13). On failure the clipped squared error is $O(r^2)$. Consequently this block contributes at least
$$
(1-\delta)(c_{\rm v}-o(1))\,l/t-O_\delta(r^2(1+R_*)).
$$
Each remainder tends to zero. There are $(1+o(1))\log(1+p)/\log\lambda$ full intervals since $N/t_0\sim p/\log^2(1+p)$, and $l/t=1-1/\lambda+o(1)$ uniformly. Summing and sending $\delta\downarrow0$, $\lambda\downarrow1$ gives a lower coefficient $c_{\rm v}$ for the log term. The same prior was used in (53) for disjoint steps. Adding and sending $\eta\downarrow0$ proves (40) and completes Theorem 5.

## 13. Universal constants for the matrix formula

It remains to compare (37)–(40) to (32)–(33). This step removes all optimizations over sequential experiments and arbitrary probability measures from the **bounds**. We show
$$
\liminf\frac{V_T}{\mathcal L_T+\mathcal I_T}\ge\frac1{4\pi^2},
\qquad
\limsup\frac{V_T}{\mathcal L_T+\mathcal I_T}\le2 .
\tag{55}
$$
All the limiting games have fixed finite dimension. The arguments below keep track of constants independently of that dimension.

### Bounded $p$

For $p\to p_0<\infty$ rescale $P_0=r^2 P_1$ and $t=sT$. Then $\mathcal L_T/p$ tends to
$$
L=\max_{P_1\in\mathcal P_1}\int_0^1
\Phi(G_{\rm v},P_1,s p_0 J)\,ds
$$
by continuity on compact sets. By (35), $\mathcal I_T/p\to I_0=\|G^0\|_{\rm op}^2$, including when $G^0=0$. For each prior in (37) take $P_1=\mathbb E uu^\top$. The visible part can be estimated linearly with integrated risk at most $L$ by completing squares as in (29). Ignoring the invisible part costs at most $I_0$ for that component. The squared triangle inequality gives $\mathcal B(p_0)\le 2(L+I_0)$.

For a lower bound set $u=0$ and take a symmetric invisible pair to get $I_0$. Also take $v=0$ and a maximizer $P_1$ of $L$. Use independent cosine-squared coordinates of half-width $\sqrt{\lambda_i(P_1)}$ in its positive eigendirections, zero on its kernel. This prior is supported on the unit ball and has information $\pi^2 P_1^{-1}$ on its support. Equation (54) gives a lower bound $\Phi(G_{\rm v},P_1,s p_0 J)/\pi^2$ for each risk by inverse order on the support. The same prior works throughout the integral. Hence $\mathcal B(p_0)\ge\max(I_0,L/\pi^2)$. If the pair is not zero then $L+I_0>0$, so (55) follows. For the zero pair use (40) and (35), giving a ratio tending to $1/4$ even if both costs vanish.

### Bounded excitation scale with large $p$

Write
$$
\mathcal F_\gamma(G')=
\min_{D\succeq0}\max_{P_1\in\mathcal P_1}
\left\{\operatorname{tr}HD+\Phi(G',P_1,\gamma^2 J_D)\right\}.
$$
With physical design $zD$ and radius allocation $r^2P_1$, (30) gives exactly
$$
\mathcal I_T/z=
\begin{cases}
\mathcal F_\beta(G^0), & A\ne0,\\
\max_{\|U\|_F\le1}\mathcal F_\beta(G^1_U), & A=0 .
\end{cases}
$$
This is continuous in $\beta$ by the compact design bound from $D=0$, and positive for each finite $\beta$ by §8. At radius one,
$\mathcal D_\gamma(G',1)\le\mathcal F_\gamma(G')$.
Use the columns of $D^{1/2}$ as queries and apply (29) with a single stacked observation. This upper bound also applies for smaller radii with the same target.

For the other direction let $0<c,\alpha\le1$. There is a uniform lower bound
$$
\mathcal D_\gamma(c G',\alpha)
\ \ge\ \frac{c^2\alpha^2}{\pi^2}\,\mathcal F_\gamma(G').
\tag{56}
$$
Choose a saddle covariance $P_1$ of $\mathcal F_\gamma(G')$ as in §7. Use the cosine-squared prior with half-widths $\alpha\sqrt{\lambda_i(P_1)}$ in positive eigendirections. Any capped adaptive design has prior-averaged cost $\operatorname{tr}HD$ with $D=\mathbb E\sum b_i b_i^\top$. Its likelihood information is exactly $\gamma^2 J_D$ by summing the conditional informations in (38). The cap ensures score integrability. By (54) and inverse order its terminal risk is at least $c^2\alpha^2\Phi(G',P_1,\gamma^2 J_D)/\pi^2$, on compressing to the support as before. Add the cost and use saddle optimality against this $D$. This proves (56).

When $A\ne0$ take $c=\alpha=1$. At $A=0$ and $\gamma>0$, take $U$ maximizing $\mathcal F_\gamma(G^1_U)$, and use orientation $U/\sqrt 2$ in (39), which leaves radius at least $1/\sqrt 2$. Apply (56) with $c=\alpha=1/\sqrt 2$. In both cases $\mathcal L_T=o(z)$, so (55) follows. For $A=0,\ \beta\to0$, equations (34)–(35) and (40) give ratios between $1/4$ and 1 in the limit, using $c_{\rm v}=0$ when $B=0$.

### Diverging excitation scale

If $\beta\to\infty$, §8 gives $\mathcal I_T\sim2m E_*$ and $\mathcal L_T=O(\log T)=o(E_*)$. By Theorem 1 the ratio tends to one. Every subsequence has a further subsequence for which $p$ and $\beta$ converge in the extended nonnegative reals. The preceding cases prove (55), hence (6). The constants are uniform in the stated local sense. All sampling and stabilization thresholds, unlike the numerical factors in (55), may depend on the plant.

Finally (37) at $p_0=0$ and (40) at the zero pair show that sufficiently small balls have vanishing regret. The same centers have diverging local minimax regret in (2)–(3). This explains why an explicit choice of neighborhood, or the radius as an argument of the formula, is essential.
