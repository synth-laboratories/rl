# Learning with frozen successor values in a Matérn space

## 1. The question and a proposed answer

A learner faces an episodic Markov decision process. It sees each state, chooses an action, observes a reward in $[0,1]$ and sees the next state. There are $H$ steps and $T$ episodes. The initial state may be chosen afresh by an adaptive adversary before each episode. Conditional on the history and present input $z=(s,a)$, the mean reward $r_h(z)$ and next-state law $P_h(\cdot\mid z)$ are fixed. No conditional independence between the current reward and the successor is needed. Let $\mathcal T_h V=r_h+P_h V$, with continuation zero at the last step, and let $Q_h^*,V_h^*$ be the optimal action and state values. Write
$$
 \mathfrak R_T=\sum_{t=1}^T
 [V^*_1(s_{t,1})-V^{\pi_t}_1(s_{t,1})].
$$
The policy in each term is fixed given the past and that episode's initial state. No queries to a simulator are allowed.

Take a nonempty compact domain $Z\subset\mathbb R^d$ of feasible inputs. Cases with state-dependent action sets are addressed in §7. Use a Matérn kernel of any fixed smoothness $\nu>0$ and fixed lengthscale, normalized to have diagonal one. More generally the kernel may give the same space with equivalent norms. For regularization parameter $1$ define
$$
 \gamma_T=\frac12\max_{z_1,\ldots,z_T\in Z}
             \log\det(I+[k(z_i,z_j)]_{i,j=1}^T).
$$
Repetitions are allowed. Changing the positive fixed regularization changes this by at most a constant factor, by comparison of the individual eigenvalue terms.

**Theorem 1 (proposed answer to FRL-621).** Suppose every backup of a measurable $V$ taking values in $[0,H]$ has norm at most $B_0$ in the given RKHS. Take $B_0\ge1$ and supply this upper bound to the learner. With probability at least $1-\delta$, for $0<\delta<1$, a deterministic online procedure achieves
$$
 \mathfrak R_T\le
 \widetilde O_{Z,k,d,\nu}\!\left(
 H^{3/2}(B_0+H)\sqrt{T\gamma_T}\right)
 \quad\text{and}\quad
 \mathfrak R_T\le
 \widetilde O_{Z,k,d,\nu}\!\left(
 H^{3/2}(B_0+H)T^{(\nu+d)/(2\nu+d)}\right).                 \tag{1}
$$
The tildes hide logarithms of $T+1,H+1,B_0+1,1/\delta$. Dependence on dimension and smoothness outside the displayed powers need not be polynomial. One may take expected regret by choosing $\delta=(T+1)^{-2}$. The proof gives actual information gain on the given compact set, which can be much smaller than an ambient dimension estimate. The procedure uses local approximations computed from the kernel class. No density for the transitions or for the states visited during play is assumed.

The ambient exponent is sharp in a worst case allowing all these domains. Section 8 gives a two-stage example with known rewards and unknown transitions. The lower bound need not apply on every domain, or for a given split into action and state dimensions. A singleton action space has zero regret.

**Source distinction.** [Vakili, §4](https://arxiv.org/pdf/2406.15250v1#page=3) poses an even broader question, with known rewards and a pointwise condition on transitions in Assumption 1. The frozen catalogue specifies bounded Bellman backups and asks for the Matérn rate. We address that formulation. Neither optimal regret for every kernel nor the sharp horizon power is asserted. On a finite reference measure space a uniformly RKHS-bounded transition density implies a norm bound for $P_h V$ by integration. A known reward need not be smooth in that version and may be added exactly to each estimate, as discussed below.

[Hu and Simchi-Levi, §§3 and 7](https://arxiv.org/pdf/2610.34045v2#page=7) already propose a sharp Sobolev result for a product domain with pointwise bounds on transition densities. Their state laws after the first step have bounded densities by their Lemma 3.3. Their exponents can be strictly *smaller* than the ambient exponent in (1). Their theorem is an essential precedent. Here even a deterministic jump to a single state is allowed if the backup condition holds. We do not claim to improve their exponent in their setting.

### Idea

Hold two successor value functions fixed while fitting a local regression. The data used for the fit arrive **after** the choice of functions. The price is that these targets can become obsolete. Measure that price on the very next states visited, and replace the pair only when the measured price warrants it.

Why can the learner afford to discard data? Each replacement reveals a large decrease of one nonnegative function at some point. Later decreases have a limited sum there. A convex body built by adding line segments in reverse time must grow by a definite fraction at each replacement. All the segments live in the same small coefficient space even when the successors have no spatial relation to their predecessors. This controls the number of regressions without a cover of the possible successor functions.

A second construction in §§9–11 needs only local approximation of the optimal action values. It gives the same exponents in $T$ for fixed dimension and horizon, with a different dependence on $H$.

## 2. A finite bound for local regressions

At each step partition inputs into at most $N$ known cells, with a known feature map $x$ of Euclidean norm at most one in $\mathbb R^p$ on each. Assume measurable cells and features. For every $0\le V\le H$ and every cell, suppose there is a coefficient of norm at most $B\ge1$ satisfying
$$
 \sup_z|(\mathcal T_h V)(z)-x(z)^\top\theta|\le\epsilon              \tag{2}
$$
on that cell. The parameters $N,p,B,\epsilon$ are known upper bounds. The same assumption is made for $V=0$ at the last step. We first take finite actions at every state with measurable ties, including finite lists of measurable actions depending on the state. The number of available actions will not occur in the bound.

Set
$$
 \begin{aligned}
 \rho&=1/H,\qquad K=1+\lceil 2pH\log(1+2BT^2)\rceil,\qquad
 \alpha=(2+2\rho K)\epsilon+1/T,\\
 \Lambda&=\log(64NH(T+1)^3/\delta),\qquad
 D=p\log(1+T),\qquad b=B+H\sqrt{D+2\Lambda},\\
 F&=\left[4b\sqrt{2D}+3H\sqrt{2\Lambda}+H\right]\sqrt{NKT}
     +\left[4(1+\sqrt{2D})\epsilon+\alpha\right]T .
 \end{aligned}                                                       \tag{3}
$$
All dimensions and horizons are positive integers. The zero-error case is included.

**Theorem 2 (local Bellman approximation).** Under (2) the following algorithm has regret at most
$$
 eHF+H\sqrt{2T\Lambda}                                               \tag{4}
$$
with probability at least $1-\delta$. On the same event each cell at each step uses at most $K$ nonempty epochs. If the approximating coefficients in (2) are provided by a fixed linear map of each backup in the cell, one can replace $\alpha$ by $4\epsilon+1/T$ in both the rule and bound. The learner need not know this linear map.

### Data and predictions

Every pair of a step and a cell has its own sequence of epochs. An epoch uses fresh data. At its start $\tau$ freeze the two **current** value bounds $V^+_{\tau,h+1}$ and $V^-_{\tau,h+1}$ on the next state space. Keep the same pair until the epoch ends. Use zero at step $H+1$. On each visit in this epoch record $x_i=x(z_i)$ and the two responses
$$
 Y_i^\pm=R_i+V^\pm_{\tau,h+1}(s_i')
$$
from the reward $R_i$ and successor $s_i'$. At the last step both responses equal the reward. From the $n$ earlier visits in this epoch compute
$$
 G_n=I+\sum_{i\le n}x_i x_i^\top,\qquad
 \widehat\theta_n^\pm=G_n^{-1}\sum_{i\le n} x_i Y_i^\pm,\qquad
 c_n(x)=\epsilon+(b+\epsilon\sqrt n)\|x\|_{G_n^{-1}} .
$$
The candidates are $x^\top\widehat\theta_n^++c_n(x)$ and $x^\top\widehat\theta_n^--c_n(x)$. Use $G_0=I$ with zero estimates.

Maintain action bounds $U_{t,h},L_{t,h}$ at the beginning of episode $t$. Start with $[0,H-h+1]$ and intersect with every candidate interval computed so far in the cell, **including all earlier epochs**. Every intersection is pointwise. If ever empty at an input, retain its previous interval there. This convention defines a bounded procedure on all histories. Define
$$
 V^+_{t,h}(s)=\max_a U_{t,h}(s,a),\qquad
 V^-_{t,h}(s)=\max_a L_{t,h}(s,a),\qquad
 W_{t,h}=V^+_{t,h}-V^-_{t,h}.
$$
These widths are pointwise nonincreasing. Use an action maximizing $U$ with a fixed tie order. All estimates used for actions are fixed before the episode. At its end compute the next candidates for visited cells, update the intersections and value functions, and only then take any new snapshots. For precision, at initialization and each reset intersect with the candidates at $n=0$ before taking snapshots. These two candidates are $\pm c_0(x)$ and independent of the targets. The convention ensures simultaneous resets are well defined.

### When to replace the targets

For a visit $i$ in episode $t_i$, compute the observable charge
$$
 A_i=W_{\tau,h+1}(s_i')-(1+\rho)W_{t_i,h+1}(s_i').
$$
Use the values from before the visit, including for the second term. End the epoch after the first $n\ge1$ visits with
$$
 \sum_{i\le n} A_i > \alpha n + 2H\sqrt{2n\Lambda}.                    \tag{5}
$$
Only the regression data and charge counter of this pair are reset. The new epoch starts next episode. Keeping the intersected bounds ensures the charges compare a wider past interval to a narrower present one. Ending an epoch needs no estimate of the transition law.

## 3. Confidence, with the sampling order explicit

At every visit condition just after choosing the input and before drawing the outcome. All targets used on this visit are then known functions. In particular the deviations
$$
 \xi_i^\pm=Y_i^\pm-(\mathcal T_h V^\pm_{\tau,h+1})(z_i)
$$
are martingale differences, conditionally $H$-sub-Gaussian by boundedness. The successor could be in a cell with no visits. The conditional means above are fixed functions within the epoch.

We use the following simultaneous event, over steps, cells, nonempty epochs and all prefixes of $n$ visits. Put $f_t=P_h W_{t,h+1}$ within a step, with $f_t=0$ at the last step. Use $f_\tau$ for the frozen function.
$$
 \begin{aligned}
 \left\|\sum_{i\le n}x_i\xi_i^\pm\right\|_{G_n^{-1}}
    &\le H\sqrt{D+2\Lambda},\\
 \left|\sum_{i\le n}\{A_i-f_\tau(z_i)+(1+\rho)f_{t_i}(z_i)\}\right|
    &\le 2H\sqrt{2n\Lambda},\\
 \left|\sum_{i\le n}\{W_{\tau,h+1}(s_i')-f_\tau(z_i)\}\right|
    &\le H\sqrt{2n\Lambda}.                                         \tag{6}
 \end{aligned}
$$
For the first line use the self-normalized argument of [Abbasi-Yadkori, Pál and Szepesvári, Theorem 1](https://proceedings.neurips.cc/paper_files/paper/2011/file/e1d5be1c7f2f456670de3d53c7b54f4a-Paper.pdf#page=4). For completeness, for a fixed vector $v$ multiply factors
$$
 \exp\{v^\top x_i\xi_i^\pm/H-(v^\top x_i)^2/2\}.
$$
The process is a nonnegative supermartingale starting at one. Use factor one off visits. Mix over a standard normal $v$. By completing the square the mixture equals
$$
 (\det G_n)^{-1/2}
 \exp\left(\frac{\|\sum_{i\le n}x_i\xi_i^\pm\|_{G_n^{-1}}^2}{2H^2}\right).
$$
Since $G_n\preceq(1+T)I$, failure of the first inequality forces this process to cross $e^\Lambda$. For the other two lines use scalar exponential supermartingales in the same way with scales $2H,H$, respectively. For each fixed $n$ and each sign, tilt by $\sqrt{2\Lambda/n}$ after dividing by the scale. A violation at the $n$-th visit again gives a crossing. The crossing probability is at most $e^{-\Lambda}$ by stopping at the first crossing and using the expectation bound. All tests on a given epoch number use predictable visit indicators. This avoids conditioning on how long an epoch lasts or where the learner will return. There are at most $T$ nonempty epochs per pair even without a sharper argument. Include also the one-sided scalar event $\sum_{i\le n}(-\xi_i^+)\le H\sqrt{2n\Lambda}$ by the same argument. A union bound for all these tests costs at most $7NH(T+1)^2e^{-\Lambda}$.

Let $x$ be a query anywhere in the cell. Write the means at the training inputs as $X\theta+e$, with rows of $X$ given by $x_i^\top$, $\|e\|_2\le\epsilon\sqrt n$, and $\theta$ as in (2) for the frozen continuation. Then
$$
 \widehat\theta_n-\theta
 =G_n^{-1}\left(\sum_{i\le n}x_i\xi_i+X^\top e-\theta\right).
$$
The operator norm of $G_n^{-1/2}X^\top$ is at most one by $X^\top X\preceq G_n$. Thus (6) and one further $\epsilon$ at the query bound the absolute prediction error for each of the two frozen backups by $c_n(x)$. This is simultaneous in the query. The approximant is needed only in this deterministic implication.

Induct on episodes. Initially $Q_h^*$ is bracketed, including by the $n=0$ estimates by (2). If all frozen continuations bracket $V^*$, their backups bracket $Q^*$ by monotonicity. So do all new candidate intervals and all intersections. The value functions then bracket $V^*$, proving the next induction step. In particular the empty-intersection convention is never needed on the event. At a visit in episode $t$ with $n$ previous epoch samples the stored action width $w_{t,h}=U_{t,h}(z)-L_{t,h}(z)$ satisfies
$$
 w_{t,h}\le f_\tau(z)+4c_n(x(z)).                                    \tag{7}
$$
Indeed each upper or lower estimate can deviate by $c_n$ in the outward direction and adds another $c_n$ of padding.

## 4. How often can a cell replace its targets?

This is a deterministic counting argument on (6). Fix a step and a cell. Suppose there are $m$ completed replacements, numbered by epoch. Let $f_j$ in this section denote $P_h W_{\tau_j,h+1}$ at the $j$-th snapshot. Include also a snapshot after the last replacement, even if the last episode has ended. Monotonicity gives $f_j\ge f_{j+1}\ge0$ everywhere.

A replacement requires
$$
 f_j(z_j)>(1+\rho)f_{j+1}(z_j)+\alpha                              \tag{8}
$$
at some input $z_j$ visited in that epoch. Indeed (5) and the second line of (6) give an average of $f_j(z_i)-(1+\rho)P_hW_{t_i,h+1}(z_i)$ strictly greater than $\alpha$. On every visit $W_{t_i,h+1}$ dominates the next snapshot. Pick one witnessing input per completed epoch. This step uses only monotonicity and the observable sum. The learner need never identify the witnesses.

Set $g_j=f_j-f_{j+1}$. It is nonnegative and equals the transition applied to a function in $[0,H]$. Subtracting the zero-continuation backup in (2) gives a vector $v_j$ of norm at most $2B$ with
$$
 |x(z)^\top v_j-g_j(z)|\le 2\epsilon
$$
on the entire cell. Write $x_j=x(z_j)$. The witnesses can all be different.

### A volume inequality

For a compact convex set $C$ symmetric about zero with nonempty interior write $h_C(x)=\max_{y\in C} x^\top y$. If $x^\top v>0$ and $x^\top v\ge\rho h_C(x)$, then
$$
 \operatorname{vol}(C+[-v,v])\ge (1+\rho)\operatorname{vol}(C).       \tag{9}
$$
In fact a chord parallel to $v$ has length at most $2h_C(x)\|v\|/(x^\top v)$ by projecting its endpoints onto $x$. Its length increases by $2\|v\|$ on the same line. Integrate over the orthogonal projection of $C$ by Fubini. In one dimension use the length of the single interval. This argument works even if the first presence of $x$ is at the very last sample of the epoch.

Suppose now at least $K$ replacements occur and keep only the first $m=K$, so $m\le T$. Begin with the Euclidean ball $C_{m+1}$ of radius $1/T$ around zero and form $C_j=C_{j+1}+[-v_j,v_j]$ in reverse order. In direction $x_j$,
$$
 \begin{aligned}
 h_{C_{j+1}}(x_j)&\le 1/T+\sum_{i>j}|x_j^\top v_i|
       \le 1/T+f_{j+1}(z_j)+2m\epsilon,\\
 x_j^\top v_j&>\rho f_{j+1}(z_j)+\alpha-2\epsilon
       \ \ge\ \rho h_{C_{j+1}}(x_j).
 \end{aligned}                                                       \tag{10}
$$
The first line uses the telescoping **nonnegative** decrements, all evaluated at $z_j$. The last step uses (3) and $\rho\le1$. On the other hand $C_1$ lies in a ball of radius $1/T+2Bm$. Applying (9) repeatedly gives
$$
 (1+\rho)^m\le(1+2BmT)^p\le(1+2BT^2)^p ,
$$
impossible since $\log(1+1/H)\ge1/(2H)$ and $m=K$. Thus at most $K-1$ replacements occur, including any on the final visit.

### A sharper threshold for linear approximation maps

Suppose the approximant on this cell is given by a fixed linear map on the span of the backups. Take the difference vectors above using that map. For any signs $\sigma_i$ on a suffix, the signed sum of the corresponding width decrements takes values in $[-H,H]$, by pointwise monotonicity and telescoping. Apply $P_h$ to its positive and negative parts and subtract. This is a difference of two backups. By linearity the error of approximating the signed sum by the signed vector sum is at most $2\epsilon$. Choose the signs to match the individual errors at $z_j$. Thus the total absolute approximation error in the suffix is at most $2\epsilon$, replacing $2m\epsilon$ in (10). This proves the second choice of threshold in Theorem 2.

The key restriction here is **uniformity over bounded continuations**. The optimal value alone gives no control on the possible successor width decrements. Section 9 will use a different mechanism in that situation.

## 5. Summing widths

For each nonempty epoch with $n$ visits, the test has not fired through visit $n-1$. The last observation adds at most $H$, even if the test then fires. Combining (5) with the last line of (6) gives
$$
 \sum_{i\le n} f_\tau(z_i)
 \le(1+\rho)\sum_{i\le n}W_{t_i,h+1}(s_i')
      +\alpha n+3H\sqrt{2n\Lambda}+H .                               \tag{11}
$$
This bound charges the learner only for uncertainty at states it really visited.

Within that epoch write $\ell_i=\|x_i\|_{G_{i-1}^{-1}}\le1$. By the matrix determinant lemma,
$$
 \sum_{i\le n}\ell_i^2\le2\sum_{i\le n}\log(1+\ell_i^2)
 =2\log\det G_n\le2D .
$$
Consequently
$$
 \sum_{i\le n}c_{i-1}(x_i)
 \le b\sqrt{2Dn}+\epsilon n(1+\sqrt{2D}).                            \tag{12}
$$
For any one step the visit counts over nonempty epochs sum to $T$ and their square roots sum to at most $\sqrt{NKT}$ by §4 and Cauchy. The number of nonempty epochs is bounded by the same quantity since $\sqrt n\ge1$ for such epochs.

Because the chosen action maximizes $U$, $W_{t,h}(s_{t,h})\le w_{t,h}$ even if the lower maximizer differs. The optimal action gap $V_h^*(s_{t,h})-Q_h^*(s_{t,h},a_{t,h})$ is also at most $w_{t,h}$. With $S_h=\sum_t w_{t,h}$ and $S_{H+1}=0$, (7), (11) and (12) imply
$$
 S_h\le(1+1/H)S_{h+1}+F,\qquad S_1\le eHF.                            \tag{13}
$$
Summing separate bounds on the action gaps would lose a factor of $H$. Instead compare the upper predictions with the rewards received. For the visited input, $V^+_{t,h}$ at its state equals $U$ there. The frozen upper estimate at this input is at most $\mathcal T_h V^+_{\tau,h+1}+2c_{i-1}$. Hence
$$
 \begin{aligned}
 V^+_{t,h}(s_{t,h})-R_i-V^+_{t,h+1}(s_i')
 &\le 2c_{i-1}-\xi_i^+
       +V^+_{\tau,h+1}(s_i')-V^+_{t,h+1}(s_i')\\
 &\le 2c_{i-1}-\xi_i^+ + A_i +\rho W_{t,h+1}(s_i').
 \end{aligned}                                                       \tag{14}
$$
Here $c_{i-1}$ is evaluated at $x_i$. The last line uses the monotonicity of the lower bounds. Summing at a fixed step and using the scalar event for $-\xi_i^+$, the overshoot estimate and (12) bounds the sum by $F+\rho S_{h+1}$. Summing (14) over $h$ telescopes the left side. On the right the iterated version of (13) gives
$$
 \sum_{h=1}^H(F+\rho S_{h+1})
 \le F\sum_{j=0}^{H-1}(1+\rho)^j \le eHF .
$$
The difference between the return of an episode and its conditional expectation is a martingale difference bounded in absolute value by $H$. Thus with additional failure probability at most $e^{-\Lambda}$, the sum of realized returns exceeds the sum of policy values by at most $H\sqrt{2T\Lambda}$. Since $V^+_{t,1}\ge V_1^*$, this proves (4). The total failure probability is at most $\delta$. This proves Theorem 2.

## 6. The Matérn geometry, including irregular domains

Use the convention $\widehat f(\omega)=\int f(z)e^{-i\omega\cdot z}\,dz$ with the corresponding fixed Fourier constants. Throughout this section constants may depend on dimension, kernel, norm equivalence and the diameter of $Z$. The Matérn space on the full space is norm equivalent to the Sobolev space with squared norm proportional to
$$
 \int_{\mathbb R^d}(1+\|\omega\|^2)^{\nu+d/2}|\widehat f(\omega)|^2\,d\omega .
$$
Indeed the spectral density is a positive constant times $(a^2+\|\omega\|^2)^{-\nu-d/2}$ with $a>0$ fixed. The Fourier feature representation gives the reciprocal spectral weight in the squared norm. Restriction to $Z$ gives the infimal extension norm. These facts and the lengthscale convention are also in [Hu and Simchi-Levi, pp. 6–7 and Appendix A](https://arxiv.org/pdf/2610.34045v2#page=6). Evaluation is continuous by Cauchy–Schwarz against the reciprocal weight, which is integrable. The kernel of restriction is therefore closed. Taking the extension orthogonal to that kernel in the Sobolev inner product gives a fixed linear minimum-norm extension. This construction also applies to arbitrary compact $Z$.

### Uniform approximation on a ball

Let a ball have center $z_0$ and radius $r\le1$. Take $q=\lfloor\nu\rfloor$ and $p=\binom{d+q}{q}$. Use the monomials through total degree $q$ in $(z-z_0)/r$, divided by $\sqrt p$. Then $\|x\|\le1$. For a function in the radius-$B_0$ ball, split its extension at frequency $1/r$. The high-frequency contribution has uniform absolute value at most
$$
 C B_0\left(\int_{1/r}^{\infty} u^{-1-2\nu}\,du\right)^{1/2}
 \le C' B_0 r^\nu .
$$
In the low-frequency part expand $e^{i\omega\cdot(z-z_0)}$ through degree $q$ in its real argument. Its remainder on the ball is at most $C(r\|\omega\|)^{q+1}$. By Cauchy–Schwarz the resulting error is bounded by
$$
 C B_0 r^{q+1}
 \left(1+\int_1^{1/r}u^{2q+1-2\nu}\,du\right)^{1/2}
 \le C' B_0 r^\nu .
$$
Here $q+1>\nu$, also for integral $\nu$. Each normalized coefficient is bounded by $C B_0$ because $r\|\omega\|\le1$ on the retained band and the Fourier transform has $L^1$ norm at most $C B_0$. Taking real parts gives a real linear map on real functions. Thus (2) holds with
$$
 B=C B_0,\qquad \epsilon=C B_0 r^\nu ,                               \tag{15}
$$
increasing $C$ to cover the coefficient norm and taking $C\ge1$. The procedure needs upper constants, obtainable from the displayed integrals, the polynomial coefficients and the specified kernel parameters. It does not need to compute the unknown extension.

### Separated points give many informative directions

For any points $z_i$ separated by at least $r$, $0<r\le1$, the least eigenvalue of their Matérn Gram matrix is at least $c r^{2\nu}$, independent of the number of points. We give the argument because using an ambient information-gain upper bound alone would not give (1) on thin domains.

Choose a nonnegative even smooth function $\psi$ supported in the unit ball of frequency space with integral one, and write $\varphi(u)=\int e^{i\omega\cdot u}\psi(\omega)\,d\omega$. Repeated integration by parts gives $|\varphi(u)|\le C_d(1+\|u\|)^{-d-2}$. For fixed $z_i$, the number of other points at distances in $[jr,(j+1)r)$ is at most $C_d(j+1)^d$ by disjoint balls of radius $r/2$, for $j\ge1$. Consequently for a sufficiently large fixed $A$ the matrix $[\varphi(A(z_i-z_j)/r)]$ has diagonal one and absolute off-diagonal row sums at most $1/2$. Its quadratic form dominates half the squared Euclidean norm.

The Matérn spectral density on $\|\omega\|\le A/r$ is at least $c r^{2\nu+d}$. It thus dominates $c' r^{2\nu}(r/A)^d\psi(r\omega/A)$ everywhere. Integrating the two densities against $|\sum_i b_i e^{i\omega\cdot z_i}|^2$ proves the Gram assertion. Norm equivalence preserves this lower bound up to a constant since a Gram quadratic form is the squared dual norm of a linear combination of evaluations.

### Pick a resolution from geometry alone

Fix a deterministic maximal $r$-separated family for every dyadic $r\in(0,1]$. Write $N_r$ for its size. Its $r$-balls cover $Z$. Resolve nearest-center ties by index to get Borel cells. The elementary packing argument gives $N_r\le C_Z r^{-d}$ and $N_{r/2}\le C_d N_r$ by covering with the larger balls.

For $T\ge N_1$ decrease $r$ from one, stopping **before** the first failure of $N_r\le T r^{2\nu}$. At the retained scale,
$$
 N_r\le T r^{2\nu}< 2^{2\nu}N_{r/2}\le C N_r,\qquad
 N_r\le C T^{d/(2\nu+d)}.                                            \tag{16}
$$
The last assertion follows already from $N_r\le\min(C_Z r^{-d},T r^{2\nu})$. The stopping procedure terminates since $N_r\ge1$. Take $\lfloor T/N_r\rfloor$ copies of each center in the information-gain experiment. Its nonzero Gram eigenvalues are those of the center Gram matrix multiplied by this repetition count. They are at least $c r^{2\nu}T/(2N_r)\ge c/2$. Extra samples cannot decrease the information since a one-point extension multiplies the regularized determinant by one plus a nonnegative conditional variance. Hence
$$
 N_r\le C\gamma_T,\qquad T r^\nu\le C\sqrt{N_r T}.                    \tag{17}
$$
For the bounded set of smaller $T$ one may use the trivial bound $HT$ and $\gamma_T\ge c>0$. Combining (3)–(4) and (15)–(17) gives (1) for finite action lists.

One can also see the usual ambient upper estimate on $\gamma_T$ from the same construction. On $N_r$ cells the approximating space has dimension at most $pN_r$. For an arbitrary $T$-tuple, let $P$ project in $\mathbb R^T$ onto this space evaluated on the sample and let $A$ be the RKHS evaluation operator. The approximants in (15) are linear. Each of the $T$ error functionals has norm at most $Cr^\nu$, so $\|(I-P)A\|_{\rm HS}^2\le C T r^{2\nu}$ by projection. The sum of the Gram eigenvalues past rank $pN_r$ is no larger. Use $\log(1+x)\le x$ on the tail and bound every eigenvalue by the trace on the head. This gives $\gamma_T\le C(N_r\log(1+T)+Tr^{2\nu})$ for fixed $p$, also for equivalent norms. Thus the actual domain is reflected on both sides of (17), up to a logarithm.

## 7. Decisions and computation

### Arbitrary compact feasible sets

Assume the usual Euclidean state and action coordinates and take nonempty compact $Z$ in their product, with state set its projection. All kernels and rewards are measurable. The same argument works on compact metric state and action spaces with compact feasible graph and continuous embedding into the given Euclidean input space. The following finite-list reduction does not require the learner's piecewise predictors to attain maxima on open cells.

Cover the input domain by a finite grid of closed boxes of diameter at most $\lambda$. For every state use one feasible action from each box meeting its fiber. Feasibility in a given box is Borel since projection of a compact set is compact. A measurable representative can be obtained by a sequence of fixed finite covers of the compact action space by closed sets of diameters tending to zero. At each depth choose the first set meeting the remaining fiber and intersect with it. Each finite sequence of choices has Borel tests by the same projection argument. The nested feasible sections shrink to one point and their chosen representative is measurable by taking limits of fixed representatives of the cover sets. Skip empty boxes, keeping at least one action.

For $0<a<\min(1,\nu)$, the Fourier estimate in §6 applied to $|e^{iu}-1|\le 2|u|^a$ gives
$$
 |F(z)-F(z')|\le C_a B_0\|z-z'\|^a
$$
for any backup in the radius-$B_0$ ball. Backward induction defines measurable full optimal values. At each step the backup is continuous, and its maximum over a compact fiber is upper semicontinuous by taking subsequences. Measurable policies attaining its supremum up to an arbitrary tolerance follow from the lists. This also identifies the backward values with optimal values among arbitrary admissible policies.

Apply the algorithm to the MDP restricted to these lists. It still satisfies the backup hypotheses. The optimal continuation of this restricted problem is measurable on the same state space. By comparison with the full $Q_h^*$ and the sup-norm contraction of conditional expectation, the initial value loss is at most $H C_a B_0\lambda^a$. Choose $\lambda$ with $C_a B_0\lambda^a\le 1/T$, adding at most $H$ to regret. This proves Theorem 1. For finite actions one can use all actions and skip this reduction.

### Known rewards

If rewards are known, set them aside. Regress just the two successor values and add the known $r_h(z)$ to both candidate endpoints, using exact rewards at the last step. Bounds (2) and (15) need then hold only for $P_h V$. The replacements and all width calculations are unchanged. For continuous actions and possibly discontinuous known rewards use, in each box, an action within $1/T$ of the supremum of the reward over its feasible section. This extension assumes access to such measurable choices at every requested precision. The full Bellman suprema are then measurable as limits of the list approximations. The choices are automatic for finite actions and obtainable for continuous rewards using compact sections. For the latter one can take exact maximizers on nonempty compact sections. The supremum on any further closed section is Borel by projecting compact superlevel sets, with value $-\infty$ on empty sections. A choice attaining the maximum follows by the same nested-cover construction using equality of those suprema. In this extension the additive loss is at most $2H$ with the preceding grid size.

For the pointwise assumption in [Vakili, p. 3](https://arxiv.org/pdf/2406.15250v1#page=3), take densities relative to a fixed measure $\mu$ with finite mass. If $\|p(s'\mid\cdot)\|_{\mathcal H}\le u$ for every $s'$, then $\|P_hV\|_{\mathcal H}\le u H\mu(\mathcal S)$. Indeed test against any finite kernel combination and integrate its inner product with the density. The assumed bound makes the resulting linear functional bounded by $u H\mu(\mathcal S)$ times the combination's norm. Extend by density and apply the Hilbert representation theorem, then evaluate on kernel sections. Without a finite reference measure or some integrability this implication requires a separate argument.

### Resources

This is a statistical theorem. Use a known net of the domain and the available finite action lists. The algorithm uses Gram matrices of size $p$, the two data sums, and a scalar charge counter in each active cell. Retain earlier candidate coefficients and Gram factors for the pointwise intersections. There are at most $O(H(T+N))$ such records, since one visit adds a constant number. A snapshot consists of time indices for these records. Its evaluation on a new state involves maximizing the saved predictors on that state's list. Every stored predictor is numerical, so there is no recursive re-evaluation of an earlier training set. For product boxes, at fixed $d,\nu$, the nets and lists can be generated on a grid with polynomial work in $T,B_0$ by using a regular lattice at comparable scales. For general compact domains we allow access to the geometric lists and claim no uniform procedure to compute them from an arbitrary presentation of a closed set.

If the horizon in episodes is unknown, restart on lengths $1,2,4,\ldots$ and give block $j\ge1$ failure probability $\delta/[j(j+1)]$. Within an incomplete final block one uses the planned length in all tuning rules. The proof also bounds its prefixes by the planned right side. The scalar return deviation at an incomplete block can be taken at that prefix, or unioned over prefixes at a logarithmic cost. Monotonicity of $\gamma_T$ and the geometric sum preserve (1) up to logs.

## 8. Which lower bound matches?

This construction uses the classical localized alternatives for Matérn bandits. See [Scarlett, Bogunovic and Cevher, §3](https://proceedings.mlr.press/v65/scarlett17a/scarlett17a.pdf#page=6) for the noisy Gaussian observation model. We spell out the embedding with bounded observed returns and known rewards.

Take three discrete states, a start and two outcomes, and action set $[0,1]^d$. Represent the three state-action sheets by three translates of the cube in $\mathbb R^d$ with positive gaps, a compact domain. With $H=2$, always start at the first state. Give reward zero at step one. At step two the known reward is one on the good outcome and zero elsewhere, regardless of action. The first transition at the start is a Bernoulli choice of outcome. At all other step-one inputs use probability $1/2$. All step-two transitions can be made constant.

Fix a nonnegative smooth function $\phi$ supported inside the unit ball and equal to one at zero, with maximum one. For small $r>0$ place $M\ge c_d r^{-d}$ disjoint radius-$r$ balls inside the start sheet, centered at $a_j$. In model $j$ use good-outcome probability
$$
 p_j(a)=1/2+\Delta\phi((a-a_j)/r),\qquad \Delta=b_0 r^\nu\le1/4 .
$$
The null model uses probability $1/2$. The bump has bounded Sobolev norm after multiplying by $\Delta$. In fact its squared norm is bounded by
$$
 C \Delta^2 r^d\int(1+\|\omega\|^2/r^2)^{\nu+d/2}
                           |\widehat\phi(\omega)|^2\,d\omega
 \le C_\phi\Delta^2 r^{-2\nu}.
$$
Extend each sheet indicator by a fixed smooth cutoff. Every bounded backup is a linear combination of these cutoffs and the scaled bump with coefficients bounded in terms of $H$. Thus some fixed $B_0$ suffices for all $T$ and all models, including for the individual transition probabilities with counting measure. This family fits the compact embedded formulation. If continuous state coordinates in addition to $d$ continuous action coordinates are required, the dimension accounting changes.

Write $N_j$ for the number of first actions in ball $j$ and $\mathbb P_j$ for the full interaction law including learner randomness. The chain rule for relative entropy gives
$$
 D(\mathbb P_0\|\mathbb P_j)\le 4\Delta^2\,\mathbb E_0 N_j.
$$
Only the outcome at a visit can contribute. The binary divergence from $1/2$ to $1/2+x$ is $-\log(1-4x^2)/2\le4x^2$ for $|x|\le1/4$. Internal sampling of the learner is the same conditional law given a history in all models. By Pinsker, concavity of the square root and disjointness,
$$
 \frac1M\sum_j\frac{\mathbb E_j N_j}{T}
 \le \frac1M+\sqrt{2\Delta^2 T/M}.
$$
Choose $r=cT^{-1/(2\nu+d)}$ with sufficiently small $c>0$. Then the right side is at most $1/2$. Outside its ball each model loses $\Delta$ per first action relative to its optimum. Some model therefore gives expected regret at least
$$
 \Delta T/2\ge c' T^{(\nu+d)/(2\nu+d)} .                              \tag{18}
$$
This is online control with an unknown transition. All information in one episode is already present in its single binary outcome. The construction uses the fact that the catalogue permits a full-dimensional continuous action sheet. It does not establish a lower bound with exponent $(\nu+d)/(2\nu+d)$ when positive Euclidean state and action dimensions are both prescribed and consume part of a common dimension budget.

## 9. What if only the optimal action values are smooth?

The preceding proof uses the full backup condition to count replacements. There is an alternative with no such condition. It can cost exponentially more as a function of feature dimension. It is of interest when optimal actions vary smoothly but other continuations are very irregular.

**Theorem 3 (only local optimal-value approximation).** Work first with finite action lists. Replace (2) by a condition on just one function at each step. On every cell suppose
$$
 |Q_h^*(z)-x(z)^\top\theta|\le\epsilon,\qquad
 \|\theta\|\le B,\qquad \|x(z)\|\le1 .                                 \tag{19}
$$
Use a known feature map of dimension $p$ and at most $N$ cells per step. A different deterministic learner has, with probability at least $1-\delta$,
$$
 \mathfrak R_T\le e H^2 C_*\sqrt T + H^2\sqrt{2T\Lambda_*},             \tag{20}
$$
where the following finite constants suffice.
$$
 \begin{aligned}
 D &=p\log(1+T),\quad K_*=1+\lceil D/\log 2\rceil,\quad
 \sigma=1/(4H\sqrt{D+1}),\\
 J &=1+\lceil\log_2(T+1)\rceil,\quad
 L=(J+1)\lceil4\sqrt p/\sigma\rceil^p,\quad
 M=2+\lceil4H\log(T+1)\rceil,\\
 \Lambda_*&=\log(64NH(T+1)^3/\delta),\qquad b_*=B+H\sqrt{D+2\Lambda_*},\\
 C_*&=\sqrt{N K_* L(H^3+16H^2\Lambda_* M)}
         +b_*\sqrt N/H+5\epsilon\sqrt T .
 \end{aligned}                                                       \tag{21}
$$
In particular for fixed $p$, this is $\widetilde O_p(\operatorname{poly}_p(H,B)(\sqrt{NT}+\epsilon T))$. The polynomial degree can depend on $p$.

Only (19) is required. In particular a small number of local features can suffice even if the transition law varies discontinuously within a cell. For Matérn $Q_h^*$, Sections 6 and 11 transfer the exponents in (1) to this assumption. The horizon dependence in Theorem 1 is preferable when that theorem applies.

### Earlier results under optimal-value assumptions

There are two important special cases. With constant features on each cell, (19) gives variation at most $2\epsilon$ within an aggregate. In their finite setting [Dong, Van Roy and Zhou, Definition 1 and Theorem 1](https://arxiv.org/pdf/1912.06366#page=5) already obtain a square-root term in aggregate count times episodes, an additive term linear in aggregate count, and linear dependence on the aggregation error times episodes, up to logs and horizon factors. They allow arbitrary transitions within an aggregate.

[Song and Sun, Assumption 2.1 and Theorem 4.1](https://arxiv.org/pdf/1905.00475#page=5) use a net when the optimal action values are Lipschitz in a known metric. For $0<\nu<1$ this already gives the ambient time exponent on compatible bounded domains at fixed horizon. Indeed the squared canonical Matérn distance at Euclidean separation $r\le1$ is bounded by a constant times
$$
 r^2\int_0^{1/r} t^{d+1}(1+t^2)^{-\nu-d/2}\,dt
   +\int_{1/r}^\infty t^{-1-2\nu}\,dt=O(r^{2\nu}),
$$
using the squared Fourier increment and polar coordinates. Bounded-norm action values are Lipschitz for a constant multiple of distance to the power $\nu$. The net can have size $O(\eta^{-d/\nu})$ at accuracy $\eta$. Take $\eta$ of order $T^{-\nu/(2\nu+d)}$. At $\nu=1$ the same integral costs an additional logarithm. For $\nu>1$, the first-order increment argument alone gives exponent one for the modulus. The point of §§9–11 is to use signed local feature differences, allowing higher-order approximation without assuming that backups of other continuations have this property. The compact-domain transfer also uses the actual packing scale in §6.

### The reference regression

Use the same upper-greedy choice, the same two maxima for value estimates and the same notation for widths. In this algorithm monotonicity is unnecessary. Clip action intervals to $[0,H-h+1]$, reverting to this entire interval if an intersection is empty. Compute predictions using only earlier episodes. The successor bounds used on any visit are the ones in force in that episode.

For one step and one cell let $G_n=I+\sum_{i\le n}x_i x_i^\top$ use **all** earlier visits to this pair. Use a new epoch when the determinant first reaches at least twice its value at the start of the current epoch. The crossing visit belongs to the old epoch. Start with $G_0=I$. There are at most $K_*$ epochs. At the beginning of an epoch with $n$ previous visits freeze $G=G_n$ and
$$
 \begin{aligned}
 \widehat\theta&=G^{-1}\sum_{i\le n}x_i
        \left(R_i+\tfrac12(V^+_{t_i,h+1}+V^-_{t_i,h+1})(s_i')\right),\\
 P&=\sum_{i\le n}W_{t_i,h+1}(s_i')^2,\qquad
 B_* = b_*+\epsilon\sqrt n+\sqrt P/2 .
 \end{aligned}                                                       \tag{22}
$$
Here $P$ is a scalar computed from samples. All summands in (22) are permanently recorded at the corresponding visit. The hypothetical response $Y_i^*=R_i+V^*_{h+1}(s_i')$ has conditional mean $Q_h^*(z_i)$. Its noise has the same concentration as in §3. On that event, provided all earlier successor intervals were valid, the midpoint response errors relative to these hidden responses have vector norm at most $\sqrt P/2$. The proof of §3 gives
$$
 \|G^{1/2}(\widehat\theta-\theta)\|\le B_* .                         \tag{23}
$$
For a direct prediction, the term in $\sqrt P$ could multiply errors across layers. We use this estimate only to correct for **differences** of nearby features.

## 10. Using an average and a signed correction

Freeze the following partition throughout one epoch. For $y=G^{-1/2}x$ we have $\|y\|\le1$. Use shells
$$
 2^{-j-1}<\|y\|\le2^{-j},\qquad 0\le j<J
$$
and the remaining inner ball of radius $2^{-J}$. On each shell split the enclosing cube $[-2^{-j},2^{-j}]^p$ equally in each coordinate into $\lceil4\sqrt p/\sigma\rceil$ parts. Do the same with $j=J$ for the inner ball. Break ties by a fixed convention. There are at most $L$ bins. For a current $x$ and an average $\bar x$ of earlier inputs in its bin, the diameter bound gives
$$
 d_x:=\|G^{-1/2}(x-\bar x)\|
 \le \sigma\|G^{-1/2}x\|\ \text{on shells},\qquad
 d_x\le \sigma/T\ \text{on the inner ball}.                           \tag{24}
$$
Only visits in that epoch count toward the average.

Use the stage lengths and previous-stage update of [Zhang, Zhou and Ji, p. 4](https://arxiv.org/pdf/2004.10019#page=4). Their stages are per tabular triple. Here each epoch starts fresh stages in its own bins. The signed correction uses the longer history through (22).

Within each bin make stages of visits of lengths $m_1=H$ and $m_{j+1}=\lfloor (1+1/H)m_j\rfloor$. The final one can be truncated. Use the trivial interval during the first stage. At any later visit use the **last fully completed stage preceding the current one** in that bin. Write $m$ for its length, $\bar x$ for its feature mean and $\bar Y^\pm$ for the means of $R_i+V^\pm_{t_i,h+1}(s_i')$ recorded in that stage. Compute the interval before clipping as
$$
 \begin{aligned}
 U^{\rm raw}&=\bar Y^+ +(x-\bar x)^\top\widehat\theta
         + B_* d_x +2\epsilon +H\sqrt{2\Lambda_*/m},\\
 L^{\rm raw}&=\bar Y^- +(x-\bar x)^\top\widehat\theta
         - B_* d_x -2\epsilon -H\sqrt{2\Lambda_*/m}.
 \end{aligned}                                                       \tag{25}
$$
The same **signed** correction is used at both endpoints. The correction need not itself be optimistic. Only its estimation error needs a bonus.

### Validity of the intervals

Use a simultaneous event consisting of the first line of (6) for the noise of $Y^*$ at every cell prefix and a scalar deviation bound $H\sqrt{2m\Lambda_*}$ on the sum of that same noise in every completed stage. The conditional means here use optimal continuation regardless of what policy the learner follows after the visit. No independence between the two kinds of deviation event is needed.

To see why the event has the asserted probability even with many bins, name a stage by the episode of its first visit for that step. Before the outcome of this visit the bin, epoch and planned stage length are known. For each possible starting time, run the scalar test of §3 with predictable indicators of membership in that particular stage. Test only through its planned length. A truncated stage will never be used as a completed stage. Conditional on the start the two-sided probability is at most $2e^{-\Lambda_*}$. There are at most $HT$ possible starts, and $NH$ self-normalized processes. This reasoning does not condition on a stage being completed.

Induct on the episodes in chronological order, using the earlier valid intervals in (23). Over the preceding stage the average hidden response lies between $\bar Y^-$ and $\bar Y^+$. Its difference from the average of $Q^*$ at the visited inputs is at most the scalar sampling bonus. Subtracting the two instances of (19), one at the query and one averaged over the stage, costs at most $2\epsilon$ when replacing their difference by $(x-\bar x)^\top\theta$. By (23), using the reference estimate in this correction costs at most $B_*d_x$. This proves coverage throughout the new stage, including at queries that are never selected. The first stage in any bin has trivial coverage. This completes the induction.

## 11. Why the correction does not amplify error exponentially in the horizon

Let $S_h$ now denote the Euclidean norm over the $T$ actual action widths at step $h$, with $S_{H+1}=0$. The corresponding vector of realized successor widths $W_{t,h+1}(s_{t,h+1})$ has norm at most $S_{h+1}$ by the greedy action rule. At noninitial visits (25) bounds the width by
$$
 \overline W + 2H\sqrt{2\Lambda_*/m} + 4\epsilon
       +2 b_* d_x +2\epsilon\sqrt n\, d_x+\sqrt P\, d_x,              \tag{26}
$$
where $\overline W$ averages the realized successor widths from the preceding stage. Here $P,n$ are the frozen quantities of (22). Set $d_x=0$ on first stages and bound their widths by $H$.

1. **Copying an average.** Its squared norm on the receiving stage is at most $(1+1/H)$ times the sum of squared successor widths in the giving stage by Jensen and the length ratio. Each completed stage gives to at most one other stage. Thus the norm from $\overline W$ is at most $\sqrt{1+1/H}\,S_{h+1}$.
2. **Sampling.** For $m\ge H$ the length increases by $\lfloor m/H\rfloor\ge m/(2H)$. Thus there are at most $M$ nonempty stages per bin, using $\log(1+1/(2H))\ge1/(4H)$. Initial charges have squared sum at most $H^3$ per bin. The squared scalar sampling charges per later stage sum to at most $16H^2\Lambda_*$ since its length is at most $2m$. Their supports are disjoint from the first-stage charges. This gives the first term in $C_*$.
3. **Reference errors.** At any visit the matrix $G_{\rm old}$ of the cell immediately before that visit satisfies $G\preceq G_{\rm old}\preceq2G$. For the second inequality, the eigenvalues relative to $G$ are at least one with product less than two. Thus $\|G^{-1/2}x\|^2\le2x^\top G_{\rm old}^{-1}x$. Summing (24) over **all** visits of this cell, across epochs, and using the determinant calculation in (12) gives
$$
 \sum_{\rm cell} d_x^2
 \le 4\sigma^2D+T(\sigma/T)^2
 \le 4\sigma^2(D+1)=1/(4H^2).                                       \tag{27}
$$
The Gram matrix was never reset. In a cell, $n$ is bounded by that cell's visit count and $P$ by its total sum of squared successor widths. Therefore across all cells the norms of the last three terms of (26) are bounded respectively by $b_*\sqrt N/H$, $\epsilon\sqrt T/H$ and $S_{h+1}/(2H)$. The direct approximation error contributes at most $4\epsilon\sqrt T$.

Adding norms and using $\sqrt{1+1/H}\le1+1/(2H)$ gives $S_h\le (1+1/H)S_{h+1}+C_*$. Hence $S_h\le e H C_*$. The sum of realized optimal action gaps is bounded by $\sum_h\sqrt T S_h\le eH^2 C_*\sqrt T$. By the Bellman equations the conditional expectation of the sum of gaps in an episode equals its regret. That sum lies in $[0,H^2]$. The one-sided martingale deviation for the difference is at most $H^2\sqrt{2T\Lambda_*}$ except with probability $e^{-\Lambda_*}$. Combining all events of §§9–11 proves (20).

### Compact actions under just optimal-value smoothness

If only $Q^*$ is smooth, restricting the actions can destroy smoothness of the optimal values of the **restricted** process. Instead use the lists of §7 for action selection and let the hidden response in §9 still use the original $V^*$. Take a grid so that at each state the best listed $Q^*$ is within $\eta=1/T$ of $V^*$. Use
$$
 V^+_{t,h}=\min\{H-h+1,\ \eta+\max_{a\ \mathrm{listed}}U_{t,h}\},\qquad
 V^-_{t,h}=\max_{a\ \mathrm{listed}}L_{t,h}.
$$
These values bracket the original optimum under the induction. Successor widths are now at most the next realized action width plus $\eta$, with norm at most $S_{h+1}+\eta\sqrt T$. Likewise each optimal action gap is at most the current action width plus $\eta$. The same recursion works with $C_*+2\eta\sqrt T$ in place of $C_*$ and the total gap sum adds at most $HT\eta$. The asymptotic exponents are unchanged. This argument assumes measurable optimal values satisfying the Bellman equations. With continuous $Q^*$ on the compact graph, the list approximation again gives measurable near optimizers. For Matérn $Q^*$ the features and constants (15)–(17) give the asserted dependence on $T$.

## 12. How much counting is necessary?

The factor $H$ in the volume argument has a deterministic explanation. In the abstract problem of bounding the number of witnesses (8), it generally cannot be replaced by an absolute constant. Take $p$ points with features the coordinate vectors in $\mathbb R^p$ and transitions to $p$ distinct atoms, each deterministically. The norm bound for all backups with zero reward is $H\sqrt p$, with no approximation error. Give all atoms initial width one. Use $\alpha=1/T$, $H\ge2$ and $T\ge 4H$. Reduce one atom at a time by dividing its width by $1+2/H$, leaving all others unchanged. Stop working on an atom before its new value would drop below $2H/T$. At the corresponding input each reduction satisfies
$$
 f_j-(1+1/H)f_{j+1}= f_{j+1}/H\ge 2/T.
$$
Thus there are $p\lfloor\log(T/(2H))/\log(1+2/H)\rfloor$ witnesses. When requiring at most $T$ witnesses, truncate the construction at $T$. This is a lower bound on the geometric implication alone. It does not assert that (5) actually fires at each such witness, since (5) also has a sampling threshold.

There is a converse geometric estimate independent of the ambient feature dimension. Suppose the backup norm is at most $B_0$ in an arbitrary RKHS. Keep the successive witnesses and let $g_i$ again denote the nonnegative decrements of the expected successor width. For every sign vector,
$$
 \|\sum_i \sigma_i g_i\|_{\mathcal H}\le2B_0,\qquad
 \sum_i\|g_i\|_{\mathcal H}^2\le4B_0^2 .                              \tag{28}
$$
The first fact uses the signed continuation argument in §4, with exact functions. The second follows by averaging squared norms over independent signs. In the span of all witness sections and $g_i$, let $A_{j+1}=\alpha^2 I+\sum_{i>j} g_i g_i^*$ with $\alpha>0$, where $g_i g_i^*$ denotes the rank-one operator. For unit-bounded kernel sections $k_j=k(z_j,\cdot)$,
$$
 \langle k_j,A_{j+1} k_j\rangle
    \le\alpha^2+f_{j+1}(z_j)^2,\qquad
 g_j(z_j)^2 > \rho^2(\alpha^2+f_{j+1}(z_j)^2)
$$
when $\rho\le1$. Therefore the matrix determinant lemma and Cauchy give
$$
 m\log(1+\rho^2)\le\log\det(I+\alpha^{-2}\sum_j g_jg_j^*).
$$
This particular upper bound on the right alone forgets the geometry of the input set. One can recover it by reversing the roles of the function vectors and evaluation vectors.

**Theorem 4 (a kernel count for arbitrary normalized kernels).** For $m$ witnesses of (8) with $0<\rho\le1$ and $\alpha>0$ in a single sequence of snapshots of one step, put $c_\rho=\log(1+\rho^2/2)$. For every $a>0$ one has
$$
 m\le \max\left\{\frac{4B_0^2 a}{\alpha^2},
       \frac{\log\det(I+a^{-1}[k(z_i,z_j)]_{i,j=1}^m)}{c_\rho}\right\}.
                                                                         \tag{29}
$$
This bound uses the witness inputs, which may repeat.

To prove it, consider testing $g_j$ against earlier evaluations. The earlier witnesses bound **row sums** of the values of later decrements. They do not immediately bound the column sums of a fixed decrement. The following triangular argument supplies the needed comparison.

For $m>0$ let $d_j=g_j(z_j)>\alpha$ and $u_j=k_j/d_j$. Use the forward design $C_j=(a/\alpha^2)I+\sum_{i<j} u_i u_i^*$ on the same finite span and put $s_j=\langle g_j,C_jg_j\rangle>0$. Since $\langle u_j,g_j\rangle=1$,
$$
 \langle u_j,C_j^{-1}u_j\rangle\ge 1/s_j .
$$
Sum the denominators **before** applying the determinant lemma. For every row $i$,
$$
 \sum_{j>i}g_j(z_i)/d_i \le f_{i+1}(z_i)/d_i < 1/\rho .
$$
All entries are nonnegative. Therefore
$$
 \sum_j s_j=\frac a{\alpha^2}\sum_j\|g_j\|^2
     +\sum_i\sum_{j>i}(g_j(z_i)/d_i)^2
 \le 4 B_0^2 a/\alpha^2+m/\rho^2 .
$$
The function $s\mapsto\log(1+1/s)$ is decreasing and convex on $s>0$. By positive semidefinite order, the determinant lemma, Sylvester's determinant identity and Jensen,
$$
 \begin{aligned}
 \log\det(I+a^{-1}[k(z_i,z_j)]_{i,j})
 &\ge \log\det(I+(\alpha^2/a)\sum_j u_j u_j^*)\\
 &\ge \sum_j\log(1+1/s_j)\\
 &\ge m\log\left(1+\frac1{\rho^{-2}+4B_0^2 a/(m\alpha^2)}\right).
 \end{aligned}                                                        \tag{30}
$$
Indeed the unscaled sum of the $k_jk_j^*$ dominates the sum of the $\alpha^2 u_j u_j^*$. If $m>4B_0^2a/\alpha^2$ the last logarithm is at least $c_\rho$. Otherwise the first term of the maximum in (29) suffices. This proves the theorem.

For example, take $a=1$. At a given threshold $\alpha$ the number of replacements is at most the larger of $4B_0^2/\alpha^2$ and $2\gamma_T/c_\rho$ when $m\le T$. One can tune $a$ using the much smaller number of witnesses. This estimate is about changes of targets. A global kernel regression can still have a large confidence radius, so (29) by itself does not resolve the optimal regret problem for arbitrary kernels.

## 13. Can the information gain alone explain this rate?

We give a contrasting pair of **fixed** kernels. The proposed separation is for arbitrary continuous kernels. It is consistent with (1). Both kernels are stationary on a circle, have exactly the same Mercer eigenvalues for uniform measure and have asymptotically equal maximum information gain, including the leading constant. The powers of $T$ in their optimal regret differ.

Use three discrete states, action space $\mathbb R/\mathbb Z$, and $H\ge2$ fixed. Each action circle is available at each state. Use a direct sum kernel across the states, meaning that the cross-state kernel values are zero. One may embed the graph as three disjoint circles. Each circle can equivalently be described by a periodic unit interval with its ends identified. Work with the same bounded-backup class as in Theorem 1. Take $B_0$ a sufficiently large fixed constant for this $H$ and kernel normalization. Denote the minimax expected regret over these MDPs and initial states by $\mathcal R_T(k)$. The lower examples can have known rewards and unknown transitions with the same norm condition on each transition probability. Upper bounds allow unknown rewards.

Choose positive nonincreasing weights $w_n$ summing to one. For a permutation $\pi$ of the positive integers set on each circle
$$
 k_\pi(x,y)=\tfrac12+\tfrac12\sum_{n\ge1}
           w_n\cos(2\pi_{\rm c}\,\pi(n)(x-y)),                       \tag{31}
$$
where $\pi_{\rm c}$ is the circle constant. The series converges uniformly. It defines a continuous positive definite kernel with diagonal one. It is strictly positive definite on distinct points since every Fourier frequency appears with a positive coefficient. Indeed zero quadratic form forces all Fourier sums of the coefficients to vanish, and the first consecutive frequencies form an invertible Vandermonde matrix.

For the easy permutation take $\pi(n)=n$. For the hard permutation assign rank $2j-1$ to frequency $16^j$ for $j\ge1$. Assign the even ranks to all remaining positive frequencies in order. Both choices are made once, independently of $T$.

**Theorem 5 (proposed spectral separation).** Let $w_n=c_\beta n^{-1-\beta}$ with $\beta>0$ and normalizer $c_\beta$. As $T\to\infty$ both kernels have
$$
 \gamma_T\sim C_\beta T^{1/(1+\beta)}
$$
with the **same** strictly positive constant on the three-state domain. Their minimax regrets satisfy
$$
 \mathcal R_T(k_{\rm easy})=\widetilde\Theta(T^{1/2+1/(2+2\beta)}),
 \qquad
 \mathcal R_T(k_{\rm hard})=\Theta(T^{1/2+1/(2+\beta)}).              \tag{32}
$$
For example, at $\beta=2$ the rates are $T^{2/3}$ up to logs and $T^{3/4}$. The difference in the exponents is positive for every $\beta>0$. Both kernels have uniformly bounded Fourier eigenfunctions and both satisfy the same polynomial *upper* eigenvalue decay condition for **every** sampling measure, as shown below.

Here is a more general quantitative claim. Put
$$
 s_k=\sum_{i>k}w_i,\qquad
 L_T=\min_{k\in\mathbb Z_{\ge0}}\{k+\sqrt{T s_k}\}.
$$
**Theorem 6 (worst rearrangement of a spectrum).** For every such weight sequence,
$$
 c\sqrt T\, L_T\le\mathcal R_T(k_{\rm hard})
 \le\sup_\pi\mathcal R_T(k_\pi)\le C\sqrt T\, L_T\log(2+T).          \tag{33}
$$
The left constant can be numerical and the upper one depends on the fixed horizon and norm bound. Thus the same permutation works up to a logarithm for every summable decreasing spectrum and every horizon. Section 16 removes the logarithm on the right for power weights. We establish no claim that all permutations either attain the maximum or have the rate of the easy permutation.

## 14. Equal information to first order

On one circle under uniform measure the complex Fourier coefficients, hence Mercer eigenvalues, are $1/2$ for the constant and $w_n/4$ at each of the two frequencies $\pm\pi(n)$. The real basis has sine and cosine in place of the two complex exponentials. With uniform mass on the states each eigenvalue is divided by three and repeated three times. Neither the resulting list nor the uniform eigenfunction bound depends on the permutation.

For any other sampling probability on the domain, use the feature covariance. Its eigenvalues away from zero agree with those of the integral operator by factoring through the feature space. Keeping the constant and first $k$ frequency pairs at each state has rank at most $3(1+2k)$ and leaves covariance trace at most $s_k/2$ since this is the pointwise squared norm of the omitted features. The sum of eigenvalues after that rank is at most this trace, by the variational principle. For $k$ a sufficiently small fixed fraction of $j$, the $j$-th eigenvalue is at most $C s_k/j$. Thus under the power weights it is $O_\beta(j^{-1-\beta})$, uniformly over sampling probabilities.

### An upper envelope and a random lower experiment

List the one-circle eigenvalues as $\lambda_i$ including multiplicities and define
$$
 F(u)=\sum_i\log(1+u\lambda_i).
$$
On one circle with $n$ observations the log determinant at noise regularization $\ell>0$ is at most $F(n/\ell)$. Indeed use complex features $\sqrt{\lambda_i}$ times unit-modulus exponentials, Sylvester's identity and Hadamard's inequality on the feature side. First truncate, then pass to the limit. The sum converges since $\sum\lambda_i=1$. For three circles the state counts sum to $T$, so by concavity the log determinant is at most $3F(T/(3\ell))$.

To get a lower bound on one circle use $n$ independent uniform inputs. With plain regularization $\ell=1$, for their Gram matrix $K$,
$$
 \mathbb E\det(I+K)=\sum_{j=0}^n (n)_j e_j(\lambda),                 \tag{34}
$$
where $(n)_j=n(n-1)\cdots(n-j+1)$, $(n)_0=1$ and $e_j$ is the elementary symmetric function. To verify this, expand in principal minors, apply Cauchy–Binet to each feature matrix and integrate the two determinants. Orthonormality leaves exactly $j!$ for each choice of $j$ distinct Fourier functions. There are $\binom nj$ choices of rows. Truncation and monotone convergence of the nonnegative terms give the infinite formula.

Divide (34) by $\exp F(n)$. The result equals
$$
 \mathbb E[(n)_J/n^J],\qquad
 J=\sum_i Y_i,\quad Y_i\ \text{independent Bernoulli}\left(
              \frac{n\lambda_i}{1+n\lambda_i}\right),
$$
with the ratio zero for $J>n$. This follows by expanding the product probabilities. Write $\mu_n=\mathbb E J\le F(n)$. It is $o(n)$ by dominated convergence applied to $\mu_n/n$. With probability at least one half, $J\le2\mu_n$. For large $n$ the ratio on this event is at least $\exp(-4\mu_n^2/n)$ by summing $\log(1-i/n)\ge-2i/n$ for $i/n\le1/2$. A maximum determinant dominates the expected determinant. Taking logarithms gives the one-circle lower bound $F(n)-4\mu_n^2/n-\log 2=(1-o(1))F(n)$, since $F(n)\to\infty$.

Take $\lfloor T/3\rfloor$ samples per circle and append the remainder. By concavity and $F(0)=0$, rounding has vanishing relative cost. We conclude that for *all* positive summable weights and all permutations,
$$
 2\gamma_T=(1+o(1))\,3 F(T/3),                                      \tag{35}
$$
uniformly over the permutations. This is an equality of first-order asymptotics. Exact equality of every finite maximum is unnecessary.

For the power sequence let $b=1+\beta>1$. Then
$$
 F(u)=\log(1+u/2)+2\sum_{n\ge1}\log(1+c_\beta u/(4n^b))
 \ \sim\ 2(c_\beta u/4)^{1/b}\int_0^\infty\log(1+y^{-b})\,dy .
$$
This is a Riemann sum of a decreasing integrable function, with tails bounded by the integral. Thus $C_\beta=3(c_\beta/12)^{1/b}\int_0^\infty\log(1+y^{-b})\,dy$ in Theorem 5. The same calculation gives $F(u)=O_\beta(u^{1/b})$ for all $u>0$.

## 15. Sign information on a single circle

We first construct coefficients. For $T\ge1$ choose $q>0$ such that
$$
 b_i=\min(1,qw_i),\qquad \sum_i b_i^2/w_i=T .
$$
The sum is continuous on bounded $q$-intervals by domination by $q^2 w_i$ with the interval's upper endpoint. It starts at zero and grows without bound since infinitely many weights are positive. Let $k$ count the saturated entries and $M=\sum_i b_i=k+q s_k$. Then $T\le q M$ and
$$
 L_T\le k+\sqrt{T s_k}\le k+\sqrt{M q s_k}\le2M .
$$
At least half of $M$ lies on odd indices by monotonicity. Keep a finite initial segment of those odd indices containing at least $M/4$. For these indices $i=2j-1$ set $a_j=b_i/\sqrt T$ and set all other $a_j$ to zero. We have
$$
 0\le a_j\le T^{-1/2},\quad
 \sum_j a_j^2/w_{2j-1}\le1,\qquad
 L_T/(8\sqrt T)\le\sum_j a_j\le1,                                    \tag{36}
$$
using Cauchy for the upper bound. Conversely any coefficients obeying the first two bounds, allowing all ranks with their corresponding weights, have sum at most $L_T/\sqrt T$ by splitting after $k$ and applying Cauchy to the tail. Thus (36) combines many possible coefficient scales.

Take the transition experiment from §8. On the start circle, the probability of the good outcome is
$$
 p_\sigma(x)=1/2+\kappa\sum_j \sigma_j a_j\cos(2\pi_{\rm c}\,16^j x),
      \qquad \kappa=1/32 ,
$$
with independent uniform signs on the retained indices. For $H>2$ append uninformative steps of zero reward. All transition probabilities and expected rewards satisfy fixed norm bounds. Indeed the nonconstant part has squared norm $2\kappa^2\sum_j a_j^2/w_{2j-1}$ and the state constants have bounded norm. Every backup is a linear combination of those probabilities and the reward with coefficients bounded by $H$. The probabilities lie between $1/4$ and $3/4$.

For every choice of signs, take a number in $[0,1)$ with digit in position $j+1$ after the radix point in base $16$ equal to zero for sign $+1$ and eight for sign $-1$, and all unused digits zero. After multiplying by $16^j$ the fractional part begins with the specified digit and the remaining contribution is at most $1/16$. Thus **all** signed cosines are at least $\cos(\pi_{\rm c}/8)> 9/10$. The long gaps between active frequencies permit a single action to specify many independent choices.

Fix the other signs and compare the two laws when sign $j$ is flipped. Whatever the input, the two probabilities differ by at most $2\kappa a_j$. By the binary bound $D(p\|q)\le(p-q)^2/[q(1-q)]$ and the chain rule, the divergence between histories before any first action, including that action, is at most $22T\kappa^2 a_j^2\le22\kappa^2$. The current action uses the same rule in both laws. For any statistic in $[-1,1]$, half the difference of its expectations is at most the total variation distance in absolute value. Applying Pinsker and averaging the other signs gives
$$
 \mathbb E[\sigma_j\cos(2\pi_{\rm c}\,16^j X_t)]\le\sqrt{11}\,\kappa .
$$
Here $X_t$ is the first action of episode $t$. Consequently the Bayes expected regret is at least
$$
 \kappa(9/10-\sqrt{11}\kappa) T\sum_j a_j\ \ge\ c\sqrt T L_T .
$$
Some fixed model attains at least this expected regret. This proves the lower side of (33) even with randomized learners. The hard **kernel** and input space are fixed, while the unknown transition law can depend on $T$ as usual in minimax lower bounds.

The power case has $s_k\asymp_\beta(1+k)^{-\beta}$ by integral comparison. Splitting at $k$ of order $T^{1/(\beta+2)}$ gives $L_T\asymp_\beta T^{1/(\beta+2)}$, by using the tail term below that split and the head term above it.

## 16. A matching upper power for every rearrangement

Here we use standard regularized confidence sets, with the scale choice of [Whitehouse, Wu and Ramdas, Theorem 2](https://arxiv.org/pdf/2307.07539#page=8) for power decay. Their GP-UCB result already has this upper exponent up to logarithms with their decay exponent $1+\beta$. We give details for a finite number of states, where it suffices to estimate a few fixed functions.

At every step use one regression for the expected reward and one for each of the three transition probabilities. Use respectively the reward and the three next-state indicators as observations. At the final step the reward suffices. The true functions have norm bounded by $B'=2B_0$ by the zero backup and differences of backups for indicator continuations. All the noises are bounded martingale differences. Let $\phi(z)=k(z,\cdot)$ and $G=\ell I+\sum_i\phi(z_i)\phi(z_i)^*$ for the earlier observations at this step, with $\ell\ge1$ fixed. Predict by the ridge estimate $G^{-1}\sum_i\phi(z_i)Y_i$ evaluated at $z$. Denote the query norm by $v(z)=\|\phi(z)\|_{G^{-1}}\le1$. Put
$$
 D_\ell=3F(T/(3\ell)),\qquad
 b_\ell=B'\sqrt{\ell}+\sqrt{D_\ell+2\log(8H(T+1)^2/\delta)}.
$$
Simultaneously at every step and time and for all queries, the errors are at most $b_\ell v(z)$ with probability at least $1-\delta/2$. In finite dimension the calculation of §3 uses a centered normal of covariance $\ell^{-1}I$, giving the regularized log determinant and a regularization error $B'\sqrt\ell$. For the infinite feature space apply the **noise inequality** to fixed deterministic truncations of the real Fourier features. On each sample path every resulting noise quadratic form converges. Indeed for a prefix with Gram matrix $A$ and noise vector $\xi$ it is $\xi^\top A(A+\ell I)^{-1}\xi$ by the ridge identity. All truncated determinants satisfy the bound of §14. A strict violation in the limit implies eventual violation at the same prefix. Fatou's lemma for the indicators of violations gives the same probability bound in the limit. The deterministic regularization estimate then uses the actual Hilbert space and the true functions. There is no truncation bias in the final estimate.

Choose a policy by backward induction. For a continuation vector $V$ of predicted values at the three states, use the estimated reward plus estimated transition row times $V$, add $(1+3H)b_\ell v(z)$ and clip to $[0,H-h+1]$. Use the maximum and a maximizing action. The optimizations are over a compact circle with continuous objective. Ties can be resolved measurably by nested closed intervals as in §7, computing suprema by dense subsets for continuous functions. Estimates need not form a probability vector. Since the true row is stochastic and each of the four estimates is controlled, the predictions dominate the optimal values by backward induction. For the chosen action the prediction exceeds the true backup of its **own** continuation by at most $2(1+3H)b_\ell v(z)$.

Along the trajectory, subtract the observed reward and the predicted value at the observed successor. This adds a conditionally centered error of range length at most $H$. Equivalently, sum these centered errors over one episode and also add the actual return minus its conditional mean. The resulting difference is conditionally centered given the initial state and has absolute value bounded by $H^2+H$. Thus with additional failure probability at most $\delta/2$ the total such error is bounded above by $(H^2+H)\sqrt{2T\log(2/\delta)}$. The predictions telescope exactly. The determinant lemma gives $\sum_t v(z_{t,h})^2\le2D_\ell$ for each step, by the same finite Gram identity. This yields
$$
 \mathfrak R_T\le 2(1+3H)H b_\ell\sqrt{2T D_\ell}
                 +(H^2+H)\sqrt{2T\log(2/\delta)} .                   \tag{37}
$$
Use $\delta=(T+1)^{-2}$ and bound regret by $HT$ off the event.

For arbitrary weights take $\ell=L_T\ge1$. For a minimizing $k$ in its definition,
$$
 D_\ell\le 3(1+2k)\log(1+T)+T s_k/(2\ell)
          \le C L_T\log(2+T)
$$
by splitting (31) and using $\log(1+x)\le x$ on the tail. This proves the upper half of (33). For the power sequence instead take $\ell=T^{1/(\beta+2)}$. Then $D_\ell\le C_\beta' (T/\ell)^{1/(1+\beta)}=C_\beta'\ell$. Since $\log(2+T)=O_\beta(\ell)$, (37) gives the upper power in (32) without logarithms. These predictions may entail expensive optimization on a highly oscillatory curve. There is no computational efficiency assertion.

## 17. Why the easy circle has a different exponent

On the easy circle the Fourier frequencies are consecutive in decreasing order of weights. If $f$ has bounded norm then its complex Fourier coefficients satisfy
$$
 |\widehat f(0)|^2+\sum_{n\ne0}|n|^{1+\beta}|\widehat f(n)|^2\le C.
$$
This follows by expressing the RKHS in the orthogonal Fourier coordinates in (31). Explicitly use the feature vector of Fourier characters multiplied by the square roots of their positive weights. Its closed span is the entire coefficient space since a vector orthogonal to all features would represent a function with absolutely summable Fourier series identically zero. All of its Fourier coefficients would vanish.

On an arc of radius $r$, use the monomials of §6 in an unwrapped coordinate with $\nu=\beta/2$. The tail after $1/r$ costs at most $C(\sum_{n>1/r}n^{-1-\beta})^{1/2}=O(r^{\beta/2})$ by Cauchy. For $q=\lfloor\beta/2\rfloor$, the truncated Taylor remainder is at most
$$
 C r^{q+1}
   \left(\sum_{1\le n\le 1/r} n^{2q+1-\beta}\right)^{1/2}
 \le C' r^{\beta/2}.
$$
Uniform coefficient bounds follow from absolute summability. There are $O(1/r)$ cells on the three circles. Choose $r$ of order $T^{-1/(1+\beta)}$. The same finite grids as in §7 apply because the Fourier series gives a Hölder bound for every positive exponent less than $\min(1,\beta/2)$. Equation (4) gives the first upper bound of (32).

For the lower bound repeat §8 with a smooth bump on a small interval away from the endpoints of $[0,1]$ and extend periodically. The Fourier coefficients away from zero have absolute value at most $C_m\Delta r(1+r|n|)^{-m}$ for each integer $m\ge1$ by integration by parts. Thus for $2m>2+\beta$ the squared norm is at most $C\Delta^2 r^{-\beta}$ by splitting the sum at $1/r$. Taking $\Delta=b_0r^{\beta/2}$ gives a uniform bound and the same testing proof with order $1/r$ alternatives proves the easy lower bound. This finishes Theorem 5.

For the power weights of Theorem 5 the hard kernel has no positive Hölder exponent. For example at a displacement $1/(2\cdot16^j)$ the drop of the kernel from its diagonal is at least $w_{2j-1}$ by the single corresponding term, all drops being nonnegative. This decreases only polynomially in $j$. A faster decay of the weights in Theorem 6 can give a smooth kernel. In fact take the $2^m$ digit choices of §15 at the first $m$ active ranks. Two distinct choices have at least one cosine differing by $9/5$ or more. The canonical distance $\|k(x,\cdot)-k(y,\cdot)\|$ is at least $c\sqrt{w_{2m-1}}$ by this coordinate alone. Thus covering the action space in the canonical distance down to this scale with a sufficiently small constant requires exponentially many points in $m$, despite smoothness of every individual Fourier eigenfunction.

## 18. Comparisons and limits

### Learning from trajectories

* [Vakili and Olkhovskaya](https://arxiv.org/abs/2306.07745) earlier claimed the ambient Matérn rate. [Maran et al., Appendix F, pp. 37–38](https://arxiv.org/pdf/2410.24071#page=37) and [Pavlovic, Vakili and Zhao, p. 29](https://arxiv.org/pdf/2605.23650#page=29) discuss a difficulty in the use of local covers for continuation values. The predecessor cell need not contain its successors. In §3, conditional on each snapshot, all responses used in that regression are collected later. In §9, the martingale uses the fixed optimal continuation, with explicit charges for the difference to observed bounds.
* [Maran et al.](https://arxiv.org/abs/2410.24071) already use local linear approximations and obtain sublinear regret for a broad smooth class. [Hu and Simchi-Levi, v2, pp. 7–9](https://arxiv.org/pdf/2610.34045v2#page=7) already give an answer to the Sobolev density model with unknown smooth rewards. On their product cubes with positive action dimension $d_A$ and state dimension $d_S$, the proposed sharp exponent under their nondegeneracy conditions is the larger of
$$
 \frac{\nu+d_A}{2\nu+d_A},\qquad
 \frac{\nu+d_A+3d_S/2}{2\nu+d_A+2d_S}.
$$
Their first state can also be adversarial. Their use of bounded state densities from the second step onward follows from pointwise smooth transition densities. The argument of §4 instead bounds changes of a continuation under the transition law directly. It applies on arbitrary compact domains under (2). The optimal split-dependent rate under only the catalogue assumptions remains a separate question.
* [Weisz, Amortila and Szepesvári, pp. 8–9](https://proceedings.mlr.press/v132/weisz21a/weisz21a.pdf#page=9) give exponential planning lower bounds for linear optimal action values. Theorem 3 pays an exponential factor in the local feature count. It concerns statistical performance without a generative model. It supplies no efficient way around those lower bounds.

### Why the additional spectral result is distinct

* [Ma and Scarlett](https://arxiv.org/pdf/2610.11082#page=7) study a general information-gain **lower** bound in kernel bandits and give matching upper rates up to logs with additional regularity. The hard permutation in §13 shows how much faster regret can grow without a Hölder assumption. The kernel is continuous on a one-dimensional action domain.
* The upper exponent for the hard power law has a direct precedent in [Whitehouse, Wu and Ramdas, Theorem 2](https://arxiv.org/pdf/2307.07539#page=8). We use their type of regularization, bound the determinant in this family and give a matching lower example with a prescribed spectrum. The determinant identity (34) is a standard integrated Gram determinant calculation.
* [Chatterji, Pacchiano and Bartlett](https://proceedings.mlr.press/v97/chatterji19a.html) consider adversarial kernel losses. [Zhang et al., Appendix B, p. 30](https://arxiv.org/pdf/2605.26585#page=30) discuss the sign construction in that line of work and the influence of action cardinality. Their polynomial eigendecay corollary uses a small logarithm of the action count. The digit construction above realizes sign choices on a single stationary kernel with an unchanging domain, a fixed stochastic transition law within each instance, and an explicit comparison to a second kernel with the very same spectrum.
* We give no claim of priority. The results for general spectra are bounds on the largest regret over permutations, up to the logarithm in (33). We have not derived an optimal rate for each possible ordering, or for arbitrary infinite-state transition models without local structure.
