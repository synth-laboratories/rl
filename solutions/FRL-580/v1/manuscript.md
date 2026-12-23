# Two leading errors in the normal approximation for averaged TD

For a learner on one Markov trajectory, two effects compete. Reusing information from recent states can bias an update. Moving too slowly also leaves the last observations with less influence on the average. With step exponent $3/4$ both effects can have size $T^{-1/4}$ after central-limit scaling. Their effects on the distribution have different symmetries, so they cannot cancel on every test set.

The question adapts the rate discussion in [Wu, Wei and Rinaldo, Theorem 4.3 and the following sharpness discussion](https://arxiv.org/pdf/2502.13822v3#page=12). The Markov bias and the finite-time covariance correction both appear in prior work. In particular, [Cai, Qin and Zhang, equations (3.35)–(3.36)](https://arxiv.org/pdf/2610.35538v1#page=14) already give a scalar shift at the zero threshold where the choice of normalizing variance has no effect. Wu et al. analyze the covariance obstruction above exponent $3/4$. The target here is a sharp distributional expansion, including the boundary exponent, for fixed-dimensional linear TD on the full range of allowed powers. We use the full average, original center and limiting covariance.

## Statement

Let $Z_t$ be a time-homogeneous Markov chain, starting from any distribution, with stationary law $\pi$ and
$$
\sup_x \|P^k(x,\cdot)-\pi\|_{\rm TV}\le C r^k,\qquad 0<r<1.
$$
Use fixed dimension, measurable bounded real matrices $A_t=A(Z_t)$ and vectors $b_t=b(Z_t)$. Use $A$ without a state argument for the stationary mean of $A_t$. Assume $\langle x,Ax\rangle\ge c\|x\|^2$ for some $c>0$. Fix $\theta_0$ and
$$
\theta_t=\theta_{t-1}+\eta_t(b_t-A_t\theta_{t-1}),\qquad
\eta_t=\eta_0t^{-\alpha},\quad \eta_0>0,\quad 1/2<\alpha<1.
$$
Write $\theta_*=A^{-1}\pi b$, $\xi_t=b_t-A_t\theta_*$ and $B_t=A-A_t$. Define using stationary expectations
$$
\begin{aligned}
\Gamma&=\mathbb E_\pi \xi_0\xi_0^\top+
\sum_{k\ge1}\mathbb E_\pi(\xi_0\xi_k^\top+\xi_k\xi_0^\top),\\
\Lambda&=A^{-1}\Gamma A^{-\top},\qquad
b_{\rm lag}=\sum_{k\ge1}\mathbb E_\pi B_k\xi_0 .
\end{aligned}
$$
These series converge absolutely by geometric mixing. Assume $\Gamma$ positive definite. Put
$$
D=\frac{\eta_0}{1-\alpha}A^{-1}b_{\rm lag},\quad
V=\int_0^\infty e^{-\eta_0 A u}\Lambda e^{-\eta_0 A^\top u}\,du .
$$
Thus $V$ is positive definite and $\eta_0(AV+VA^\top)=\Lambda$, by differentiation of the integrand. Let $\bar\theta_T$ average iterates one through $T$ and $X_T=\sqrt T(\bar\theta_T-\theta_*)$. Put $h_T=\max(T^{1/2-\alpha},T^{\alpha-1})$.

**Proposed theorem.** With $d_{\mathcal C}$ the supremum of absolute probability differences over convex Borel sets,
$$
d_{\mathcal C}\!\left(\mathcal L(X_T),\,N(T^{1/2-\alpha}D,\ \Lambda+T^{\alpha-1}V)\right)=o(h_T).
$$
In particular for $G\sim N(0,\Lambda)$, uniformly over those test sets $C$,
$$
\begin{aligned}
\Pr(X_T\in C)-\Pr(G\in C)&=T^{1/2-\alpha}\mathbb E[\mathbf1_C(G)D^\top\Lambda^{-1}G]\\
&\quad+\tfrac12T^{\alpha-1}\mathbb E[\mathbf1_C(G)
(G^\top\Lambda^{-1}V\Lambda^{-1}G-\operatorname{tr}(\Lambda^{-1}V))]+o(h_T).
\end{aligned}
$$
The displayed terms are the two first derivatives of the Gaussian law, with respect to its mean and covariance. Along a bounded segment of means and uniformly positive definite covariances in a compact set, second derivatives of the density are bounded by an integrable polynomial times a Gaussian envelope. Taylor's remainder in $L^1$ is $O(h_T^2)$.

When $\alpha\ge3/4$, the rate against $N(0,\Lambda)$ is exactly of order $T^{\alpha-1}$. Take a symmetric slab $|v^\top x|\le \sqrt{v^\top\Lambda v}$ for any nonzero $v$. Its first derivative in the mean vanishes. Its covariance derivative is $-\varphi(1)v^\top Vv/(v^\top\Lambda v)$ with $\varphi$ the standard normal density. When $\alpha<3/4$ and $D\ne0$, a halfspace through zero normal to $D$ gives order $T^{1/2-\alpha}$. If $D=0$ and $\alpha<3/4$ the statement so far only asserts a smaller error than $h_T$. At equality the expansion identifies both coefficients. Away from equality the remainder can exceed the smaller of the two displayed terms. The result then identifies only the leading term. The leading constant in convex distance is the supremum over sets of the absolute value of the leading coefficient, retaining both terms at equality. This follows from uniformity.

For the TD application take $Z_t=(S_{t-1},S_t)$, $A_t=\phi(S_{t-1})(\phi(S_{t-1})-\gamma\phi(S_t))^\top$ and $b_t=\phi(S_{t-1})r(S_{t-1})$. The pair chain mixes uniformly after allowing one extra step, since applying the joint transition to a marginal distribution contracts total variation. Stationarity and Cauchy–Schwarz give $\langle v,Av\rangle\ge(1-\gamma)\mathbb E_\pi(v^\top\phi(S_0))^2$. Thus the boundedness, feature, mixing and covariance assumptions of Wu et al. suffice. We need neither reversibility nor a density condition at initialization under this uniform mixing hypothesis.

## Deterministic weights

Write $G_{i:j}=\prod_{k=i}^j(I-\eta_kA)$ with empty products equal to the identity, and define
$$
W_{t,T}=\eta_t\sum_{s=t}^T G_{t+1:s}.
$$
All factors here commute. Constants may depend on the fixed instance, dimension, initial iterate, step scale and exponent. We use Euclidean and induced operator norms, and the fourth-moment norm for random vectors denoted by $\|\cdot\|_4$. Accretivity gives
$$
\|G_{i:j}\|\le C\exp\left(-c'\sum_{k=i}^j\eta_k\right).
$$
Indeed the squared norm of each factor is at most $1-2c\eta_k+\|A\|^2\eta_k^2$ and a finite initial segment is absorbed in $C$.

The weight definition, cancellation and variation estimates have precedents in [Wu, Wei and Rinaldo, Appendix A](https://arxiv.org/pdf/2502.13822v3#page=20). Their Theorem A.13 already gives the deterministic covariance correction below with a sharper remainder under their hypotheses. We derive the order needed here and keep the terminal weight ratio explicit.

The weights are uniformly bounded. More precisely,
$$
W_{t,\infty}=A^{-1}+O(t^{\alpha-1}),\qquad
C_{t,T}:=W_{t,\infty}-W_{t,T}
 =\frac{\eta_t}{\eta_{T+1}}G_{t+1:T+1}W_{T+1,\infty}.
$$
For the first estimate, telescoping gives $\sum_{s=t}^\infty \eta_{s+1}G_{t+1:s}=A^{-1}$. In the difference, for $t\le s\le2t$, use $0\le\eta_t-\eta_{s+1}\le C\eta_t(s+1-t)/t$ and sum against $C e^{-c'(s-t)t^{-\alpha}}$, with $c'$ reduced if needed. The result is $O(t^{\alpha-1})$. Beyond $2t$ the product decays as $C\exp(-c' s^{1-\alpha})$. The second identity follows by splitting the tail. For $t<T/2$ that tail is exponentially small in $T^{1-\alpha}$ after absorbing a polynomial factor. For $t\ge T/2$ it is bounded by $C e^{-c'(T-t)T^{-\alpha}}$.

Two further identities control cancellation and variation.
$$
\begin{aligned}
\sum_{t=1}^T W_{t,T}
 &=\sum_{s=1}^T(I-G_{1:s})A^{-1}=TA^{-1}+O(1),\\
W_{t,T}-W_{t+1,T}
 &=\left(\eta_t/\eta_{t+1}-1\right)W_{t+1,T}
 +\eta_t(I-AW_{t+1,T}).
\end{aligned}
$$
For the first, reverse the order of summation and telescope in $t$. The first term of the second identity has norm $O(1/t)$. For the other, multiply the infinite-weight error by $\eta_t$ to get $O(1/t)$, and sum the tails multiplied by $\eta_t$ to get $O(1)$. Thus total variation of the weights along the row is $O(\log(2T))$.

Dropping the second subscript for brevity, these estimates imply
$$
\begin{aligned}
T^{-1/2}\sum_{t=1}^T\eta_t W_t b_{\rm lag}&=T^{1/2-\alpha}D+O(T^{-1/2}\log(2T)),\\
T^{-1}\sum_{t=1}^T W_t\Gamma W_t^\top&=\Lambda+T^{\alpha-1}V+o(T^{\alpha-1}).
\end{aligned}
$$
The first follows by integral comparison. For the second, the linear terms about $A^{-1}$ total $O(1)$ before division, by the cancellation identity. The squared infinite-weight errors sum to $O(T^{2\alpha-1})=o(T^\alpha)$. The squared tails sum to $O(T^\alpha)$, making the mixed term $o(T^\alpha)$ by Cauchy–Schwarz. For fixed $u\ge0$, $t=T-\lfloor uT^\alpha\rfloor$ gives
$$
C_{t,T}\longrightarrow e^{-\eta_0 A u}A^{-1}.
$$
The sum of the step sizes in the product tends to $\eta_0u$ and their squared sum tends to zero, proving the limit by the matrix logarithm near the identity. The exponential tail envelope on the final half and the negligible initial half yield $T^{-\alpha}\sum C_{t,T}\Gamma C_{t,T}^\top\to V$ by dominated convergence for the corresponding step functions.

## Bounding the iterates and isolating the bias

Let $\mathcal F_t$ contain the chain through $t$ and no future information. We use a lag estimate. For adapted vectors $Y_i$ and deterministic matrices $D_i$, over a finite index interval with $i>h\ge1$,
$$
\left\|\sum_i D_i(Y_i-\mathbb E[Y_i\mid\mathcal F_{i-h}])\right\|_4
\le C\sqrt h\left(\sum_i\|D_i\|^2\|Y_i\|_4^2\right)^{1/2}.
$$
Split by residues modulo $h$. Each resulting sum has martingale differences. For a scalar partial sum $S$ and next difference $U$ write $s=\|S\|_4$, $u=\|U\|_4$. Expansion and Hölder give $\|S+U\|_4^4\le s^4+6s^2u^2+4su^3+u^4\le(s^2+4u^2)^2$. Iterate coordinatewise, use conditional Jensen for centering and Cauchy–Schwarz over residue classes.

Set $e_t=\theta_t-\theta_*$. We first prove
$$
\|e_t\|_4=O\!\left(\sqrt{\eta_t\log(2t)}\right).
$$
The exact iteration about the stationary matrix gives
$$
e_t=G_{1:t}e_0+\sum_{i=1}^t \eta_iG_{i+1:t}(\xi_i+B_i e_{i-1}).
$$
Write $M_{t-1}=1+\max_{0\le j<t}\|e_j\|_4$. The initial term and terms with $i\le t/2$ have combined norm at most $C e^{-c't^{1-\alpha}}M_{t-1}$, reducing $c'$ to absorb polynomial factors. In the other terms $\eta_i\|G_{i+1:t}\|\le C\eta_t e^{-c'\eta_t(t-i)}$. These coefficients have bounded sum and squared sum $O(\eta_t)$.

Choose $h=\lceil C_0\log(2t)\rceil$ so $r^h\le t^{-4}$ and take $t$ large enough that $h<t/4$. Replace $e_{i-1}$ by $e_{i-h}$. The error has fourth-moment norm at most $Ch\eta_t M_{t-1}$ after summation by the original update and bounded data.
For $Y_i=\xi_i+B_i e_{i-h}$ the conditional expectation at lag $h$ has fourth-moment norm at most $Ct^{-4}M_{t-1}$ by mixing and stationarity of the centering. The lag estimate bounds the centered sum by $C\sqrt{h\eta_t}M_{t-1}$. Together these imply $\|e_t\|_4\le C\sqrt{h\eta_t}M_{t-1}$. For all sufficiently large $t$ the coefficient is at most $1/2$, so the running maximum stays bounded by the larger of one and a finite initial maximum. Substitution proves the claim.

Average the exact iteration and put
$$
L_T=T^{-1/2}\sum_t W_t\xi_t,\qquad R_T=T^{-1/2}\sum_t W_tB_t e_{t-1}.
$$
Then $X_T=L_T+R_T+O(T^{-1/2})$, since $\sum_t\|G_{1:t}\|$ converges. We show
$$
\left\|R_T-T^{1/2-\alpha}D\right\|_4\le C T^{-\alpha/2}\log^3(2T).
$$
Set $h=\lceil C_0\log(2T)\rceil$ as before. The first $2h$ terms cost $O(h/\sqrt T)$. At later times use the exact identity
$$
e_{t-1}= e_{t-h}+\sum_{i=t-h+1}^{t-1}\eta_i(\xi_i-A_i e_{i-1}).
$$
For the first term apply the lag estimate to $B_t e_{t-h}$ and use the iterate bound. Its total contribution has fourth-moment norm at most
$$
C T^{-1/2}\sqrt{h\sum_{t>2h}\eta_t\log(2t)}+C\sqrt T r^h.
$$
For the terms containing $A_i e_{i-1}$ the triangle inequality gives
$$
C h T^{-1/2}\sum_{t>2h}t^{-3\alpha/2}\sqrt{\log(2t)}.
$$
Both fit the claimed bound by integral comparison since $\alpha>1/2$.

The remaining terms are $T^{-1/2}\sum_{t>2h}W_tY_t$ with $Y_t=\sum_{k=1}^{h-1}\eta_{t-k}B_t\xi_{t-k}$. Their summands before weighting satisfy $\|Y_t\|\le Ch\eta_t$. At lag $2h$ the conditional expectation differs uniformly from the stationary expectation by at most $Ch\eta_t r^h$, by mixing up to the first state of the block and conditioning on that state. The centered part is bounded in fourth-moment norm by
$$
C h^{3/2}T^{-1/2}\left(\sum_t\eta_t^2\right)^{1/2}
=O(h^{3/2}T^{-1/2}).
$$
In the stationary term replacing $\eta_{t-k}$ by $\eta_t$ costs $O(h^2 T^{-1/2})$ in total since the differences are at most $Ck\eta_t/t$. Extending the lag series to infinity costs $O(\sqrt T r^h)$ and restoring the first $2h$ indices costs $O(h/\sqrt T)$. The resulting deterministic sum is precisely $T^{-1/2}\sum_t\eta_t W_t b_{\rm lag}$. This proves the residual estimate.

## Normal approximation for the weighted chain

The following argument handles the leading statistic directly. It uses bounded deterministic weights with the row variation and nondegeneracy just established, in fixed dimension. Write $\Sigma_T=\operatorname{Cov}(L_T)$. This is the covariance of the linear statistic. The argument will approximate the law of the full recursion without asserting the same remainder for its covariance. Mixing gives $\|\mathbb E L_T\|=O(T^{-1/2})$ and
$$
\Sigma_T=T^{-1}\sum_t W_t\Gamma W_t^\top+O(T^{-1}\log(2T)).
$$
Indeed, at lag $k\ge0$, $P^k\xi$ has norm at most $Cr^k$. Integrating $\xi(P^k\xi)^\top$ against the law of $Z_t$ instead of $\pi$ costs $O(r^{t-1+k})$, as does subtracting the product of nonstationary means. The sum of these errors before division is bounded.
Replacing $W_{t+k}$ by $W_t$ in the stationary sum and restoring missing terminal lags costs $O((1+\log(2T))\sum_{k\ge1}kr^k)$ by the row variation estimate. The reversed products are transposes. Thus $\Sigma_T=\Lambda+T^{\alpha-1}V+o(T^{\alpha-1})$, in particular with eigenvalues bounded above and away from zero for large $T$.

**Uniform analytic bound.** For each unit vector $v$ consider the scalar sum $H=\sum_{t=1}^T f_t(Z_t)$ where $f_t=v^\top W_t\xi$. The functions are bounded uniformly by a constant $M$. There is a disk of fixed radius about zero on which $\log\mathbb E\exp(zH)$ has an analytic branch vanishing at zero and bounded by $CT$ uniformly in $v,T$. Here are details to justify uniformity for time-dependent weights.

Choose a fixed integer $m$ so $\|P^m-\Pi\|_{\infty\to\infty}\le1/8$ on bounded complex functions, where $\Pi g=\pi g$ is a constant. This follows from uniform mixing, allowing a constant for complex functions. Pad the sum at the end by zeros to a multiple of $m$. In each successive block let $Q(z)$ denote the operator mapping $g$ to
$$
x\longmapsto\mathbb E_x\!\left[\exp\!\left(z\sum_{j=0}^{m-1}f_{s+j}(Z_{s+j})\right)g(Z_{s+m})\right]
$$
for a chain begun at $Z_s=x$. Its norm difference from $P^m$ is bounded by $e^{|z|mM}-1$. Choose a disk where this is at most $1/16$.

Starting from $g=1$, work backwards through the blocks. Whenever $\pi g=1$ and $\|g-1\|_\infty\le1$, the image satisfies $\|Q(z)g-1\|_\infty\le1/4$. Extract the scalar $a=\pi Q(z)g$ and replace $g$ by $Q(z)g/a$. The normalized function differs from one by at most $2/3$ and retains stationary integral one.
All operations are analytic by uniform convergence of the exponential series and the lower bound on $|a|$. The original moment generating function is the product of these scalars and the expectation of the last normalized function under the initial law. Every factor is within $2/3$ of one. Summing their analytic logarithms proves the bound.

**Smoothing.** Cauchy's estimate on a smaller disk gives, uniformly,
$$
\log\mathbb E e^{zH}
=z\mathbb E H+\tfrac12 z^2\operatorname{Var}(H)+O(T|z|^3).
$$
Evaluate at $z=i\|s\|/\sqrt T$, $v=s/\|s\|$ when $s\ne0$. For $\|s\|\le c_0\sqrt T$ with $c_0$ small enough, the real part of the remainder is bounded by one quarter of the quadratic form $s^\top\Sigma_Ts$. Integrating the derivative of the exponential between the two exponents yields
$$
\left|\mathbb E e^{i s^\top L_T}-e^{-s^\top\Sigma_Ts/2}\right|
\le \frac{C(\|s\|+\|s\|^3)}{\sqrt T}e^{-c_1\|s\|^2}.
$$
At real $z=\pm u/\sqrt T$ the same expansion gives $\log\mathbb E e^{\pm u v^\top L_T}\le C(1+u^2)$ for $0\le u\le c_0\sqrt T$. An exponential tail bound along coordinate directions therefore gives probability $O(T^{-3})$ outside a cube of radius $C_2\sqrt{\log(2T)}$ with $C_2$ large. Indeed take $u$ proportional to the desired radius with a sufficiently small constant.

Add independent centered Gaussian noise with coordinate standard deviation $\sigma_T=\log(2T)/\sqrt T$ to each law, using covariance $\sigma_T^2 I$. Fourier inversion bounds the sup norm of the density difference by $O(T^{-1/2})$. The displayed bound is integrable on the inner ball and the remaining integral is bounded by
$$
2\int_{\|s\|>c_0\sqrt T}e^{-\sigma_T^2\|s\|^2/2}\,ds
\le C\sigma_T^{-d}e^{-c_3\log^2(2T)}.
$$
The smoothed distributions have the same cube tail estimate after enlarging the constant. Integrating over the cube and adding the tails yields total variation $O(T^{-1/2}\log^{d/2}(2T)+T^{-3})$.

For completeness, a Gaussian with eigenvalues bounded below assigns at most $C_d\epsilon$ additional mass after enlarging a closed convex set by $[-\epsilon,\epsilon]^d$ and loses at most this much on erosion by that cube. Add or erode by one coordinate segment at a time. Each slice parallel to the segment is an interval, and gains or loses length at most $2\epsilon$. The conditional density along this coordinate given all others is uniformly bounded by the covariance lower bound. This also covers empty or unbounded slices. One may pass to the closure of any convex Borel set for the Gaussian calculation, since its boundary is null. For a full-dimensional set the latter fact also follows by the erosion estimate and exhaustion of its interior. Lower dimensional sets lie in proper affine subspaces.

The noise exceeds $\epsilon=C\sigma_T\sqrt{\log(2T)}$ in sup norm with probability at most $T^{-3}$ for a suitable $C$. If the unsmoothed vector belongs to a convex set, the smoothed vector belongs to the expanded closure outside this exceptional event. Conversely, if the smoothed vector lies in the closure eroded by $2\epsilon$, the original vector lies in its interior outside the event. Use the same comparisons for the Gaussian side, and the preceding bounds with radius at most $3\epsilon$. This gives
$$
d_{\mathcal C}(\mathcal L(L_T),N(0,\Sigma_T))
=O(T^{-1/2}(\log^{d/2}(2T)+\log^{3/2}(2T))).
$$

## End of the proof

Write $h_T=T^{-a}$ with $a=\min(\alpha-1/2,1-\alpha)$. On the specified interval $2\alpha>5a$, by checking each affine branch. Choose $\delta>0$ with $2\alpha>5a+4\delta$. The fourth-moment bound and Markov's inequality give
$$
\Pr\{\|X_T-L_T-T^{1/2-\alpha}D\|>T^{-a-\delta}\}
\le C T^{-2\alpha+4a+4\delta}\log^{12}(2T)=o(h_T).
$$
Compare expanded and eroded sets once more. Since $a\le1/4$, the error for $L_T$ and the Gaussian boundary mass are both $o(h_T)$. Finally the covariance approximation changes the Gaussian in total variation by $o(T^{\alpha-1})$ by the density derivative estimate. This proves the theorem.

## A two-state example with constant reward

Even independent states do not suffice for the independent-transition rate when consecutive updates use overlapping pairs. Consider two states drawn independently and uniformly at every time, a chain started in stationarity with absolute spectral gap one. Give both states reward one. Use discount $1/2$ and scalar features $1/2$ and $1$. Write the feature of state $S_j$ as $X_j=(3+U_j)/4$ with independent uniform signs $U_j$. Then
$$
A_t=X_{t-1}(X_{t-1}-X_t/2),\quad b_t=X_{t-1},\quad A=11/32,\quad \theta_*=24/11 .
$$
The feature second moment is $5/8$. Direct substitution gives
$$
\xi_t=\frac{-16U_{t-1}+9U_t+3U_{t-1}U_t}{44},\qquad
B_t=\frac{-9U_{t-1}+3U_t+U_{t-1}U_t}{32}.
$$
In particular
$$
\Gamma=\frac{(-16+9)^2+3^2}{44^2}=\frac{29}{968},\quad
b_{\rm lag}=\frac{-9\cdot9}{32\cdot44}=-\frac{81}{1408}.
$$
For the covariance, sum the coefficients of a given interior sign in $\sum_t\xi_t$. Distinct sign monomials are orthogonal. For the lag bias, only the sign shared between $B_{t+1}$ and $\xi_t$ contributes. These constants are both nonzero. This single admissible instance therefore attains order
$$
T^{-\min(\alpha-1/2,\ 1-\alpha)}
$$
for every fixed $\alpha$ and every fixed positive step scale. For the uncorrected full average at limiting covariance, exponent $3/4$ is the unique best fixed power for the class, with error of order $T^{-1/4}$ on this instance and bounded by that order on each fixed admissible instance. No logarithm is needed for this upper bound. The constants are instance dependent.

The effect of breaking adjacency is testable. Keep the same state law, features, discount, reward and number of updates but train on disjoint independent pairs. This costs additional state draws. The population matrix and target are unchanged. Now $b_{\rm lag}=0$ and the variance of the residual sum per update tends to $(16^2+9^2+3^2)/44^2$. At $\alpha=2/3$ the distributional error relative to this version's own limiting Gaussian is $o(T^{-1/4})$. Indeed the residual bound allows a transfer radius $T^{-b}$ for any $1/4<b<4/15$, since $2\alpha-4b>1/4$, and the covariance correction is $O(T^{-1/3})$. For adjacent pairs the same step rule gives an error of order $T^{-1/6}$, visible just by asking how often the full average at horizon $T$ exceeds the target.

For example set $\eta_0=1/4$, $\alpha=3/4$ and retain adjacent pairs. The standardized shift is $D/\sqrt\Lambda=-81/(32\sqrt{58})$. The relative variance coefficient is $V/\Lambda=64/11$. For any fixed threshold $x$ the prediction is
$$
\lim_{T\to\infty}T^{1/4}\big[\Pr(X_T\le x\sqrt\Lambda)-\Phi(x)\big]
=\varphi(x)\left(\frac{81}{32\sqrt{58}}-\frac{32}{11}x\right).
$$
The intercept at zero isolates the effect of reusing a state, while a symmetric interval isolates the variance coefficient. This concerns the distribution across runs and allows atomic laws at each finite time. No tuning of a finite-size constant enters either prediction.

## Which sets detect the error?

The expansion gives an exact constant and a way to tune the step coefficient. Let $s$ denote the leading score polynomial in the Gaussian variable $G$. For $\alpha=3/4$ it is
$$
s(x)=D^\top\Lambda^{-1}x+
\tfrac12\{x^\top\Lambda^{-1}V\Lambda^{-1}x-\operatorname{tr}(\Lambda^{-1}V)\}.
$$
Below $3/4$ keep only the linear term. Above $3/4$ keep only the centered quadratic. The score has mean zero and is convex. For every measurable $C$,
$$
\left|\mathbb E[\mathbf 1_C(G)s(G)]\right|\le\tfrac12\mathbb E|s(G)|.
$$
Indeed subtract twice the restricted integral from the full integral and use the triangle inequality. The convex set $\{s\le0\}$ realizes equality. The uniform expansion therefore gives
$$
\lim_{T\to\infty}\frac{d_{\mathcal C}(\mathcal L(X_T),N(0,\Lambda))}{h_T}=\tfrac12\mathbb E|s(G)|.
$$
Only the limiting score was optimized over all measurable sets. The unsmoothed finite-sample laws may be singular.

At $\alpha=3/4$ write $u=\eta_0$. Define $U$ as the linear score at $u=1$ and $W$ as the centered quadratic score there, evaluated at $G$. The coefficients scale as $D_u=uD_1$ and $V_u=V_1/u$. Reflection of the Gaussian changes the sign of $U$ and preserves $W$. The leading constant equals
$$
F(u)=\tfrac12\mathbb E|uU+W/u|
=\tfrac12\mathbb E\max(u|U|,|W|/u).
$$
Here $u=1$ is a reference scale in the general theorem. Any constraint $0<u<1/2$ still restricts the final choice. The two contributions cannot cancel in this measure of distributional error.

When $\mathbb E|U|>0$, $F$ diverges at zero and infinity and is continuous on $(0,\infty)$ by dominated convergence on compact intervals. As a function of $\log u$ it is strictly convex. For each outcome with at least one positive absolute score the maximum is strictly convex in log scale. A zero branch may simply be omitted. The minimizer is therefore unique. If the linear score vanishes, $F$ instead decreases inversely with $u$.

### A rule using just two expectations

The balanced choice
$$
u_b=\sqrt{\mathbb E|W|/\mathbb E|U|}
$$
has leading constant within $4\sqrt6/9<1.089$ of the unrestricted optimum whenever the linear score is nonzero. This is a multiplicative guarantee. It concerns Gaussian approximation error at fixed power, with no claim about expected reward or finite-horizon regret.

To see this, let $X=u_b|U|$, $Y=|W|/u_b$ and $M=\mathbb EX=\mathbb EY>0$. Compare against $u=t u_b$ with $t\ge1$. Put $J_t=\mathbb E\max(tX,Y/t)$. Pointwise,
$$
\max(X,Y)\le t^{-1}\max(tX,Y/t)+(1-t^{-2})Y.
$$
Taking expectations and using $J_t\ge tM$ gives $J_1\le(2/t-1/t^3)J_t$. The factor has maximum $4\sqrt6/9$ at $t=\sqrt{3/2}$. Swap $X$ and $Y$ for $t<1$. The factor is sharp over arbitrary matched nonnegative scores. With probability $2/3$ take $(X,Y)=(1,3/2)$ and otherwise $(1,0)$. Then $J_1=4/3$ and $J_{\sqrt{3/2}}=\sqrt{3/2}$. This example makes no sharpness claim within Gaussian score pairs.

For a closed interval of allowed positive coefficients, project the balanced choice onto that interval. The same guarantee holds relative to its constrained optimum. If projection moves toward the unrestricted minimizer without passing it, the objective decreases. If it goes beyond the minimizer, or moves away from it, the projection is the constrained optimum. At an excluded endpoint this statement concerns a limit from within the interval.

### The exact scalar choice

In dimension one with nonzero lag bias, reflect the standard normal coordinate $z$ if necessary. The score is $auz+(b/u)(z^2-1)$ with $a=|D_1|/\sqrt\Lambda$ and $b=V_1/(2\Lambda)=1/(4A)$, both positive. Put $r=au^2/b$ and $t=(\sqrt{r^2+4}-r)/2$. Then $0<t<1$, $r=t^{-1}-t$, and the negative-score interval is $(-1/t,t)$. Integrating the negative score there yields
$$
F(u)=\frac{b}{u}\left(\frac{\varphi(t)}{t}+t\varphi(1/t)\right).
$$
Indeed $(z+r)\varphi(z)$ has derivative $(1-z^2-rz)\varphi(z)$. When differentiating the integral in $u$, both moving endpoints have zero integrand. Thus
$$
u F'(u)=\frac{b}{ut}\left((1-2t^2)\varphi(t)-(2-t^2)\varphi(1/t)\right).
$$
There is exactly one zero by strict convexity in $\log u$ and divergence at both ends. It lies in $0<t<1/\sqrt2$. Equivalently, let $t_0$ be the unique root in that interval of
$$
(1-2t_0^2)e^{(t_0^{-2}-t_0^2)/2}=2-t_0^2.
$$
The optimum is $u_*=\sqrt{(t_0^{-1}-t_0)b/a}$. Numerically $t_0\approx0.553793$ and $t_0^{-1}-t_0\approx1.251935$. This single constant applies to every admissible scalar instance with nonzero lag bias under the general step rule. With an upper bound excluding $u_*$ one should instead approach that bound from below.

For the two-state example $a=81/(8\sqrt{58})$ and $b=8/11$. The scalar formula gives $u_*\approx0.828$. The catalogue fixes $0<u<1/2$. On that interval the leading constant for this example decreases, with infimum approached as $u$ tends to $1/2$ from below. This is an instance calculation for the leading constant. Estimating it from training data would require another analysis.
