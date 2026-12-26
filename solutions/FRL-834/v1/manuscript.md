# How much must an optimization algorithm pay at the points it actually queries?

A procedure that reports an average can have excellent statistical accuracy while suffering large losses at its oracle calls. [Ge, Jain, Kakade, Kidambi, Nagaraj and Netrapalli, §2.2](https://proceedings.mlr.press/v99/ge19b/ge19b.pdf#page=3) ask whether this is inevitable even with arbitrary predetermined linear combinations of earlier gradients. The answer depends on the model, the loss and the meaning of a condition number.

Here are our main results in fixed finite dimension, with positive noise and radius budgets.

* **Streaming least squares.** With a positive curvature floor, the optimal asymptotic query penalty over the statistical benchmark has order $\sqrt\kappa$. A two-state rule achieves this with scalar coefficients. The lower bound allows time-dependent full matrices, offsets and random precommitment. Even **one fixed data law** can force the penalty infinitely often. It is strictly greater than one for each $\kappa>1$, equals one at $\kappa=1$, and stays finite at every fixed condition bound.
* **No curvature floor.** The sharp uniform anytime order of the expected excess loss at queries is $t^{-2/3}$, against $t^{-1}$ for a separate output. One fixed law forces an unbounded ratio, although our lower bound for the exact polynomial order allows the law to change with the horizon.
* **Squared gradient norm.** On convex quadratics under the uniform variance assumption the corresponding orders are $\sqrt\kappa$ times the statistical rate with a positive floor, and $t^{-4/5}$ without one. We give variants for the first moment of the gradient norm.
* **Nonsmooth objectives.** At the usual bounded second moments, the logarithmic penalty is avoidable. We include this known answer to specify when it applies.

The parameters in these statements are **class bounds**, including a uniform fourth-moment envelope for streaming regression. The gradient results concern quadratics. Sections 10–15 give an exact variational formula and converging bounds for the optimal asymptotic constant in the scalar-coefficient class under the indicated noise models. It need not have a simple closed form. We leave general smooth nonlinear objectives and a projection in the linear query rule outside these results.

## 1. Model, rates and quantifiers

A query is $w_t$, chosen before observing $g_t$. Upper bounds on queries use only
$$
 w_1=0,\qquad w_t=\sum_{j<t} A_{tj} g_j
$$
with deterministic **scalar** coefficients, which may use the class bounds. Every oracle call counts, including repeats. For lower bounds we allow
$$
 w_t=a_t+\sum_{j<t} A_{tj} g_j
$$
with $d$-vectors and $d\times d$ matrices chosen jointly before seeing the data, using an independent seed. Entries must be finite almost surely. The quadratic risk bounds allow arbitrary such randomization, including a distribution over infinite arrays with no moment assumptions. Expectations include the seed.

Write $e=w-w_*$, $\|w_*\|\le D$ and $\mu I\preceq H\preceq L I$, with $d\ge1$, $D,L,\sigma>0$ and $0\le\mu\le L$. Let $F(w)-F(w_*)=e^\top H e/2$. In both models $g=He+\zeta$ with $\zeta$ conditionally centered given the past and the query.

**Model 1, loss $\ell_1=e^\top H e/2$.** The data are fresh independent copies of $(X,Y)$, $H=\mathbb E XX^\top$, $g=X(X^\top w-Y)$ with $\mathbb E g(w_*)=0$. Use the assumptions
$$
 \mathbb E g(w_*)g(w_*)^\top\preceq \sigma^2 H,\qquad
 \mathbb E\|X\|^2 XX^\top\preceq R^2 H.
$$
Use finite mean square residuals so the regression objective itself is defined. The first condition is Eq. (3) in the question. The second is the standard streaming bound in the [step-decay analysis](https://arxiv.org/pdf/1904.12838). We also treat the simpler oracle $g=He+\zeta$ with conditional covariance bounded by $\sigma^2 H$ and no fourth-moment restriction on a design, called the **additive model** below.

**Model 2, loss $\ell_2=\|He\|^2$.** Assume $\mathbb E[\|\zeta\|^2\mid\text{past}]\le \sigma^2$, the uniform centered variance bound of Eq. (2). In particular this includes fresh additive noise. This is a different noise budget from Model 1.

For the streaming model define
$$
 L_0=\min(L,R^2/d).
$$
Take $R>0$ and assume $L_0\ge\mu$. In the other two models put $L_0=L$. Indeed, the trace of the streaming inequality gives $(\operatorname{tr} H)^2\le \mathbb E\|X\|^4\le R^2\operatorname{tr} H$. Thus $L_0$ bounds the **mean** eigenvalue and is attainable by an isotropic Hessian. It need not bound the largest eigenvalue. Put $\kappa=L_0/\mu$ for $\mu>0$. With only the usual streaming envelope one can take $L=R^2$ and then $\kappa=R^2/(d\mu)$. The single-law spectral condition number and the fourth-moment parameter $R^2/\mu$ serve different purposes. An isotropic law in a class with a wide range of possible curvatures can be hard.

Let $\mathcal R_p^*(t)$ denote the minimax expected $\ell_p$ of a **separate output** after $t$ calls, with arbitrary adaptive algorithms and the indicated oracle. We will show
$$
 \mathcal R_1^*(t)\sim \frac{d\sigma^2}{2t}\quad(\mu>0),\qquad
 \mathcal R_1^*(t)=\Theta(t^{-1})\quad(\mu=0),\qquad
 \mathcal R_2^*(t)\sim\frac{\sigma^2}{t}\quad(\mu\ge0).
$$
Using $t-1$ instead changes none of these asymptotics. Write $P$ for an admissible law or oracle.

**Theorem 1 (positive floor).** Let $k=\sqrt\kappa$, $w=1-\kappa^{-1}$, and for $0<w<1$ put
$$
 l_y=\operatorname{arcosh}\left(\frac{2}{wy}-1\right),\qquad
 C(\kappa)=\sup_{0<y<1} y^2\frac{l_y}{l_1}.
$$
Let $s(w)$ be the positive root of $2w s^2+(2+w)s=w$ for $w>0$. Every precommitted affine rule has a fixed $P$ such that
$$
 \limsup_{t\to\infty}\frac{\mathbb E_P\ell_p(w_t)}{\mathcal R_p^*(t)}
 \ \ge\ \max\{C(\kappa),\,1+s(w)^2\}.
$$
At $w=0$ the right side is defined to be one. A scalar rule satisfies
$$
 \limsup_{t\to\infty}\sup_P \frac{\mathbb E_P\ell_p(w_t)}{\mathcal R_p^*(t)}
 \ \le\ U(k)=\frac{k}{2}+\frac{\sqrt k}{2}+\frac14
$$
for Model 1 and for Model 2 with fixed noise covariance, or a common fixed covariance upper bound of trace at most $\sigma^2$. Under the full conditional Model 2 assumption the same rule gives $d\,U(k)$. At $k=1$ a scalar rule gives one in all cases. Since $l_1=2\operatorname{artanh}(1/k)$, the choice $y=3/4$ yields
$$
 C(\kappa)\ge (9\log 3/32+o(1))\sqrt\kappa\qquad(\kappa\to\infty).
$$
Constants in the uniform-in-time transient can depend on all the class bounds. No asymptotic ratio here takes a growing dimension or an ill-conditioned limit before the large-time limit.

**Theorem 2 (no floor).** For $p=1,2$ put $\nu_p=2p/(2p+1)$. There are scalar rules with
$$
 \sup_P\mathbb E_P\ell_p(w_t)=O(t^{-\nu_p})\qquad(t\ge1).
$$
Conversely, for all sufficiently large $N$, even for an affine rule designed for those $N$ calls,
$$
 \sup_P\sum_{t=1}^N \mathbb E_P\ell_p(w_t)\ \ge\ c_p N^{1/(2p+1)}
$$
with $c_p>0$ depending only on the class. This rules out a uniform $o(t^{-\nu_p})$ anytime guarantee. For any one infinite rule there is also a fixed $P$ with $\limsup_t t\,\mathbb E_P\ell_p(w_t)=\infty$.

### Scope and relation to prior work

[Petkov, December 2026](https://hexagonmath.org/pdf/2612.01041v1) gives a particularly close prior answer. It includes an affine-matrix resolvent obstruction for additive least squares, a strict gap at fixed $\kappa>1$, a growth bound of order at least $\log\kappa/(d\log\log\kappa)$ for large $\kappa$, an unbounded smooth-case ratio, and the isotropic equality case. We use the same idea of changing curvature by a resolvent and compare with the same statistical normalization. The arguments below use a rational function with many real poles and a diagonal rescaling by cumulative squared response. These yield the square-root lower bound and finite-horizon polynomial orders. The matching upper bounds use a two-state recursion and a batched extrapolation rule, respectively. The tests giving the lower bounds can be implemented by actual streaming regressions. In particular, Petkov's Remark 1.3 and the discussion preceding it report numerical evidence for two-state rules of this order and identify the open growth problem. We distinguish those numerical curves from the uniform bounds and the variational solution below. For the known nonsmooth constructions see §9.

The fourth-moment budget matters. In dimension one let $X$ vanish with probability $1-r$ and equal $\sqrt{\lambda/r}$ otherwise, with $Y=Xw_*$ and $w_*=\pm D$. The noise at the optimum vanishes. When no nonzero sample occurs the two experiments coincide, giving worst expected loss at least $\lambda D^2(1-r)^t/2$ even with raw samples. Taking $r\le1/(2t)$ rules out a uniform vanishing statistical benchmark under Eq. (3) alone, even with each fourth moment finite. A fixed design with finite positive second and infinite fourth moment can make the first nonzero scalar gradient coefficient have infinite risk on a noiseless regression with nonzero optimum. Conditioning on the other samples shows why cancellation cannot rescue such a first query. These observations preclude a literal uniform $1/t$ claim on the unbounded class.

## 2. What a separate output can do

The following arguments fix the denominator, including its leading constant in the positive-floor case.

**Lower bounds.** Take $H=L_0 I$. For regression sample a uniform index $i$, let $X=\sqrt{d L_0}\,e_i$ in standard basis notation, and observe $Y=X^\top w_*+\epsilon$ with independent Gaussian noise of variance $\sigma^2$. This respects the fourth-moment budget. In the other models take fresh Gaussian additive noise with covariance $\sigma^2 H$ or $\sigma^2 I/d$, respectively. Raw regression samples are at least as informative as gradients. For additive gradients the experiment subtracting $Hw_t$ reveals independent noisy copies of $-H w_*$, even for adaptive designs that know $H$.

For completeness, use an independent smooth product prior inside $(-D/\sqrt d,D/\sqrt d)^d$ vanishing at the endpoints, with finite coordinate Fisher information $J$, for example scaled squared cosines. The joint log-density score in coordinate $i$ has second moment $J+t I_i$, where $I_i=L_0/\sigma^2$ for regression and additive Model 1, and $I_i=d L_0^2/\sigma^2$ for Model 2. Integrating the coordinate estimation error against the differentiated density gives one by integration by parts. One may first clip the estimator to the prior box. Thus each coordinate mean square is at least $1/(J+t I_i)$ by Cauchy–Schwarz. Multiplying by $d L_0/2$ or $d L_0^2$ gives the claimed lower asymptotics.

**Model 1 upper bounds.** Run ordinary SGD from zero for $n$ calls with constant $\eta\le 1/(2R^2)$ and output the average of the $n$ queried points. In the additive case use $R^2=L$ in this argument. For $P_j=\mathbb E e_j e_j^\top$, $P_1\preceq D^2 I$, we have
$$
 P_{j+1}\preceq P_j-\eta(HP_j+P_j H)
       +2\eta^2\mathbb E[XX^\top P_j XX^\top]+2\eta^2\sigma^2 H.
$$
This uses $(v+z)(v+z)^\top\preceq 2vv^\top+2zz^\top$, without requiring conditional centering of the residual given $X$. For the additive model replace $XX^\top$ by $H$. The linear map in $P_j$ is positive by expanding the congruence by $I-\eta XX^\top$ and adding one more positive term. It sends $C I$ to at most $CI-\eta C H$. It follows by induction that
$$
 P_j\preceq C_j I,\qquad
 C_j=D^2(1-\eta\mu)^{j-1}+2\eta\sigma^2.
$$
In an eigenvector of eigenvalue $\lambda$ the noise second moment is bounded by $(\sigma+R\sqrt{C_j})^2\lambda$ by the triangle inequality in mean square, using that centering reduces variance.

For $\mu=0$ keep a fixed step. In a positive eigendirection, the initial error coefficient in the average is at most $\min(1,1/(n\eta\lambda))$, and each noise coefficient has magnitude at most $1/(n\lambda)$ by summing a geometric series. Orthogonality of martingale differences then gives $O(1/n)$ weighted mean square uniformly, since $\lambda \min(1,1/(n\eta\lambda))^2\le1/(n\eta)$. Zero modes cost nothing. For $\mu>0$ take $\eta=\min(n^{-1/3},1/(2R^2))$. The initial term costs $O(1/(n\eta)^2)=o(1/n)$. The average of the $C_j$ tends to zero uniformly, so the noise contributes at most $(\sigma^2+o(1))/n$ per eigenvalue to the weighted error. This proves the leading constant.

**Model 2 upper bound.** A separate-output method may make costly probes. Write $h=Hw_*$. Estimate $h$ by minus the mean of $n-d$ gradients at zero. Use one probe at $n e_i$ per column to estimate $H e_i$ by $(g(n e_i)+\widehat h)/n$. Thus
$$
 \mathbb E\|\widehat h-h\|^2\le\sigma^2/(n-d),\qquad
 \mathbb E\|\widehat H-H\|_F^2=O(n^{-2}).
$$
Choose $\widehat w$ of norm at most $D$ minimizing $\|\widehat H w-\widehat h\|$, with ties broken by least norm. This is a measurable choice, for instance by vanishing positive quadratic regularization. Nonexpansiveness of projection onto the compact convex image of the ball, applied to $\widehat h$ and $\widehat H w_*$, gives
$$
 \|H\widehat w-h\|\le \|\widehat h-h\|+2D\|\widehat H-H\|_F.
$$
The triangle inequality in mean square yields the result for fixed $d$, even for singular $H$. This uses the unbounded query domain and the uniform variance bound at the far probes.

## 3. From changing the curvature to a causal matrix

Fix the seed and a finite prefix of length $N$. Stack vectors in time and write $A$ for the strictly block lower triangular matrix of coefficients. Choose a scale $h>0$ and let
$$
 M=(I-h A)^{-1},\qquad S=I-M.
$$
Let $U$ insert a scalar time series in coordinate $i$. Put $T=U^\top S U$. It is a strictly lower triangular real matrix. For curvature $H=h(I-q e_i e_i^\top)$, $0\le q<1$, take $w_*=x e_i$ and write $\mathbf 1$ for the $N$-vector of ones. Moving the term $h A$ to the left in the stacked equations gives
$$
 w=M a+ S\left[q U U^\top w+(1-q)x U\mathbf 1-\zeta/h\right].
$$
Since $T$ is nilpotent, defining
$$
 R_q=T(I-qT)^{-1},\qquad b_q=\mathbf 1-(1-q) R_q\mathbf 1
$$
gives
$$
 U^\top w-x\mathbf 1
 =(I-qT)^{-1}U^\top M a-x b_q
 - h^{-1}(I-qT)^{-1}U^\top S\zeta.
$$
In particular the coefficient matrix from the $i$th noise component is $-R_q/h$. Even when noise depends on earlier queries the random vector in the last term is centered conditional on the seed. The covariance in time is block diagonal by martingale orthogonality. If the other directions are flat and noiseless, the same equations hold using just the scalar subarray $U^\top A U$ and scalar offset. This follows directly by closing the equation for $U^\top w$.

Use $h=L_0$ for the full-rank family. For a diagonal $H$ with diagonal entries $\lambda_j\le L_0$, choose $X=\sqrt{d\lambda_j}\,e_j$ with probability $1/d$ for each $j$ and $Y=X^\top w_*+\epsilon$ as in §2. Then $\mathbb E\|X\|^2 XX^\top\preceq dL_0 H$ and the conditional covariance of $\zeta$ is **at least** $\sigma^2 H$. Indeed the centered design term $(XX^\top-H)e$ is uncorrelated with $-X\epsilon$. In the additive models take the same covariances as in §2, with $H$ updated. For rank-one tests with unknown nonzero direction gain $\lambda\le L_0$ along $e_i$, take $X=\sqrt{\lambda}\,e_i$ or the corresponding scalar additive experiment, using variance $\sigma^2$ along $i$ in Model 2.

Write $a_1=1/2$, $a_2=1$ and $v_1=\sigma^2/2$, $v_2=\sigma^2/d$ (or $\sigma^2$ for the scalar Model 2 test). For **each row**, the expected loss is at least its contribution from the noise. Averaging $x=\pm D$ also removes the offset cross term. Summing any set $I$ of rows gives
$$
 \frac12\sum_{\pm}\sum_{t\in I}\mathbb E_{\pm}\ell_p(w_t)
 \ \ge\
 a_p D^2 h^p(1-q)^p\,\mathbb E\|b_q[I]\|^2
 + v_p(1-q)^2\,\mathbb E\|R_q[I,:]\|_F^2. \tag{1}
$$
All expectations on the right are over the seed. The noise bound alone holds for $x=0$. On the full isotropic law $q=0,x=0$, the $d$ coordinate bounds add on **the same experiment**. For isotropic gains $h(1-q)$ in all coordinates at once, replace $T$ by $S$ and $U$ by the block identity. Then the variance contribution is $v_p$ times the squared Frobenius norm of
$$
 V_q=(1-q) S(I-q S)^{-1}.
$$
The squared bias for a target on coordinate $j$ uses $(I-V_q)(\mathbf 1\otimes e_j)$. These formulae require no commutation of the blocks of $A$.

### A strict penalty from two gains

Take the two isotropic endpoints $q=0,w$, initially with $w\in(0,1)$. Suppose the limsup of $t$ times expected loss divided by $d v_p$ is bounded by $B<\infty$ for the finite set of laws with targets $0,\pm D e_j$ at those gains. Define $J_{ij}=\mathbf 1_{\{j\le i\}}/i$ for time indices $1,\ldots,N$, and write $J$ also for its tensor product with $I_d$. The identities
$$
 J+J^\top=JJ^\top+\operatorname{diag}(1/i)\otimes I_d,\qquad
 \|J\|_F^2=d H_N,\qquad H_N=\sum_{i=1}^N 1/i
$$
imply $\|I-J\|_{\rm op}\le1$, $\|J\|_{\rm op}\le2$. For $K=J-J^2$ we have $\|K\|_{\rm op}\le 2$ and $\|K\|_F^2=d H_N-O(d)$. Indeed $KK^\top=J(I-\operatorname{diag}(1/i)\otimes I_d)J^\top$ and $\sum_{i\ge1}H_i/i^2<\infty$.

First work on a seed event of probability $r$ arbitrarily close to one on which the finitely many initial rows preceding the asymptotic bounds are bounded. We can do this since the prefix entries are finite almost surely. Conditional cumulative variances give
$$
 \limsup_N\mathbb E[\|V_q\|_F^2\mid\text{event}]/(d H_N)\le B/r.
$$
For each target direction the conditional expected squared norm of the row-sum errors is $O(\log N)$ by (1) in its block form. Their contribution to $\langle V_q-J,J\rangle_F$ is $O(\sqrt{\log N})$ in conditional mean by Cauchy–Schwarz against the square-summable weights $1/i$. Consequently $B/r\ge1$ and both $E=S-J$ and $G=V_w-J$ have conditional mean squared Frobenius norm at most $(B/r-1+o(1))d H_N$.

The resolvent identity $V_w=(1-w)S+w V_w S$ gives
$$
 w K=((1-w)I+wJ)E-G(I-wJ)+w GE .
$$
Take the inner product with $K$. The two linear multipliers have operator norms at most $1+w$ and $1$ respectively, using $I-wJ=(1-w)I+w(I-J)$. Also $|\langle K,GE\rangle_F|\le 2\|G\|_F\|E\|_F$. Take conditional expectations, divide by $dH_N$, send $N\to\infty$ and then $r\to1$. This proves
$$
 B\ge1,\qquad w\le(2+w)\sqrt{B-1}+2w(B-1).
$$
Taking the maximum limsup on the finite set proves the strict fixed-law assertion. At $w=0$ use the same argument for $V_0$ alone. This proof follows the block-resolvent approach of Petkov. For the condition-number order we need a continuum of gains.

## 4. A rational test for the square-root penalty

Here is the key constraint on a finite strictly lower triangular matrix $T$. All the norms in this section are Euclidean, Frobenius or induced Euclidean. Define the energy through row $t$ by
$$
 A_t=\sum_{i\le t}\sum_{j<i} T_{ij}^2,\qquad A_0=0 .
$$
We will use the same test at two different scales, first with fixed condition bound and then with a bound depending on $N$.

### 4.1. Damping by the actual row energies

For $0<y<1$ let $\Delta$ be diagonal with entries $d_t=\exp(-A_t/(2y^2))$. Then
$$
 \|\Delta T\Delta^{-1}\|_{\rm op}\le y,\qquad
 \|\Delta T\Delta^{-1}\|_F\le\sqrt{A_N}. \tag{2}
$$
The second inequality follows by monotonicity. For the first, row Cauchy–Schwarz gives, for every vector $v$,
$$
 \|\Delta T\Delta^{-1}v\|^2
 \le\sum_j d_j^{-2} v_j^2 \sum_{t>j} d_t^2(A_t-A_{t-1}).
$$
Each inner summand is at most $y^2(d_{t-1}^2-d_t^2)$ by $1+x\le e^x$. This proves (2), with the **strict** time ordering essential to the telescoping.

For a power series $F$ with nonnegative coefficients, no constant term and convergence at $y$, nilpotence and (2) imply
$$
 \|\Delta F(T)\Delta^{-1}\|_F\le \sqrt{A_N}\,F(y)/y,\qquad
 \|\Delta F(T)\Delta^{-1}\|_{\rm op}\le F(y). \tag{3}
$$
Moreover, for any real matrix $B$ and $0<\rho<1$, entrywise Hölder gives
$$
 \|\Delta^\rho B\Delta^{-\rho}\|_F
 \le \|B\|_F^{1-\rho}\|\Delta B\Delta^{-1}\|_F^\rho. \tag{4}
$$
Indeed each squared entry on the left is the weighted geometric mean of the corresponding squared entries on the right. We use this interpolation at the level of the **whole** test function.

### 4.2. Poles and coefficients

For $0<w<1$ and a positive integer $n$ put
$$
 \theta_j=(2j-1)\pi/(2n),\quad
 q_j=w(1+\cos\theta_j)/2,\qquad
 c_j=(-1)^{j-1}\frac{w}{2n}\sin\theta_j\qquad (1\le j\le n).
$$
With $\mathsf T_n$ the Chebyshev polynomial of the first kind, set
$$
 F_n(z)=\frac{1}{\mathsf T_n(2/(wz)-1)}
 =\frac{2(w/4)^n z^n}{\prod_j(1-q_j z)}
 =\sum_{j=1}^n c_j\frac{z}{1-q_j z}. \tag{5}
$$
To see both equalities use the zeros and leading coefficient $2^{n-1}$ of $\mathsf T_n$. In the variable $x=1/z$, the residues are $w/(2\mathsf T'_n(\cos\theta_j))=c_j$ since $\mathsf T_n(\cos\theta)=\cos(n\theta)$. The proper rational function in $x$ has no polynomial part. In particular $\sum_j |c_j|\le w/2$, the Taylor coefficients of $F_n$ are nonnegative starting at degree $n$, and
$$
 F_n(z)=1/\cosh(n l_z),\qquad
 e^{-n l_z}\le F_n(z)\le2 e^{-n l_z}\quad (0<z\le1).
$$
Crucially,
$$
 F_n(T)\mathbf 1=F_n(1)\mathbf 1-\sum_j\frac{c_j}{1-q_j} b_{q_j}. \tag{6}
$$
Thus accurate queries at the pole gains force a response of size $F_n(1)$ to the constant input. By (3) a low-energy triangular array can only respond at scale $F_n(y)$ after damping.

### 4.3. A single law, without a uniform rate assumption

Suppose each of the two sign laws in (1) has finite $\limsup_t t\,\mathbb E\ell_p(w_t)$ at **each** $q\in[0,w]$. No common constant or starting time is assumed. We claim for every $c<C(1/(1-w))$ with $c>0$ that
$$
 \Pr\{A_N\le c\log N\}\longrightarrow 0. \tag{7}
$$
The probability is over the seed, and $T$ is the response matrix at the top gain. To justify choosing many nodes, fix $0<\delta<1/2$. There is a compact $E\subset[0,w]$ of Lebesgue measure at least $(1-\delta)w$ and an integer $m$ such that for $q\in E$, $t\ge m$,
$$
 \mathbb E\big[|b_q(t)|^2+\|R_q[t,:]\|^2\big]\le m/t.
$$
Indeed for each $t$ the expectation on the left is lower semicontinuous in $q$ by Fatou applied to random polynomials in that prefix. The closed sets defined by the simultaneous bounds for $t\ge m$ increase to the interval by (1). This argument covers possibly infinite moments in initial rows.

Map each $q_j$ to its quantile $\widetilde q_j$ at fraction $q_j/w$ of the uniform measure on $E$. Continuity of the cumulative distribution gives
$$
 |\widetilde q_j-q_j|\le \delta w,\qquad
 |\widetilde q_i-\widetilde q_j|\ge(1-\delta)|q_i-q_j|.
$$
For the first bound, the length of omitted intervals is at most $\delta w$ and $|E|/w\ge1-\delta$. For the second, length dominates mass measured in unnormalized Lebesgue units. The quantiles may be chosen in $E$.

Use the product in (5) with these moved poles and unchanged numerator, denoting it by $\widetilde F$. Its residues in $x=1/z$ satisfy
$$
 |\widetilde c_j|=\frac{2(w/4)^n}{\prod_{i\ne j}|\widetilde q_j-\widetilde q_i|}
 \le (1-\delta)^{1-n}|c_j|.
$$
The new series is still nonnegative and (6) still holds with all the moved quantities. Uniformly for $0<z\le1$,
$$
 |\log(\widetilde F(z)/F_n(z))|\le b\delta n,\qquad b=w/(1-w)
$$
by the derivative bound for $\log(1-q z)$.

Choose $0<y<1$ and $\rho$ with
$$
 c<y^2 l_y/l_1,\qquad l_1/l_y<\rho<1,\qquad \rho c<y^2 .
$$
Take $\delta$ so small that $b\delta+2\delta<\rho l_y-l_1$. Use $n=\lfloor\sqrt{\log N}\rfloor$ for large $N$. With probability tending to one,
$$
 \max_j\big(\|R_{\widetilde q_j}\|_F+\|b_{\widetilde q_j}\|\big)\le (\log N)^2.
$$
For rows $t\ge m$ this follows by Markov and a union bound with failure $O_m(n/(\log N)^3)$. For the initial rows the supremum over the compact parameter interval is finite almost surely, so the probability it exceeds half the threshold tends to zero.

On this event, if also $A_N\le c\log N$, set $v=\Delta^\rho\mathbf 1$. Then
$$
 \|v\|\ge N^{(1-\rho c/y^2)/2}.
$$
By (6) and $-\log(1-\delta)\le2\delta$,
$$
 \|\Delta^\rho\widetilde F(T)\Delta^{-\rho}\|_{\rm op}
 \ge \widetilde F(1)-\frac{\exp(2\delta n)(\log N)^2}{(1-w)\|v\|}
 \ge (1-o(1))\exp[-(l_1+b\delta)n].
$$
On the other hand $\|\widetilde F(T)\|_F\le\exp(2\delta n)(\log N)^2$ by its partial fractions. Equations (3) and (4) bound the same operator norm by
$$
 [e^{2\delta n}(\log N)^2]^{1-\rho}
 \left[2\sqrt{c\log N}\,e^{-n(l_y-b\delta)}/y\right]^\rho .
$$
For a contradiction choose $\delta$ smaller if necessary so that
$$
 2(1-\rho)\delta+(1+\rho)b\delta<\rho l_y-l_1 .
$$
Then the latter bound is strictly smaller for large $N$, since $\log\log N=o(n)$. This proves (7).

### 4.4. Finishing the fixed-law lower bound

If a fixed sign law already has an infinite limsup, the conclusion holds. Otherwise apply (7) separately for all $d$ coordinates of the full isotropic top-gain response. On a joint event of probability tending to one the sum of the energies exceeds $dc\log N$. Deleting any fixed finite prefix preserves this lower bound up to an arbitrarily small loss in $c$ in probability, since the deleted energy is almost surely finite. Thus on the **single** top-gain law with $w_*=0$, (1) gives
$$
 \liminf_N\frac{1}{\log N}\sum_{t=m}^N \mathbb E\ell_p(w_t)\ge d v_p C(\kappa)
$$
for each fixed $m$. If the limsup of $t\,\mathbb E\ell_p(w_t)$ were smaller, the harmonic sum bound for a sufficiently late tail would contradict this. This deletion is needed for random arrays with nonintegrable early entries. The law giving the larger of this bound and the two-gain bound proves the lower half of Theorem 1.

For $\mu=0$, use the same argument on intervals $[0,w]$ increasing to $[0,1)$, with $h=L_0$ held fixed. Either there is a fixed sign law with infinite limsup, or the **same** isotropic law has an arbitrarily large lower bound. This proves the fixed-law claim of Theorem 2. The polynomial rate requires a different choice of $n$.

## 5. The finite-horizon obstruction with no curvature floor

Work on the rank-one experiments of §3 with $h=L_0$. Write $M_N$ for the supremum of cumulative expected loss over these tests, allowing an arbitrary seed and horizon dependence. In (5) take $n\ge2$, $w=1-1/n^2$ and leave the poles unmoved. Then
$$
 F_n(1)\ge 9/41,\qquad F_n(1/2)\le 2^{-n}F_n(1).
$$
Indeed $n l_1=2n\operatorname{artanh}(1/n)\le2\log3$ by the positive power series for $\operatorname{artanh}$. The second assertion follows term by term in the nonnegative series.

If $A_N\le n\log 2/4$, (3) with $y=1/2$ gives
$$
 \|F_n(T)\|_{\rm op}\le e^{2 A_N} F_n(1/2)\le F_n(1)/2 .
$$
By (6), on that event,
$$
 \tfrac12\sqrt N F_n(1)\le
 \sum_{j=1}^n |c_j|\|b_{q_j}\|/(1-q_j).
$$
There is no exponential ill-conditioning in this bound. With $r_j=1-q_j$,
$$
 W_p=\sum_j |c_j|r_j^{-1-p/2}\le 26 n^p .
$$
Indeed $r_j\ge w\sin^2(\theta_j/2)\ge w(j-1/2)^2/n^2$ and $|c_j|\le w\pi(j-1/2)/(2n^2)$. Bound the remaining sum of $(j-1/2)^{-1-p}$ by $2^{1+p}+2^p/p$ and use $w\ge3/4$.

If the low-energy event has probability at least $1/2$, taking expectation and using (1) and Cauchy–Schwarz gives
$$
 \frac{9\sqrt N}{164}\le W_p\sqrt{\frac{M_N}{a_p D^2 h^p}}.
$$
Otherwise the single top-gain noise law costs at least $v_p n\log 2/8$. Thus for **every** integer $n\ge2$,
$$
 M_N\ \ge\ \min\left\{\frac{v_p n\log 2}{8},\ a_p D^2 h^p \left(\frac{9}{164\cdot26}\right)^2\frac{N}{n^{2p}}\right\}. \tag{8}
$$
Taking $n$ of order $N^{1/(2p+1)}$ proves the lower half of Theorem 2. To see why this precludes even an eventual uniform $o(t^{-\nu_p})$ guarantee, suppose such a guarantee holds starting at $m$. Condition on a seed event of positive probability $r$ bounding all offsets and coefficient entries through row $m$. Such an event exists since the finite prefix is finite almost surely. On it the early expected risks are uniformly finite by second-moment induction using the class bounds. Each late risk of the conditioned rule is bounded by the original risk divided by $r$, by nonnegativity. Summing gives $o(N^{1-\nu_p})$ for an admissible rule, contradicting (8) even if the unconditioned prefix had infinite expectation.

This is a tradeoff between total noise amplification at the largest tested gain and the bias left at some smaller gain. It does not lower-bound every single call of a schedule specialized to one terminal time.

## 6. A two-state rule with a square-root penalty

Assume $\mu>0$. Normalize gradients by $\mu$. For $k=\sqrt\kappa>1$ put
$$
 \alpha=\frac{1}{2k},\quad \epsilon=\frac{1}{2\sqrt{k}},\quad
 b=1+\epsilon,\quad a=b-1/2,\quad
 c=\frac{a}{2}(1+\alpha/\epsilon)=\frac{(1+2\epsilon)^2}{4},\quad
 \beta=c-\alpha a .
$$
Start at $w_1=z_1=0$. With $n=t$ update after the call by
$$
 w_{t+1}=w_t-\frac{\alpha g_t/\mu+\beta z_t}{n},\qquad
 z_{t+1}=z_t+\frac{g_t/\mu-b z_t}{n}.
$$
All coefficients in the expansion in earlier gradients are predetermined scalars. The transient may be large. Only the leading asymptotic penalty is being optimized.

### 6.1. Per-mode calculation

In an eigenmode $\lambda=\mu u$, $u\ge1$, let $X_t$ now denote the pair of scalar coordinates of $(w_t-w_*,z_t)$, and $\xi_t=\zeta_{t,i}/\mu$. Then
$$
 X_{t+1}=(I-B/n)X_t+f\xi_t/n,\qquad
 B=\begin{pmatrix}\alpha u&\beta\\-u&b\end{pmatrix},\qquad f=\binom{-\alpha}{1}.
$$
The shifted matrix $Q=B-I/2$ has trace $s=\alpha u+\epsilon$ and determinant $v=cu-a/2>0$. Its eigenvalues have positive real part for **all** $u\ge1$. Let $P$ solve
$$
 QP+P Q^\top=ff^\top.
$$
The normalized variance factor is
$$
 r(u)=u^2 P_{11}=\frac{u^2}{2s}\left(\alpha^2+\frac{c^2}{v}\right). \tag{9}
$$
For example, the scalar response $h(t)=(e^{-tQ}f)_1$ solves $h''+s h'+v h=0$ with $h(0)=-\alpha$, $h'(0)=s\alpha-c$. The Lyapunov integral gives $P_{11}=\int_0^\infty h^2$. Multiply the equation by $2h'$ and by $h$ and integrate, using exponential decay. This gives $2s\int(h')^2=h'(0)^2+v h(0)^2$ and $v\int h^2=\int(h')^2+h(0)h'(0)+s h(0)^2/2$, proving (9).

The useful upper bound is affine in the gain,
$$
 r(u)\le \tfrac12\alpha u+\frac{c}{2\alpha}. \tag{10}
$$
The first term of (9) is bounded using $s\ge\alpha u$. For the second use
$$
 s v-\alpha c u^2=\epsilon(cu-a/2)-\alpha a u/2=\epsilon a(u-1)/2\ge0 .
$$
In Model 1 the average of $u$ is at most $k^2$. Thus the average of (10) is at most $\alpha k^2/2+c/(2\alpha)=U(k)$. For Model 2 every $u\le k^2$, giving the same pointwise bound. In particular this tuning controls a streaming spectrum where a few individual eigenvalues exceed $L_0$.

### 6.2. From the Lyapunov calculation to actual iterates

We give the details because a stationary additive calculation alone need not control a random design. All bounds here are uniform over the indicated laws at fixed class parameters. The $u$ range is a compact subset of $[1,L/\mu]$. Let $W=W(u)$ solve $Q^\top W+W Q=I$, defined by the positive integral of $e^{-tQ^\top} e^{-tQ}$. The eigenvalues of $W$ lie between positive constants uniformly by continuity, which also follows by inverting the finite-dimensional Lyapunov operator. Then $B^\top W+W B=W+I$. Write $S_t=\sum_i \mathbb E X_{t,i}^\top W_i X_{t,i}$ over mode pairs. In regression,
$$
 \mathbb E \zeta_{t,i}^2\le
 \lambda_i\left(\sigma+ R\sqrt{\mathbb E\|w_t-w_*\|^2}\right)^2 ,
$$
by bounding the design term in the second-moment norm using independence and $\mathbb E\|X\|^2 XX^\top\preceq R^2 H$. In particular $\sum_i \mathbb E\xi_{t,i}^2\le C(1+S_t)$ in all models. Expanding the recursion and using conditional centering yields, for some fixed $\delta>0$ and $C<\infty$,
$$
 S_{t+1}\le (1-(1+\delta)/n+C/n^2)S_t+C/n^2.
$$
This implies $S_t=O(1/t)$ by comparison with $K/t$ from a sufficiently late time. The finite prefix is bounded by the same recursion with enlarged positive coefficients. For regression the scalar innovation variance now satisfies
$$
 \mathbb E\xi_{t,i}^2\le \sigma^2\lambda_i/\mu^2+O(t^{-1/2}).
$$
For additive Model 1 take the same leading bound. In Model 2 use $\tau_i/\mu^2$ with $\tau_i$ the diagonal of the fixed covariance envelope in this eigenbasis, or take $\tau_i=\sigma^2$ for each mode under only the full conditional variance hypothesis.

Let $b_i$ denote the resulting leading variance bound for $\xi_{t,i}$. For each mode, dominate its uncentered second-moment matrix by the exact linear recursion using a deterministic variance $b_i+C t^{-1/2}$ at each step and the same initial moment. This follows by induction through congruences. Its solution $P_t^+$ satisfies
$$
 t P_t^+\longrightarrow b_i P
$$
uniformly. To see this, substitute $b_i P/t$ in the recursion. The order $t^{-2}$ terms cancel by the Lyapunov equation, leaving a discrepancy $O(t^{-5/2})$ in the unscaled matrix. On multiplying the difference by $t+1$, the linear part has norm at most $1-\delta'/t$ for all large $t$ in $\|W^{1/2}(\cdot)W^{1/2}\|_F$, for some uniform $\delta'>0$. Indeed the squared induced norm of $I-B/t$ in the $W$ metric is at most $1-(1+\delta)/t+O(t^{-2})$. The perturbation after scaling is $O(t^{-3/2})$. Products of the contraction factors tend to zero and the perturbation is summable, proving convergence.

The leading contribution to $t\,\mathbb E\ell_1$ is therefore bounded by $(\sigma^2/2)\sum_i r(u_i)$, and that to $t\,\mathbb E\ell_2$ by $\sum_i\tau_i r(u_i)$. Equation (10) proves Theorem 1 for $k>1$.

When $k=1$, the trace bound forces $H=\mu I$. Use $w_{t+1}=w_t-g_t/(\mu t)$. Then $t(w_{t+1}-w_*)=-\sum_{j=1}^t\zeta_j/\mu$. In Model 2 use the total variance directly. For Model 1 the same second-moment argument applies with scalar drift $B=1$ and yields the sharp constant even with a random design. This proves the endpoint.

**A refinement near one.** If $H\preceq L_0 I$, a single step coefficient $(1+1/\kappa)/(2\mu t)$ gives a useful alternative. The scalar drift $x=(1+1/\kappa)u/2$ exceeds $1/2$, and the variance factor $x^2/(2x-1)$ has its maximum on this interval at both endpoints, $(\kappa+1)^2/(4\kappa)$. The same proof as above applies. For Model 1 under this extra spectral bound and for fixed covariance Model 2 the optimal excess over one is therefore asymptotic to $(\kappa-1)^2/4$ as $\kappa\downarrow1$, since $s(w)\sim w/2$. Imposing this extra bound retains the two isotropic lower tests.

## 7. Matching the polynomial orders at every query

With no floor the difficulty is to reduce long-lived bias in nearly flat directions while querying points with small noise error in steep directions. Use epochs of $m=1,2,4,\ldots$ steps. Within an epoch take a batch of $B=m^{2p}$ oracle calls per step. Start with $x_{-1}=x_0$, initially zero and in subsequent epochs the preceding average specified below. For $s=0,\ldots,m-1$ use
$$
 y_s=2x_s-x_{s-1},\qquad
 x_{s+1}=y_s-\overline g_s/L,
$$
where every one of the $B$ calls in $\overline g_s$ is at $y_s$. Start the next epoch at $m^{-1}\sum_{s=1}^m x_s$, resetting momentum. No call at a hidden auxiliary point is needed. This is a single infinite scalar algorithm for each loss, including inside the batches.

### 7.1. Response to the starting point and to each innovation

Use a single eigenmode with $u=\lambda/L\in[0,1]$, $\sin\theta=\sqrt u$, $a=\cos\theta=\sqrt{1-u}$. Subtract the optimum. The recurrence for $x$ in this mode is
$$
 e_{s+1}=(1-u)(2e_s-e_{s-1})-\overline\zeta_s/L.
$$
The start coefficient of $x_s$ is $a^s\cos(s\theta)$, that of $y_0$ is one and that of $y_s$ for $s\ge1$ is $a^{s-1}\cos((s+1)\theta)$. They all have magnitude at most one. For the restart average the magnitude is at most
$$
 \min\{1,2/(m\sqrt u)\}
$$
for $u>0$, by summing powers of $a e^{i\theta}$ and using $|1-a e^{i\theta}|=\sqrt u$.

The impulse response to $-\overline\zeta_s/L$ at $x_{s+j}$, $j\ge1$, is
$$
 h_j=a^{j-1}\frac{\sin(j\theta)}{\sin\theta}.
$$
At $y_{s+1}$ it is $2$, and at $y_{s+j}$ for $j\ge2$ it is
$$
 2h_j-h_{j-1}=a^{j-2}\frac{\sin((j+1)\theta)}{\sin\theta}.
$$
These identities follow by the angle addition formula or induction, interpreting zero gains by continuity and the zeroth power as one. Thus either impulse sequence $H_j$ satisfies, with absolute constants,
$$
 \sum_{j=1}^m u^2 H_j^2\le C,\qquad
 \sum_{j=1}^m u^{2-p} H_j^2\le C m^{2p-1}. \tag{11}
$$
For the first use the geometric series with ratio $a^2=1-u$ and bound the initial impulse separately. For the second use $|\sin(j\theta)|\le\min\{j\sin\theta,1\}$, yielding a constant per term for $p=1$ and $O((j+1)^2)$ for $p=2$. At $u=0$ take $u^0=1$. There is no lower bound on a nonzero eigenvalue.

### 7.2. Uniform control of the raw errors

For each epoch, write $D_m=\mathbb E\|x_0-w_*\|^2$ at its start and $M_m$ for the maximum expected squared error among its $x_s,y_s$ including $x_m$. In each mode, by the variance calculation of §6 and martingale orthogonality inside a batch,
$$
 \mathbb E(\overline\zeta_{s,i}/L)^2
 \le C (1+M_m) u_i^{2-p}/B.
$$
Here and below $C$ can change and depend on the fixed class. For regression one may use the sharper replacement $\mathbb E\|y_s-w_*\|^2$ in place of $M_m$. Batch errors are centered given the past and orthogonal to the starting errors and to all earlier batch errors. Thus the second bound of (11), summed over modes, gives
$$
 M_m\le D_m+C(1+M_m)/m .
$$
All quantities in any fixed finite prefix are bounded uniformly by ordinary one-step second-moment induction, since the oracle second moments grow at most quadratically in the query norm. For sufficiently large $m$, absorption gives
$$
 1+D_{2m}\le1+M_m\le(1+C'/m)(1+D_m)
$$
using Jensen for the restart. The product is bounded since $m$ doubles. Thus every raw second moment is bounded uniformly across time and all admissible spectra, including null directions.

### 7.3. Uniform control of the losses

In a fixed mode let $E_m=u^p\mathbb E |x_{0,i}-w_{*,i}|^2$ at the start of the epoch. By the first bound in (11), the weighted mean square at each queried point is at most $E_m+C/m^{2p}$. The average of the noise responses has squared norm at most the average of their squared norms. Using the start coefficient bound for the restart, we obtain for $u>0$
$$
 E_{2m}\le\min\{1,4/(m^2u)\} E_m+C/m^{2p}.
$$
When $m^2 u\ge2^{2p+4}$ the coefficient is at most $2^{-2p-2}$. When $m^2 u$ is smaller, the raw bound gives $E_m\le C' m^{-2p}$. In both cases $(2m)^{2p}E_{2m}\le m^{2p}E_m/4+C''$ for a common constant. This bounds $m^{2p} E_m$ by induction, also trivially for $u=0$. Summing over the fixed number of modes and restoring the scale gives $O(m^{-2p})$ expected loss at every call. The last call in the epoch has index at most $\sum_{j=0}^{\log_2 m}2^{(2p+1)j}=O(m^{2p+1})$. This proves the claimed uniform upper bound.

## 8. The norm of the gradient itself

In Model 2 the separate-output minimax expected **norm** has order $\sigma/\sqrt{t}$ for fixed positive parameters. For an upper bound use §2 and Jensen. For a lower bound use $H=L I$, Gaussian noise of variance $\sigma^2$ along the first coordinate and targets $\pm\sigma e_1/(4L\sqrt t)$ for large $t$. After subtracting the known linear response the two Gaussian experiments have total relative entropy $1/8$ and thus total variation at most $1/4$. An incorrect sign estimate incurs norm error at least $\sigma/(4\sqrt t)$.

For the original deterministic linear class, including deterministic affine matrices, all the Model 2 lower tests used above can be Gaussian. Then $H e_t$ is an affine Gaussian vector, and
$$
 \mathbb E\|H e_t\|\ge 3^{-1/2}\sqrt{\mathbb E\|H e_t\|^2}.
$$
Indeed the fourth moment of the norm is at most three times the squared second moment, by the scalar Gaussian inequality and Cauchy–Schwarz across coordinates. Interpolating the first and fourth moments gives the display. Consequently the fixed-floor query penalty in expected norm has order $\kappa^{1/4}$ as $\kappa$ grows at fixed $d$, with a fixed-law lower bound. Without a floor there is an $O(t^{-2/5})$ uniform expected-norm rule and no uniform $o(t^{-2/5})$ anytime rule. The latter follows by squaring a putative uniform bound on the Gaussian tests and applying (8). Again a fixed Gaussian law forces an unbounded ratio to the statistical benchmark. We make no reverse-Jensen assertion for mixtures of precommitted arrays.

## 9. Nonsmooth objectives and the role of the moment assumption

This part records the known negative answer for a logarithmic penalty. See [Cutkosky, Algorithms 1–2](https://proceedings.mlr.press/v97/cutkosky19a/cutkosky19a.pdf) on querying averages and [Petkov, §1.1](https://hexagonmath.org/pdf/2612.01041v1) for the explicit unconstrained rates. Here $g_s$ has conditional expectation $\bar g_s\in\partial F(w_s)$ and $\mathbb E\|g_s\|^2\le G^2$ along the trajectory. All vectors lie in unconstrained Euclidean space. The bound concerns the gradients themselves. Eq. (2) alone controls only the centered noise.

Choose positive weights $\gamma_s$ with partial sums $\Gamma_t$. Query $w_t=\sum_{s\le t}\gamma_s u_s/\Gamma_t$ where $u_s$ is chosen before observing $g_s$. If $F$ is $\mu$-strongly convex, allowing $\mu=0$, define
$$
 q_s(u)=\langle g_s,u-w_s\rangle+\mu\|u-w_s\|^2/2 .
$$
The lower supporting inequalities at $w_s$ evaluated at $w_*$ and $w_{s-1}$ with weights $\gamma_s$ and $\Gamma_{s-1}$ give
$$
 \Gamma_t\mathbb E[F(w_t)-F(w_*)]\le
 \sum_{s\le t}\gamma_s\mathbb E[q_s(u_s)-q_s(w_*)]
 -\frac{\mu}{2}\sum_{2\le s\le t}\frac{\gamma_s\Gamma_s}{\Gamma_{s-1}}\mathbb E\|u_s-w_s\|^2 .
$$
Indeed $\Gamma_{s-1}(w_{s-1}-w_s)=-\gamma_s(u_s-w_s)$ and the weighted function differences telescope. The first step uses $u_1=w_1$.

For $\mu=0$, take $\gamma_s=1$, $\eta_s=D/(\sqrt{2s}\,G)$, $u_s=-\eta_s\sum_{j<s}g_j$, with $G,D>0$ and $\|w_*\|\le D$. Telescoping the minima $-\eta_s\|\sum_{j<s}g_j\|^2/2$ and using the decrease of $\eta_s$ gives the usual regret bound
$$
 \sum_{s\le t}\langle g_s,u_s-w_*\rangle\le
 \frac{D^2}{2\eta_{t+1}}+\frac12\sum_{s\le t}\eta_s\|g_s\|^2.
$$
Taking expectations and using $\sum_{s\le t}1/\sqrt{s}\le 2\sqrt t-1$ yields expected query loss at most $\sqrt2 GD/\sqrt t$.

For known $\mu>0$ take $\gamma_s=s$, $u_1=0$ and minimize $\sum_{j\le s} j q_j$ to get
$$
 u_{s+1}=\frac1{\Gamma_s}\sum_{j\le s}j(w_j-g_j/\mu).
$$
Again all query coefficients are deterministic scalars. Telescoping the minima gives the bound on weighted surrogate regret
$$
 \sum_{s\le t}s(q_s(u_s)-q_s(w_*))
 \le\sum_{s\le t}\frac{s^2}{2\mu\Gamma_s}\|g_s+\mu(u_s-w_s)\|^2 .
$$
Each summand on the right is the exact decrease of the cumulative quadratic from $u_s$ to its new minimizer. For $s\ge2$ use $\|a+b\|^2\le(1+\beta)\|a\|^2+(1+1/\beta)\|b\|^2$ with $1+1/\beta=\Gamma_s^2/(s\Gamma_{s-1})$. The negative term in the weighted function bound cancels the second term exactly. Including $s=1$ directly gives
$$
 \mathbb E[F(w_t)-F(w_*)]\le
 \frac{G^2}{\mu\Gamma_t}\sum_{s\le t}\frac{s(s+1)}{s^2+3}
 \le\frac{28G^2}{13\mu(t+1)}.
$$
The last inequality uses $(s-6)(s-7)\ge0$ for integer $s$.

For example, the trajectory assumption follows for $F(w)=\mu\|w-w_0\|^2/2+h(w)$ with convex $L_h$-Lipschitz $h$ and noise variance at most $\sigma^2$. Write $g_s=\mu(w_s-w_0)+v_s+\xi_s$ with predictable $v_s=\bar g_s-\mu(w_s-w_0)$ of norm at most $L_h$. The $w_s$ term cancels from the update for $u_{s+1}$. Hence $\mathbb E\|u_{s+1}-w_0\|^2\le2(L_h^2+\sigma^2)/\mu^2$ by Jensen. Including $u_1$ in the average gives $\mathbb E\|w_s-w_0\|^2\le\|w_0\|^2+2(L_h^2+\sigma^2)/\mu^2$, so $G^2=2\mu^2\|w_0\|^2+6L_h^2+5\sigma^2$ suffices by conditional centering. Strong convexity and small centered variance alone impose no such control on the deterministic gradients.

In fact there is no finite uniform nonsmooth statistical benchmark from centered variance and a radius alone. Give the oracle the noiseless functions $K|x-a|$ with $a$ uniform on $[-D,D]$ and $K$ known. Each query gives a sign, apart from a null set of ties. Conditional on an algorithm's seed there are at most $2^t$ intervals after $t$ calls. On an interval of length $b$ the integrated absolute error is at least $b^2/4$, by minimizing at the midpoint. Thus prior expected absolute error is at least $D/2^{t+1}$. Let $K$ grow. Adding $\mu x^2/2$ retains this obstruction since for $K>\mu D$ the minimizer remains $a$ and the excess loss is at least $(K-\mu D)|x-a|$.

## 10. An exact variational solution with a positive floor

There is a sharper way to pose the constant question. What is the infimum of the leading query penalty over **all** scalar arrays, allowing unlimited memory? We will equate this infimum to a planar variational problem. It can be approached with finite memory. A numerical grid of stable recursions would give only the constructive side of this statement.

Use the streaming or additive Model 1 and, in Model 2, use a fixed covariance upper bound of trace at most $\sigma^2$ per oracle, allowed to vary between oracles. Take $\mu>0$, $\kappa>1$. For streaming define
$$
 h=\min\{L,R^2-(d-1)\mu\}.
$$
Otherwise let $h=L$. This is the largest attainable individual eigenvalue. Set $b=h/\mu$ and $E=[1,b]$. The real parameter $a=h/\lambda$ is an **inverse gain**. A tuple $(a_1,\ldots,a_d)\in E^d$ is admissible if $\sum_i h/a_i\le R^2$ for streaming, with no further restriction in the other cases. In regression every such diagonal Hessian is realizable by sampling index $i$ with probability $\lambda_i/\operatorname{tr} H$, taking $X=\sqrt{\operatorname{tr} H}\,e_i$ and using the output noise of §2.

Let $\mathcal P$ consist of mixtures of the empirical measures $d^{-1}\sum_i\delta_{a_i}$ of admissible tuples. Equivalently draw a random admissible tuple and then one of its coordinates uniformly. This is a compact convex set of probabilities in the weak topology by compactness of the tuple space. With no tuple restriction it contains every probability on $E$. Fix one reference probability $\nu_0\in\mathcal P$ dominating a positive multiple of uniform measure on $E$. For example let one coordinate be uniform and all others $b$. We use probabilities $\nu\in\mathcal P$ satisfying $\nu\ge\eta\nu_0$ for some $\eta>0$, possibly very small.

Here is the variational problem. Use complex planar area $dA$ and write
$$
 \rho_a(x)=\frac{a^2}{|x-a|^4},\qquad
 \rho_\nu(x)=\int_E \rho_a(x)\,d\nu(a).
$$
Area densities always transform with the Jacobian, so these are regular positive densities near infinity in the chart $1/x$. For mass $C>0$ find a nonnegative potential $U$ on the sphere which vanishes near $E$, with
$$
 \Omega=\{U>0\},\qquad
 \Delta U=4\rho_\nu\,\mathbf 1_\Omega\,dA-4\pi C\,\delta_\infty,\qquad
 U(x)=2C\log|x|+O(1)\quad(x\to\infty). \tag{12}
$$
Here $\Delta$ is the distributional planar Laplacian as a measure in conformal charts, normalized by $\Delta\log|x|=2\pi\delta_0$. Require continuity off infinity. We show that there is a unique solution and a unique mass $C_\nu$ for which the boundary of the positive region passes through **zero**. Put
$$
 \mathcal K=\sup_{\nu\in\mathcal P,\ \nu\ge\eta\nu_0\text{ for some }\eta>0} C_\nu. \tag{13}
$$

**Theorem 3 (sharp constant).** With the noise and class restrictions of this section,
$$
 \begin{aligned}
 \mathcal K
 &=\inf_{\text{random affine scalar arrays}}\ \sup_P\limsup_t\frac{\mathbb E_P\ell_p(w_t)}{\mathcal R_p^*(t)}\\
 &=\inf_{\text{deterministic scalar arrays}}\ \limsup_t\sup_P\frac{\mathbb E_P\ell_p(w_t)}{\mathcal R_p^*(t)}\\
 &=\inf_{\text{finite-state scalar rules of §14}}\ \limsup_t\sup_P\frac{\mathbb E_P\ell_p(w_t)}{\mathcal R_p^*(t)} .
 \end{aligned} \tag{14}
$$
An affine scalar array allows arbitrary offsets but each coefficient matrix is a multiple of the identity. The first infimum may also use **full matrices** if all tuples are admissible. This includes streaming with $L\le R^2/d$. With a binding trace restriction Theorem 1 still applies to full matrices. The supremum over laws in the first line of (14) need not be attained in our proof. For every strictly smaller constant there is a single law witnessing the failure. The value is independent of the reference probability. For rational problem data it admits converging certified lower and upper bounds in the mathematical sense of §15. The procedure there may be expensive.

The rest of the argument has three components.

1. Determinants convert the response to a constant input into a nonnegative subharmonic function. Its weighted area integrals are bounded by the cumulative noise costs at **different gains for the same array**. This is the lower-bound certificate.
2. A weighted quadrature domain gives the best area comparison needed here. For background on such domains, see [Gustafsson and Roos on partial balayage](https://arxiv.org/abs/1605.03102). We supply the specific construction, separation and continuity arguments. The shape where the expanding region first reaches zero is what relates the two orders of optimization in (14).
3. A conformal map of this domain attains the dual area integrals. Approximation by stable rational functions gives actual gradient algorithms, with every query charged.

### 10.1. A finite determinant inequality

Let $T$ be any strictly lower triangular matrix, including one with time blocks. Let $J$ have $m$ orthonormal columns, and put
$$
 R_q=T(I-qT)^{-1},\quad B_q=(I-qT)^{-1}(I-T)J,\quad
 F(z)=J^*(I-zT)^{-1}(I-T)J .
$$
Here $J$ is an isometric embedding, unrelated to the averaging matrix in §3. The matrix polynomial satisfies $F(1)=I_m$. For $0<c<1$ take
$$
 V(z)=\int_0^{2\pi}\log|\det(I_m-e^{-i\theta}F(z)/c)|\,\frac{d\theta}{2\pi}
      =\sum_{i=1}^m \log^+(|\lambda_i(F(z))|/c) .
$$
Take $\log^+0=0$. The identity follows by factoring the determinant and using the circular mean of $\log|1-r e^{i\theta}|$, which equals $\log^+ r$. In particular $V$ is continuous and nonnegative. It is subharmonic by the submean inequality for the log modulus of each polynomial. Integration of that inequality is justified locally by the uniform upper bound and the finite displayed means, or by first truncating the logarithms from below. Thus $V(1)=m\log(1/c)$.

For real $q$ with $\|B_q\|_{\rm op}<c$ we claim
$$
 \int_{\mathbb C}\frac{V(z)}{|z-q|^4}\,dA(z)
 \le\frac{\pi}{2}\|R_q\|_F^2
 \left(1+\frac{\|B_q\|_{\rm op}}{c-\|B_q\|_{\rm op}}\right)^2. \tag{15}
$$
In fact for $z=q+\xi$,
$$
 F(q+\xi)=F(q)+\xi J^* R_q (I-\xi R_q)^{-1}B_q.
$$
Writing $\gamma=c e^{i\theta}$ and factoring out $\det(I_m-F(q)/\gamma)$, the remaining determinant is
$$
 \det(I-\xi D_\theta),\qquad
 D_\theta=R_q+R_q B_q(\gamma I_m-F(q))^{-1} J^* .
$$
This uses $\det(I-AB)=\det(I-BA)$ and $\det(I-\xi R_q)=1$. The log modulus of the removed factor averages to zero since $\|F(q)\|_{\rm op}\le\|B_q\|_{\rm op}<c$.

Average first on a circle $|\xi|=r$ and then over $\theta$. The result is the $\theta$-average of $\sum_i\log^+(r|\lambda_i(D_\theta)|)$. The two angular integrations commute, by the finite log means and bounded positive parts at fixed $r$. Now
$$
 2\pi\int_0^\infty r^{-3}\log^+(r u)\,dr=\pi u^2/2\quad (u\ge0).
$$
Summing squared eigenvalue moduli costs at most the squared Frobenius norm by unitary triangularization. The inverse in $D_\theta$ has norm at most $1/(c-\|B_q\|_{\rm op})$. These facts prove (15). There is no normality assumption on $T$.

### 10.2. Simultaneous costs and the lower bound

Set $W(x)=V(1-1/x)$, subharmonic on the sphere off $x=0$, and $q=1-1/a$. The transformation gives exactly
$$
 \int W(x)\rho_a(x)\,dA(x)
 = (1-q)^2\int_{\mathbb C} V(z)|z-q|^{-4}\,dA(z),\qquad
 W(\infty)=m\log(1/c). \tag{16}
$$
To see how to use this inequality, for now take the following consequence of (12), proved in §11. For each $C<C_\nu$ with $C>0$, the closure of $\Omega$ avoids $E\cup\{0\}$ and
$$
 \int_{\Omega} W\rho_\nu\,dA\ge\pi C W(\infty). \tag{17}
$$
For any $0<\delta<1$, approximate $\nu$ by a finite mixture $\nu'$ of admissible empirical measures with $\rho_{\nu'}\ge(1-\delta)\rho_\nu$ on $\overline\Omega$. This follows by uniform continuity and positivity on the compact product with $E$, using area in a regular spherical metric. In the unrestricted tuple case use a finite mixture of **isotropic** tuples.

For a scalar array, normalize the top reference gain to $h$ as in §3. Here $T=I-(I-h A)^{-1}$ acts on time alone and $J=\mathbf 1/\sqrt N$, so $m=1$. At each chosen tuple the expected cumulative noise contribution divided by $d v_p$ is at least the seed expectation of
$$
 \frac1d \sum_i(1-q_i)^2\|R_{q_i}\|_F^2,\qquad q_i=1-1/a_i .
$$
This is (1) simultaneously in all coordinates, using the design with sampling probabilities proportional to $\lambda_i$, or the corresponding additive Gaussian tests. For Model 2 use isotropic noise. With arbitrary matrices and all tuples admissible take $T=S$ on time and space from §3 and $J=\mathbf 1\otimes I_d/\sqrt N$, so $m=d$. At isotropic tuples the same normalized contribution is at least the expectation of $(1-q)^2\|R_q\|_F^2/d$. In either case the normalized weighted average is bounded below by
$$
 \mathbb E\left[\frac1m\int_E (1-q)^2\|R_q\|_F^2\,d\nu'(a)\right]. \tag{18}
$$
These variance contributions use the **zero** target at each tuple. Use the additional sign targets $\pm D e_i$ to control $B_q$. For scalar arrays it suffices to use a coordinate containing the tested gain. For matrix arrays use all columns. No comparison between expectations taken on coupled sample paths is required.

If a law in this finite family has infinite limsup, we are done. Otherwise (1) and its block version show, simultaneously over the finitely many gains in $\nu'$, with seed probability tending to one,
$$
 \sqrt N \|B_q\|_F\le(\log N)^2 .
$$
Indeed each column times $\sqrt N$ is the bias response to a constant unit target, the tail rows have expected squared norm summing to $O(\log N)$, and the initial rows have finite values almost surely. This uses the same prefix argument as §4.3. Take $c=(\log N)^4/\sqrt N$ for large $N$. By (15)–(17), on this event the quantity inside the expectation in (18) is at least
$$
 2(1-\delta) C \log(1/c)(1-o(1))=
 (1-\delta)C(1-o(1))\log N .
$$
We used nonnegativity to integrate over the full plane in (15). Deleting any fixed prefix of response rows costs $o(\log N)$ in probability, even with no seed moments. Taking expectations after this deletion and applying the harmonic sum argument to the finite mixture, one fixed law has limsup penalty at least $(1-\delta)C$. Taking the supremum over laws and then letting $\delta\downarrow0$, $C\uparrow C_\nu$ proves the required lower bound.

## 11. The weighted area comparison

We prove the needed facts about (12). In this section $\nu$ has a positive uniform component on the full interval. Estimates of separation and compactness may be taken uniformly for $C$ bounded above and that component bounded below. This is useful when optimizing over $\nu$.

### 11.1. Construction and comparison

In the chart $z=1/(x-1)$, infinity is $z=0$, the source, and the density is
$$
 f(z)=\int_E \frac{a^2}{|1+(1-a)z|^4}\,d\nu(a).
$$
Start in a large disk $|z|<D_0$ with zero boundary values and continuous capped density $f_M=\min(M,f)$. This cap is continuous even at poles, as also follows from the lower estimates below. We seek a nonnegative continuous solution off the source with
$$
 \Delta U=4g\,dA-4\pi C\delta_0,\qquad
 0\le g\le f_M,\qquad g=f_M\ \text{on }\{U>0\}
$$
up to measure zero. For clarity, the point mass here is at zero **in the chart**.

One construction uses the Dirichlet Green operator $P$ solving $-\Delta P(v)=v$ with zero boundary data. Write $U_\varepsilon=2C\log(D_0/|z|)+u$. Solve
$$
 u=-P(4 f_M\,\chi_\varepsilon(2C\log(D_0/|z|)+u)),\qquad
 \chi_\varepsilon(t)=\min(1,\max(0,t/\varepsilon)).
$$
Set the cutoff equal to one at the source. The right side is a continuous compact self-map of a sufficiently large closed ball of continuous functions, by the disk Green integral with bounded integrands. Indeed $P(1)=(D_0^2-|z|^2)/4$ bounds the image after scaling, giving uniform smallness near the boundary. On interior compact sets, the logarithmic singularity is uniformly integrable on small disks and the kernel away from it is uniformly continuous. Schauder's fixed point theorem applies. A negative component of $U_\varepsilon$ would be harmonic with zero boundary values, so there is none. Take a uniformly convergent subsequence of the regular parts as $\varepsilon\downarrow0$. Distributional limits give the bounds on $g$ and equality on positive open sets.

The comparison used repeatedly below is elementary. If the difference of two functions has nonpositive boundary values and is subharmonic wherever positive, it is nonpositive. The equal logarithmic singularities in differences cancel, with regular parts continuous at the source. This proves uniqueness of the capped solution because on $\{U_1>U_2\}$ one has $U_1>0$, hence $\Delta(U_1-U_2)\ge0$. All comparisons can use the distributional subharmonicity criterion for continuous functions.

### 11.2. Why the region stays away from the poles

For **every** $a\in E$ use the chart $z_a=1/(x-a)$. The transformed density is at least $c_0/(1+|z_a|)$, with $c_0>0$ uniform. Indeed, integrate over $v\in E$ with $|v-a|\le 1/(1+|z_a|)$. The denominator $|1+(a-v)z_a|^4$ is at most 16, $v^2\ge1$, and the interval has length at least $\min\{1,b-1\}/(1+|z_a|)$. In the original plane this gives a lower bound $c_0/(|x-a|^3(1+|x-a|))$. It also proves the asserted continuity after capping.

For $r=|z_a|$ put $m(r)=2\int_0^r t c_0/(1+t)\,dt$ and choose $R_C$ with $m(R_C)=C$. Define
$$
 V_a(r)=2\int_r^{R_C}\frac{C-m(t)}{t}\,dt\quad (r<R_C),\qquad
 V_a(r)=0\quad (r\ge R_C).
$$
The function and its first derivative match at the cutoff. Its Laplacian in this chart is $4 c_0/(1+r)$ on the positive region with the same source $-4\pi C\delta_0$, and zero outside. In the original disk chart the regular Laplacians divided by four of these comparison functions are uniformly bounded even as $a$ varies. In fact on $|z_a|\le R_C$ the Jacobian from the $z$ chart is $|1+(a-1) z_a|^4\le(1+(b-1)R_C)^4$. Take $M$ larger than this uniform density bound. On $\{U>V_a\}$ the difference is subharmonic, including at a canceled source. Comparison on the disk gives $U\le V_a$ for every $a$.

Take $D_0>R_C+1$. With $a=1$ the solution vanishes on a collar of the outer circle. In the $x$ plane the bounds for all $a$ give a zero region within distance $1/R_C$ of $E$. Increasing $M$ initially so it exceeds the true transformed density on the rest of the compact disk makes the cap irrelevant on the positive set. We may thus extend by zero and have $0\le g\le\rho_\nu$ away from the poles in planar $x$ coordinates, with equality on $\Omega$. The source is included in $\Omega$ by convention. The same comparison as before works globally since the solutions vanish on a common neighborhood of $E$. The positive region is connected. Any component without the logarithmic source would contradict the maximum principle.

### 11.3. Geometry and the boundary measure

The solution is invariant under complex conjugation by uniqueness. Reflect in any line for which $E$ lies in one closed half-plane. For $x$ in the opposite open half-plane write $x'$ for its reflection. Then
$$
 U(x)\ge U(x').
$$
Indeed $\rho_\nu(x')\ge \rho_\nu(x)$ since $x'$ is at least as close to each pole. Where $U(x')-U(x)>0$, the reflected point is in the positive region, giving subharmonicity of the difference. Its boundary value is zero on the line and it tends to zero at infinity by the common logarithmic expansion with continuous regular part.

It follows that the compact complement $K$ has vertical sections that are intervals centered on the real axis, with empty sections allowed. On the real axis the zero set is an interval containing $E$, by reflection in vertical lines to either side. Thus $K$ is connected. Moreover every boundary point has positive distance from the convex segment $E$. In a sufficiently small ball about such a point there is an open cone of directions pointing away from $E$ so that $U$ is nondecreasing along **every** segment in the ball with direction in that cone. Use the perpendicular bisector of each segment in the preceding comparison. This gives a local Lipschitz graph for the boundary. In coordinates along the cone axis, upward rays from the positive set remain positive, and downward rays from the zero set remain zero. The smaller upward cone from the boundary point lies in the positive set by approximation from positive points. A smaller downward cone lies in the interior of the zero set. Hence nearby parallel lines have one transition height, and the two cones bound the difference of heights by a constant times the transverse distance.

In particular the boundary has planar area zero. Since $g$ has a density away from the source, and is zero in the interior of the zero set, we have (12) as stated. The compact Lipschitz boundary consists of finitely many disjoint simple closed curves, by the local graphs and compactness. There is only one curve since both sides are connected, by the Jordan curve theorem. Thus $\Omega$ is a Jordan domain on the sphere. These arguments use the interval geometry of the pole set. Arbitrary weights in a planar obstacle problem need not give this shape.

### 11.4. First contact and continuity

For small $C$, the radial bound with $a=1$ shows that $x=0$ lies inside the zero set. For large $C$, $U(0)>0$ in $x$ coordinates. In the $z$ chart take a disk centered at $-1/2$ with radius strictly between $1/2$ and $1/2+1/(b-1)$. This disk contains $0$ and $-1$ and avoids the transformed interval. On it $f$ is bounded by some $M_1$ uniformly in $\nu$. Twice $C$ times the positive Green function with pole at zero, normalized with singularity $-\log|z|$, plus $M_1(|z+1/2|^2-\text{radius}^2)$ is below $U$ by comparison. At $z=-1$ it is positive for large $C$.

Positive sets expand strictly. Write $U_C$ for a solution at fixed $\nu$. If $\sigma>1$, then for every sufficiently small complex translation $h'$,
$$
 \sigma U_C(x-h')\le U_{\sigma C}(x).
$$
In fact the translated positive region remains separated from $E$ and $\sigma\rho_\nu(x-h')\ge\rho_\nu(x)$ there by uniform relative continuity, including the limit of the ratio at infinity. Compare where the left side is larger, canceling the logarithmic singularities. Thus $\Omega_{\sigma C}$ contains a neighborhood of $\overline{\Omega_C}$. This proves strict expansion even at nonsmooth contact points.

We detail the continuity used below. For $\nu_j\to\nu$ weakly with a common positive uniform component and $C_j\to C>0$, the cap and disk above can be chosen in common. The capped densities converge uniformly by separation near the interval and uniform convergence of integrals of a compact equicontinuous family off it. For the regular parts one again has compactness from the Green representation with uniformly bounded source densities. The limiting inequalities and equality on positive sets identify the limit uniquely, giving local uniform convergence after subtraction of the singularities. In addition, a compact set inside the interior of $K$ eventually stays in the zero sets. Near the poles this follows from the radial bounds. Elsewhere take a disk inside the zero set where the densities are bounded below by $m_0>0$. A positive point $x_j$ in a smaller concentric disk would force a value at least $m_0 r^2$ on a circle of fixed small radius $r$ centered there. Apply the maximum principle to $U_j(x)-m_0|x-x_j|^2$ on the positive component inside this circle. This contradicts uniform convergence to zero.

Consequently there is exactly one $C_\nu$ with $0\in\partial\Omega$ in $x$ coordinates. Below that mass the closure avoids zero, above it zero is positive. This follows by the two open conditions, the small and large mass tests and strict expansion. Those tests and continuity at masses slightly below and above a given critical mass give $C_{\nu_j}\to C_\nu$ under a common uniform component. As $C\uparrow C_\nu$, the subcritical positive sets exhaust the critical one. The large-mass upper bound is independent of how small the uniform component is.

### 11.5. Quadrature

For any continuous subharmonic $W$ in a neighborhood of $\overline{\Omega}$, (12) and $U\ge0$ give
$$
 \int_\Omega W \rho_\nu\,dA\ \ge\ \pi C W(\infty),
$$
with equality for harmonic $W$. For smooth $W$ this is integration against the distributional Laplacian, since $\int U\Delta W\ge0$. For a continuous subharmonic function use smooth convolution on a slightly smaller neighborhood in the $z$ chart and uniform convergence there. The support is compact in that chart. This proves (17), and explains why the determinant calculation needs control at only finitely many interior test gains for each strict lower bound.

## 12. From critical domains to a minimax profile

Fix $\nu$ and now let $\Omega_\nu$ be the critical region. The point $x=0$ is the **left** real endpoint of its complement, since this endpoint lies to the left of $E$ and the complement contains a neighborhood of $E$. Use the conformal coordinate $\zeta_\nu:\Omega_\nu\to\mathbb D$ sending $\infty$ to the disk center, real on the real axis and positive immediately to the left of the complement. It extends continuously and one-to-one to the boundary, in particular $\zeta_\nu(0)=1$. Here we use the Riemann mapping theorem and [Carathéodory's boundary theorem](https://sites.math.washington.edu/~marshall/math_536/caratheodory.pdf#page=1). In the $z=1/(x-1)$ chart the map is just the normalized disk coordinate with negative derivative at zero. Conjugation symmetry gives reality on the axis and the sign picks the endpoint.

Define
$$
 s_\nu(x)=\frac{1+\zeta_\nu(x)}{2(1-\zeta_\nu(x))},\qquad
 H_\nu(x)=
 \begin{cases}
 \Re s_\nu(x),& x\in\Omega_\nu,\\
 0,&x\notin\Omega_\nu,\ x\ne0.
 \end{cases}
$$
Then $H_\nu(\infty)=1/2$. The function is positive harmonic inside the critical domain and extends by zero to a continuous subharmonic function on the sphere off $0$. At an ordinary boundary point the local submean inequality follows from nonnegativity and the zero value. Put
$$
 J_a(\nu)=\frac{2}{\pi}\int H_\nu \rho_a\,dA.
$$
By harmonic equality on the closures of subcritical regions and monotone convergence as the mass increases,
$$
 \int_E J_a(\nu)\,d\nu(a)= C_\nu. \tag{19}
$$
This includes finiteness. Each $\rho_a/\rho_\nu$ is uniformly bounded on the region, which is separated from $E$, so every $J_a$ is finite and the profile is continuous in $a$. Apply subharmonic quadrature on the subcritical domains of any other allowed $\xi$. These closures avoid $0$. Since $H_\nu\ge0$, we have
$$
 C_\xi\le\int_E J_a(\nu)\,d\xi(a). \tag{20}
$$
Thus a single profile majorizes the critical values for **all** mixtures, with equality at its own mixture.

For use in optimizing, $J_a(\nu_j)\to J_a(\nu)$ uniformly in $a$ under weak convergence with a common uniform component. Indeed the normalized domain coordinates converge on compact subsets of $\Omega_\nu$ by the [Carathéodory kernel theorem](https://arch.library.northwestern.edu/downloads/3197xm31f?locale=en#page=26). In the $z$ chart the domains are uniformly bounded, contain the common center, and their kernel for every subsequence is exactly the limiting domain by §11.4. Compact subsets inside it are eventually in all the domains. No neighborhood of a boundary point can be in the kernel because it includes an interior point of the limiting zero set. Thus $H_{\nu_j}\to H_\nu$ off a null set, including convergence to zero in the interior of the complement. By (19) the nonnegative densities $H_{\nu_j}\rho_{\nu_j}$ converge in integral as well, hence in $L^1$ by integrating their pointwise minimum with the limit. On their common possible support the ratios $\rho_a/\rho_{\nu_j}$ are uniformly bounded and converge uniformly in both $a$ and $x$, using spherical area at infinity. This proves the asserted uniform profile convergence.

For $0<\eta<1$ maximize $C_\nu$ over the compact set
$$
 \mathcal P_\eta=\{\eta\nu_0+(1-\eta)\lambda:\lambda\in\mathcal P\}.
$$
Call a maximizer $\nu$. For $\xi\in\mathcal P_\eta$ and $0<t<1$ put $\nu_t=(1-t)\nu+t\xi$. From (19) and (20),
$$
 \int_E J_a(\nu_t)\,d(\nu_t-\nu)(a)\le C_{\nu_t}-C_\nu\le0 .
$$
Divide by $t$ and take $t\downarrow0$. Uniform profile convergence gives $\int J_a(\nu)\,d\xi(a)\le C_\nu$. In particular
$$
 \sup_{\lambda\in\mathcal P}\int_E J_a(\nu)\,d\lambda(a)
 \le \frac{C_\nu}{1-\eta}\le\frac{\mathcal K}{1-\eta}. \tag{21}
$$
In using the last inequality, every member of $\mathcal P_\eta$ satisfies the lower-density condition in (13). This optimization argument does not require that subtracting $\eta\nu_0$ from an arbitrary dominated member leave a rescaled feasible mixture.

## 13. Stable rational approximation with the same profile

Write $x=x(\zeta)$ for the inverse disk coordinate of the chosen domain, and
$$
 g_a(\zeta)=\frac{x(\zeta)}{x(\zeta)-a},\qquad
 g_a=\frac{g_1}{a-(a-1)g_1}.
$$
These functions are analytic on the disk, continuous on its closure, real-symmetric, with $g_a(0)=1$ by the removable value at $x=\infty$ and $g_a(1)=0$. All denominators in the second formula are bounded away from zero uniformly on $E\times\overline{\mathbb D}$, since $x(\zeta)$ stays away from $E$ and the denominator equals $(x-a)/(x-1)$. Conformal change of variables gives
$$
 J_a(\nu)=\frac1\pi\int_{\mathbb D}|g_a'(\zeta)|^2
 \frac{1-|\zeta|^2}{|1-\zeta|^2}\,dA(\zeta). \tag{22}
$$
Indeed $|d(x/(x-a))/dx|^2=\rho_a(x)$ and $2\Re s=(1-|\zeta|^2)/|1-\zeta|^2$.

We record a short coefficient proof of the local Dirichlet integral formula used here. For background see [Richter and Sundberg's formula in the literature on local Dirichlet integrals](https://arxiv.org/abs/2008.13310). Write $g_a=\sum_{j\ge0} c_j\zeta^j$ and $B_m=\sum_{j=0}^m c_j$. Angular Parseval applied to $g_a'/(1-\zeta)$ and radial integration turn (22) into
$$
 J_a(\nu)=\sum_{m\ge1}\frac{|\sum_{j=1}^m j c_j|^2}{m(m+1)}
          =\sum_{m\ge0}|B_m|^2 . \tag{23}
$$
For the second equality the sum through $m=N$ on the left is exactly $\sum_{m=0}^N |B_m-\overline B_N|^2$, where $\overline B_N$ is the arithmetic mean, by the one-step update of a sum of squared deviations. Indeed $\sum_{j=1}^m j c_j=m(B_m-\overline B_{m-1})$. The means tend to $g_a(1)=0$ by Fejér convergence. Fatou gives the upper bound on the infinite sum of $|B_m|^2$, and subtracting a mean only reduces the finite sum, proving equality.

Thus $g_a/(1-\zeta)$ belongs to the disk Hardy space $H^2$ with squared norm $J_a(\nu)$. Under
$$
 \zeta=\frac{s-1/2}{s+1/2},\qquad G_a(s)=g_a(\zeta),
$$
this says exactly
$$
 \frac1{2\pi}\int_{\mathbb R}|G_a(i\omega)|^2\,d\omega=J_a(\nu), \tag{24}
$$
since $|d\omega/d\theta|=1/|1-e^{i\theta}|^2$ on the circle. The boundary values in this calculation agree off $\zeta=1$ by continuity there and the $L^2$ limit of square-summable Taylor series.

Use (23) at $a=1$. Take the Fejér polynomials
$$
 P_N(\zeta)=\sum_{j=0}^N(1-j/(N+1))B_j\zeta^j,\qquad
 \widehat g(\zeta)=(1-\zeta)P_N(\zeta).
$$
Then $P_N\to g_1/(1-\zeta)$ in disk $H^2$. We also have **uniform** convergence $\widehat g\to g_1$ on the closed disk. In fact the difference of $\widehat g$ from the Fejér polynomial of $g_1$ is $-(N+1)^{-1}\sum_{j=0}^N B_j\zeta^{j+1}$, with norm at most $\sqrt{J_1(\nu)/(N+1)}$. The continuous boundary values of $g_1$ have uniformly convergent Fejér means. The polynomials are real and $P_N(0)=1$ throughout.

For large $N$ the denominators $a-(a-1)\widehat g$ have no zeros on the closed disk, uniformly in $a\in E$. Under the same change of variables let $F(s)=\widehat g(\zeta)$ and
$$
 F_a(s)=\frac{F(s)}{a-(a-1)F(s)}.
$$
These are strictly proper real rational functions with all poles in the open left half-plane, and $F(1/2)=1$. Subtracting the fractions for $F_a,G_a$ gives a bound by a common constant times $|F-G_1|$ on the imaginary axis. Hence the squared norms of $F_a$ in (24) converge uniformly to the profile $J_a(\nu)$. Uniform approximation preserves stability, and the weighted coefficient approximation controls the unbounded frequency interval.

## 14. Realization by an anytime scalar rule

Use any strictly proper real rational $F(s)=c^\top(sI+Q)^{-1}b_0$ with poles in the open left half-plane, $F(1/2)=1$, and
$$
 1-(1-1/a)F(s)\ne0\quad(\Re s\ge0,\ a\in E).
$$
Take a stable realization, meaning all eigenvalues of $Q$ have positive real part. For the approximations of §13 this is elementary. Expand in powers of $(s+1/2)^{-1}$, using $1-\zeta=1/(s+1/2)$. Take $Q$ to be half the identity minus the shift sending basis vector $j$ to $j+1$ and killing the last vector, $b_0$ the first vector, and $c$ the list of expansion coefficients.

Maintain a list $v_t$ of $d$-vectors, initially zero. All fixed matrices act on the **list** index, identically on each spatial coordinate. Query and update by
$$
 w_t=c^\top v_t,\qquad
 v_{t+1}=v_t+\frac1t\big[-(Q+I/2)v_t+b_0(w_t-g_t/h)\big].
$$
This is a scalar-coefficient gradient rule with no unknown problem data in its coefficients. In a mode of inverse gain $a$, the equilibrium list is $(Q+I/2)^{-1}b_0 w_*$ in that coordinate, which reads out as $w_*$ since $F(1/2)=1$. The drift on the error list is $Q_a+I/2$, where
$$
 Q_a=Q-(1-1/a)b_0c^\top .
$$
The determinant lemma gives $\det(sI+Q_a)=\det(sI+Q)(1-(1-1/a)F(s))$, so the shifted stability margin is positive uniformly on $E$. Solving the rank-one resolvent equation gives
$$
 a^{-1} c^\top(sI+Q_a)^{-1}b_0=F_a(s).
$$

The proof of §6.2 applies with these finite matrices, $f=-b_0$, noise divided by $h$, and readout $c^\top$. All metric and perturbation bounds there use only compactness, stability after the half shift, finite dimension, martingale centering and the second-moment envelope. In particular multiplicative noise contributes $o(1)$ to the rescaled leading bound. The normalized per-mode factor now equals
$$
 a^{-2}\int_0^\infty |c^\top e^{-Q_a t} b_0|^2\,dt
 =\frac1{2\pi}\int_{\mathbb R}|F_a(i\omega)|^2\,d\omega
$$
by Fourier Plancherel applied to the response extended by zero at negative times. In Model 1 take its uniform average over the actual spectrum. In Model 2 take the average weighted by the diagonal of the covariance envelope divided by $\sigma^2$, with total weight at most one. The latter is bounded by the largest mode cost, as included in $\mathcal P$ for Model 2.

Choose the optimizing profile in (21), then its finite approximation. The uniform leading query penalty is at most $\mathcal K/(1-\eta)$ plus an arbitrarily small approximation error. Letting $\eta\downarrow0$ proves (14) by the lower bound in §10.2 and the elementary ordering of the three infima. In particular one does not need a prior on the true gains in the algorithm. The mixture is used to **design** its coefficients.

## 15. How to bracket the sharp value

The variational answer has a computability consequence for rational class parameters. We give the details to distinguish a convergent procedure from the heuristic of solving an obstacle problem on one fixed mesh. There is no claim of good complexity.

**Upper certificates.** Enumerate rational real polynomials $P$ with $P(0)=1$, using $(1-\zeta)P$ as in §13. Absence of denominator zeros on the closed disk for all real $a\in E$ is a first-order test over the reals, separating real and imaginary parts. The realization of §14 is rational. The energy is $a^{-2}c^\top P_a c$ where the unique matrix $P_a$ solves
$$
 Q_a P_a+P_a Q_a^\top=b_0 b_0^\top.
$$
For a rational upper value, comparison of its bound with the supremum of the empirical mean of these energies over admissible tuples is also a first-order test, using the supremum over single gains in Model 2. Real closed field decision thus gives finite tests. Small coefficient perturbations preserve the strict stability test by compactness and change the energy uniformly little, so rational coefficients suffice to approach (14) from above.

**Lower certificates.** In the $z=1/(x-1)$ chart use a finite rational mixture of rational admissible tuples, with transformed density $f$ as in §11.1. Search for a nonnegative potential $U$ with compact support disjoint from $-1$ and the transformed poles $[1/(b-1),\infty)$, satisfying
$$
 \Delta U\le4 f\,dA-4\pi C\delta_0 .
$$
Here $C>0$ is rational. Only the support and a neighborhood of it matter. Integration against nonnegative subharmonic functions as in (17) gives the lower certificate directly, using the finite tests in §10.2. For the full-matrix conclusion in the unrestricted tuple case use only isotropic tuples in this search.

One effective family uses $U=C G_R+B^2 p^2$, where $R>0$ is rational, $p$ is a rational polynomial in the two real variables and $B$ is a compactly supported nonnegative $C^2$ piecewise polynomial cutoff with rational data. Take $t=|z|^2/R^2$ and set
$$
 G_R(z)=-\log t-\sum_{j=1}^3(1-t)^j/j\quad(t<1),\qquad G_R(z)=0\quad(t\ge1).
$$
It is nonnegative by the log series, is $C^2$ across the edge, and
$$
 \Delta G_R=12(1-t)_+^2/R^2\,dA-4\pi\delta_0.
$$
Thus even the singular part of this test has an algebraic regular Laplacian. Cutoffs equal to one on prescribed compact subsets of an open set can be made from finitely many nested rational boxes, using products of one-dimensional cutoffs with a quintic transition having its first two derivatives zero at both ends. Combine overlapping cutoffs $B_i$ of values in $[0,1]$ by $1-\prod_i(1-B_i)$. Require the closed disk and outer boxes to avoid the forbidden sets. All the differential inequalities can now be decided over the reals.

Here is why the search approaches the answer. For any rational $C<\mathcal K$ with $C>0$ take $C<C'<C_\nu$. Scale the solution at $C'$ by $C/C'$ in the chart, leaving strict slack relative to $4 f_\nu$ on a compact neighborhood of its support disjoint from the forbidden sets. If all tuples are admissible, their mixture of gains can equally be generated with isotropic tuples. Subtract $C G_R$ for a sufficiently small rational $R$. The remainder is continuous, bounded and nonnegative, since the logarithmic terms cancel and $-2C\log R$ tends to positive infinity in the difference on the small disk. It has compact support and distributional Laplacian given by a bounded function. Convolve this remainder with a smooth nonnegative approximate identity of compact support. After adding $C G_R$ back, the inequality still has strict slack there for small smoothing radius. Indeed one can convolve the upper bound on the remainder's Laplacian, using uniform continuity of $f_\nu$ and of the regular part of $\Delta G_R$ on this neighborhood.

For a smooth nonnegative remainder $v$ so obtained choose $B$ equal to one on its support and supported in the same neighborhood. Approximate $\sqrt{v+\varepsilon}$ in $C^2$ on a bounding box by a rational polynomial $p$. This elementary approximation follows for example by approximating with Bernstein polynomials, whose first two derivatives use the corresponding scaled finite differences, then rounding finitely many coefficients. Now $B^2p^2$ is arbitrarily close in $C^2$ to $v+\varepsilon B^2$. Take $\varepsilon$ small enough to retain strict slack. Finally approximate the density uniformly there by a rational finite mixture of rational tuples, possible by compactness and continuity. In the trace-restricted case round inverse gains **upward** within $E$ so the budget remains feasible. This proves completeness of the lower certificates. Enumerating both families eventually brackets the value to every prescribed positive precision.

## 16. What remains

The area comparison gives a limiting constant through an optimization problem. It would be useful to have a simple closed form or a fast certified computation, especially in the large-condition regime. The full matrix case with a binding trace restriction, sharp dimension dependence for gradient noise whose covariance can change arbitrarily, nonlinear smooth objectives, and projected query rules remain separate issues. In the no-floor result, a fixed law forces an unbounded ratio, while a uniform polynomial lower bound uses a family of laws. Determining the fastest forced divergence along a single fixed law is another question.
