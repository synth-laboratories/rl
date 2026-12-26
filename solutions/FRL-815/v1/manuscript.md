# The cost of incremental Gaussian prediction with a bound on retained information

[Wen, Precup, Van Roy and Singh](https://arxiv.org/pdf/2507.21479v1#page=5) limit the information in the **current memory about the entire observation history**. Each new observation is free to inspect, but the next memory must be produced from that observation and the previous memory. A sensor that charges only newly transmitted bits has a different constraint.

We give four results.

* The water-filling benchmark is attainable exactly when a precision inequality holds on the support of the filtered signal. The condition is necessary even for the **infimum over nonlinear randomized agents**. A logarithmic violation gives a quantitative two-time excess risk bound. The result handles arbitrary changes of rank. In a two-step family, a small convex program delivers globally optimal Gaussian learners even where the original inequality fails at invertible gains.
* At every finite horizon and capacity there is an exact linear optimization problem over distributions of posterior beliefs, with a construction of an optimal learner. We give a finite approximation with **two-sided error bounds**. This covers the coupled regime where water filling fails.
* For stable dynamics and positive definite process and observation noises, zero-initialized blocks determine the optimal long-run loss from any Gaussian initialization. The error of a block of length $N$ divided by $N$ is $O((\log N)^3/N)$. A randomly staggered startup pays for the extra memory it uses. For the coupled system of Figure 7, the positive-gap interval in the long run is exactly $(0,B_*)$ with $99.048<B_*<99.049$ bits. At 80 bits the total gap lies between $0.0064099045$ and $0.0064099050$. The lower bound allows joint nonlinear memory across all 300 coordinates.
* For a specified action and observation protocol the posterior formulation extends to active finite-horizon control. Endogenous histories change the information constraint. A fully observed vector control problem has an exact unrestricted solution, and noisy full observation admits a sharp stabilization threshold. A positive scalar action cost can force a strict price relative to the directed-information benchmark.

The general low-capacity solution is variational and admits a convergent computation for computably specified inputs under the indicated nonsingularity conditions. It gives neither a practical solver at the scale of Figure 7 nor a claim of Gaussian optimality when the benchmark fails. The active formulation places actions in the recorded history. We exhibit why the convention matters.

## 1. Model and notation

Use independent centered Gaussian initial state and noises, with
$$
\theta_{t+1}=A\theta_t+\omega_t,\qquad Y_t=C\theta_t+\nu_t,\quad
H_t=(Y_1,\ldots,Y_t).
$$
Write $Q=\operatorname{Cov}(\omega_t)$ and $R=\operatorname{Cov}(\nu_t)$. The memory starts constant and $S_t$ is obtained by a kernel of $(S_{t-1},Y_t)$ with fresh private randomness. Readouts use only $S_t$. Spaces are standard Borel. We use the times $1,\ldots,T$ for both predictions and budgets in equation (6), consistently with the loss and theorems. Set $0\le B<\infty$ in nats, $I(S_t;H_t)\le B$ at **each** time. Time-dependent kernels are allowed. Let $F_T(\Sigma_0,B)$ be the infimum of summed mean-square errors, with initial covariance $\Sigma_0$.

Write $X_t=\mathbb E[\theta_t\mid H_t]$, $M_t=\operatorname{Cov}(\theta_t\mid H_t)$ and $V_t=\operatorname{Cov} X_t$. The error of any state is at least
$$
\operatorname{tr} M_t+\mathbb E\|X_t-\mathbb E[X_t\mid S_t]\|^2,
$$
with equality for its conditional-mean readout. The innovations have nonsingular covariance $R_t=C P_t C^\top+R$, where $P_t=A M_t A^\top+Q$. We assume $R_t\succ0$ and nonsingular first observation covariance. With $L_t=P_t C^\top R_t^{-1}$ and $K_t=(I-L_t C)A$,
$$
Y_{t+1}=CA X_t + R_t^{1/2} e_{t+1},\qquad
X_{t+1}=K_t X_t+L_tY_{t+1}=A X_t+L_t R_t^{1/2}e_{t+1}.
$$
Here $e_{t+1}$ is standard Gaussian independent of all earlier observations and private draws. $L_t$ is the Kalman gain, and $K_t$ is the transition holding the new observation fixed. This distinction matters in the matrix condition.

For $B>0,V_t\ne0$, choose $c_t>0$ so that
$$
\sum_{\lambda_i>c_t}\log(\lambda_i/c_t)=2B
$$
for eigenvalues $\lambda_i$ of $V_t$. Define the error covariance $\Gamma_t^*$ and precision $J_t$ in that eigenbasis by
$$
\gamma_i=\min(\lambda_i,c_t),\qquad
j_i=\begin{cases}1/c_t-1/\lambda_i&\lambda_i>c_t,\\0&\lambda_i\le c_t.\end{cases}
$$
When $B=0$ or $V_t=0$ set $\Gamma_t^*=V_t$ and $J_t=0$. The relaxed per-time optimum is $d_t^*=\operatorname{tr}(M_t+\Gamma_t^*)$ by [Theorem 2](https://arxiv.org/pdf/2507.21479v1#page=6). We recover its lower bound below. At $B=0$ independent memory cannot help and the zero predictor suffices. We henceforth use $B>0$ unless specified.

## 2. Necessity, sufficiency and a quantitative gap

**Theorem 1.** At every finite horizon,
$$
F_T(\Sigma_0,B)=\sum_{t=1}^T d_t^*
\quad\Longleftrightarrow\quad
x^\top K_t^\top J_{t+1} K_t x\le x^\top J_t x
\quad(x\in\operatorname{range}V_t,\ t<T). \tag{1}
$$
When the inequalities hold, a linear Gaussian learner attains the value. Invertibility of the water-filling gains is unnecessary. When both gains are invertible on the ambient space, (1) is precisely the noise condition in equation (14).

Here is a quantitative version. Whiten the full history by concatenating the standard innovations up to $t$ in $Z_t$. Thus $Z_t$ has identity covariance, is equivalent to $H_t$, and $X_t=W_tZ_t$, $W_tW_t^\top=V_t$. Put $G_t=R_t^{-1/2}CAW_t$ and define positive definite forms
$$
D_t^0=I+G_t^\top G_t+W_t^\top J_t W_t,\qquad
D_t^1=I+G_t^\top G_t+W_t^\top K_t^\top J_{t+1}K_t W_t.
$$
Let $\ell_{t,k}$ be the sum of the largest $k$ log generalized eigenvalues of $(D_t^1,D_t^0)$, truncated below at zero **after** summation. Equivalently take the positive part of the log of the largest determinant ratio on a $k$-dimensional subspace. The equivalence follows by whitening the denominator and using eigenvalue interlacing, with equality on the leading eigenspace.

For any agent put $g_t=\mathbb E\|\theta_t-\hat\theta_t\|^2-d_t^*$. Whenever both consecutive filtered covariances are nonzero,
$$
\frac{g_t}{c_t}+\frac{g_{t+1}}{c_{t+1}}
\ \ge\ \big(\sqrt{k+\ell_{t,k}}-\sqrt k\big)^2
\qquad(1\le k\le \dim Z_t). \tag{2}
$$
A strict violation of (1) forces both covariances nonzero and $\ell_{t,1}>0$. No closure of conditional independence under weak limits is needed for this implication.

### 2.1 The cost of a non-Gaussian or misaligned posterior

Write $D_t=\mathbb E\operatorname{Cov}(Z_t\mid S_t)$ and $m_t=\mathbb E[Z_t\mid S_t]$. Then $0\prec D_t\preceq I$. A zero residual eigenvalue would let $S_t$ reveal a nondegenerate Gaussian scalar exactly, contradicting finite information. Gaussian maximum entropy, or the conditional KL calculation below, gives
$$
0\le \epsilon_t=B+\tfrac12\log\det D_t,\qquad
\mathbb E\,\mathrm{KL}\!\left(P_{Z_t\mid S_t}\,\Vert\,N(m_t,D_t)\right)
= I(S_t;Z_t)+\tfrac12\log\det D_t\le\epsilon_t . \tag{3}
$$
Indeed the expected Gaussian quadratic term equals the dimension. The entropy chain rule is applicable since the source is nonsingular Gaussian, both mutual informations in an adjacent pair are finite, and their residuals have finite second moments.

Let $D_t^*=(I+W_t^\top J_tW_t)^{-1}$. Its eigenvalues in right singular coordinates are $\min(1,c_t/\lambda_i)$ on the positive signal modes and one elsewhere. In particular $\log\det D_t^*=-2B$ for $V_t\ne0$, and $W_tD_t^*W_t^\top=\Gamma_t^*$. For
$$
E_t=(D_t^*)^{-1/2}D_t(D_t^*)^{-1/2},\quad
\phi(z)=z-1-\log z,\qquad b_t=g_t/c_t
$$
we have, counting all eigenvalues $z$ of $E_t$ with multiplicity,
$$
b_t\ \ge\ \operatorname{tr}(E_t-I)
=2\epsilon_t+\sum_z\phi(z). \tag{4}
$$
To verify the inequality, the excess loss is at least $\operatorname{tr}[W_t^\top W_t(D_t-D_t^*)]$. On an active diagonal $\lambda_i=c_t/(D_t^*)_{ii}$. On an inactive diagonal $\lambda_i\le c_t$ and $(D_t)_{ii}-1\le0$. This proves the trace comparison even with zero modes. The equality follows from the determinant. Since $\phi\ge0$, the relaxed lower bound follows as well.

### 2.2 Directions invisible to the new observation

Suppress $t$ and write $Z^+=(Z_t,e_{t+1})$. Let $U$ have orthonormal columns spanning any $k$-dimensional subspace of the graph $\{(v,-G_t v)\}$, and $U_\perp$ complete the orthogonal matrix. Put $a=U^\top Z^+$ and $b=U_\perp^\top Z^+$. Then $Y_{t+1}$ is a function of $b$. Conditional data processing gives
$$
h(a\mid b,S_{t+1})\ge h(a\mid b,S_t).
$$
The old state has residual covariance $D=\operatorname{diag}(D_t,I)$ for $Z^+$. Compare the true conditional law to the Gaussian with the same conditional mean and this **averaged** covariance. Its joint expected KL is at most $\epsilon_t$ by (3) and independence of the innovation. Conditioning the Gaussian on $b$ gives precision $U^\top D^{-1} U$ for $a$. Its expected conditional cross entropy under the true law is precisely the conditional Gaussian entropy. Indeed the conditional Gaussian predictor is a fixed linear regression on the centered $b$ residual, with intercept from the conditional mean. Its mean error covariance is the Schur complement of the averaged covariance, $(U^\top D^{-1}U)^{-1}$. The chain rule bounds the remaining conditional KL by $\epsilon_t$.

The same comparison at $S_{t+1}$ with $D_{t+1}$ gives an upper entropy bound by nonnegativity of conditional KL. Combining the two bounds,
$$
\log\det(U^\top D_{t+1}^{-1}U)
\le \log\det(U^\top D^{-1}U)+2\epsilon_t . \tag{5}
$$
In particular, **only one information slack** is paid for the entire subspace. The argument needs neither a Gaussian memory nor invertibility of the individual conditional covariance matrices.

### 2.3 From conditional information to a gap in squared error

For $z\ge1$, $(\log z)^2\le2\phi(z)$ by the second-order lower bound on the exponential for nonnegative arguments. For $0<z\le1$, $(1-z)^2\le2\phi(z)$ by integrating $1/x-1$ on $[z,1]$. Thus
$$
(-\log z)_+\le\phi(z)+\sqrt{2\phi(z)},\qquad
(\log z)_+\le\sqrt{2\phi(z)}.
$$
For any full-rank matrix $U$ with $k$ columns, the ratio
$$
\frac{\det(U^\top D_t^{-1}U)}{\det(U^\top (D_t^*)^{-1}U)}
$$
is the determinant of the compression of $E_t^{-1}$ to the orthonormalization of $(D_t^*)^{-1/2}U$. Interlacing bounds the log ratio above by the sum of the $k$ largest positive parts of $-\log z$ and below by minus the sum of the $k$ largest positive parts of $\log z$. The same bounds apply after appending an identity block. Cauchy–Schwarz and (4) therefore bound the upward change by $b_t-2\epsilon_t+\sqrt{2kb_t}$ and the downward change in magnitude by $\sqrt{2kb_t}$.

Apply these bounds on the old and new sides of (5). The old $-2\epsilon_t$ cancels its information charge. Replace the graph basis by $(v,-G_t v)$ for a basis of the desired subspace of the old coordinates. The basis determinants cancel in the ratio. Along the graph, $X_{t+1}$ changes by $K_tW_tv$ since the new observation is fixed. This yields precisely the benchmark forms $D_t^1,D_t^0$ and
$$
\ell_{t,k}\le b_t+\sqrt{2kb_t}+\sqrt{2kb_{t+1}}
\le s+2\sqrt{ks},\qquad s=b_t+b_{t+1}.
$$
Solving for $s$ proves (2). The range of $W_t$ is exactly that of $V_t$, proving necessity in (1) including for an infimum.

### 2.4 Building the equality learner

Use memory $S_t=J_t^{1/2}X_t+\zeta_t$ where $\zeta_t$ has standard Gaussian law independent of the environment. At time one this is possible from $Y_1$. The state has information $\frac12\log\det(I+W_t^\top J_tW_t)\le B$ and the conditional-mean readout has error $d_t^*$. Condition (1) makes
$$
T_t J_t^{1/2}x=J_{t+1}^{1/2}K_t x,\qquad x\in\operatorname{range} V_t
$$
a well-defined contraction on the given image. A kernel vector on the left must vanish on the right. Extend by zero on the orthogonal complement. Now use
$$
S_{t+1}=T_t S_t+J_{t+1}^{1/2}L_tY_{t+1}
 +(I-T_tT_t^\top)^{1/2}\xi_{t+1}
$$
with fresh independent standard normals. The new noise is again standard and independent of the environment. Zero active dimension needs no special inverse.

On a signal with all ambient modes active the noise covariance in equation (14) is $J_t^{-1}$ because $\psi_i/f_i^2=\gamma_i/(1-\gamma_i/\lambda_i)=1/j_i$. The equivalence of the two matrix orders follows by testing whether $J_{t+1}^{1/2}K_tJ_t^{-1/2}$ has norm at most one on either side. With singular gains and full signal support, the contraction includes the inactive-to-active exclusion in [Theorem 6](https://arxiv.org/pdf/2507.21479v1#page=12). The support qualification matters if filtered signal directions are identically zero.

For (26) in the [same section](https://arxiv.org/pdf/2507.21479v1#page=12), the final diagonal entry uses $\lambda_m$. The repeated $\lambda_1$ in that entry of v1 conflicts with (9), (23) and the diagonal identity in the proof of its Theorem 6. We use the individual mode eigenvalues. Inactive columns number $d-m$.

For example take $A=0$ and $C=I$ with diagonal positive noises giving unequal filtered variances. For a sufficiently small positive budget only the largest mode is active, yet the criterion holds at every time. Even with a singular gain, linear Gaussian optimality follows. Condition (1) tests **equality with the relaxed benchmark**. It does not by itself test whether the best positive-gap learner is Gaussian.

### 2.5 A coupled positive-gap problem solved in closed form

**Proposition 2.** The matrix condition is unnecessary for **global optimality of a linear Gaussian learner** if the optimal incremental cost is allowed to exceed the benchmark. The following family gives a positive gap on a whole budget interval.

Take $T=2$, $\theta_0=0$, $A_{32}=4$ as the only nonzero transition entry, $Q=\operatorname{diag}(8,2,1)$, $C$ selecting the first two coordinates and $R=\operatorname{diag}(8,2)$. Write $U_t,V'_t$ for the two fresh posterior means, independent across coordinates and times with variances $4,1$. Then
$$
X_1=(U_1,V'_1,0),\qquad X_2=(U_2,V'_2,4V'_1).
$$
Let $0<B\le(\log2)/2$ and $z=e^{-2B}$. The relaxed optimum stores only $U_1$ at time one and only $V'_1$ at time two. Its sum of errors on the filtered signals is $4z+1+5+16z$. The incremental optimum stores a Gaussian rate-$B$ version of $V'_1$ immediately and keeps that state unchanged. Its filtered-signal cost is $4+z+5+16z$. The unavoidable Kalman errors are identical in both problems, so the exact gap is
$$
3(1-e^{-2B}).
$$
At the upper endpoint this is $3/2$. The transition sends a first-time inactive mode to the second-time active mode, violating (1).

**Proof.** Write $i=I(S_1;V'_1)$ and $j=I(S_2;V'_1)$. The fresh second observation is independent of $(S_1,V'_1)$, so $j\le i\le B$. Put $x=B-i$, $y=B-j$, giving $0\le x\le y\le B$. By independence and the chain rule the memory can respectively have at most $x$ information about $U_1$ and $y$ about $(U_2,V'_2)$. The latter two-dimensional benchmark at such a budget uses just its larger mode. The scalar Gaussian lower bounds on $V'_1$ at each time and the fresh-signal bounds give total excess over the proposed incremental learner of at least
$$
z(e^{2x}-1)+16z(e^{2y}-1)+4(e^{-2x}-1)+4(e^{-2y}-1)
\ \ge\ (2z-8)x+(32z-8)y\ \ge\ -7x+8y\ge0.
$$
This proves optimality against arbitrary state spaces and nonlinear updates. In particular a decision about whether to retain an apparently minor mode can reverse the entire first-period allocation.

### 2.6 An invertible example and an exact small convex program

There is a stronger distinction. The **ordinary inverse** inequality (14) of the source paper can fail at invertible water-filling gains and the best incremental learner can still be Gaussian. The following result gives an exact optimizer in a family with a noisy observation of an old coordinate.

**Proposition 2A.** At two times, use independent standard normals $Z,T$ as the first whitened history. Suppose its filtered cost above the Kalman term has weights $\lambda,\mu>0$ on these two orthogonal modes. The second observation after invertible scaling is $Y=hZ+\eta$, with column $h$ and independent standard Gaussian vector $\eta$. Let the second filtered signal be $W(Z,\eta)$ for a fixed linear map $W$. Put
$
\rho=e^{-2B},\qquad H=h^\top h,\qquad v=(1,-h).
$
Assume $\lambda\ge\mu H$. Let $S_*$ be the relaxed optimal residual covariance for $(Z,\eta)$ at time two. Assume
$
v^\top S_*^{-1}v\le 1/\rho+H . \tag{5a}
$
Then the exact two-step optimal cost, excluding the Kalman terms, is the minimum of
$
\lambda d+\mu e+\operatorname{tr}(WSW^\top)
$
under the constraints
$
\begin{gathered}
0<d,e\le1,\quad de\ge\rho,\quad 0\prec S\preceq I,\quad\det S\ge\rho,\\
e(1+Hd)\ge \rho\,v^\top S^{-1}v .
\end{gathered} \tag{5b}
$
This is a compact convex program. A minimizer gives a linear Gaussian incremental learner.

**Converse.** For any memories $M_1',M_2'$ use the averaged residual variances of $Z,T$ given $M_1'$ for $d,e$, and the averaged residual covariance of $(Z,\eta)$ given $M_2'$ for $S$. The determinant bounds follow by maximum entropy and, at time one, the diagonal product bound. Writing $\mathsf h$ for entropy, we have
$
\begin{aligned}
\mathsf h(Z\mid T,Y,M_2')&\ge\mathsf h(Z\mid T,Y,M_1')\\
&=\mathsf h(Z,T,\eta\mid M_1')-\mathsf h(T,Y\mid M_1')\\
&\ge\tfrac12\log\big(2\pi\mathrm e\,\rho/[e(1+Hd)]\big).
\end{aligned}
$
Indeed $T$ and $Y$ contribute at most the Gaussian bounds from variance $e$ and covariance $I+d hh^\top$, respectively. Dropping $T$ on the left and regressing on $Y$ as in Section 2.2 gives an upper bound of $\frac12\log(2\pi\mathrm e/(v^\top S^{-1}v))$. This proves (5b). Taking logs gives convex constraints since $1/(v^\top S^{-1}v)$ is the minimum of $x^\top Sx$ over $v^\top x=1$. The determinant lower bounds and identity upper bounds keep all variables away from singularity.

**Recovery.** Set
$
e'=\min(1,e+H(de-\rho)),\qquad d'=\rho/e'.
$
Then $e\le e'\le1$, $d'\le d$, and
$
e'-e\le H(de-\rho)=H\{e(d-d')-d'(e'-e)\}\le H(d-d').
$
Thus the old loss does not increase. If the cap does not bind, $e'(1+Hd')=e(1+Hd)$, so $v^\top S^{-1}v\le1/d'+H$. If the cap binds, use $S_*$ instead of $S$. This can only lower the new cost and (5a) gives the same inequality since $d'=\rho$. Denote the selected new covariance by $S'$.

Use independent unit-noise measurements of $Z,T$ with precisions $1/d'-1,1/e'-1$ as first memory. Put $F=((S')^{-1}-I)^{1/2}$. At time two the desired channel mean is
$
F(Z,\eta)=Fv\,Z+F(0,Y),\qquad \|Fv\|^2\le1/d'-1 .
$
Use the first measurement with coefficient $Fv/\sqrt{1/d'-1}$ and add the observed term. Complete its noise to identity by independent Gaussian noise. For $d'=1$ the coefficient and $Fv$ are both taken to be zero. This gives residual $S'$ and uses at most $B$ information about the **whole** second history, since the unused $T$ is independent. Hence the convex lower bound is attained. No Gaussian restriction entered the converse.

**Concrete instance.** Set $\theta_0=0$, $C=I$, $Q=\operatorname{diag}(2,16)$, $R=\operatorname{diag}(2,240)$, $A_{21}=2$, all other entries of $A$ zero. Then $V_1=I$, $M_1=\operatorname{diag}(1,15)$, $V_2=\operatorname{diag}(1,72/13)$, and the only nonzero entry of $K_1$ is $24/13$ in position $(2,1)$. Indeed the second predicted state has prior error variance 20 in its second coordinate, observation innovation variance 260, and filtered variance $4+400/260$. With $Z,T$ the first and second filtered coordinates at time one, $h=(0,2/\sqrt{260})$ and $H=1/65$. The two rows of $W$ select the fresh first innovation and $2Z+(20/\sqrt{260})\eta_2$. In particular $Wv=(0,24/13)$.

Write $t=72/13$, $k=24/13$ and $y=e^B$. Since $k^2/t=8/13$, the relaxed residual satisfies
$
v^\top(S_*^{-1}-I)v=k^2 j_{\rm top}\le(k^2/t)(y^2-1)\le1/\rho-1
$
where $j_{\rm top}$ is the second-time precision of the large mode. This uses at most $B$ nats on that mode and proves (5a). Yet for every $B>0$,
$
k^2 j_{\rm top}=
\begin{cases}
(k^2/t)(y^2-1),& 1<y\le\sqrt t,\\
(k^2/\sqrt t)y-k^2/t,&y>\sqrt t
\end{cases}
\quad >\quad y-1 .
$
For the first branch $(8/13)(y+1)>1$, and for the second $k^2/\sqrt t>1$. The right side is exactly the first-time precision. Thus (1) fails at **every positive capacity**. For $B>\tfrac12\log(72/13)$ both water-filling gains are invertible. In this whole region the original matrix inequality fails, the optimal incremental gap is strictly positive and a globally optimal Gaussian learner is delivered by (5b).

## 3. An exact optimization over posterior distributions

The next result treats all capacities and couplings. It keeps information about histories that have the same Kalman mean but can have different costs under a future memory update. Replacing a memory by its estimate of $X_t$ alone would require separate justification.

Let $\mathcal H_t$ be the observation history space, $P^H_t$ its fixed probability law and $\mathcal P_t$ the space of Borel probability measures on $\mathcal H_t$ with weak convergence. Let $\mathcal H_0$ be a singleton. For $b\in\mathcal P_t$ let $\mathcal K_t(b)$ be the law of the following **random posterior** on the next history space. First sample the new observation from the mixture
$$
p_b(y)=\int p_t(y\mid h)\,b(dh)
$$
of the Gaussian predictive densities. Then return
$$
\beta_{b,y}(dh,dy')=\frac{p_t(y\mid h)b(dh)}{p_b(y)}\,\delta_y(dy').
$$
The predictive density uses the known Kalman mean at history $h$, with the first observation handled by its prior. In particular $\mathcal K_t$ appends the observation after whatever information was lost at time $t$.

**Theorem 3.** The following linear program over finite measures has a minimizer and value $F_T(\Sigma_0,B)$. Its variables are probability laws $\mu_t$ on $\mathcal P_t$ and couplings $\pi_t$ of pairs of posteriors $(\beta,b)$ at time $t$. Start with $\mu_0$ the point mass at the trivial prior. For $1\le t\le T$ impose
$$
\begin{aligned}
(\pi_t)_1&=\int \mathcal K_{t-1}(a)\,\mu_{t-1}(da),
&(\pi_t)_2&=\mu_t,\\
\mathbb E_{\pi_t}[\beta\mid b]&=b,
&\int\mathrm{KL}(b\Vert P^H_t)\,\mu_t(db)&\le B .
\end{aligned} \tag{6}
$$
The measure-valued conditional-mean equality means that for all bounded continuous functions $f$ of the history and $u$ of the second posterior,
$$
\int u(b)\left[\int f\,d\beta-\int f\,db\right]\,\pi_t(d\beta,db)=0.
$$
Minimize
$$
\sum_{t=1}^T\left[
\operatorname{tr}M_t+\int \left(\int\|X_t(h)\|^2b(dh)
-\left\|\int X_t(h)b(dh)\right\|^2\right)\mu_t(db)\right]. \tag{7}
$$
All posterior integrals here have fixed barycenter $P^H_t$. In particular second moments are finite almost everywhere. The exact gap is obtained by subtracting $\sum d_t^*$ from this program. The feasible variables specify a learner without any optimization over memory dimension.

**Proof of exactness.** For any original state $S_t$ let $b$ be the conditional law of $H_t$ given $S_t$. The information equals the average KL in (6). The conditional law before the new compression, given $(S_{t-1},Y_t)$, is exactly $\beta$ from the displayed update. The conditional independence of memory randomization gives the martingale equality by iterated conditioning. The Bayes readout gives (7). This is the posterior comparison underlying Blackwell's order of experiments, applied separately to each memory update.

Conversely disintegrate $\pi_t(d\beta,db)$ to obtain a kernel $D_t(db\mid\beta)$. At runtime store only the current $b$. Given the previous stored posterior $a$ and new observation compute $\beta_{a,y}$, draw $b$ from $D_t$ and use $\int X_t(h)b(dh)$ as the prediction. Inductively the full history has conditional law $a$ given the previous memory. Hence the pre-compression law has the prescribed first marginal, and the conditional law of the history after drawing $b$ is $\mathbb E[\beta\mid b]=b$. This proves feasibility and cost. One need not sample a hypothetical true history or recover forgotten observations. Any posterior-law pair satisfying the linear constraints can be implemented in this way.

**Proof of attainment.** These are Polish probability spaces. Laws of posteriors with a fixed barycenter are uniformly tight. For example choose compact sets $K_j$ of histories with prior mass outside at most $\epsilon\,2^{-2j}$ for $j\ge1$. Except on posterior-law mass at most $\epsilon$, simultaneously $b(K_j)\ge1-2^{-j}$ for every $j$ by Markov's inequality. This family of $b$ is tight and closed, hence compact. Barycenters are preserved by (6) and appending the predictive law. Both marginals in (6) thus have tight families, as do the couplings.

The map $a\mapsto\mathcal K_t(a)$ is weakly continuous. For a weakly converging sequence, the bounded continuous likelihood at fixed $y$ gives convergence of the predictive density and weak convergence of the corresponding posterior since the denominator is positive. Predictive densities converge in $L^1$ by normalization and pointwise convergence. Test bounded continuous functions of the posterior and integrate, using dominated convergence against the limiting density. This proves the assertion. The coupling equalities are now closed. The entropy integrand is nonnegative lower semicontinuous. For the objective, truncate the linear function $X_t$ to a bounded continuous function by projection onto a growing ball. The integrated squared norms of posterior means change uniformly by at most the $L^2(P^H_t)$ truncation error times twice the original $L^2$ norm, by conditional Jensen and Cauchy–Schwarz. This proves continuity after integration. Tightness, closedness, and feasibility of the constant state prove attainment.

This construction differs from a recursion that merely names the current channel as a state and reoptimizes over all possible kernels. Both the Bayes update before compression and the constraint after compression enter linearly in the laws. The next section gives finite, explicit approximation errors.

## 4. Finite optimization with a two-sided error

This section supplies a stopping rule for arbitrary finite $T$. Its size can grow very rapidly. Fix $B>0$. Let $\mathcal C_t$ be a finite quantization of the observation at time $t$, and write $C^t$ for the sequence of cell indices through $t$. Use quantized target vectors $x_t(C^t)$ with $\|x_t\|\le M$. Put
$$
e^2=\sum_t\mathbb E\|X_t-x_t(C^t)\|^2,\qquad
U^2=\sum_t\mathbb E\|X_t\|^2,\qquad E=e(2U+e).
$$
Let $N$ bound the cardinality of every prefix alphabet, with $N\ge2$. The cell process uses the **true joint** cell probabilities of the Gaussian history. To reconstruct pseudo-observations from cells, choose any product of per-time kernels supported in their cells. Let $\delta$ bound total variation between the resulting full reconstructed law and the true observation law.

Choose an integer $J$ and use $M_s=(J+1)^N$ possible states at each time, before any information repair. Use an integer $G$ as probability denominator. Set
$$
d=\delta+T(N/J+M_s/G)\le 1/2,\quad
r=2h_2(d)+2d\log N,\quad \xi=\frac{r}{B+r},
$$
where $h_2$ denotes binary entropy in nats. Parameters can always be refined to achieve the bound on $d$ with the Gaussian grids below.

Enumerate all incremental stochastic matrices on these state and cell alphabets with entries integer multiples of $1/G$. For each policy compute the Bayes squared error on $x_t(C^t)$ and $I_{\max}=\max_t I(S_t;C^t)$ from the finite joint laws. If $I_{\max}>B$, choose the policy only with probability $B/I_{\max}$ and otherwise use a constant state and zero prediction. The choice is made once, independently, and stored as part of memory. This *repair* multiplies every information by the chosen probability, by the chain rule. Denote by $D_{\rm grid}$ the minimum quantized loss after this repair. Put $D_M=\sum_t\operatorname{tr}M_t$.

**Theorem 4.** The original optimum lies in the interval
$$
D_M+D_{\rm grid}-E-4TM^2 d-\xi TM^2
\ \le\ F_T(\Sigma_0,B)\ \le\
D_M+D_{\rm grid}+E. \tag{8}
$$
A minimizing repaired policy can operate on the original stream by quantizing each observation as it arrives. Its original error with the quantized readout is at most the right hand side plus $2e^2$ if one uses only the elementary bound below. Recomputing the conditional means for the true target gives the stated right hand side.

**Proof.** For any fixed agent the distance in the direct sum of $L^2$ spaces from the targets to the corresponding state-measurable readouts changes by at most $e$ when replacing $X_t$ by $x_t$. The two distances are bounded by $U$ and $U+e$, by testing zero. The squared distances differ by at most $E$. For a cell-driven policy $I(S_t;H_t)=I(S_t;C^t)$, proving the upper bound. Keeping the quantized Bayes readout directly gives a distance at most $\sqrt{D_{\rm grid}}+e$, hence the stated extra $2e^2$ using $\sqrt{D_{\rm grid}}\le U+e$. The argument applies to the repaired branch too, because the zero output has norm zero and the unrepaired branch is Bayes.

For the other direction start with a continuous agent using Bayes readouts. On seeing each cell, generate its reconstructed observation independently from the chosen kernel and run that agent. Under the true cell process this changes the joint law of each $(C^t,S_t)$ by at most $\delta$, by data processing of the full observation-law comparison. The original joint law has $I(S_t;C^t)\le B$. The simulation so far may still have infinitely many memory values.

For the simulated agent, partition each state according to its posterior vector on the finite $C^t$, rounding each coordinate down to multiples of $1/J$. There are at most $M_s$ bins. The total variation between a posterior in a bin and the average posterior of that bin is at most $N/J$. Construct an incremental agent on bins. From a bin at time $t$, draw an old memory with its conditional distribution given that bin in the simulation, apply the simulated update to the new cell and output the next bin. These operations define a finite stochastic matrix, even though the proof uses a continuous disintegration.

To see the transition error, keep the simulated joint distribution of cell prefix and bin. Resampling the old memory conditionally on just its bin changes the joint distribution with the prefix by at most $N/J$, by the posterior comparison. Future cells condition only on the cell history since the simulation uses independent private randomness. Appending the next cell and applying the update cannot enlarge total variation. Replacing the input prefix and bin distribution by the one actually generated adds at most the previous discrepancy. Round each matrix row to denominator $G$ with total variation at most $M_s/G$, for example by flooring and distributing the remaining units. The triangle inequality gives the stated cumulative bound. Null bins can use arbitrary transitions. The first memory is constant before processing the first cell.

Thus some grid policy has $(C^t,S_t^{\rm grid})$ within $d$ of the law of the true cell prefix and the **binned original memory**, using the same bin map. For any two joint laws within $d$ on a finite first alphabet and arbitrary common second space, the conditional entropy of the first differs by at most $h_2(d)+d\log N$. To see this, split off the common measure, of mass at least $1-d$, and condition also on the mixture indicator. Revealing it changes conditional entropy by at most its binary entropy, and the residual conditional entropies lie in $[0,\log N]$. This also bounds ordinary entropy, giving the conservative continuity modulus $r$ for information. Binning cannot increase the original information. Hence $I_{\max}\le B+r$.

For distortion one must additionally account for what binning discards. Compare first to the **unbinned simulation**. At each time, rather than using a fixed readout per bin, sample a simulated memory conditionally on that bin and apply its quantized Bayes readout. The same posterior argument gives an extra $N/J$ for this last resampling. There are only $T-1$ previous-memory resamplings through time $T$, so the bound $d$ already includes it. The quantized loss is at most $4M^2$ per step because all such predictions lie in the radius-$M$ ball. The simulation differs from the unbinned original joint law by at most $\delta$, so its optimal quantized loss is at most that of the original plus $4TM^2\delta$, using the original bounded Bayes readout. Together the comparison costs at most $4TM^2d$. A Bayes readout on the finite grid only improves the randomized resampling estimate. The information repair costs at most $\xi TM^2$. Applying the target replacement estimate and taking the infimum proves (8).

**An explicit refining sequence.** For fixed horizon and growing integer $n$, use boxes of mesh at most $n^{-6}$ within $[-n,n]$ per scalar coordinate and two overflow cells. Use midpoints for bounded cells, zero for overflow, and apply the linear map giving the filtered mean to these representative histories. Take independent uniform reconstructions inside bounded cells and any supported reconstruction on overflow. With fixed model and $T$, $M=O(n)$, $\log N=O(\log n)$ and $e\to0$ by Gaussian second-moment tails. On every no-overflow product cell the log Gaussian density oscillates by $O(n^{-5})$. In detail, in dimension $mT$ the oscillation is bounded by $\|\operatorname{Cov}(H_T)^{-1}\|\,mT n\,n^{-6}$ by the gradient norm. The ratio to the cell average is at most the exponential of that bound. Therefore $\delta$ is at most the Gaussian overflow probability plus that exponential minus one. Use $J\ge N n^6$, $G\ge M_s n^6$. Now $M^2(d+r)\to0$ and the bracket shrinks to zero. All bounds allow explicit substitution of a covariance norm and Gaussian tail integrals. For computable nonsingular Gaussian data and a known positive budget the finite sums and cell integrals can also be enclosed to arbitrary accuracy. The repair factor is continuous at $I_{\max}=B$, so no oracle for exact comparison of real numbers is required. To implement an enclosure safely use an upper bound on $I_{\max}$ for the retained fraction, with a compensating lower bound on the budget.

## 5. A finite-block formula for the long run

Assume $A$ is Schur stable and $Q,R\succ0$ in this section. The filtered *signal* may still be singular. Let $a_N=F_N(0,B)$, the exact optimum for deterministic initial state zero. Define $V_\infty$ as the infimum over infinite learners of the limsup of the Cesàro mean of expected losses.

**Theorem 5.** For every finite Gaussian initialization covariance $\Sigma_0$ and fixed $B>0$,
$$
V_\infty=\sup_{N\ge1}\frac{a_N}{N}
=\lim_{N\to\infty}\frac{F_N(\Sigma_0,B)}N,\qquad
0\le V_\infty-\frac{a_N}{N}=O\!\left(\frac{(\log N)^3}{N}\right).
\tag{9}
$$
The infimum of the limsup of **individual** expected losses has the same value. There is a single infinite learner attaining both criteria. The computable upper bound in (11) below and the program in Sections 3–4 specify the optimum to arbitrary accuracy. This argument does not require convergence of optimal kernels or a stationary optimizer.

### 5.1 Every block pays at least the zero-initialized cost

At a block boundary $s$ condition on the old observations and the actual latent state there, $W=(H_s,\theta_s)$. The future process driven by new noises after subtracting $A^i\theta_s$ from $\theta_{s+i}$ and $CA^i\theta_s$ from $Y_{s+i}$ starts at zero and is independent of $W$. A zero-initialized learner may privately sample $W$ and an old memory according to its conditional law, reconstruct the observations with the offsets, run the original policy and subtract the offsets from its predictions. Only $W$ and the current memory need be carried. The initial draw may be made in the first update from a constant initial state.

Let $H_i^0$ denote the zero-initialized observations in that simulation. Its capacity charge is
$$
I(W,S_{s+i};H_i^0)=I(S_{s+i};Y_{s+1:s+i}\mid H_s,\theta_s)
\le I(S_{s+i};H_{s+i})\le B.
$$
For the inequality, the memory is conditionally independent of $\theta_s$ given all observations through $s+i$, since the environment is exogenous and all private draws independent of it. Use the chain rule on $(H_{s+i},\theta_s)$. Thus an arbitrary block of length $N$ costs at least $a_N$. In particular $(a_N)$ is superadditive, uniformly bounded above by a linear function, and $a_N/N\to\sup_N a_N/N$. This lower bound also applies to every finite-horizon optimum by partitioning it into whole blocks and discarding a nonnegative remainder.

### 5.2 A simulation with bounded relative density

Resetting an arbitrary optimal zero-initialized policy on the actual stationary stream can violate the information budget. Small total variation alone does not control the mutual information of two continuous variables. We construct a Gaussian input whose density is bounded above by a known multiple of the ideal law. This comparison works for **any** memory kernel, including kernels with rare, highly informative messages.

Fix $1\le h$ with $2h<N$. In the ideal zero-initialized block let
$$
E=Y_{1:h},\qquad D=Y_{h+1:2h},\qquad
F=(Y_{2h+1:N},\theta_{2h+1:N})
$$
and let $\Sigma$ be their joint covariance. Actions are absent here. The ideal target states in $F$ are included only in the analysis. In a real block the initial covariance $\Xi$ obeys
$$
0\preceq\Xi\preceq\Xi_+=\Sigma_{\rm stat}+\sum_{j\ge0}A^j\Sigma_0(A^j)^\top,\qquad
\Sigma_{\rm stat}=\sum_{j\ge0}A^j Q(A^j)^\top .
$$
The infinite sums are the unique solutions of discrete Lyapunov equations. Write $Z=\operatorname{tr}\Xi_+$.

Ignore the first $h$ real observations. Retain the next $h$ after adding independent noise of covariance $N^{-4}I$ at each time, calling this buffer $\widetilde D$. Draw $\widetilde E$ from the ideal conditional law of $E$ given $D=\widetilde D$. Keep the actual future variables $F$ unchanged at this stage. The drawing uses only the saved buffer and fresh randomness. Call the resulting covariance $\widehat\Sigma(\Xi)$. It is affine increasing in $\Xi$ in semidefinite order, by the fixed linear conditional regression with independent residual. Compute
$$
\delta_N=\max_{\Xi\in\{0,\Xi_+\}}
\left\|\Sigma^{-1/2}\widehat\Sigma(\Xi)\Sigma^{-1/2}-I\right\|_{\rm op}.
$$
This holds uniformly as an upper bound for all intermediate $\Xi$. Whenever $\delta_N<1$, choose
$$
c=(1+\delta_N)^{-1/2},\qquad
L_N=\left(\frac{1+\delta_N}{1-\delta_N}\right)^{\dim(\Sigma)/2}.
$$
Scale all pseudo-observations and, in the comparison only, the true target states in $F$, by $c$. Their joint Gaussian density is bounded by $L_N$ times the ideal density. Indeed the whitened covariance now lies between $(1-\delta_N)/(1+\delta_N)$ times identity and identity, so the exponential likelihood factor is at most one, and the determinant gives the multiplier. Every marginal obeys the same domination.

Run an ideal optimal $N$-step learner on the scaled pseudo-observations. At the end of the buffer we can simulate its first $2h$ updates in a single kernel and discard the buffer. Thereafter each update uses only the new scaled observation and the previous simulated memory. Divide predictions after time $2h$ by $c$. At relative time $i>2h$ the actual expected loss is at most $L_N c^{-2}$ times the ideal loss at $i$, by the joint density comparison.

For information, if an input law $P'$ is dominated by $L_N P$ and the channel is fixed, then
$$
I_{P'}(X;S)\le\int\mathrm{KL}(P_{S\mid x}\Vert P_S)\,P'(dx)
\le L_N I_P(X;S). \tag{10}
$$
The first inequality uses the ideal output marginal as a trial marginal. This bounds the information in the simulated memory about the pseudo-observation prefix by $L_NB$. It bounds information about the **whole real history** too, since the simulated memory depends on it only through this random pseudo-prefix, with independent channel randomness. This applies already at time $2h$. During buffer collection, the information is at most
$$
J_N=\tfrac12 h m\log(1+M_Y N^4)
$$
for observation dimension $m$ and any uniform operator bound $M_Y$ on the real buffer covariance, for instance its norm at $\Xi_+$. This follows from the Gaussian additive-noise formula for any collected prefix. Use zero predictions throughout the first $2h$ times.

### 5.3 Paying the startup charge at every time

Choose a delay uniformly in $\{0,\ldots,N-1\}$ once independently. After the delay run repeated fresh blocks of length $N$. During the delay the prediction is zero and memory retains just the independent schedule. At every absolute time, each active relative phase has mass at most $1/N$. Consequently the full charge, including the stored schedule, is at most $L_N B+2h J_N/N$. Use the entire procedure only with probability
$$
w=\frac{B}{L_N B+2hJ_N/N}
$$
and otherwise keep a constant prediction of zero. The extra selection bit is independent of the exogenous history. The resulting policy meets the original bound at **every** time. For absolute times at least $N$ all delay choices have started, and the expected loss at each such time is bounded above by
$$
U_N=w\left(L_N c^{-2}\frac{a_N}{N}+\frac{2hZ}{N}\right)+(1-w)Z. \tag{11}
$$
Indeed each relative phase occurs exactly once over the delay choices. At earlier times $U_N+Z$ is a valid uniform bound. The upper bound remains valid with any feasible ideal cost in place of $a_N$, permitting use of Section 4. The proof relies on the pointwise **unconditional mutual information** specified in the question. A constraint conditional on the schedule would forbid this averaging.

### 5.4 Why the covariance error decays

We prove $\delta_N\le C_1(e^{-\alpha h}+N^{-4})$ for constants independent of $h,N$. They need not be estimated to use (11), since both trial covariances can be calculated directly.

Group entries by time. The covariance of the entire ideal state and observation sequence has eigenvalues in a fixed interval $[a,b]$ with $a>0$. The forward convolution from innovations has bounded operator norm, since $\sum_j\|A^j\|<\infty$ and $Q,R$ are fixed. Its inverse takes one-step differences of states and subtracts $C\theta_t$ from observations, then whitens the noise. This also has uniformly bounded norm. These bounds pass to every principal submatrix, including $\Sigma$. Its block entries satisfy $\|\Sigma_{ij}\|\le K r^{|i-j|}$ for some $r<1$, by stability and bounded state covariance. The same upper bounds hold for the real unscaled observation covariances for bounded initial covariance.

Here is the inverse decay argument. Conjugate $\Sigma$ by the diagonal time weights $\exp(\alpha i)$ and by their reciprocals. The difference from $\Sigma$ has block row and column norm sums at most $2K\sum_{j\ge1}r^j(e^{\alpha j}-1)$. Choose $\alpha>0$ so this is below $a/2$. The operator norm is bounded by the geometric mean of the maximal block row and column sums, by scalar Cauchy–Schwarz on the vector of block norms. Both conjugated inverses thus have norm at most $2/a$. Undoing the weights gives
$$
\|(\Sigma^{-1})_{ij}\|\le(2/a)e^{-\alpha|i-j|}.
$$
In particular the entire off-diagonal $E,F$ block of the precision has norm $O(e^{-\alpha h})$ by summing geometric tails. Conditional on $D$, the precision of $(E,F)$ is this principal block matrix. Inverting it gives a conditional cross covariance of norm $O(e^{-\alpha h})$. To see this, replace the two off-diagonal blocks by zero and apply the inverse-difference identity. Both inverse norms are bounded by $b$.

If $(D,F)$ were ideal, resampling $E$ given only $D$ would change exactly this conditional cross covariance and its transpose. The actual covariance of $(\widetilde D,F)$ differs from the ideal one by $O(r^{2h}+N^{-4})$. The initial-state term is a bounded covariance sandwiched by the stacked map of powers $A^j$ or $CA^j$ for $j>h$, whose norm is $O(r^h)$, enlarging $r<1$ if necessary. The covariance perturbation is multiplied on both sides by uniformly bounded operators since the fixed regression $\Sigma_{ED}\Sigma_{DD}^{-1}$ has norm at most $b/a$. Whitening costs at most $1/a$. Reducing the exponential constant if necessary proves the assertion.

Take $h$ a sufficiently large constant times $\log N$ rounded up. Then $\delta_N=O(N^{-4})$, $L_N-1=O(N^{-3})$, $J_N=O((\log N)^2)$, and $a_N/N$ is bounded by the zero-predictor risk. Thus (11) is within $O((\log N)^3/N)$ of $a_N/N$. Equations (8) and (11) give two-sided bounds by testing finite $N,h$ and refining the finite computation. The lower bound from Section 5.1 and the upper policies prove (9) for both asymptotic objectives and for the limit of finite-horizon values.

**One learner for the infinite horizon.** Take block lengths $N_j\uparrow\infty$ with valid choices of $h$, $U_{N_j}\to V_\infty$, and uniformly bounded $U_{N_j}$. Use the corresponding infinite procedures in sequence. Switch to procedure $j$ at an independent uniformly chosen time in a deterministic window of length at least $jN_j$, with successive windows disjoint and separated by at least $N_j$ times after window $j$. At a switch discard the old state and start fresh. Only the next switch time needs to be stored. Conditional on the switching schedule the random phase and selection within each procedure are still independent of the environment and retain the same budget. At any time in or just after window $j$, the probability of a new procedure of age below $N_j$ is at most $1/j$, and the previous procedure, if active, is already past its startup. The bound $U_{N_j}+Z$ covers the exceptional event. Hence the individual limsup is at most $V_\infty$, and the block lower bound forces equality for both criteria.

## 6. The steady precision test and allocation across independent systems

Continue to assume stability and $Q,R\succ0$. Use $M,V,L,K,R_{\rm in}$ for the steady limits of $M_t,V_t,L_t,K_t,R_t$. These exist by steady Kalman filtering under these assumptions, as in [Section 6 of the paper](https://arxiv.org/pdf/2507.21479v1#page=13). In the stationary two-sided Gaussian process, let $X$ denote the conditional mean given the entire observation past through the present. Its covariance is $V=\Sigma_{\rm stat}-M$. Indeed conditional expectations given longer finite pasts converge in mean square to this one and the finite-past covariances converge to the steady solution. The same update holds by taking these limits. Let $c,J,\Gamma^*$ be the steady water-filling quantities.

### 6.1 The long-run equality set

**Theorem 6.** The gap $\Delta=V_\infty-\operatorname{tr}(M+\Gamma^*)$ vanishes exactly when
$$
K^\top J K\preceq J\quad\text{as forms on }\operatorname{range}V. \tag{12}
$$
For $V\ne0$ and $B>0$, form the steady versions of $D^0,D^1$ with $W=V^{1/2}$ and define $\ell_k$ as in Theorem 1. For $1\le k\le\operatorname{rank} V$,
$$
\Delta\ \ge\ \frac c2\big(\sqrt{k+\ell_k}-\sqrt k\big)^2. \tag{13}
$$
The same bound works for any prescribed $k$-dimensional test subspace of the signal support, with its own positive log determinant ratio.

**Proof.** In (2) we may use the square root of the filtered covariance in place of the history factor, up to adding or deleting common identity directions. For all sufficiently large $t$ the innovation dimension accumulated through $t$ is at least the state dimension. Orthogonal change of basis then realizes $W_t=[V_t^{1/2},0]$. The positive-budget water level varies continuously where the limiting covariance is nonzero, by the strictly decreasing equation in the active range. The spectral function for precision extends continuously across zero eigenvalues by zero. Thus the fixed-size forms converge. Sum (2) over consecutive times, bound both inverse levels eventually by $1/(c-\varepsilon)$ for $0<\varepsilon<c$, take long-time limits and then let $\varepsilon$ decrease to zero. This proves (13) and necessity. If $V=0$ the zero predictor has limiting excess zero.

For sufficiency construct the stationary version of the equality learner in Section 2.4. A stationary standard normal noise with update matrix the indicated contraction exists even at unit norm. Start it with its invariant law independent of the entire environment. Given the two-sided observations, the memory has the indicated mean and identity covariance, so its information about the entire past is at most $B$.

Here and below we can **transfer** any such stationary causal policy to the zero-initialized block comparison. Draw a private copy of the stationary boundary state $\theta_0$ and starting memory in their joint law, independently of the zero-initialized stream. Store the sampled boundary state and the evolving simulated memory. Add $CA^i\theta_0$ to the new observations, and subtract $A^i\theta_0$ from the predictions. This realizes the stationary loss, and
$$
I(\theta_0,S_i;H_i^0)
=I(S_i;Y_{1:i}\mid\theta_0)
\le I(S_i;Y_{-\infty:i}).
$$
The inequality is the chain rule and conditional independence of memory and boundary state given the entire observation past through $i$, just as in Section 5.1. This works for a private stationary noise process independent of the environment. Thus $a_N/N$ is at most the stationary cost and Theorem 5 applies. No initial free correlated observation is assumed.

For $V\succ0$ at high budget, $J=c^{-1}I-V^{-1}$. If $\|K\|_{\rm op}<1$, (12) eventually holds. If $\|K\|_{\rm op}>1$, it eventually fails and (13) gives
$$
\liminf_{B\to\infty}\Delta/c\ge
\tfrac12\big(\sqrt{1+2\log\|K\|_{\rm op}}-1\big)^2 .
$$
Indeed the largest generalized ratio tends to $\|K\|_{\rm op}^2$ after multiplying both forms by $c$. At norm one the test is still $I-K^\top K\succeq c(V^{-1}-K^\top V^{-1}K)$, including its cross terms. In general for a positive semidefinite $D$ and symmetric $E$, $D\succeq cE$ for all sufficiently small $c>0$ iff the compression of $E$ to $\ker D$ is negative semidefinite and each null vector of that compression is killed by $E$ itself. Necessity follows by a zero quadratic form in a positive semidefinite matrix. For sufficiency remove these common null directions and take the Schur complement on the range of $D$. The positive term on the remaining kernel is of order $c$ and the correction is of order $c^2$.

### 6.2 An exact separation rule with a shared memory

Suppose there are independent groups $P$ and $Z$ of coordinates with separate observation streams, under the preceding stable assumptions. Suppose $Z$ attains its relaxed steady benchmark $D_Z(s)$ at every budget $s$. Write $D_P(x)$ for the **incremental** steady optimum of $P$ alone, given by Theorem 5. Both values are continuous, convex and nonincreasing on $[0,\infty)$. Convexity follows by choosing once between two learners with a stored independent flag. The relaxed benchmark and the zero predictor imply right continuity at zero.

**Theorem 7.** With completely unrestricted joint memory, the steady optimum is
$$
\min_{0\le s\le B}\{D_P(B-s)+D_Z(s)\}. \tag{14}
$$
If $D_Z$ is strictly convex then the optimizer is unique and every asymptotically optimal learner has
$$
\frac1N\sum_{t=1}^N I(S_t;H_t^Z)\longrightarrow s .
$$
Thus the charge to $Z$ is its marginal information and the remaining capacity is available for $P$, including conditional information. This specifies the allocation when synergistic encoding could make the sum of two marginal informations strictly less than the charge.

**Proof.** Independent policies give the upper bound. We need a property of the unrestricted value for the converse. A zero-initialized length-$N$ learner with information charges $b_i$ of **average** at most $x>0$ can be used in (11) with $B=x$ and its own ideal total cost. Indeed (10) bounds the simulated charge at phase $i$ by $L_N b_i$, and the randomized schedule uses each phase with mass at most $1/N$. Nothing else in the upper bound needs a phase-specific bound. Consequently any sequence of bounded average losses with limiting upper average charge $x$ has lower limiting average loss at least $D_P(x)$. Apply (11) with $x+\varepsilon$ and take limits, using continuity also at $x=0$. This conclusion holds from a general initial covariance by simulating the initial state privately as in Section 5.1.

For a joint policy, a learner on $P$ alone can privately simulate the independent $Z$ stream, carrying its whole history along with the joint memory. The new information charge is exactly
$$
I(H_t^Z,S_t;H_t^P)=I(S_t;H_t^P\mid H_t^Z)\le B-I(S_t;H_t^Z).
$$
It can generate the next simulated observation by the predictive law given the stored history. The induced loss on $P$ is unchanged. Along any subsequence where the average marginal $Z$ charge converges to $s$, the preceding property lower bounds the $P$ loss by $D_P(B-s)$. The $Z$ loss is at least the relaxed benchmark evaluated at its actual marginal charge at each time. This benchmark converges uniformly on $[0,B]$ to $D_Z$ by joint continuity of the water-filling value in the covariance and budget, including zero. Jensen gives the other term of (14). One may take independent initialization or, for the value, use Theorem 5 first. The marginal convergence assertion refers to independent streams. Uniqueness now forces the limit.

This argument uses no assertion that a separately simulated learner can always achieve both *marginal* charges. The relaxed equality hypothesis for one group is essential to this proof.

## 7. The grey band of Figure 7

[Case 4, pp. 17–19 and Figure 7 on p. 20](https://arxiv.org/pdf/2507.21479v1#page=17) has 100 independent copies of a pair and a scalar. All observation matrices, process noise covariances and observation noise covariances are identities. The transitions are
$$
A=\begin{pmatrix}0.95&0.05\\0&0.95\end{pmatrix},\qquad a=0.95.
$$
Use **total bits** $b=B/\log2$ in this section. All reported gaps are for the **sum** over 300 coordinates per time in the long run.

**Theorem 8.** There is a number $b_*$, specified in (15) below, with $99.048<b_*<99.049$. The gap is strictly positive exactly for $0<b<b_*$. The allocation in (14) assigns no bits to the scalars up through 43.95 bits and assigns them positive capacity from 44.61 bits on. The following enclosures hold, including for joint nonlinear incremental learners.

| Total bits | Lower bound on optimal gap | Upper bound on optimal gap | Optimal paired allocation in bits |
| --- | --- | --- | --- |
| 20 | 0.00197247 | 0.00565033 | 20 |
| 40 | 0.00346772 | 0.00860416 | 40 |
| 60 | 0.00419264 | 0.00853790 | 51.91 to 52.37 |
| 80 | 0.0064099045 | 0.0064099050 | 62.1418 to 62.1420 |

The paired allocation means $b$ minus the marginal scalar charge. Independent groups attain the optimum by (14). The relaxed scalar activation is separate from the interval for the incremental activation. The interval at 80 bits is small but positive in width. It does not establish Gaussian optimality.

### 7.1 The exact boundary

Let $\lambda_1>\lambda_2$ denote the pair eigenvalues of $V$ and $\lambda_0$ the scalar filtered variance. For the pair,
$$
M=I-(AMA^\top+2I)^{-1},\quad L=M,\quad
R_{\rm in}=(I-M)^{-1},\quad K=(I-M)A,\quad V=\Sigma_{\rm stat}-M .
$$
The scalar formulas are the one-dimensional versions. The eigenvalues are in $(17.82681,17.82682)$, $(6.60220,6.60221)$ and $(9.64882,9.64883)$ respectively. The scalar $|K|<1$, so the scalar group always satisfies (12) and has cost equal to its constant Kalman term plus $100\lambda_0 2^{-s/50}$ at $s$ bits. This is strictly convex.

Use descending eigenvalue coordinates for the pair, writing the transition holding observations fixed as
$$
K'=\begin{pmatrix}p&q\\r&d\end{pmatrix}.
$$
With the orientation specified below, $0.012082<q<0.012083$ and $\|K'\|_F<1$. For positive budget the top precision $j_1$ is positive. Let $x=j_2/j_1$. Test (12) after division by $j_1$. The determinant is
$$
\det\left(\operatorname{diag}(1,x)-(K')^\top\operatorname{diag}(1,x)K'\right)
=-q^2+u x-r^2 x^2,\quad u=1-p^2-d^2+\det(K')^2 .
$$
At zero it is negative, at one the matrix is positive definite. Hence the matrix is positive semidefinite on $[0,1]$ exactly from the first root on, by continuity of eigenvalues and positivity of the determinant up to one. Put
$$
x_*=\frac{2q^2}{u+\sqrt{u^2-4q^2r^2}},\qquad
c_*=\frac{1-x_*}{1/\lambda_2-x_*/\lambda_1},\qquad
b_*=50\log_2\frac{\lambda_1\lambda_2\lambda_0}{c_*^3}. \tag{15}
$$
Here $0.00019683<x_*<0.00019684$. The ratio is zero until the second pair mode activates, then increases strictly to one as the level decreases. Its activation budget is $50\log_2(\lambda_1\lambda_0/\lambda_2^2)\in(99.021,99.022)$. Thus even activation of **all** modes leaves a nonempty positive-gap interval. This proves the first assertion by (12). For the four budgets in the table set
$$
F=2^{b/50},\qquad c=\max(\lambda_1/F,\sqrt{\lambda_1\lambda_0/F}).
$$
The relaxed cost per copy after removing the Kalman errors is $\lambda_2+c+\min(\lambda_0,c)$.

### 7.2 Explicit feasible learners and the first scalar allocation

For a pair use the stable signal recursion $m'=Wm+GY'$ and memory $m+\zeta$, where $\zeta$ is an independent stationary unit-covariance noise process with transition $W$. Require $WW^\top\preceq I$ so fresh noise of covariance $I-WW^\top$ suffices. The memory itself updates from the old memory and $Y'$. At stationarity write $\Sigma=\Sigma_{\rm stat}$ and compute $D=\operatorname{Cov}(\theta,m)=\operatorname{Cov}(X,m)$ and $P=\operatorname{Cov}m$ by
$$
D=\Sigma G^\top+ADW^\top,\qquad
P=WPW^\top+G(\Sigma+I)G^\top+GADW^\top+WD^\top A^\top G^\top .
\tag{16}
$$
The rate per pair is $\tfrac12\log_2\det(I+P)$ bits and the remaining filtered-signal error is $\operatorname{tr} V-\operatorname{tr}(D(I+P)^{-1}D^\top)$. Use the stationary transfer in Section 6.1. Combining these learners with optimal scalar learners is feasible at the sum of the rates.

For the first three upper bounds take $W,G_0$ in row-major order from the indicated row and compute $P_0$ via (16) with $G_0$. Use $G=\sqrt t G_0$ for the unique $t>0$ satisfying $\det(I+tP_0)=\lambda_1/c$. This assigns the relaxed rate to each group, changing the encoder within the pairs.

```text
20  0.656902931712 -0.753975157488 0.105784426837 0.092164973114 0.791723934378 0.501133410072 0.296848819230 0.181811227337
40  0.656415194777 -0.754399822287 0.105641771503 0.091920573108 0.793787294570 0.501308519547 0.297584898475 0.180335681527
60  0.655916723440 -0.754833260867 0.105496872191 0.091672116649 0.793180206181 0.499612890049 0.297408519394 0.177999369412
```

We can locate the scalar entry transition before deriving any stronger lower bound. Suppress the constant Kalman terms. Write $P_*(x)$ for the optimal paired cost at $x$ total bits and $\kappa=(\log 2)/50$. Near the relaxed scalar activation $b_0=50\log_2(\lambda_1/\lambda_0)\in(44.281,44.282)$ the relaxed lower bound is $p(x)=100(\lambda_2+\lambda_1e^{-\kappa x})$. Use the 40-bit row rescaled at $c=\lambda_0$ to see $P_*(b_0)-p(b_0)<0.00883$. At both $x=43.95$ and $x=44.61$,
$$
p(x)-p(b_0)+100\kappa\lambda_0(x-b_0)>0.01000 .
$$
Consequently $P_*(x)+100\kappa\lambda_0 x$ is strictly larger at either endpoint than at $b_0$. By convexity its left derivative is negative at and below the left endpoint and positive at and above the right endpoint (for positive argument). In (14) the right derivative at scalar allocation zero is the negative of this left derivative, establishing the asserted regimes. More precisely, zero is optimal iff that left derivative is nonpositive. This also defines the transition variationally.


### 7.3 A lower bound allowing arbitrary nonlinear incremental memory

By (14) we can work with the 100 pairs alone at $b-s$ bits, minimizing over scalar allocation $s$ at the end. Put $u=\lambda_0 2^{-s/50}$. Components within the paired group need not be encoded separately.

Use a Gaussian statistic $U$ of a pair's past, either the filtered signal $X$ or $(X,m)$ with the auxiliary stable signal in (16). In both cases $X$ consists of its first two coordinates. Write the limiting dynamics and covariances as
$$
Y'=JU+\eta,\quad U'=T(U,Y'),\quad
C_U=\operatorname{Cov} U,\quad \Lambda=\operatorname{Cov}\!\binom{U}{Y'},\quad
\eta\sim N(0,R_{\rm in}).
$$
Here $\Lambda$ is the joint covariance, and $J$ denotes the observation predictor in this section, $A$ on the first two coordinates and zero elsewhere. $T$ is linear, and $\eta$ is independent of the past. For the chosen statistics $C_U$ and $\Lambda$ are positive definite. The added statistic is just a deterministic function of the history for the converse. Giving a learner free access to it is not assumed.

Let $S$ be a subsequential time and copy average of the expected conditional covariance of $(U,Y')$ given the **new** joint memory. Then $\Gamma=TST^\top$ is the corresponding averaged residual covariance of the statistic given current memory. Let $O$ be the first two rows of $T$. Per-copy loss after removing the fixed Kalman terms is at least $\operatorname{tr}(OSO^\top)+u$ including the scalar.

For every nonzero column $v$ in the old statistic space, set
$$
w=(v,0),\qquad h=v^\top J^\top R_{\rm in}^{-1}Jv,\qquad
d(S)=w^\top S^{-1}w,\qquad
\delta(\Gamma)=\det\Gamma\,(v^\top\Gamma^{-1}v+h).
$$
The following constraints hold simultaneously:
$$
\begin{aligned}
0\prec S&\preceq\Lambda,\quad 0<u\le\lambda_0,\\
f_1(S,u)&=\log\frac{F u\det S}{\lambda_0\det\Lambda}\ge0,\\
f_2(S,u)&=\log\frac{F u\,\delta(TST^\top)}{\lambda_0\det C_U\,d(S)}\ge0.
\end{aligned} \tag{17}
$$
The same formulas hold in innovation coordinates $(U,\eta)$ if $T,\Lambda$ are transformed accordingly and $w=(v,-Jv)$. The density change has determinant one.

**Entropy proof.** First consider one step with parameters at that time and write $S_i$ for the new residual matrix of pair $i$, $\Gamma_i$ for the old residual of $U_i$. With no initial cross-covariances the pairs are independent before conditioning. The information budget is at least the mutual information between the new memory and all $(U_i,Y'_i)$, since these are functions of the new histories. Bound the joint conditional entropy by the sum of Gaussian bounds with covariances $S_i$. This gives the first log inequality after averaging log determinants. The conversion is $2(b-s)\log2/100=\log(Fu/\lambda_0)$.

For the other inequality rotate each old $U_i$ with first direction $v/\|v\|$. Let $a$ collect all 100 first coordinates and $D_0$ collect all remaining coordinates and **all** new observations. The update can only lose information about $a$ conditional on $D_0$. Thus
$$
h(a\mid D_0,\text{new memory})\ \ge\
h(a,D_0\mid\text{old memory})-h(D_0\mid\text{old memory}).
$$
Here $h(\cdot\mid\cdot)$ denotes differential entropy. The first term on the right is at least the sum of the old unconditional Gaussian entropies and independent innovation entropies, minus the old budget in nats. Bound the second term above by the sum of Gaussian entropies with determinants
$$
\det R_{\rm in}\cdot\delta(\Gamma_i)/\|v\|^2.
$$
Indeed the joint residual matrix before deleting the first coordinate is the shear of $\operatorname{diag}(\Gamma_i,R_{\rm in})$ by $Y'=JU+\eta$. Deleting the first coordinate multiplies the determinant by the corresponding diagonal of its inverse. Bound the left side above by the sum of conditional Gaussian entropies with variances $\|v\|^2/d(S_i)$, by linear regression of each first coordinate on its local complement and observation after centering given new memory. These two factors of $\|v\|$ cancel. This proves the inequality averaged over copies with the separate log terms. Finite information makes these joint and conditional entropies finite whenever the source covariances are nonsingular, as in Section 2.2.

Both $\log\delta(\Gamma)$ and $-\log d(S)$ are concave. For the first, use the log determinant of the deleted covariance above, affine in $\Gamma$. For the second, $1/d(S)=\min_{w^\top z=1}z^\top S z$ is concave and positive. Thus Jensen applies to the separate terms, across time as well as across copies.

For the passage to limiting matrices use a zero start for both the process and any auxiliary statistic. The Kalman parameters converge, and the statistic covariances converge by stability of the auxiliary recursion and convergence of each finite lag covariance. For example the old filtered signal has the same covariance with past observations as the latent state, and the tails of the filter are uniformly small in mean square. All individual residuals on a sufficiently late tail lie in a compact subset of the positive cone. Their upper bound is their unconditional covariance, and the determinant is at least its unconditional determinant times $e^{-2B}$ by the single-variable information bound. Thus changing to limiting parameters in the averages costs $o(1)$ by uniform continuity. The average of old covariances is $TST^\top$ because the one-step index shift loses only endpoints. This proves (17) for any converging subsequence. One can apply the bounds directly to an asymptotically optimal independent learner in (14).

### 7.4 Tangent certificates

Choose a trial matrix $P_0\succ0$, nonnegative multipliers $l_1,l_2$, $\alpha=l_1+l_2>0$, $q=\min(\lambda_0,\alpha)$ and write
$$
\begin{aligned}
\mathcal L(S,u)&=\operatorname{tr}(OSO^\top)+u-l_1 f_1(S,u)-l_2 f_2(S,u),\\
G_*&=\nabla_S\mathcal L(P_0,q),\qquad
\langle X,Y\rangle=\operatorname{tr}(X^\top Y).
\end{aligned}
$$
Every feasible cost per copy is at least
$$
\mathcal L(P_0,q)+\langle G_*,S-P_0\rangle+\alpha\phi(u/q).
\tag{18}
$$
Indeed the matrix part is convex and the scalar difference is $\alpha\phi(u/q)+(q-\alpha)(u/q-1)$. The last term is nonnegative. If $G_*\preceq \tau I$, $\tau\ge0$, we can replace the middle term by $\langle G_*,\Lambda-P_0\rangle-\tau\operatorname{tr}\Lambda$.

For $U=X$ in observation coordinates take $T=O=[K,M]$, $P_0=\Lambda-zz^\top$. The rows below give $z$ (four entries), $l_1,l_2,v_1,v_2$. Use $\tau=10^{-10}$.

```text
20  1.7100709916928 1.0754475561297 1.8338734326908 1.1203755352515 6.9416736190090 6.5684640481519 0.5187982903863 -0.8548966802440
40  2.2672847655584 1.4258740555299 2.4314273010301 1.4854414788158 5.2607936713392 4.9779760676368 0.5187982903871 -0.8548966802435
60  2.4929984978770 1.5678232979799 2.6734818233880 1.6333208036442 4.4458807715063 4.2068863911570 0.5187982903873 -0.8548966802434
```

For reproduction put $\Gamma_0=TP_0T^\top$, $p=(-v_2,v_1)^\top$, $y=P_0^{-1}w$. Then $\delta=p^\top\Gamma_0p+h\det\Gamma_0$ and
$$
G_*=O^\top O-l_1P_0^{-1}
-l_2\left(\frac{yy^\top}{d(P_0)}+
 T^\top\frac{pp^\top+h\,\operatorname{adj}\Gamma_0}{\delta(\Gamma_0)}T\right).
$$
Direct substitution confirms $\tau I-G_*\succ0$. For evaluating the lower bound use $\log x\le x-1$ for the two trial log arguments. Multiply by 100 and subtract the relaxed cost. This gives the first three lower bounds in the table.


### 7.5 A sharper certificate at 80 bits

A lower bound based solely on the two filtered coordinates can leave significant slack. Add to them the two **noiseless signal** coordinates $m$ of the candidate learner. The memory still observes only its noisy version. The resulting four-dimensional statistic keeps track of which part of the old information the learner could carry forward.

Use
$$
\begin{aligned}
t&=-0.45635500171619225,\quad s_0=0.13941294805676788,\quad
a=\frac{(1-t^2,2t)^\top}{1+t^2},\\
W&=\begin{pmatrix}a_1&a_2\\-s_0a_2&s_0a_1\end{pmatrix},\\
G&=\begin{pmatrix}
0.13479043527522144&0.084564735862350401\\
0.05058020975109042&0.029700360566611062
\end{pmatrix}.
\end{aligned}
$$
One singular value of $W$ is exactly one, and the other is $s_0<1$. The bound $\|W^2\|_F<1$ certifies stability. Compute $D,P$ by (16). Put
$$
\Pi=(I+P)^{-1},\quad E=D\Pi,\quad
\alpha=\lambda_0\det(I+P)/F,\quad
C_U=\begin{pmatrix}V&D\\D^\top&P\end{pmatrix}.
$$
Here $0<\alpha<\lambda_0$. Give the scalar group the remaining bits so its per-coordinate filtered error is $\alpha$. This gives the feasible upper bound
$$
100(\lambda_1+\alpha-2c-\operatorname{tr}(ED^\top))
$$
on the gap.

In innovation coordinates use
$$
\Lambda=\operatorname{diag}(C_U,R_{\rm in}),\qquad
T=\begin{pmatrix}A&0&M\\ GA&W&G\end{pmatrix}
=\begin{pmatrix}O\\D_m\end{pmatrix}.
$$
Here $D_m$ denotes the two rows predicting the next signal, so $T\Lambda T^\top=C_U$ and $D_m\Lambda D_m^\top=P$. Use the trial residual
$$
P_0=\Lambda-\Lambda D_m^\top\Pi D_m\Lambda,\qquad
v=\frac{1}{a_2}\begin{pmatrix}-E\\\alpha\Pi+E^\top E\end{pmatrix}e_2 .
$$
No optimality condition is assumed for this choice. Let $d=C_Uv$, $d_m$ its last two entries, $w=(d,-Jd)$, $r=a^\top d_m$. The **test direction** in (17) is now $d$, with covector $v=C_U^{-1}d$. Put
$$
n=v^\top d+(Jd)^\top R_{\rm in}^{-1}Jd+\|d_m\|^2,\quad
n'=n-\|d_m\|^2+\|W d_m\|^2,\qquad
l_2=n/r,\quad l_1=\alpha-l_2 .
$$
Both multipliers are positive. At $(P_0,\alpha)$ the two log arguments are $1,n/n'$. To check, $P_0^{-1}=\Lambda^{-1}+D_m^\top D_m$, $D_m w=Wd_m$ and $(TP_0T^\top)^{-1}=C_U^{-1}+\operatorname{diag}(0_2,I_2)$ by the unit-noise observation formula. Both determinant reductions are $1/\det(I+P)$. The trial objective before the log terms is precisely the feasible cost above, before subtracting the relaxed cost.

Write $A_c=O\Lambda$, $D_c=D_m\Lambda$, $T_c=T\Lambda$ and
$$
z_1=T_c^\top(v+(0,0,d_m^\top)^\top),\qquad z_2=w+D_c^\top Wd_m .
$$
Differentiating (17), or using $d(S^{-1})=-S^{-1}(dS)S^{-1}$, gives
$$
\Lambda G_*\Lambda=A_c^\top A_c-l_1\Lambda-l_2T_c^\top C_U^{-1}T_c
-\alpha D_c^\top D_c+\frac{l_2}{n} z_1z_1^\top-\frac{l_2}{n'} z_2z_2^\top .
$$
The following explicit correction is useful:
$$
h_0=(-50.1232,135.8771)^\top,\quad
C_0=10^{-13}\Lambda^{-1}+4\cdot10^{-9}D_m^\top h_0h_0^\top D_m,\qquad
H_0=\Lambda(C_0-G_*)\Lambda\succ0 .
$$

To see how to use this check, put $\widehat S=\Lambda^{-1/2}S\Lambda^{-1/2}$ and likewise for $P_0$. The matrix part of (18) has the additional lower bound term $l_1\|\widehat S-\widehat P_0\|_F^2/2$. This follows by integration of the second derivative of $-\log\det$ on matrices bounded above by identity, since $\operatorname{tr}(X^{-1}YX^{-1}Y)\ge\|Y\|_F^2$ there for symmetric $Y$. The other matrix term is convex. Split $G_*=(G_*-C_0)+C_0$ in the tangent. For the first part use $S\preceq\Lambda$ and for the second complete the square with this extra term. Consequently the upper bound on total gap minus
$$
100\left[
l_2(n/n'-1)+\operatorname{tr}(\Pi D_m H_0 D_m^\top)
+\frac{\|\Lambda^{1/2}C_0\Lambda^{1/2}\|_F^2}{2l_1}
\right] \tag{19}
$$
is a valid lower bound, still with an additional $100\alpha\phi(u/\alpha)$ available. The squared norm is $6\epsilon^2+2\epsilon\tau z+\tau^2 z^2$ with $\epsilon=10^{-13},\tau=4\cdot10^{-9},z=h_0^\top P h_0$. Substitution gives an upper gap in $(0.0064099048932,0.0064099048933)$ and a subtraction below $3.53\cdot10^{-10}$.

For either 60 or 80 bits let $e$ equal the table width in the gap columns divided by $100\alpha$. We have $q=\alpha$, so $\phi(u/q)\le e$ at the optimum. The log bounds of Section 2.3 give
$$
\left|(b-s)-\big(b-50\log_2(\lambda_0/q)\big)\right|
\le 50(e+\sqrt{2e})/\log2 .
$$
This proves the allocation intervals. For 80 bits the center is in $(62.14188954,62.14188955)$.

**Arithmetic details.** The displayed decimals in the witness matrices and directions are exact rationals. Here is a reproducible interval procedure for the numerical inequalities, which are separate from the Lean declarations.

1. Round both ways at multiples of $10^{-112}$ after each elementary operation, using integer endpoint products and reciprocal bounds. Enclose positive roots by adjacent grid points using integer powers. Compute $\log x$ for $x\ge1$ with $z=(x-1)/(x+1)$, summing $2z^{2j+1}/(2j+1)$ for $0\le j<112$ and adding the interval $[0,2z^{225}/(225(1-z^2))]$. Use reciprocals for $x<1$.
2. Start the pair Kalman iteration at $I$. Take 136 iterates, replacing each entry by its rounded midpoint after each iteration and symmetrizing the final off-diagonal. The center is positive definite. On positive semidefinite inputs the map has Frobenius Lipschitz constant at most $\|A\|_F^2/4<1/2$ by the inverse-difference identity. Expand each entry by twice the sum of absolute residual bounds. The scalar $M$ is the positive root of $a^2 M^2+(2-a^2)M-1=0$ for $a=0.95$. Orient the top pair eigenvector along $(\lambda_1-V_{22},V_{12})$ and rotate it counterclockwise by 90 degrees for the second column.
3. Use interval elimination in natural order, dividing each pivot row and eliminating all other rows. For (16) solve first for $D$, then for $P$ in row-major order. Check positive pivots for each symmetric positive definiteness test, including $P_0$ in Section 7.4, $C_U$ and $H_0$ in Section 7.5. In Section 7.2 the tabulated matrices have $I-WW^\top\succ0$ and $\|W^2\|_F<1$. The final unit-singular-value witness uses the exact parametrization instead. No eigenvalue tolerance or optimization solver is needed.


## 8. Active learning and control

[Section 8 of the paper](https://arxiv.org/pdf/2507.21479v1#page=21) asks for a control extension. One must specify the history being charged. We take
$$
H_t=(Y_1,A_1,Y_2,\ldots,A_{t-1},Y_t).
$$
The agent chooses $A_t$ using $S_t$, then updates from $(S_t,A_t,Y_{t+1})$. It pays $I(S_t;H_t)\le B$ before acting. Actions can change the latent transition, the observation law, or both. Rewards seen by the agent are included in observations. There is no private memory outside $S_t$, and the update can use the executed action. The following applies also to unknown parameters carried as part of the hidden state.

### 8.1 Exact posterior optimization and attainment

For a history $h$ and action $a$, let $c_t(h,a)$ be the expected stage cost and $p_t(dy\mid h,a)$ the next predictive law, both under the environment filter. The filter is independent of the agent's unobserved randomization, given the full history. To see this, start with independence before any actions. Conditional on past history, drawing an action using the memory still leaves the environment state independent of the private variables given the action. Propagating the environment with this action and conditioning on its next observation preserves conditional independence. The private update then preserves it as well. Equivalently the policy likelihood at fixed history factors out of the environmental posterior.

**Theorem 9.** The finite-horizon active problem and its infinite discounted version have the following exact formulation. Use the posterior marginal $\mu_t$, compression coupling $\pi_t$ and martingale equalities from (6), now on the active histories. Add an occupation law $\xi_t(db,da)$ with first marginal $\mu_t$. Starting with the first observation as before, require
$$
\begin{aligned}
(\pi_{t+1})_1&=\int\mathcal K_t(b,a)\,\xi_t(db,da),\\
\bar b_t&=\int b\,\mu_t(db),\qquad
\int{\rm KL}(b\Vert\bar b_t)\,\mu_t(db)\le B.
\end{aligned}
\tag{20}
$$
Here $\mathcal K_t(b,a)$ appends the given action and new observation to the history. It samples $y$ from $\int p_t(dy\mid h,a)b(dh)$ and returns the corresponding Bayesian reweighting of $b$, with $(a,y)$ appended. Minimize the sum, with the chosen positive discount weights, of
$$
\int\!\!\int c_t(h,a)b(dh)\,\xi_t(db,da).
$$
The barycenters are now **endogenous**. At fixed proposed history marginals, adding those marginal equalities gives linear programs. The overall optimization need not be convex.

The formulation attains its infimum for finite POMDPs with bounded costs. It also does so, when the value is finite, for finite-dimensional linear Gaussian systems with affine control, continuous linear sensing matrices depending on the action, independent nonsingular Gaussian observation noises with a common positive covariance lower bound, and continuous nonnegative quadratic state and action costs coercive in the action (a positive multiple of squared action norm suffices as a lower bound). Use closed Euclidean action sets and positive discount weights summable for the discounted problem. The exact flow interpretation extends to long-run average cost using the corresponding limsup objective, without an attainment claim in that generality.

**Proof.** For a given learner take the law of the current history posterior together with the action. Given a memory and its chosen action, the earlier history posterior is unchanged. Thus the pre-update posterior has precisely the law in (20). The chain of conditional expectations proves the martingale constraint. Conversely use the disintegration of $\xi_t$ to choose an action at a given posterior and of $\pi_{t+1}$ to compress the observation update. The conditional history law is the stored posterior by induction exactly as in Theorem 3. The charge and cost follow, including for one infinite sequence of kernels.

For finite alphabets the predictive posterior-law kernel is continuous, including at a zero-probability observation because the weight of its summand tends to zero. The relevant spaces of probability laws are compact. For the Gaussian model the history filter has continuous means and covariances by the controlled Kalman formulas. The update kernel is weakly continuous by the density argument of Theorem 3, also for converging actions. Its likelihood is uniformly bounded at fixed observation, and the predictive densities converge in $L^1$. An origin-independent affine term can be handled by translation. For each fixed time, costs bounded along a minimizing sequence give tightness of action marginals by coercivity. Predictive continuity and induction give tightness of histories. Indeed on a compact set of histories and actions the predictive laws form a compact family, and the input is in such a compact set with uniformly high probability. Tight barycenters imply tight posterior laws as in Section 3. Hence all occupation and coupling laws are tight at each fixed time.

Pass to a subsequence, diagonally for countably many times. The barycenter map is weakly continuous, and the information integral is lower semicontinuous. In detail it equals the KL of the law $\mu_t(db)b(dh)$ relative to $\mu_t(db)\bar b_t(dh)$. Both measures depend weakly continuously on $\mu_t$, by testing bounded continuous functions, and joint KL is lower semicontinuous. Costs pass by lower semicontinuity of the nonnegative conditional stage costs and then by finite partial sums. Bounded finite-alphabet costs can be made nonnegative by shifts. All equalities are closed by the same test-function argument as before.

### 8.2 A finite algorithm with a correction for information leaked by actions

For a finite POMDP of horizon $T$, let costs lie in $[0,C]$ after scaling, let $N\ge2$ bound all history alphabet sizes and $A_0$ bound action counts. Assume common action availability. At $B=0$ the action is independent of the full history at every step. Its law is therefore equivalent for cost to open-loop independent actions, and a deterministic action sequence attains the minimum. For $B>0$, use posterior bins as in Section 4 with $M_s=(J+1)^N$ labels, and enumerate stochastic action and memory tables with denominator $G$. Put
$$
d=T(N/J+(A_0+M_s)/G)\le1/2,\qquad
r=2h_2(d)+2d\log N .
$$
There is a grid policy with raw cost at most the optimum plus $CTd$ and each charge at most $B+r$.

Indeed resample old memory given a bin, choose the action and pass the observation to the old update before binning again. This is realizable by two tables. Use the action marginal given the bin and for the next table mix old memories according to their law given **bin and sampled action** in the resampling, applying the update at the supplied observation. This simulates the resampling experiment because that private draw is independent of the actual history before the action. Under the original bin law the replacement changes the joint law of history and old memory by at most $N/J$. The environment kernel given history and action is fixed. Propagating in total variation and rounding both tables gives the bound $d$ through every stage including its action. The same comparison before the action controls information by the finite-history continuity bound, since binning the original memory could only decrease information.

An independent initial switch to a fallback policy could disclose the switch through actions. Instead use the following repair on any enumerated policy. Let $r'$ be the positive part of its maximum information minus $B$, and put $p_0=0$. When still running, **after** receiving observation $t$ and before acting, switch permanently to a single fallback memory with probability
$$
z_t=\min\left(1,\frac{r'+H(p_{t-1})}{B+r'}\right),\qquad
p_t=p_{t-1}+(1-p_{t-1})z_t,\qquad H(p)=h_2(\min(p,1/2)).
$$
Use fixed fallback actions. The switch coins are independent, and conditional on no earlier switch the history and pre-switch memory have their original joint law. Charging the earlier failure indicator costs at most $H(p_{t-1})$. The current independent erasure leaves at most $(1-z_t)(B+r')$ conditional information on survival up to this step. If $z_t<1$ these bounds sum to $B$, and at $z_t=1$ memory is constant. The expected cost rises by at most $CTp_T$ by coupling.

Write $p_T(r)$ for this recursion at the uniform error $r$. It is nondecreasing in the argument by clipping and induction, and tends to zero at zero for fixed $B,T$. If $U$ is the least actual cost of the repaired enumerated policies then the optimum lies in
$$
[\,U-CT(d+p_T(r)),\ U\,].
$$
All input finite laws can be evaluated directly. This yields convergent finite computations as $J$ and then $G$ are chosen so $d\to0$. For discounted bounded costs, a fixed constant-memory tail supplies the usual discounted truncation bound. Thus action-dependent information gathering is covered even when a static rate split is not meaningful.


### 8.3 Exact vector control without an action penalty

Here is a continuous control problem in which one can go beyond the flow characterization. Let
$$
x_{t+1}=Ax_t+u_t+\omega_t,\qquad Q=\operatorname{Cov}\omega_t\succ0,
$$
with independent Gaussian process noises, independent centered nonsingular Gaussian $x_1$, full observation $Y_t=x_t$, and action $u_t$ in the full state space. Charge the history including past actions as above. Minimize the limsup average of $\mathbb E[x_t^\top Lx_t]$ with $L\succ0$. There is no action cost. Rates in the remainder are in nats.

The information benchmark is closely related to [Tanaka, Mohajerin Esfahani and Mitter, Sections V–VII](https://arxiv.org/pdf/1510.04214), who study minimum directed information in LQG control and the unstable-eigenvalue law. Their rate charges information **conditional** on earlier actions. Here the whole memory must fit the unconditional budget at each time. We show why the same matrix program can be attained for the present unpenalized plant, and why even a scalar action cost can make the two problems strictly different.

**Theorem 10.** The value is the following convex optimization, with empty feasible set meaning infinite cost:
$$
\min_{D\succ0}\operatorname{tr}(LP),\qquad
P=ADA^\top+Q,\quad D\preceq P,\quad
f(D)=\log\det P-\log\det D\le 2B. \tag{21}
$$
When finite, the minimum is attained and a time-dependent memoryless Gaussian sensor and controller achieve it. The same value holds for the individual limsup. The argument also gives the sharp threshold for bounded second moments when the observation is corrupted by nonsingular additive independent Gaussian noise with constant covariance, even for arbitrary nonlinear controllers.

**Converse.** Write $u^t=(u_1,\ldots,u_t)$ and $D_t=\mathbb E\operatorname{Cov}(x_t\mid u^t)$. Before acting, the corresponding averaged conditional covariance is $P_t=AD_{t-1}A^\top+Q$ for $t>1$, with $P_1=\operatorname{Cov}x_1$. Thus $D_t\preceq P_t$. By causality, given full history $H_t$ the action is independent of $x_t$ even with noisy observations. Then
$$
I(x_t;u_t\mid u^{t-1})\le I(H_t;u_t\mid u^{t-1})
=I(H_t;u_t)-I(u^{t-1};u_t)\le B .
$$
We need consider only finite second moments. The process noise supplies positive conditional entropy before the action, and the information bound keeps conditional entropy finite after it, in particular $D_t\succ0$.

Compare $x_t$ given the actions through $t$ with a Gaussian of the same conditional mean and common covariance $D_t$. Apply the next transition including the known action to both laws. KL contraction gives
$$
h(x_{t+1}\mid u^t)-h(x_t\mid u^t)\ge\tfrac12 f(D_t).
$$
This is the difference of two Gaussian entropy deficits, whose covariance terms are exact after averaging over the actions. Telescoping gives
$$
\sum_{t<T} f(D_t)\le 2(T-1)B+\log\det P_T-\log\det P_1 .
$$
Along horizons with bounded average costs through $T$, the last positive contribution is at most $O(\log T)$ since $\operatorname{tr}P_T=O(T)$. Convexity of $f$ follows by differentiating twice. For direction $E=E^\top$, its Hessian quadratic form is
$$
\|D^{-1/2}ED^{-1/2}\|_F^2-\|P^{-1/2}AEA^\top P^{-1/2}\|_F^2\ge0
$$
since $P^{-1/2}AD^{1/2}$ is a contraction. Average $D_t$ through $T-1$ and pass to a convergent subsequence. Jensen and $P\succeq Q$ keep the limit positive definite. Summing $D_t\preceq P_t$ gives the limiting constraint $D\preceq P$ because the endpoint correction is at most $P_1/(T-1)$. The average of $P_2,\ldots,P_T$ is exactly $A\bar D A^\top+Q$ and gives the cost lower bound. The same compactness argument on cost sublevel sets proves attainment in (21).

**Achievability.** Given a feasible pair, take $H^\top H=D^{-1}-P^{-1}$. Suppose the unconditional covariance of $x_t$ is bounded by $\rho_t P$ for $\rho_t\ge1$, choosing an initial finite bound. Use only
$$
S_t=Hx_t+\sqrt{\rho_t}\,\zeta_t,\qquad u_t=-A\,\mathbb E[x_t\mid S_t],
$$
with fresh independent standard Gaussian noise. The states are centered Gaussian. The information about **all** of $H_t$ equals that about $x_t$ and is at most $\frac12\log\det(I+HPH^\top)=f(D)/2$. Posterior covariance is at most $\rho_t D$ by inverse order. Hence the next covariance is at most $\rho_t P-(\rho_t-1)Q$. Take $0<\epsilon\le1$ with $Q\succeq\epsilon P$ and use $\rho_{t+1}=1+(1-\epsilon)(\rho_t-1)$. This proves both upper bounds. Cancellation of the predicted state is what makes a memoryless realization possible.

**Threshold.** If $A$ is Schur stable, zero memory and zero control suffice for bounded second moments. Otherwise the threshold under full or additive noisy observation is precisely
$$
B>\sum_{|\lambda_i(A)|\ge1}\log|\lambda_i(A)|. \tag{22}
$$
For necessity take a real invariant block decomposition separating the eigenvalues of modulus at least one, and change coordinates by similarity. The matrix inequality and determinant ratio use congruence. Projection onto the nondecaying block gives
$$
\det P/\det D\ \ge\ \det P_{uu}/\det D_{uu}\ >\ \det(A_u)^2.
$$
The first inequality follows from Schur-complement monotonicity for $P\succeq D$ (minimize the quadratic form over the projected coordinates). The second uses positive process noise in the nonempty block.

For sufficiency, for $\gamma>0$ iterate $P\mapsto A(P^{-1}+\gamma I)^{-1}A^\top+Q$ from $Q$. This increasing iteration is bounded above by $\gamma^{-1}AA^\top+Q$ and converges. The fixed point and $D=(P^{-1}+\gamma I)^{-1}$ satisfy the order conditions. Along a subsequence as $\gamma\downarrow0$, $\gamma P\to Z\succeq0$ and
$$
Z=AZ(I+Z)^{-1}A^\top,\qquad f(D)=\log\det(I+\gamma P).
$$
The range of $Z$ is carried onto itself by $A$. On this range, with restriction $A_0$, taking determinants gives $\det(I+Z)=\det(A_0)^2$ (empty determinant one). Every eigenvalue of $A_0$ has modulus greater than one since $A_0^{-1}Z A_0^{-\top}=Z(I+Z)^{-1}\prec Z$ there. Thus the limit charge is at most the sum in (22). This proves feasibility under the strict inequality.

For $Y_t=x_t+\nu_t$ with covariance $R$ for the observation noise, choose the same feasible matrices. Fix $\rho$ large so $\operatorname{Cov}Y_1\preceq\rho P$. Apply the channel to $Y_t$ with this constant $\rho$, cancelling $A\mathbb E[Y_t\mid S_t]$. If $\operatorname{Cov}Y_t\preceq\rho P$, the information bound still holds. By the quadratic inequality for a difference of two vectors, the next observation covariance is at most
$$
(1+\delta)\rho ADA^\top+(1+1/\delta)ARA^\top+Q+R .
$$
Choose $\delta>0$ small enough that $P-(1+\delta)ADA^\top\succ0$, then increase $\rho$ to close the induction. This establishes bounded second moments, without an exact noisy-observation cost claim.


### 8.4 A strict price for retaining action information

Take a scalar, fully observed plant with $A=a\ne0$, $Q>0$ and $0<B<\infty$, with $a^2e^{-2B}<1$. The cost is now $x_t^2+r u_t^2$ for $r>0$. Compare to a relaxation that allows the controller all past states and actions and requires only
$$
I(x^t;u_t\mid u^{t-1})\le B
$$
at each time. Every retained-memory policy meets this requirement by the chain rule. Define
$$
z=e^{-2B},\qquad D=\frac{zQ}{1-a^2z},\qquad
p=1+\frac{a^2pr}{p+r},\qquad k=\frac{ap}{p+r},
$$
where the Riccati equation uses its unique positive root.

**Theorem 11.** The relaxed infimum of limsup average costs is
$$
J_{\rm dir}=pQ+(p+r)k^2D. \tag{23}
$$
The retained-memory infimum is finite and **strictly larger**. This is a separation of values over unrestricted controllers, including limiting sequences. At $r=0$ the two values coincide.

**Proof.** Let $m_t=\mathbb E[x_t\mid u^t]$, $e_t=x_t-m_t$, $d_t=\mathbb E e_t^2$. Let $n_t$ denote conditional entropy power after the action, that is $\exp(2h(x_t\mid u^t))/(2\pi e)$, and $q_t$ the corresponding quantity before the action. Set $b_t'=I(u^{t-1};u_t)$. For the retained problem,
$$
d_t\ge n_t\ge zq_t e^{2b'_t},\qquad q_{t+1}\ge a^2 n_t+Q .
$$
The first line uses maximum entropy and the earlier action information subtraction. The second inequality on the next prior follows from the entropy power inequality conditional on each action history followed by Jensen for $s\mapsto\log(a^2e^s+Q)$. The same bounds with $b'_t$ replaced by zero hold in the relaxation. Thus $d_t\ge n_t\ge D_t^0$ where $D_1^0=z\operatorname{Var}x_1$ and $D_{t+1}^0=z(a^2D_t^0+Q)$ converge to $D$.

Completing the square gives exactly
$$
\begin{aligned}
\mathbb E[x_t^2+r u_t^2]
&=pQ+p(\mathbb E x_t^2-\mathbb E x_{t+1}^2)\\
&\quad+(p+r)\big(\mathbb E(u_t+k m_t)^2+k^2d_t\big).
\end{aligned}
$$
For a finite limsup average, take arbitrarily long horizons $T$ with $\mathbb E x_{T+1}^2$ bounded by twice a fixed upper bound on late averages. Such horizons exist by averaging. Summation proves the lower bound (23).

For equality in the relaxation, condition on previous actions. Maintain a Gaussian prior of mean $\mu$ and variance $P_t^0=D_t^0/z$. Draw
$$
m_t=\mu+(1-z)(x_t-\mu)+\xi_t,\quad
\operatorname{Var}\xi_t=z(1-z)P_t^0,\quad u_t=-k m_t
$$
with fresh independent Gaussian $\xi_t$. The action reveals $m_t$, the posterior mean, to the controller with access to past actions. The conditional rate is $B$ and the residual variance $D_t^0$. The next prior has mean $(a-k)m_t$ and variance $a^2 D_t^0+Q$. Since $(a-k)^2<1$ by $p=1+rk^2+(a-k)^2p$, the second moments stay bounded. This proves attainment.

For strictness, suppose there were a sequence of retained learners with limsup averages tending to (23). For each choose arbitrarily long horizons as in the lower bound, with one common bound on terminal second moments and average cost at most (23) plus an error tending to zero. Along this sequence the time averages of both
$$
\mathbb E(u_t+k m_t)^2,\qquad d_t-D_t^0
$$
tend to zero, by the exact identity and nonnegativity. Choose a late triple $t-1,t,t+1$ in each such horizon on which all six quantities tend to zero and all state and action second moments stay bounded. Indeed on the middle half of each horizon the fraction failing a vanishing threshold for these errors tends to zero by Markov's inequality, while a sufficiently large constant second-moment cutoff excludes less than half the indices. On these triples $n_i,d_i\to D>0$ and $b_i'\to0$ since $n_i\ge e^{2b_i'}D_i^0$.

Pass to a joint weak limit of the triples of states, actions, errors and means, including the intervening process noises. Tightness follows from the second-moment bounds. In this limit $u_i=-km_i$ and consecutive actions are independent, by the vanishing mutual informations and Pinsker's inequality. Moreover
$$
\mathbb E\,{\rm KL}(P_{e_i\mid u^i}\Vert N(0,d_i))=\tfrac12\log(d_i/n_i)\longrightarrow0.
$$
Consequently $e_i$ has law $N(0,D)$ independent of the triple's actions up to $i$. Independence of each process noise from the past also passes to the limit. These assertions concern joint laws and do not require convergence of second moments. The linear identities for state evolution survive.

In the limiting triple, condition on $m_t$. Independence of the consecutive actions implies the conditional mean of $m_{t+1}$ is constant. The identities
$$
m_{t+1}+e_{t+1}=(a-k)m_t+a e_t+\omega_t
$$
give that this same mean is $(a-k)m_t$. Since $a-k\ne0$, $m_t$ is constant. Thus $x_t=m_t+e_t$ has variance $D$ in the limit. But $x_t=(a-k)m_{t-1}+a e_{t-1}+\omega_{t-1}$ has variance at least $a^2D+Q=D/z>D$, a contradiction. Finiteness is supplied by the stabilizing controller of Theorem 10, whose action has bounded second moments. At zero action penalty (21) reduces to the scalar value $Q/(1-a^2z)$, also obtained by (23) with $p=1,k=a$.

**Why the history convention matters.** If only exogenous environment noises and initial state are charged, a different answer is possible even for stability. Use $Y_t=x_t+\nu_t$, $S_t=Y_t+\zeta_t$ with independent private Gaussian variance $\tau^2$, and $u_t=-aS_t$. Then $x_{t+1}=\omega_t-a(\nu_t+\zeta_t)$ has bounded variance for every fixed finite $\tau$. For $t>1$ the part of $S_t$ independent of all environment noises has variance $(1+a^2)\tau^2$, and the exogenous part has uniformly bounded variance independent of $\tau$. The analogous private variance at time one is $\tau^2$. The information about the exogenous stream therefore tends uniformly to zero with $1/\tau$. For $|a|>1$ this differs from (22). Recording actions in the history prevents that conclusion.

The active results give an exact decision problem and several solved control regimes. They leave open a closed formula for the positive-action-cost retained optimum and an efficient solution for large, general partially observed control systems.
