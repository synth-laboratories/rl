# When one least-squares fit primes the next

The first fit gives the correct variable a much higher score than almost any irrelevant one. That does not make the second fit sparse. Thousands of individually weak variables can still interpolate a substantial part of the signal. For independent signs or standard Gaussians the balance for one target coordinate occurs at $t^2\asymp d$ past examples. A second fit with a fixed positive ridge penalty moves it to $t^3\asymp d^2$.

This paper proposes a negative answer for the two least-squares fits in the question. It also asks how much can be saved while keeping the order in which the first fit ranks the features. A simple threshold followed by least squares attains logarithmic expected loss. We give its sharp leading constant at every fixed sparse target, including for discrete sign inputs. In the Gaussian coordinate case we calculate the optimal loss through the additive constant and show what happens when the priming power grows with dimension.

## 1. Question, models and main results

[Warmuth and Amid, §2 and Figure 1](https://proceedings.mlr.press/v195/warmuth23a/warmuth23a.pdf#page=2) pose broad questions about competitive and optimal priming. The third rule in §2 uses the minimum-norm solution twice. The note also suggests powering the factors. It describes an outer ridge in the noisy discussion. Its figure averages three sign features and plots error on the whole data matrix. Here we study the online error on a fresh observation after each prefix. The specific logarithmic claim and Gaussian variant are the catalogue formulations. The note emphasizes worst-case regret.

[Xu, Fu, Zhang and Tao](https://arxiv.org/pdf/2608.17573#page=2) already give the adversarial lower bound, even with clipping, and optimal results for other priming classes. [Their §7](https://arxiv.org/pdf/2608.17573#page=12) credits [512 Lab](https://doi.org/10.5281/zenodo.25391101) with the entropy construction and further bounds for individual rules. Our description of that work relies on their account. [Their Theorem E.2 and Corollary Q.7](https://arxiv.org/pdf/2608.17573#page=66) already give a clipped lower bound against adaptive outer ridge for powers at least one. On their paired Hadamard design the query signs are independent, but every query is followed by its negative. The question here is what happens when all rows and all entries are independent. Ordering by absolute minimum-norm coefficients is familiar from [high-dimensional least-squares projection screening](https://arxiv.org/pdf/1506.01782). We take this ordering as given and optimize the second fit subject to it. [Fletcher, Rangan and Goyal](https://arxiv.org/pdf/0804.1839#page=5) study support detection by maximum correlation. Here the objective charges the error on every prefix and allows arbitrary refits of the dual form below. [Kaushik and coauthors](https://arxiv.org/pdf/2406.02769#page=4) analyze a related reweighting method with sample splitting. Reusing the observations requires controlling the random direction inside the weighted covariance in §3.

### Sampling and loss

Rows are independent and have independent entries, either all standard normal or all uniform signs. The sign case is bounded as in the question. The Gaussian case is isotropic and unbounded. The same noiseless parameter $\theta$ is used throughout. Its $k\ge1$ nonzero entries on $S$ are fixed as $d$ increases, with $\|\theta\|_1\le1$. Write $\rho=\|\theta\|_2$, $a=\theta_S/\rho$, $L=\log d$, with natural logarithms. Transpose is denoted by a prime. At history length $t$ let $X=[x_1,\ldots,x_d]$ have the past rows, $y=X\theta$, and

$$
w=X^\dagger y=P\theta,\qquad P=X^\dagger X.
$$

The dagger denotes the Moore–Penrose inverse. Choose nonnegative scales $s_j$, put $D=\operatorname{diag}(s)$, and predict with the effective coefficient $\beta=Dv$. The second fit minimizes

$$
\|XDv-y\|^2+\lambda\|v\|^2
$$

with minimum Euclidean norm at $\lambda=0$. The penalty uses the **sum** of squared errors. Both fits use exactly the same observations. Changing the signs of the scales leaves the predictor unchanged. We predict zero on the empty history. All choices precede the new row. Conditional on the history and any fitting randomness, the expected square loss, hence expected regret against the noiseless target, is $R_t=\|\beta-\theta\|^2$. Write $\mathcal R_T=\sum_{0\le t<T}\mathbb E R_t$, allowing $T=\infty$. Predictions are raw linear predictions except where we state a clipped result for signs.

### Theorem 1. Fixed powers

Take $s_j=|w_j|^p$ with fixed $p>0$. Let $0\le\lambda=\lambda_d\le C$ be deterministic. Set

$$
N=d^{1/(p+1)},\quad M=(\lambda d^{2p})^{1/(2p+1)},\quad
A=\max(N,M).
$$

For a standard normal $G$ put $s_p=\mathbb E|G|^{2p}$, $h_p=\mathbb E|G|^{2p+2}=(2p+1)s_p$. Suppose $N/A\to u$ and $M/A\to v$. For $x>0$ put

$$
Q=(u/x)^{p+1},\quad \mu=\rho^{-2p}(v/x)^{2p+1},\quad
J=\operatorname{diag}(|a_i|^{2p}),\quad
F=J+\mu I+Q[s_p I+(h_p-s_p)aa'].
$$

At $t/A\to x$ the random conditional risk tends in probability to

$$
f(x)=\rho^2\|a-JF^{-1}a\|^2.
\tag{1}
$$

For $0<p\le1$, and also for **every** fixed $p>0$ when $k=1$, this convergence is in mean and, whenever $T/A\to z\in[0,\infty]$,

$$
\frac{\mathcal R_T}{A}\longrightarrow\int_0^z f(x)\,dx .
\tag{2}
$$

Realized cumulative square loss divided by $A$ has the same limit in mean absolute error. For other fixed powers and supports, (1) still gives the right side of (2) as a lower bound on the liminf of expected loss divided by $A$.

For equal magnitudes on $S$,

$$
f(x)=\rho^2\left(\frac{h_p Q+\mu}{k^{-p}+h_p Q+\mu}\right)^2.
\tag{3}
$$

For a unit coordinate and $p=1$, the total at zero penalty is asymptotic to $(\pi\sqrt3/4)\sqrt d$. Indeed $h_1=3$ and $\int_0^\infty(1+r^2)^{-2}\,dr=\pi/4$. The scale for a constant positive penalty is $d^{2/3}$. At $\lambda\asymp d^{-1/2}$ both terms matter. On the three-feature average in Figure 1 the zero-penalty limiting curve at $t/\sqrt d\to x$ is $(1/3)(9/(9+x^2))^2$. Squaring the factors still costs at least order $d^{1/3}$ on this target.

**Clipping and adaptation.** With independent signs the cumulative statements (2), including convergence of the realized loss in mean absolute error, also hold after clipping to $[-1,1]$ in the same range of $p$ and $k$. In the remaining cases the same expected lower bound holds. For a unit coordinate on signs, the curve gives a lower bound even if the learner can choose any penalty at or above $\lambda_d$ after each history. Specifically, write $C_n$ for its realized cumulative clipped loss. Then
$$
\mathbb E\sup_{n\ge0}\left(\int_0^{n/A} f(x)\,dx-C_n/A\right)_+\longrightarrow0.
$$
At the deterministic floor itself one can replace the positive part by absolute value. These statements are uniform over nonanticipating choices of penalties in the sense that the bounds on expectations are independent of the procedure. Thus at a unit target even a penalty tuned adaptively cannot improve the leading curve on sign data.

The finite argument in §2 gives an independent proof for the original power. It gives a lower bound even for clipped predictions on independent signs. A nonnegative ridge parameter chosen anew from the history cannot remove the expected lower bound for a unit coordinate at zero penalty. This follows from signal bias alone in §2. In particular the bounded random design already disproves a uniform $O(k\log d)$ guarantee. A single history length proportional to $A$ can also retain a constant test error. The present results concern fixed parameter vectors and noiseless labels.

### Theorem 2. Optimal refitting under an order constraint

Require only that $|w_i|\ge|w_j|$ implies $s_i\ge s_j$. Equal scores get equal scales. The choices can use the entire past. The lower bound even allows any predictor of the form

$$
\beta_j=s_j^2 x_j'\alpha
\tag{4}
$$

for a common history-dependent vector $\alpha$. This includes the minimum-norm and ridge refits by the singular value decomposition.

Write $Y$ for a single label. Define the rate function on $b\ge0$ by

$$
I(b)=\begin{cases}
 b^2/(2\rho^2)&\text{for Gaussians},\\
 \sup_{r\ge0}\{rb-\mathbb E\log\cosh(rY)\}&\text{for signs}.
\end{cases}
$$

Put $\tau_i=1/I(|\theta_i|)$ for $i\in S$. These are finite and positive. For $T/L\to z\in[0,\infty]$, every such procedure satisfies

$$
\liminf_{d\to\infty}\frac{\mathcal R_T}{L}
\ \ge\ \sum_{i\in S}\theta_i^2\min(z,\tau_i).
\tag{5}
$$

A single rule given any fixed upper bound $k_0\ge k$ attains the right side as a limit. Take the $(k_0+1)$st largest absolute score $q$ and keep the coordinates

$$
B=\{j: |w_j|>q+\min(t,d)^{3/4}/d\}.
\tag{6}
$$

Use scale one on $B$ and zero elsewhere. Use all zeros if $B$ is empty or if $X_B'X_B/t$ has an eigenvalue outside $[1/2,2]$. Also use all zeros if the ordinary refit on $B$ would have norm greater than two. This last check uses the candidate linear solution on observed data. Equivalently compute the gated second fit directly. All guards are common to the selected set. Use zero penalty.

Thus the leading total in the Gaussian model is $2k\rho^2\log d$, depending on the target through its support size and squared length. In the sign model it is at most this large since $\log\cosh r\le r^2/2$. A unit sign coordinate costs $\log d/\log 2$ to first order. For the three-sign average the rate at $1/3$ is the maximum over $r\ge0$ of

$$
r/3-\tfrac14\log\cosh r-\tfrac34\log\cosh(r/3).
$$

The optimizer solves $\tanh r+\tanh(r/3)=4/3$ by differentiation. This gives $r\approx1.426$, $I(1/3)\approx0.19637$ and leading cumulative loss about $1.69746\log d$ under the cutoff rule, compared with $2\log d$ for the corresponding Gaussian average.

These are pointwise asymptotics for fixed nonzero coefficients. They do not assert a uniform error term as a coefficient vanishes or $k$ grows. The order condition matters. For example, on a noiseless Gaussian unit-coordinate problem an unrestricted learner can usually identify the target from the first pair.

### Theorem 3. Finer laws for one Gaussian coordinate

For unknown target $\pm e_j$ take the infimum over order-preserving refits of the worst expected loss over those targets. Denote it by $V_T$. The larger class (4) gives exactly the same value. For $x_d=2L-3\log L-\log(4\pi)$, uniformly over all horizons,

$$
V_T=\sum_{0\le t<T}\Pr\{\chi_t^2\le x_d\}+o(1),\qquad
V_\infty=2L-3\log L+\tfrac32-\log(4\pi)+o(1).
\tag{7}
$$

Here $\chi_0^2=0$. For the simpler family of pure powers, take $p=cL$, $0<c<1$ fixed, and no ridge. Then

$$
\mathcal R_\infty\sim 2c\exp(1/c-1)L.
\tag{8}
$$

Consequently the infimum of the total over single powers, allowed to depend on dimension, is asymptotic to $2L$. No claim of the lower order terms in (7) is made for pure powers.

The proofs follow. Sections 2–4 study the fixed-power transition, §§5–6 establish the order result, and §§7–8 give the Gaussian refinements. Throughout, the notation $C,c$ in estimates denotes positive constants that can change between occurrences. Constants may depend on the fixed target and power, and on a fixed tail exponent in probability estimates.

## 2. Algebra of the second fit

For $t>0$ normalize by $b=(\rho t/d)^{2p}$. Let $V=X_S/\sqrt t$, $g_j=s_j^2/b$ and $J_t=\operatorname{diag}(g_i:i\in S)$. Write

$$
B_0=\sum_{j\notin S}g_jx_jx_j'/t+\lambda I/(tb),\qquad
K=VJ_tV'+B_0,\qquad H=V'K^{-1}V.
$$

First work with $\lambda>0$ and all signal scales positive. Inverse formulas below extend by a limit from positive penalties wherever used at zero. In particular $V'K^{-1}V$ has a finite limit since $K\succeq VJ_tV'$. The ridge normal equations give

$$
\beta_S=J_tH\theta_S,\qquad
\beta_j=g_j x_j'K^{-1}V\theta_S/\sqrt t\quad (j\notin S).
$$

Consequently

$$
\|\beta_{S^c}\|^2\le(\max_{j\notin S}g_j)
\theta_S'(H-HJ_tH)\theta_S .
\tag{9}
$$

Indeed one power of $g_j$ is bounded by the maximum, and the remaining sum is bounded by $B_0=K-VJ_tV'$.

If $U'V=I$, the variational formula for an inverse, with test vectors restricted to the columns of $U$, gives

$$
(J_t+U'B_0 U)^{-1}\preceq H\preceq J_t^{-1}.
\tag{10}
$$

For the upper bound, maximize $2z'V'h-h'Kh$ over $h$ after dropping $B_0$. For the lower bound take $h=Ur$ and optimize over $r$. When the entries of $J_t$ are bounded above and away from zero, (9)–(10) imply, with $E=\min(1,\|U'B_0U\|)$,

$$
\|\theta_S-\beta_S\|\le C E,\qquad
\|\beta_{S^c}\|^2\le C E\max_{j\notin S}g_j .
\tag{11}
$$

This uses the resolvent identity and $H-HJ_tH=H(I-J_tH)$.

**Coordinate bias.** [Xu et al., Theorem 3](https://arxiv.org/pdf/2608.17573#page=4) give the zero-penalty identity when the nuisance columns interpolate. In this case their minimum squared nuisance norm is the reciprocal of $D_*$ below, by the minimum-norm formula. [Their Lemmas Q.1 and Q.2](https://arxiv.org/pdf/2608.17573#page=61) give the ridge identity and monotonicity as well. For a nonzero target column and positive penalty, $D_*$ in (12) is $1/q_\lambda$ in their notation. We give a variational derivation that also handles a singular matrix at the endpoint. [Warmuth, Kotłowski, Jones and Amid, Appendix D.4](https://mwarmuth.bitbucket.io/pubs/C122.pdf#page=35) analyze a tuned primed ridge in a noisy batch model. For $\theta=e_1$ let $a_0=P_{11}$, which is positive if $x_1\ne0$. The first effective coefficient $z=\beta_1$ lies in $[0,1]$ and is nonincreasing in $\lambda$ by the inverse order in $H$. More explicitly we have

$$
D_*=\min_{\alpha:x_1'\alpha=1}
\left(\sum_{j>1}|w_j|^{2p}(x_j'\alpha)^2+\lambda\|\alpha\|^2\right),
\quad
1-z=\frac{D_*}{D_*+a_0^{2p}}.
\tag{12}
$$

The identity follows by minimizing the full weighted quadratic form under this constraint. For a positive definite matrix $M_0$ that minimum is $1/(x_1'M_0^{-1}x_1)$. At zero penalty take the decreasing limit, using any minimizer at zero for the reverse inequality. Also

$$
\|\beta_{\{2,\ldots,d\}}\|^2
\le z(1-z)\max_{j>1}|w_j/a_0|^{2p}
\tag{13}
$$

by (9). Thus a lower bound from the zero-penalty squared bias survives arbitrary adaptive choices of nonnegative outer penalty. We do not need monotonicity of the full risk.

### A finite obstruction, including clipped predictions

Here is a shorter route to the negative answer for $p=1$. It needs no random matrix limit. Take **any** $t$-row design. For each possible coordinate target $e_i$, write $w^{(i)}=Pe_i$, $a_i=P_{ii}$, and let $z_i$ denote the effective coefficient on that target after refitting. Allow a different nonnegative penalty $\lambda_i$ for each target and history. For any $q\ge0$ satisfying either of the following conditions we have $0\le z_i\le\min(1,q a_i)$ for all $i$.

* $q^2\ge d$.
* The entries of $X$ have magnitude at most one and $q^2(t+d\lambda_i)\ge dt$ for all $i$.

Indeed choose a dual vector $\alpha$ solving

$$
\left(\sum_j (w^{(i)}_j)^2 x_jx_j'+\lambda_i I\right)\alpha=x_i.
$$

Such a vector exists also at zero penalty, since $Xw^{(i)}=x_i$ puts $x_i$ in the span of the scaled columns. At zero penalty this gives the minimum-norm fit, as the fitted vector in scaled coordinates lies in the row space of the scaled matrix and interpolates. A null component in the dual does not affect those coordinates. At positive penalty this is the usual ridge identity. Put $E=x_i'\alpha$. Then

$$
E=\sum_j w^{(i)}_j x_j'\alpha
=\sum_j(w^{(i)}_j x_j'\alpha)^2+\lambda_i\|\alpha\|^2,\qquad z_i=a_i^2 E .
$$

The first equality gives $E^2\le d\sum_j(w^{(i)}_j x_j'\alpha)^2$. Consequently $E\le d$. On bounded designs also $E^2\le t\|\alpha\|^2$, so $(t+d\lambda_i)E^2\le dt E$. Thus $E\le q^2$ in either case, treating $t=0$ by $E=0$. Retaining just term $i$ in the sum of squares gives $E\ge a_i^2 E^2$. Hence $0\le z_i\le1$ and $z_i^2\le z_i\le(q a_i)^2$ as claimed.

The trace of $P$ is at most $t$. Averaging squared signal bias over all targets and using Cauchy–Schwarz gives

$$
\frac1d\sum_{i=1}^d (1-z_i)^2
\ge (1-qt/d)_+^2 .
\tag{13a}
$$

This lower bounds the average raw loss on a fresh isotropic row. The same lower bound holds with predictions **clipped** to $[-1,1]$ for a fresh uniform sign row. Use the pairing in [Xu et al., Lemma 2 and Theorem 3](https://arxiv.org/pdf/2608.17573#page=4). Flip only feature $i$. The two predictions, multiplied by their respective labels, have mean $z_i$. Clipping commutes with multiplication by the label. If either product is below $-1$, the pair loses at least four in total. Otherwise its mean after clipping is at most $z_i$, giving average loss at least $(1-z_i)^2$ by convexity.

Take independent uniform sign rows. For $4T^2\le d$ use $q=\sqrt d$. Alternatively if every penalty is at least $\lambda>0$ and $4T^3\le\lambda d^2$, take $q=\sqrt{T/\lambda}$. In either case every length $t<T$ satisfies $qt\le d/2$. In fact each single fixed coordinate has expected loss at least $T/4$ both raw and clipped. Indeed exchangeability of the design columns gives $\mathbb E a_i\le t/d$ and the pointwise inequality $z_i\le q a_i$ needs no symmetry of the penalty rule. Jensen gives at least $(1-qt/d)^2\ge 1/4$ each round. Since clipped loss never exceeds $4T$, for $T>0$ the chance of at least $T/8$ clipped loss is at least $1/31$. These are the constants used in the formal result.

Keeping the dependence on $t$ improves the expectation to $7T/12$. Indeed the left Riemann sum for $(1-x/2)^2$ on $[0,1]$ with mesh $1/T$ is at least its integral $7/12$. The probability of at least $T/4$ clipped loss is therefore at least $(7/12-1/4)/(4-1/4)=4/45$. Raw loss dominates clipped loss on these targets.

This finite argument is specific to the stated two fits and complements the existing worst-case results. We next compute the actual limiting curve.

## 3. A weighted covariance on the same observations

We give details because an independence assumption between the two stages would change the problem.

**Elementary estimates.** All one-dimensional unit projections of either input law have moment generating function bounded by $\exp(r^2/2)$ at argument $r$. For signs this follows from $\cosh z\le\exp(z^2/2)$. Thus they have tail at most $2\exp(-x^2/2)$ at absolute level $x$. If $|Z|\le B W^2$ for such a projection $W$, integration gives $\mathbb E|Z-\mathbb EZ|^m\le m!(CB)^m$. The exponential series then gives $\mathbb E\exp(r(Z-\mathbb E Z))\le\exp(C'B^2r^2)$ for $|r|\le c/B$. This proves the Bernstein bound $2\exp[-cn\min(\delta^2,\delta)]$ for an average deviating by $B\delta$ over $n$ independent observations. The same series proof works with conditional means and a uniform conditional tail by iterated conditioning.

A Euclidean sphere in dimension $m$ has an $\eta$-net of size at most $(1+2/\eta)^m$ by packing disjoint balls. The maximum absolute quadratic form on a $1/4$-net bounds the symmetric operator norm up to a factor two by the triangle inequality. Thus $XX'/d\to I$ in operator norm in probability if $t=o(d)$. For $t\le c_0 d$ with $c_0$ small enough, its spectrum and that after removing any one column are in $[1/2,2]$ except with probability $C\exp(-cd)$. Here and below the divisor remains $d$. The transposed estimate holds for $X'X/t$ at $t\ge C_0d$. These arguments apply also to the fixed support alone with divisor $t$.

**Smooth weights.** Let $u_0$ be any unit vector in $\mathbb R^t$ independent of a noise column $x$. For signs assume $\|u_0\|_\infty=o(1)$. For a bounded smooth function $\varphi$ with bounded derivatives through order three, the expectation over $x$ of

$$
\varphi(u_0'x)\binom{1}{x}\binom{1}{x}'
$$

differs by $o(1)$ in operator norm from

$$
\begin{pmatrix}
m_0&m_1 u_0'\\
m_1u_0&m_0 I+(m_2-m_0)u_0u_0'
\end{pmatrix},
\quad m_j=\mathbb E[G^j\varphi(G)].
\tag{14}
$$

For normals this is exact by rotation. For signs, the scalar argument tends to a standard normal by the triangular-array central limit theorem, since its summands are uniformly small. Deleting any one or two terms gives the same limit uniformly, by bounded Lipschitz continuity for the functions used. Averaging over one sign gives the first derivative integrated over a symmetric interval, times the corresponding $u_{0i}$. Averaging over two different signs gives the second derivative integrated against the two uniform probability measures, times $u_{0i}u_{0j}$. The limiting derivatives have expectations $m_1$ and $m_2-m_0$ by normal integration by parts. Thus the off-diagonal errors are at most $o(1)|u_{0i}u_{0j}|$ and the vector errors $o(1)|u_{0i}|$. The missing diagonal correction is $O(\|u_0\|_\infty^2)$. Cauchy–Schwarz proves the operator claim. Continuous weights of polynomial growth follow by truncation and uniform smooth approximation on compact sets. The operator error is controlled by the square root of the mean squared weight error times a uniform fourth-moment bound for affine unit projections. The tail estimate makes the truncation error uniformly small.

**Dependence on the direction.** Write

$$
W(q)=d^{-1}\sum_{j\notin S}|x_j'q|^{2p}x_jx_j'.
$$

At the lengths $t/A\to x>0$ we have $t\to\infty$ and $t/d\le C d^{-\delta}$ for some $\delta>0$. Put $u_0=y/\|y\|$ when defined, using an arbitrary unit vector otherwise. Conditional on the support, (14) applies in probability because $\|y\|/(\rho\sqrt t)\to1$ and $\|u_0\|_\infty=o_{\Pr}(1)$. For $W(u_0)$ clip the weights at $(C\log d)^p$. With probability tending to one no value is clipped. The mean changes by $o(1)$ in operator norm by the same fourth-moment bound. The Bernstein and net estimates with $B=(C\log d)^p$ give convergence in operator norm to the conditional mean, since $t(\log d)^{2p}/d\to0$. The factor $(d-k)/d$ tends to one. Hence

$$
W(u_0)=s_p I+(h_p-s_p)u_0u_0'+o_{\Pr}(1).
\tag{15}
$$

This still uses the direction of the labels, while the actual direction involves all columns. For $r=2p+2>2$ we have

$$
\sup_{\|v_0\|=1}d^{-1}\sum_{j\notin S}|x_j'v_0|^r
=O_{\Pr}(1+t^{r/2}/d).
\tag{16}
$$

Indeed, for a fixed vector the chance that the $j$th largest absolute projection exceeds $b_0$ is at most $(ed/j)^j 2^j e^{-jb_0^2/2}$. Take $b_0=C\sqrt{\log(ed/j)+t/j}$ and union over $j$ and a $1/2$-net of size at most $5^t$. The resulting probability tends to zero for large $C$. Summing the $r$th powers uses $\sum_j j^{-r/2}<\infty$ and $\sum_{j=1}^d \log^{r/2}(ed/j)\le C_r d$ by integration. Apply the triangle inequality for the induced norm into $\ell_r$ to extend the estimate to the whole sphere.

Set $q=(XX'/d)^{-1}u_0$ on the good Gram event. Then $q-u_0=o_{\Pr}(1)$ in Euclidean norm. With $\gamma=\min(1,2p)$, apply

$$
\big||z|^{2p}-|z'|^{2p}\big|
\le C_p|z-z'|^\gamma (|z|+|z'|)^{2p-\gamma}
$$

to a unit quadratic form of $W(q)-W(u_0)$, omitting any zero power. Hölder's inequality with powers proportional to $\gamma,2p-\gamma,2$ summing to $r$ and (16) give

$$
\|W(q)-W(u_0)\|
\le O_{\Pr}(1+t^{p+1}/d)\|q-u_0\|^\gamma .
$$

This is small after multiplication by $d/t^{p+1}$ since $t$ is at least a constant times $N$.

**Limit.** The identity $w_j=(\|y\|/d)x_j'q$ shows that

$$
B_0=(d/t^{p+1})(\|y\|/(\rho\sqrt t))^{2p}W(q)
+\lambda I/(tb).
$$

We have $V'V=I+o_{\Pr}(1)$, $u_0=Va+o_{\Pr}(1)$ and $J_t=J+o_{\Pr}(1)$. Replacing $V$ by $V(V'V)^{-1/2}$ changes it by $o_{\Pr}(1)$. Thus in the orthonormal support frame $K$ has block $F$ and in its orthogonal complement scalar $s_p Q+\mu$, up to an operator error tending to zero in probability. The scalar is strictly positive because $\max(u,v)=1$. Inverting gives $H\to F^{-1}$ in probability. Moreover $\max_{j\notin S}|x_j'q|/\sqrt t=o_{\Pr}(1)$. For $u_0$ use the sub-Gaussian tail and $t\gg\log d$. For the difference use $\max_j\|x_j\|=O_{\Pr}(\sqrt t)$, by the same tail on a net. Now (9) proves (1). In the coordinate case the signal error alone has the displayed limit, proving the claimed lower bound under adaptive ridge by (12) and Fatou's lemma applied to the step functions at $t=\lfloor Ax\rfloor$.

## 4. From a critical length to the whole trajectory

We need uniform estimates. In particular, rare ill-conditioned fits cannot be discarded merely because their probabilities are small.

**Projection bound.** For any fixed $0<\delta<1$ and $D_0>0$ there is an event of probability at least $1-d^{-D_0}$ on which, simultaneously for $1\le t\le(1-\delta)d$,

$$
\max_{i,j}\left|P_{ij}-\tfrac t d{\bf1}_{i=j}\right|
\le C_{\delta,D_0}\frac{\sqrt{t L}+L}{d}.
\tag{17}
$$

Here is an elementary proof. Let $P_l$ project onto the first $l$ rows and $R_l^0=I-P_l$. For a fixed unit vector $h$, write $q_l=h'R_l^0 h$. Conditional on the past, for the next row written as a column $z$ set $U_l=(z'R_l^0 h)^2$ and $D_l=z'R_l^0 z$. Then $\mathbb E_l U_l=q_l$, and if $D_l>0$, $q_{l+1}=q_l-U_l/D_l$.

For any orthogonal projection $Q_0$ of rank $m$,

$$
\mathbb E\exp(r\|Q_0 z\|^2)\le(1-2r)^{-m/2}\quad(0<r<1/2).
$$

Indeed introduce an independent normal vector $Z$ and average $\exp(\sqrt{2r} Z'Q_0 z)$ in the two orders using the linear moment bound. The upper tail about $m$ at $C\sqrt{d L}$ is therefore at most $d^{-D_0-6}$ with a suitable constant. For signs, use the complementary projection for the lower tail, since $\|z\|^2=d$. For normals use the negative chi-square moment generating function. Inducting until the first failure, uniformly $D_l=d-l+O(\sqrt{d L})>0$ for the indicated steps except with the union-bound probability.

In the recursion replace $D_l$ by $d-l$, making error at most $C_\delta\sqrt{L/d}\,U_l/d$ per step. Subtract the deterministic recursion for $1-l/d$ and propagate errors to time $t$ with the products of $1-1/(d-l)$. These are deterministic and at most one. The centered terms $U_l-q_l$ satisfy the conditional Bernstein estimate of §3. Hence their weighted sums, with deterministic weights of absolute value at most one, are at most $C(\sqrt{tL}+L)$ in absolute value except with probability $d^{-D_0-6}$ per sum. Apply this to the propagated coefficients multiplied by $\delta d$ and also to the unweighted sum, giving $\sum_{l<t}U_l\le C(t+L)$. The denominator errors are within the bound in (17) since $t\le d$. Take a union over $t$ and $h=e_i,(e_i\pm e_j)/\sqrt2$ for distinct indices and polarize. This proves (17) for large $d$.

For $C_1 L\le t\le c_0 d$, (17) implies $c\le g_i\le C$ on the support and $\max_{j\notin S}g_j\le C(L/t)^p$, choosing $C_1$ large enough. For $c_0 d\le t\le C_0 d$ all $|w_i|$ on the support are bounded below by a fixed positive constant with arbitrarily high polynomial probability. To see this up to $t_*=\lfloor(1-\delta)d\rfloor$ use (17). Afterwards use

$$
\|(I-P_t)\theta\|^2\le\|(I-P_{t_*})\theta\|^2\le 2\delta\rho^2
$$

for small fixed $\delta$. Choose $\sqrt{2\delta}\rho<\min_{i\in S}|\theta_i|/4$. This argument also shows that all support scores exceed all outside scores by a fixed gap in the latter length range. In the former range the gap is at least $c t/d$.

**Exceptional histories.** For $p\le1$ the vector $w$ itself is a feasible effective interpolant. Its penalty norm squared, omitting zero coordinates, is $\sum_{w_j\ne0}|w_j|^{2-2p}\le d^p\rho^{2-2p}$. This bounds $\|v\|^2$ also at positive penalty by comparison. Thus $\|\beta\|^2\le d^p\rho^{2-2p}\max_j |w_j|^{2p}\le d^p\rho^2$. For $t\le C_1 L$, (17) gives $\max |w_j|\le C L/d$ off an event with arbitrarily small polynomial probability, so the expected risk is uniformly bounded there.

For $k=1$, divide the target by its signed amplitude, adjusting the penalty by $\rho^{-2p}$ and multiplying risks by $\rho^2$. For signs, $a_0\ge 1/d$ at all positive lengths by projecting on just the first row, so (13) gives a polynomial bound. At $t\le C_1 L$, the good Gram bounds give $a_0\ge t/(2d)$ and $P_{jj}\le 2t/d$. Then $|P_{1j}|\le\sqrt{P_{11}P_{jj}}$ and the expected risk is bounded there too.

For a Gaussian unit coordinate, the Haar calculation in §7 gives $w_{j}/a_0=u_{j-1}/\sqrt r$ for $j>1$, with $u$ a uniform unit sphere vector in dimension $d-1$ and $r=\chi_t^2/\chi_{d-t}^2$ independent of $u$, with independent chi-squares. For $t\ge C_p$ sufficiently large and $t<d$, (13) gives a polynomial second moment of risk, since $\mathbb E r^{-2p}\le C_p(d/t)^{2p}$ by the gamma integral. For $t\ge d$ the off-target weights vanish almost surely. At all $1\le t\le C_1 L$ the small-length estimate proved in §7 gives bounded expectation. Thus throughout the ranges claiming mean convergence, polynomially rare exceptions at $t\ge C_1 L$ cost $O(d^{-4})$ per step by Cauchy–Schwarz if the probability exponent is chosen large enough first.

**Middle lengths.** For $C_1 L\le t\le c_0d$, intersect the good events above with $V'V$ having spectrum in $[1/2,2]$ and the good Gram events in §3. All failures meet the exceptional probability requirement by taking $C_1$ large. Denote the intersection by $\mathcal E$. Take $U=V(V'V)^{-1}$. For any fixed $m>0$ and $j\notin S$,

$$
\mathbb E[{\bf1}_{\mathcal E}|w_j|^m]\le C_m(\sqrt t/d)^m,\qquad
\mathbb E[{\bf1}_{\mathcal E}\|U'x_j\|^m]\le C_m.
$$

For the first inequality, condition on the design without column $j$. If $F_j=\sum_{i\ne j}x_ix_i'$ is well conditioned at scale $d$ and $\|y\|\le C\sqrt t$, the representation

$$
w_j=\frac{x_j' F_j^{-1}y}{1+x_j' F_j^{-1}x_j}
$$

bounds the absolute value by that of a sub-Gaussian projection of scale $C\sqrt t/d$. Both conditioning requirements hold on $\mathcal E$ and depend only on the other columns. For the second inequality condition just on the support.

Apply Cauchy–Schwarz to each term $g_j\|U'x_j\|^2/t$, then use the triangle inequality in $L^2$ over columns. The result is

$$
(\mathbb E[{\bf1}_{\mathcal E}\|U'B_0 U\|^2])^{1/2}
\le C\left(\frac{d}{t^{p+1}}+\frac{\lambda d^{2p}}{t^{2p+1}}\right)=:C b_t .
$$

Equivalently each column contributes at most $C t^{-p-1}$ in this norm. By (11), on the good event risk is bounded, and including the exceptions,

$$
\mathbb E R_t
\le C\left[\min(1,b_t^2)+(L/t)^p\min(1,b_t)\right]+O(d^{-4}).
\tag{18}
$$

In particular (1) holds in mean in the stated cases. The first term in (18) has summable scaled tail since for $t\ge A$ we have $b_t\le2(A/t)^{p+1}$. The second has sum $o(A)$ by dominated convergence in $t/A$ with envelope $C\min(1,(A/t)^{p+1})$ on these lengths.

**Late lengths.** At $c_0d\le t\le C_0d$ use $t_0=\lfloor c_0d\rfloor$ rows and $V_0=X_{1:t_0,S}/\sqrt{t_0}$. Pad $V_0(V_0'V_0)^{-1}$ with zeros and multiply by $\sqrt{t/t_0}$ to obtain $U'V=I$. Except on the polynomially rare event, $\|U\|\le C$, $\max_{j\notin S}\|U'x_j\|^2\le C L$ by conditioning on the support, and signal scales are bounded above and away from zero. Since $\sum |w_j|^{2p}\le d^{(1-p)_+}\rho^{2p}$, (11) gives

$$
\mathbb E R_t\le C L d^{-\min(p,1)}+O(d^{-4}).
$$

The sum here is $o(N)$ for every fixed $p>0$. For $t\ge C_0d$, on the good transposed Gram event $w=\theta$, and the effective support error has norm $O(\lambda/t)$ directly by the normal equations on the fixed support. Failure contributes at most a polynomial in $d$ times $e^{-ct}$ by the exceptional-history estimates. Thus the entire remaining tail is negligible.

**Summing.** Small lengths contribute $O(L)$. For the middle lengths, (1) and the bounded good-event risk give convergence in mean absolute error at $t=\lfloor Ax\rfloor$ for each $x>0$. Integrate first on a finite interval of the scaled axis and then use (18) and the later bounds. This yields (2) and even convergence in mean for the random sum of conditional risks. If only (1) is asserted, nonnegativity and Fatou give the lower bound.

For realized losses, truncate to the middle lengths up to $C A$ and multiply by the history-measurable good-event indicator for each length. On that event the centered difference between square loss and conditional risk is a martingale difference with bounded second moment by the fourth-moment bound for projections. The standard deviation of its sum is $O(\sqrt{CA})$. The omitted terms of both sums have the same expectations, negligible after scaling and then taking $C\to\infty$. This proves the stated realized-loss conclusion for finite and infinite horizons.

### Clipped loss on independent signs

At $t/A\to x>0$, the argument in §3 gives convergence in probability of the support part of the coefficient to $\beta^0=\rho J F^{-1}a$, and the Euclidean norm of the part off the support tends to zero. In fact with $B=J+(\mu+s_p Q)I$ we have
$$
\beta^0=\frac{\rho J B^{-1}a}{1+(h_p-s_p)Q\,a'B^{-1}a}.
$$
Thus $|\beta^0_i|\le|\theta_i|$ on $S$. Its prediction on a sign row belongs to $[-1,1]$. Clipping is nonexpansive, so the conditional mean squared difference between the clipped prediction and this limiting prediction is at most the squared coefficient error relative to $\beta^0$ extended by zeros. Conditional clipped risk tends in probability to $f(x)$, hence in mean by boundedness. Integrate first on bounded intervals. In the range of (2) the clipped tail is bounded by the raw one. Otherwise the bounded intervals alone prove the expected lower bound. For realized clipped losses the martingale increments are bounded by four, so normalized fluctuations through any fixed multiple of $A$ vanish in mean. This proves the asserted cumulative statements.

For the adaptive lower bound take $\theta=e_i$ and keep the deterministic floor $\lambda_d$ for comparison. At each $t$ write $b_t$ for the squared signal bias at that floor. By (12) and sign pairing, for **every** admissible procedure the conditional mean clipped loss on round $t+1$ is at least $b_t$. This also covers the empty history. At each $x>0$, $b_{\lfloor Ax\rfloor}\to f(x)$ in probability by §3. On $[0,C]$ the integral of the absolute difference therefore tends to zero in mean by boundedness. It controls the maximum error of the corresponding cumulative sums up to $\lfloor CA\rfloor$. The maximal inequality for square-integrable martingales bounds the mean maximum deviation of the realized clipped losses from their predictable sums on that interval by $8\sqrt{CA}$. Divide by $A$. After that interval cumulative loss cannot decrease and the additional target integral is bounded by $\int_{\lfloor CA\rfloor/A}^\infty f$, which vanishes in the successive limits $d\to\infty$ and $C\to\infty$. This proves the uniform deficit assertion. For the floor itself use the same bounded-interval argument with the actual conditional clipped risk and the preceding tail estimate in both directions.

## 5. Which variables can a ranked refit recover?

We prove (5) at logarithmic lengths $t/L\to\alpha\in(0,\infty)$, away from finitely many transition points. For signs write $m=\mathbb E|Y|$ and $\psi(r)=\mathbb E\log\cosh(rY)$. We have

$$
|\theta_i|=|\mathbb E[X_{1i}Y]|\le m,\qquad
I(m)=\Pr(Y\ne0)\log 2 .
$$

The second formula follows from monotone convergence of $r|Y|-\log\cosh(rY)$. The derivative $\psi'$ increases strictly from zero to $m$ on the nonnegative half-line. For $0<b<m$, $I(b)=rb-\psi(r)$ where $\psi'(r)=b$, with $I'(b)=r>0$. The function is continuous at $m$ by its supremum representation and monotonicity. For normals take $m=\infty$, $\psi(r)=\rho^2r^2/2$. These facts give the asserted positivity and finiteness of the rates.

Define $b_\alpha$ by $I(b_\alpha)=1/\alpha$ in the interior if possible, and by $b_\alpha=m$ when $1/\alpha\ge I(m)$ for signs. We omit the points $\alpha=\tau_i$ and, for signs, $\alpha=1/I(m)$ in the pointwise arguments. They do not affect the integrals.

### The upper bound

At the logarithmic lengths under consideration,

$$
\max_j|d w_j/t-x_j'y/t|=O_{\Pr}(\sqrt{t/d}).
\tag{19}
$$

Indeed $\|XX'/d-I\|=O_{\Pr}(\sqrt{t/d})$ by the net estimate in §3 and $\max_j\|x_j\|=O_{\Pr}(\sqrt t)$ by the same argument with a sufficiently large constant since $t\asymp\log d$. Apply the inverse Gram identity. In particular the rescaled absolute signal scores converge to $|\theta_i|$.

The largest and the $(k_0+1)$st largest of $|x_j'y/t|$ among noise columns both converge to $b_\alpha$ and their **difference** is $o_{\Pr}(t^{-1/4})$. Here are the details, keeping track of the actual ratio $t/L$, which may approach its limit slowly.

Conditional on the support design let

$$
\psi_t(r)=t^{-1}\log\mathbb E[\exp(rx_j'y)\mid X_S]
=\begin{cases}
r^2\|y\|^2/(2t)&\text{for normals},\\
t^{-1}\sum_{\ell=1}^t\log\cosh(ry_\ell)&\text{for signs}.
\end{cases}
$$

At deterministic bounded $r$, including varying sequences, this and its first derivative differ from $\psi,\psi'$ by $O_{\Pr}(t^{-1/2})$ by their bounded variances. The second derivative is bounded on the event $\|y\|^2/t\le 2\rho^2$. In the interior put $b=b_{t/L}$ and $\Delta=t^{-1/3}$. The conditional exponential bound at $r=I'(b)$ shows that the chance any noise score exceeds $b+\Delta$ in absolute value tends to zero. Indeed $tI(b)=L$, $r$ stays bounded above and away from zero, and the extra exponent is $-rt\Delta+O_{\Pr}(\sqrt t)$.

For the reverse estimate tilt a single column by the density $\exp(rx_j'y-t\psi_t(r))$ with $r=I'(b-2\Delta)$. Its conditional mean score is $b-2\Delta+O_{\Pr}(t^{-1/2})$ and variance $O_{\Pr}(1/t)$. Thus the interval $[b-3\Delta,b-\Delta]$ has tilted probability tending to one in probability. In the original law it has conditional probability at least

$$
(1-o_{\Pr}(1))\exp\{-t[I(b-2\Delta)+r\Delta]+O_{\Pr}(\sqrt t)\}.
$$

Since $I(b)-I(b-2\Delta)\ge 2r\Delta$, the conditional expected count diverges and binomial concentration suffices. In the saturated sign case $1/\alpha>I(m)$, the maximum possible score $\sum |y_\ell|/t$ is attained by a polynomially growing number of noise columns with high probability. Each column agrees with the label signs on all nonzero rows with probability $2^{-\#\{\ell:y_\ell\ne0\}}$. This proves the claim also at saturation.

At an interior point, (19) and the strict gap in (6) now exclude all noise variables. They include exactly the signals with $|\theta_i|>b_\alpha$, equivalently $\alpha>\tau_i$, with high probability. To see the exclusion, the $(k_0+1)$st overall score lies between the largest and $(k_0+1)$st noise scores. At saturation no score, including a signal score, can beat the maximum unprojected absolute correlation. The same margin and (19) select nothing.

The selected signal subset is therefore deterministic with probability tending to one. The law of large numbers for the entire fixed support shows that its refit converges to the corresponding restriction of $\theta$, so a nonempty such fit passes both guards with high probability. Risk is always at most nine. We have proved convergence in mean to

$$
\sum_{i:\alpha<\tau_i}\theta_i^2 .
\tag{20}
$$

Integrate on bounded intervals in $t/L$. For $C_1 L\le t\le C_0d$ choose $C_1$ large enough in (17) that every signal outranks every noise coordinate by more than the margin in (6) with exceptional probability at most $d^{-4}$. Here (17) and its continuation in §4 give the gaps. Since $k\le k_0$, all signals are selected. Uniformly over subsets of size at most $k_0$ the Gram test holds except with probability $d^{-4}$, by the net estimate and a union over at most $(k_0+1)d^{k_0}$ subsets with $C_1$ large. Refitting then recovers the target exactly, even if some extra variables are included. After $C_0d$ the good transposed Gram event ensures exact recovery with exponentially small failure probability. The sum of these tails tends to zero.

## 6. Lower bounds for every order-preserving rule

Suppose $\alpha<\tau_i$. We show that with probability tending to one

$$
|\beta_i|^2\le o(1)\|\beta_{S^c}\|^2
\tag{21}
$$

simultaneously for all predictors (4). More precisely, the best required factor can be bounded by a random quantity tending to zero in probability. This covers exact ties and zero scales. Indeed if a set $A_i$ of noise variables scores at least as high as signal $i$ in absolute value, then for the common vector $h$ in (4),

$$
\|\beta_{S^c}\|^2\ge s_i^4\sum_{j\in A_i}|x_j'h|^2,\qquad
|\beta_i|^2=s_i^4|x_i'h|^2 .
\tag{22}
$$

So it suffices to find a large collection of higher scoring columns whose quadratic form dominates that of $x_i$. On histories with $R_t\le\rho^2$ the norm of $\beta$ is bounded by $2\rho$. Hence (21), simultaneously on the finitely many missed coordinates, gives (20) as a lower bound up to a term tending to zero in probability. On histories of higher risk the bound already holds. Taking expectations and applying Fatou to the nonnegative step functions in $t/L$ proves (5).

### Interior signal level

Suppose first $|\theta_i|<m$. Choose a fixed $b>|\theta_i|$ below $m$ with $I(b)<1/\alpha$, and put $r=I'(b)$. Take a small fixed $\eta>0$ so that $b-\eta>|\theta_i|$ and $I(b)+2r\eta<1/\alpha$. Use noise columns in the slab $|x_j'y/t-b|\le\eta$. By (19) they outrank signal $i$ with probability tending to one.

The following thinning argument proves a quadratic-form bound even for directions selected after the design is known. Condition on $X_S$. Under the tilt in §5 at $r$ the entries remain independent. In the normal case they have means $r y_\ell$ and variances one. In the sign case they have means $\tanh(ry_\ell)$ and variances bounded below by $1/\cosh^2(r)$ since $|Y|\le1$. With probability tending to one over $X_S$, the tilted score mean is within $\eta/2$ of $b$, and its probability of leaving the slab is at most $2e^{-ct}$ by the centered independent normal or bounded-summand bound, using $\|y\|^2\le 2\rho^2t$. Under the tilt $\mathbb E\|x_j\|^4=O(t^2)$. Thus even after conditioning the tilt on this slab, the second-moment matrix has smallest eigenvalue at least a fixed positive constant, since dropping the complement costs at most $O(t)e^{-ct/2}$ in operator norm.

Accept a noise column with probability

$$
{\bf1}_{\rm slab}\exp\{r x_j'y-rt(b+\eta)\}
$$

independently given the columns. Conditional on the support, the expected number accepted is

$$
(d-k)\exp\{-t[r(b+\eta)-\psi_t(r)]\}\Pr_{\rm tilt}(\text{slab}).
$$

With high probability this exceeds $d^\nu$ for some fixed $\nu>0$. Accepted columns, conditional on their indices and the support, have exactly the tilted law conditioned on the slab. Their empirical second moment differs from its mean by $o_{\Pr}(1)$ in operator norm since the expected squared Frobenius error is $O(t^2)$ divided by the count and the count concentrates. The entire slab dominates this subcollection, so the lower bound holds for the original design after forgetting the auxiliary randomness. As $\|x_i\|^2=O_{\Pr}(t)$, (22) proves (21).

### Endpoint signal level for signs

The remaining case is $|\theta_i|=m$ with $1/\alpha>I(m)$. Multiplying the signal column by the sign of its coefficient, assume it is aligned with the label on every nonzero row. This follows almost surely from equality in $|\mathbb E[X_{1i}Y]|\le\mathbb E|Y|$. Sign changes do not affect any absolute scores or quadratic forms. Condition on the support data. Write $J_0$ for the nonzero rows, $Z_0$ for the zero rows, and $s$ for the vector of label signs on $J_0$. Let $\mathcal M$ be the noise columns equal to $s$ on $J_0$. By the law of large numbers and binomial concentration, with high probability

$$
d^{\nu_1}\le |\mathcal M|\le d^{1-\nu_1}
$$

for some $\nu_1>0$, because $|J_0|\log 2/L\to\alpha I(m)\in(0,1)$. If $\Pr(Y=0)=0$ these columns duplicate the signal exactly, and (21) follows. Otherwise $n=|Z_0|$ is of order $t$ with high probability. The tied raw correlations may now be split by the first least-squares fit. We must control which of the tied columns actually outrank the signal.

Write $R_j=x_j'y$ and $\xi_j=x_{j,Z_0}$, including the aligned signal in this notation. Reveal the noise entries on $J_0$. For $h_*=(XX'/d)^{-1}y$, put

$$
H_*=-d^{-1}\sum_{j\notin S,\ j\notin\mathcal M}R_j\xi_j .
$$

We have

$$
\|(h_*)_{Z_0}-H_*\|=o_{\Pr}(\sqrt{t/d}),\quad
\|H_*\|\asymp t/\sqrt d\ \text{with high probability}.
\tag{23}
$$

Indeed, with $E_0=XX'/d-I$ expand the inverse through $I-E_0$. The remainder applied to $y$ has norm $O_{\Pr}(t^{3/2}/d)$, and $y_{Z_0}=0$. The support contributes $O(k t^{3/2}/d)$. The matching noise terms have conditional mean squared norm at most $n|\mathcal M|t^2/d^2$ by independent signs on zero rows. This proves the first estimate.

For the second, conditional on the support alone the noise $R_j^2$ have mean $\|y\|^2\asymp t$ on typical histories and are bounded by $t^2$. Their sum is of order $dt$ with high probability by Chebyshev, and removing $\mathcal M$ loses $o(dt)$. After revealing the entries on $J_0$ the components of $H_*$ are independent centered sub-Gaussian variables of common variance

$$
\sigma^2=d^{-2}\sum_{j\notin S,\ j\notin\mathcal M}R_j^2\asymp t/d
$$

and moment generating functions bounded by $\exp(\sigma^2 r^2/2)$. Hence $\|H_*\|^2/(n\sigma^2)\to1$ in probability by the fourth moments. For $v_*=H_*/\|H_*\|$ we also have $\|v_*\|_\infty=o_{\Pr}(1)$ by a union bound, and $v_*'\xi_i=O_{\Pr}(1)$ by the projection tail, since the aligned signal is fixed under this conditioning.

Now condition additionally on the zero-row entries of the nonmatching noise columns. This fixes $H_*$ while leaving the $\xi_j$ for $j\in\mathcal M$ independent and uniform. Choose a fixed $B>0$ so that the event $v_*'\xi_i>B-1$ has arbitrarily small limiting upper probability. By (23),

$$
\sup_{\xi\in\{-1,1\}^n}
\frac{|\xi'((h_*)_{Z_0}-H_*)|}{\|H_*\|}=o_{\Pr}(1).
$$

Consequently every matching column with $v_*'\xi_j>B$ has score at least that of the aligned signal, up to an event of arbitrarily small limiting probability. They have the same nonzero-row part, their signed scores are positive by (19), and only the zero-row part remains to compare.

For any such fixed $B$ take a smooth weight $0\le\varphi\le1$ positive on some open subinterval and supported inside $(B,B+1)$. Apply (14) to the augmented vectors $(1,\xi_j)$ in dimension $n+1$ and direction $v_*$. The limiting smallest eigenvalue is positive. On the plane spanned by the constant coordinate and the direction this is the positive definite Gram matrix of $1,G$ for the measure $\varphi(G)$ times normal law. Transversely the eigenvalue is $m_0>0$. The empirical error tends to zero by the squared Frobenius bound $(n+1)^2/|\mathcal M|$. Thus, simultaneously for all $h$,

$$
\sum_{j\in\mathcal M:\ v_*'\xi_j>B}|x_j'h|^2
\ge c_B|\mathcal M|\left[(s'h_{J_0})^2+\|h_{Z_0}\|^2\right]
$$

with probability tending to one. The aligned signal form is at most $(1+n)$ times the bracket by Cauchy–Schwarz. The ratio in (22) therefore vanishes. The exceptional tolerance in the choice of $B$ was arbitrary. This completes (21) and Theorem 2.

## 7. A Gaussian coordinate, down to the additive constant

### Pointwise optimum

By symmetry take $\theta=e_1$. For any design and any rule satisfying the order constraint, let $S_*=\{i:|w_i|\ge|w_1|\}$. Work on these coordinates. If $P_*$ projects onto the rows of $X_{S_*}$, put $n_*=(I-P_*)e_1$. For $s_1>0$, (4) implies

$$
\langle e_1-\beta_{S_*},D_{S_*}^{-2}n_*\rangle
=\|n_*\|^2/s_1^2,\qquad
\|D_{S_*}^{-2}n_*\|\le\|n_*\|/s_1^2.
$$

The first identity uses $X_{S_*} n_*=0$ and $(n_*)_1=\|n_*\|^2$. Cauchy–Schwarz proves $R_t\ge\|n_*\|^2$, also true for $s_1=0$ since then $\beta_1=0$. Equality is attained by retaining precisely $S_*$ with unit weights and taking its minimum-norm refit. At positive history length the unique column equal to the labels up to sign is identifiable almost surely under the Gaussian model. Thus this rule is feasible for all signed coordinate targets without being given their identity. Break exceptional ambiguities by using all unit scales. At $t=0$ the error is one. This proves pointwise optimality and the minimax interpretation for every horizon. With strictly positive scales one gets the same infimum by giving excluded coordinates scale $\epsilon\downarrow0$. The refits have penalty norm at most one by the true feasible vector. Hence excluded effective coefficients vanish, and every limit minimizes norm on the retained set by comparison. Dominated convergence applies, with exact recovery from $t=d$.

### Gaussian geometry

For $1\le t<d$ write $a_0=P_{11}$ and $r=a_0/(1-a_0)$. By rotational invariance the row space is uniform. Projection onto a uniform $t$-plane gives $a_0$ the law of the first $t$ squared coordinates of a uniform sphere point summed together. Thus

$$
r=W_t/D_{d-t},\qquad
W_t\sim\chi_t^2,\quad D_{d-t}\sim\chi_{d-t}^2
$$

in distribution with independent variables. Conditional on $a_0$, the rows span the orthogonal sum of the direction $(\sqrt{a_0},\sqrt{1-a_0}\,u)$ and $\{0\}\times B$, where $u$ is a uniform unit vector in dimension $d-1$ and $B$ a uniform $(t-1)$-plane in $u^\perp$. Indeed the direction is $Pe_1/\sqrt{a_0}$ and invariance under all rotations fixing $e_1$ gives these laws independently of $a_0$. In particular $w=(a_0,\sqrt{a_0(1-a_0)}\,u)$.

If $A_0$ is a set of $K_0$ off-target coordinates chosen from $u,r$, put $Z=\|u_{A_0}\|^2$ and

$$
H_0=\operatorname{dist}^2(u_{A_0},B_{A_0}),
$$

where the subscript restricts the whole subspace. For $K_0<t$ this is zero almost surely. For $K_0\ge t$, conditionally on $u,r$,

$$
H_0\ \ge_{\rm st}\ Z V_0,\qquad
V_0\sim{\rm Beta}((K_0-t+1)/2,(t-1)/2),
\tag{24}
$$

where $V_0=1$ if $t=1$. To see this, generate $B$ by projecting independent normal rows perpendicular to $u$. On restriction their covariance is $I-u_{A_0}u_{A_0}'$. It is positive definite when $K_0<t$ almost surely, giving the full span there. Otherwise this is a compression along the target direction by $\sqrt{1-Z}$ applied to standard normal rows. Compressing a space along a unit direction cannot decrease the distance of that unit vector from the space. For a vector with axial component $a_1$ and perpendicular part $b_1$, the squared cosine after compression by $c\le1$ is $c^2a_1^2/(c^2a_1^2+\|b_1\|^2)$ whenever defined. Take the supremum over vectors, handling zero compression by orthogonality. Before compression the squared distance has the beta law by the uniform projection formula. This proves (24).

### Weighted and unweighted residuals

For an effective interpolant $(z,h)$, the constraints are

$$
h\perp B,\qquad u'h=\sqrt r(1-z).
$$

Under the rank cutoff $A_0=\{j:u_j^2\ge r\}$, require also that $h$ is supported on $A_0$. The smallest possible $\|h\|^2$ at fixed $z$ is $r(1-z)^2/H_0$ by projection and Cauchy–Schwarz. If $H_0=0$ we must have $z=1$. Minimizing after adding $z^2$, the optimal signal coefficient is $r/(r+H_0)$, and the error of this projection is

$$
R_t^*=\frac{H_0}{r+H_0}.
\tag{25}
$$

When $K_0\ge t+2$ we have $Z\ge K_0 r$. By (24) and the inverse beta moment,

$$
\mathbb E[1-R_t^*\mid u,r]\le
\frac{K_0-2}{K_0(K_0-t-1)}.
\tag{26}
$$

For positive powers put

$$
H_p=\min_{b_1\in B}\sum_{j=1}^{d-1}|u_j|^{2p}(u_j-b_{1j})^2,\qquad
m_*=\max_j u_j^2 .
$$

All entries are nonzero almost surely. The smallest $\sum_j h_j^2/|u_j|^{2p}$ is $r(1-z)^2/H_p$. Indeed use $u-b_1$ in Cauchy–Schwarz with $h\perp B$. Equality is attained with $h$ proportional to the weighted residual $(|u_j|^{2p}(u_j-b_{1j}))_j$, orthogonal to $B$ by optimality. The second-fit penalty norm to minimize at zero ridge is therefore

$$
\frac{z^2}{a_0^{2p}}+\frac{r(1-z)^2}{[a_0(1-a_0)]^p H_p}.
$$

This gives the zero-ridge coefficient $z_0$ and, by (13) and $z\le z_0$, bounds valid at every ridge level,

$$
1-z_0=\frac{H_p}{H_p+r^{p+1}},\qquad
\|h\|^2\le\min\left\{\frac{r m_*^p}{H_p},\tfrac14(m_*/r)^p\right\}.
\tag{27}
$$

Here $h$ in the bound denotes the actual off-target coefficients, even when the penalized fit does not interpolate.

For the small-length bound used in §4, let $A_0$ now be the largest $K_0=\lceil(d-1)/2\rceil$ entries of $u$ in absolute value. Then $Z\ge1/2$ and $H_p\ge H_0\min_{j\in A_0}|u_j|^{2p}$. For $t\le C_1 L$ the conditional inverse first moment of $H_0$ is bounded by (24). Write $u=G_*/\|G_*\|$ with independent normal coordinates and let $J_*$ be the $K_0$th largest absolute coordinate of $G_*$. Normalization cancels in the ratio $m_*^p/\min_{j\in A_0}|u_j|^{2p}$. The maximum absolute normal has every fixed $q$th moment $O_q(L^{q/2})$ by the union tail. For small $z>0$, $\Pr(J_*<z)\le 2^{d-1}(C z)^{\lfloor(d-1)/2\rfloor}$ by a union over subsets, giving bounded inverse moments of every fixed order for sufficiently large $d$. Cauchy–Schwarz, independence of $r$, and $\mathbb E r=t/(d-t-2)$ give $\mathbb E\|h\|^2\le C_p t L^p/d$ for fixed $p$. This closes the small-length estimate.

### Locating the cutoff to additive accuracy

Return to (25). Here

$$
K_0=\#\left\{j:G_{*j}^2\ge W_t\,\frac{\|G_*\|^2}{D_{d-t}}\right\}.
$$

We compare sums of $\mathbb E R_t^*$ with sums of the probabilities $\Pr(W_t\le x_d)$. Only the marginal law at each length is needed. Put $\epsilon=L^{-1/8}$. For $1\le t\le C L$, the ratio $\|G_*\|^2/D_{d-t}$ differs from one by at most $d^{-1/4}$ except with probability $O(e^{-c\sqrt d})$. This follows from the chi-square moment generating function. We use the bound

$$
\Pr(|W_t-t|\ge z)\le 2\exp[-c\min(z^2/t,z)]
$$

from that same calculation.

In the central window $|t-2L|\le L^{2/3}$, count squared normals exceeding the two deterministic levels $x_d\pm\epsilon/2$. Their expected counts are respectively

$$
(d-1)\sqrt{2/\pi}\,(x_d\pm\epsilon/2)^{-1/2}
\exp[-(x_d\pm\epsilon/2)/2](1+O(1/L))
=2L(1\mp\epsilon/4+o(\epsilon)).
$$

The normal-tail estimate follows by integration by parts. By binomial concentration, except with probability $O(e^{-c\epsilon^2 L})$ their counts are respectively below $t-c\epsilon L$ and above $t+c\epsilon L$, since $L^{2/3}=o(\epsilon L)$. On these events and the ratio event, $W_t\le x_d-\epsilon$ implies $K_0\ge t+c\epsilon L$. Then (26) bounds the expected deficit from one by $C/(\epsilon L)$, conditionally also on the scalar normal lengths used to generate $r,u$, since the plane is still uniform. For $W_t\ge x_d+\epsilon$ we have $K_0<t$ and the loss is zero. The cumulative deficit error across this window is $O(L^{2/3}/(\epsilon L))+o(1)=o(1)$.

For $t<2L-L^{2/3}$ the variable $W_t$ is at most $2L-L^{2/3}/2$ except with probability $O(e^{-c L^{1/3}})$. Then use the deterministic level $2L-L^{2/3}/3$ after the ratio correction. The expected count there exceeds $\exp(c L^{2/3})$, so binomial concentration and (26) show that the total expected deficit from one here is $o(1)$. Both chi-square comparison sums have the same property. For $2L+L^{2/3}<t\le C L$ reverse the chi-square inequality, using $2L+L^{2/3}/2$ as a lower bound. The expected count beyond $2L+L^{2/3}/3$ is exponentially small in $L^{2/3}$. Thus these tails cost $o(1)$ as well.

For $CL<t<d$, except with probability $O(e^{-ct})$, we have $W_t\ge t/2$, $\|G_*\|^2\ge d/2$ and $D_{d-t}\le2d$. Nonzero loss requires $\max G_{*j}^2\ge t/8$. The sum of these probabilities is $o(1)$ for large fixed $C$ by the Gaussian union bound. From $t=d$ on the loss vanishes. The chi-square comparison tails for all $t>CL$ sum to $o(1)$.

Consequently for every truncation the answer lies between the sums in (7) at $x_d-\epsilon$ and $x_d+\epsilon$ up to $o(1)$ independent of the truncation. To remove the slack, for $y>0$ the sum over even positive degrees of freedom at threshold $y$ is $y/2$, since sums of independent $\chi_2^2$ variables are arrival times of a Poisson process of rate $1/2$. For odd degrees condition first on $W_1$. The sum is

$$
\Pr(W_1\le y)+\tfrac12\mathbb E(y-W_1)_+= y/2+1/2+o(1)
$$

as $y\to\infty$. Adding one for the empty history gives $y+3/2+o(1)$. The two infinite sums at the displaced thresholds differ by $o(1)$, so every partial difference does too. This proves (7).

## 8. Powers growing like the logarithm

Take $p=cL$ for fixed $0<c<1$ in the Gaussian coordinate model without ridge. We prove that for $t/L\to\alpha>0$,

$$
\frac{\log H_p-p\log(L/d)}{L}\ \longrightarrow\
c\log(2c)-c
\quad\text{in probability}.
\tag{28}
$$

For the upper bound choose the zero vector in the minimum defining $H_p$. With $n=d-1$, the sphere moment formula gives

$$
\mathbb E H_p\le
n\frac{\Gamma(n/2)\Gamma(p+3/2)}
        {\Gamma(1/2)\Gamma(n/2+p+1)}.
$$

By Stirling's formula its log upper bound is $p\log(2p/d)-p+o(L)$. Here shifting the large gamma argument by $p+1=O(L)$ incurs an error $O((p+1)^2/d)$ beyond the linear log term. Apply Markov's inequality with any factor $d^\epsilon$.

For the lower bound retain the largest $K_0=\lfloor d^{1-c}/L\rfloor$ absolute coordinates of $G_*$. Write $J_*$ for the smallest retained absolute value, $M_*$ for the largest, and $D_*^0=\|G_*\|^2$. With high probability $J_*^2\ge 2cL$ since the expected count above that level is of order $d^{1-c}/\sqrt L$. As in §7,

$$
H_p\ge (J_*^2/D_*^0)^p H_0,\qquad
Z\ge K_0 J_*^2/D_*^0.
$$

In (24), $V_0\to1$ in probability by its mean and $t/K_0\to0$. Since $D_*^0/d\to1$ in probability, substitution yields the reverse side of (28). Also $r/(L/d)\to\alpha$ in probability. Consequently

$$
\frac1L\log\frac{r^{p+1}}{H_p}\to
c\log(\alpha/(2c))+c-1 .
$$

By (27) the squared bias converges to one below $\alpha_c=2c\exp(1/c-1)$ and zero above, also in mean.

### Preventing rare large off-target coefficients

Fix any $C_2>0$ and consider $1\le t\le C_2 L$. The inverse beta moment in (24) is uniformly bounded for the retained count just chosen. Conditional on the generating normals we therefore have

$$
\mathbb E\left[\frac{m_*^p}{H_p}\,\middle|\,G_*\right]
\le C\frac{M_*^{2p}D_*^0}{K_0 J_*^{2p+2}}.
\tag{29}
$$

For some $q>1$ with $qc<1$,

$$
\mathbb E M_*^{2pq}\le C_q(2L)^{pq}.
$$

Indeed for $z\ge1$ the tail at $M_*^2/(2L)>z$ is at most $2e^{-L(z-1)}$ and $z^{pq}\le e^{pq(z-1)}$. Integrating gives the asserted bound. For any fixed $q'>1$,

$$
\mathbb E J_*^{-2(p+1)q'}\le(2cL)^{-(p+1)q'}(1+o(1)).
$$

To verify this, the probability of $J_*<\sqrt{2cL}$ is at most $\exp(-c' d^{1-c}/\sqrt L)$ by binomial concentration. On the part above a small fixed $z_0>0$ this absorbs the factor $z_0^{-2(p+1)q'}$ and any $\exp(O(L\log L))$. Below $z_0$ integrate the bound $\Pr(J_*<z)\le 2^n(Cz)^{n-K_0+1}$. Choose $z_0$ so small that $2^n(Cz_0)^{n-K_0+1}\le e^{-c'n}$ for all large $n$. The inverse exponent is only $O(L)$, so this part too is negligible.

Apply Hölder to (29) with the indicated $q$ and two further fixed exponents whose reciprocals sum to $1-1/q$. The fixed-order norm of $D_*^0$ is $O(d)$. By independence of $r$ and (27),

$$
\sup_{1\le t\le C_2 L}\mathbb E\|h\|^2
\le d^{-1+c-c\log c+o(1)}=o(1).
$$

The exponent is negative exactly as needed for $0<c<1$. This is why the argument stops short of $c=1$.

### Late lengths

For $C_2 L<t<d$ and $q=p,2p,2p+2$ we have

$$
\mathbb E m_*^q\le (C_c L/d)^q,\qquad
\mathbb E r^{-q}\le (C_c d/t)^q
$$

once $C_2$ is sufficiently large. The first follows by bounding the maximum moment by the sum of the coordinate moments in the sphere formula, with $d^{1/q}$ bounded. The second follows from independence and chi-square moments. For instance use the integer $l=\lceil q\rceil<t/4$ and the products $\mathbb E W_t^{-l}=\prod_{j=1}^l(t-2j)^{-1}$ and $\mathbb E D_{d-t}^l=\prod_{j=0}^{l-1}(d-t+2j)$, then take the lower order norm. The constants can be kept independent of $C_2$.

Use $H_p\le m_*^p$, independence and (27). Expected squared bias is at most $(C_c d/t)^2(C_c L/t)^{2p}$ and expected off-target error at most $(C_c L/t)^p$ after enlarging constants. Choose the fixed $C_2>\alpha_c$ so large that these bounds are both $O(d^{-3})$. From $t=d$ there is exact recovery. Integration over $t/L$ on the bounded remaining interval now proves (8). The lower bound for the infimum over powers is (7). For the upper bound let $c\uparrow1$ after the dimension limit.

## 9. Scope

The negative result already uses the stated two minimum-norm fits on bounded, noiseless data. The positive cutoff result optimizes a larger class that respects the order of the first fit. It leaves the general worst-case choice of priming method to the separate adversarial literature. Neither the noisy statistical problem nor the other source questions about disjunctions, kernels and stretched examples follow from these arguments. These results are proposed for review. The formal checks cover the finite components identified in the accompanying scope note.
