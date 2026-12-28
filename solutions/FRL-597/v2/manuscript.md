# Learning from the visible walk in sequential calibration

For exact, unbinned binary calibration, the minimax exponent satisfies
\[
                       \gamma^\star>\frac{580275433}{10^9}=0.580275433.       \tag{1}
\]
The same lower bound holds with oblivious outcomes. Together with the earlier [transport upper bound](https://github.com/synth-laboratories/rl/blob/48af3707065b2ab7e265f90f8bece817986b15c0/solutions/FRL-597/v1/manuscript.md), this gives
\[
                  0.580275433 < \gamma^\star \le 125/206 .
\]
The exact exponent and its relation to $3/5$ remain open.

We use the two ordered walks, stationary change of law, first-walk likelihood and Jensen argument from [Noarov, §6, especially the proof of Lemma 6.2](https://arxiv.org/pdf/2612.31356v1#page=62). The reduction there gives a test that may look at one walk only. The second walk affects how the first one moves on paths that remain ordered. Summarizing the first walk by its current position can discard some of that information. We remember the observed walk on two time scales. A second test bounds the cost of the missing information. It is used only to prove the inequality and never to make a prediction. We can analyze the resulting test even though the observed process after the change of measure need not be Markov.

There are two further questions. Can one approximate the exponent without enumerating every rank history? And could a sharper version of the previous leaf estimate suffice to prove $\gamma^\star\le 3/5$? We give a finite algorithm for the first and a family of obstructions for the second.

* **Part A** proves the strict lower bound using a test of the observed walk. Its coefficients are given in §A.6.
* **Part B** computes an interval of width $O(\log m/m)$ using $2^{O(m^4)}$ bit operations. It compresses records at every prefix of the weighted rank game.
* **Part C** optimizes a moment over separated rank trees. A uniform estimate on this moment followed by the stated interpolation cannot give an upper endpoint below $\log_{10}4$. The entropy objective behaves differently on the very same class of trees.

The parts use separate equation numbers. They depend independently on Noarov's results. The checked components cover the algebraic and numerical argument in A and the finite approximations in B. The probability limits, bit costs and Part C are mathematical arguments in this paper. The earlier upper bound has its own proof and review.

## A. Two filters for one observed walk

### A.1. The interface and the bound

Let $p_t$ be a forecast in $[0,1]$, and $y_t$ a binary outcome. We study
\[
  \sum_{p\in[0,1]}\left|\sum_{t:p_t=p}(y_t-p)\right|.
\]
Only finitely many terms are nonzero. The adversary may know the forecast law before choosing an outcome. It does not see the fresh draw first. Write $\gamma=\gamma^\star$ for the exponent of the minimax expected error and $\alpha=2\gamma-1$. We use $\gamma\in[1/2,2/3]$ and the common exponent of adaptive and revealed-oblivious play from [Noarov, Theorem 1.1](https://arxiv.org/pdf/2612.31356v1#page=5). The ordinary oblivious value lies between them, so it has that exponent too. Existence of the logarithmic exponent yields the same infimum of admissible powers even when the bound at the endpoint itself is unknown.

Fix $s>0$, $\rho=e^{-s}$ and $\omega^2=1-\rho^2$. Let $P_s$ be the Gaussian transition with mean $\rho x$ and variance $\omega^2$ from $x$. We use the same symbol for its density. On $x<y$, the transition for two such walks killed on contact is
\[
 K_s((x,y),(x',y'))=P_s(x,x')P_s(y,y')-P_s(x,y')P_s(y,x'),\qquad x'<y'.
\]
It is strictly positive in the interior. Starting from $(-2,2)$, let $(X_i,Y_i)$ denote the positions. Use $\mathbb E_K$ for integration along the killed paths, without normalizing. For every integer $m\ge3$ and nonnegative continuous function $L$ of $X_1,\ldots,X_{m-1}$, [Lemmas 6.1](https://arxiv.org/pdf/2612.31356v1#page=62) and [6.5, equation (52)](https://arxiv.org/pdf/2612.31356v1#page=66) of Noarov imply
\[
 \mathbb E_K[{\bf 1}_{X_m\le-2,\,Y_m\ge2} L^\alpha]
       \le e^{-(5-7\gamma)sm}(\mathbb E_{P_s} L)^\alpha.            \tag{2}
\]
The law on the right is the unrestricted single walk started at $-2$. We use strictly positive tests with expectation one. The discrete rank construction, reflection argument and repetition on logarithmic time scales giving (2) are prior results.

Use coordinates $c=(x+y)/2$, $d=(y-x)/2>0$, hence $x=c-d$. Write $\mu$ for two independent standard Gaussians conditioned on $x<y$. Its density in $(c,d)$ is $2e^{-c^2-d^2}/\pi$. For functions of this pair write
\[
 \Gamma(u,v)=(u_c v_c+u_d v_d)/2,\qquad
 \langle u\rangle=\frac{\int u g^2\,d\mu}{\int g^2\,d\mu}.
\]
Here $g$ is any nonzero polynomial divisible by $d$. Set $Z_0=\int g^2\,d\mu$. For every polynomial $u$ on the half-plane write
\[
 \mathcal H_g u=g\big(cu_c+du_d-\tfrac12\Delta u\big)
             -\nabla g\cdot\nabla u.
\]
Choose a polynomial $h(x)$ on the line and a scalar $D>0$. For each $j=1,\ldots,J$ choose a rate $a_j>0$, a polynomial $f_j(x)$ on the line, and polynomials $p_j,u_j$ on the half-plane. Put
\[
\begin{aligned}
 e&=Z_0^{-1}\int\Gamma(g,g)\,d\mu,\qquad
 w_j=(1+a_j)x-2h-2\sum_{\ell=1}^J\frac{f_\ell}{a_j+a_\ell},
 \qquad v_j=w_j-Df_j,\\
 b_j&=(w_j+Df_j)p_j-D\{a_jp_j^2+\Gamma(p_j,p_j)\},\\
 t_j&=\frac{-v_j^2+2\Gamma(v_j,u_j)-a_j\Gamma(u_j,u_j)}{4a_j D},\\
 B&=\left\langle xh-h'-h^2-x\sum_j f_j +\sum_j(b_j+t_j)\right\rangle
      -\frac1{Z_0}\sum_j\frac{\int(\mathcal H_g u_j)^2\,d\mu}{4a_jD}.
\end{aligned}                                                     \tag{3}
\]
Here $h'$ denotes differentiation in the scalar argument. We prove that
\[
                   5-7\gamma \le e-\alpha B .                     \tag{4}
\]
Only $h,f_j,a_j$ specify the observed test. The function $g$ changes the joint path law in the proof. The polynomials $p_j,u_j$ control opposite sides of an inverse operator. No Poisson equation needs to be solved exactly.

### A.2. Paying for the joint law

Let $F=|g|$, $Z_0=\int g^2\,d\mu$, and $Z_s=\int F K_s F\,d\mu$. With integrals against the transition understood, define
\[
 \nu_s(dz)=Z_s^{-1}F(z)K_sF(z)\,\mu(dz),\qquad
 Q_s(z,dz')=\frac{K_s(z,dz')F(z')}{K_sF(z)},\qquad z=(c,d).
\]
By detailed balance for the Gaussian pair, also valid for its reflected term, the measure $\nu_s(dz)Q_s(z,dz')$ is symmetric. Thus $Q_s$ is a self-adjoint contraction in $L^2(\nu_s)$ and preserves $\nu_s$. Its denominator is positive everywhere on $d>0$. The entropy cost per step relative to the killed transition is
\[
 C_s=\int\log \frac{F}{K_sF}\,d\nu_s
 \ \le\ \frac{Z_0-Z_s}{Z_s}
 \ \le\ \frac{\int g(I-K_s)g\,d\mu}{Z_s}.                          \tag{5}
\]
The stationary expectation uses the identical marginals for the log numerator and denominator. The logarithms are integrable. For instance $u|\log u|\le C(1+u^2)$ on $u>0$, and each of $F,K_sF$ is bounded by a polynomial in the norm of $z$ for fixed $s$. Zeros of $F$ have zero $\nu_s$ mass. The inequalities use $\log t\le t-1$ and $F(z)F(z')\ge g(z)g(z')$.

As $s\downarrow0$, we have $Z_s\to Z_0$ and all polynomial moments of $\nu_s$ converge to those of $g^2\mu/Z_0$. Indeed, for fixed initial $z$ the unrestricted endpoint can be written $\rho z+(\omega/\sqrt2)\xi$ with $\xi$ standard normal in the plane. The ordered transition subtracts the endpoint reflected in $d=0$ on the event the unrestricted endpoint has negative $d$. The probability of that event tends to zero for fixed positive $d$, and Gaussian moments dominate the integrals.

Write $(u,v)_s=\int uv\,d\nu_s$. We need two limits for the energy.
\[
 \lim_{s\downarrow0}\frac{\int g(I-K_s)g\,d\mu}{s}
    =\int\Gamma(g,g)\,d\mu,\qquad
 \lim_{s\downarrow0}\frac{(u,(I-Q_s)v)_s}{s}
    =\langle \Gamma(u,v)\rangle                                   \tag{6}
\]
for polynomials $u,v$. For the first, extend $g$ oddly across $d=0$. Its boundary values are zero and the extension is continuously differentiable with polynomial growth of the gradient. By reflection the numerator equals the ordinary Gaussian integral of the extended function times its difference from its one-step expectation. By reversibility it is half the mean squared increment. Dividing an increment by $\sqrt{s}$ gives the gradient dotted with $\xi$ in the limit. The mean value bound gives an integrable dominator for the product of scaled increments since $|1-\rho|/\sqrt s$ and $\omega/\sqrt{2s}$ are bounded for $0<s\le1$.

For the second limit, the numerator is
\[
 \frac1{2Z_s}\int F(z)F(z')\{u(z')-u(z)\}\{v(z')-v(z)\}\,
                  \mu(dz) K_s(z,dz').
\]
Use the same argument on the unrestricted positive endpoints. On the reflected negative endpoints the distance from $z$ to the reflected point is no greater than the original displacement. Thus the same polynomial domination works and the subtracted term tends to zero after scaling. This also proves (6) when either polynomial has nonzero boundary values. From (5) and (6), $\limsup_{s\downarrow0}C_s/s\le e$.

### A.3. Reading the first walk

For $r_j=e^{-a_j s}$ maintain the $J$ memories before each observation by
\[
 U_{1,j}=0,\qquad U_{i+1,j}=r_j U_{i,j}+s f_j(X_i),\qquad
 b_i^{\rm obs}=h(X_i)+\sum_j U_{i,j}.
\]
Use
\[
 L=\prod_{i=1}^{m-2}\exp\left\{b_i^{\rm obs}(X_{i+1}-\rho X_i)
                           -\omega^2(b_i^{\rm obs})^2/2\right\}.    \tag{7}
\]
This is positive and continuous. Each factor has conditional mean one under the unrestricted first walk by the Gaussian moment formula. Thus $\mathbb E_{P_s}L=1$, even for high degree polynomials.

For the lower estimate on the left of (2), start the intermediate positions $1,\ldots,m-1$ at $\nu_s$ and run $Q_s$. Integrate the final transition over the required terminal region. The first and last steps cost only a bounded amount in expected log likelihood at fixed $s$. In detail, the initial transition from $(-2,2)$ has Lebesgue density at $(c,d)$ bounded below by $c_s e^{-M_s(c^2+d^2)}\min(1,d)$ with $c_s,M_s>0$. The same lower bound, with possibly different constants, holds for the probability of a terminal step from $(c,d)$ to the region by using a compact rectangle strictly inside it. These follow by factoring the killed density into the direct Gaussian product times $1-\exp(-4\rho d d'/\omega^2)$. The Gaussian tail bound for $\nu_s$ with a polynomial factor makes both log costs integrable, including $|\log d|$ at the boundary. Its own density has finite log integral in absolute value by the argument after (5).

Jensen's inequality for the logarithm, applied with this intermediate path law, now gives
\[
       -(5-7\gamma)sm\ \ge\
        \alpha\,\mathbb E_{\nu_s,Q_s}\log L-(m-2)C_s-O_s(1).
\]
In particular
\[
 5-7\gamma \le C_s/s-\alpha B_s,\qquad
 B_s=\lim_{m\to\infty}\frac1{sm}\mathbb E_{\nu_s,Q_s}\log L .        \tag{8}
\]
For existence of the limit, extend the stationary chain to integer times. The series
\[
 U_j=s\sum_{t\ge1}r_j^{t-1} f_j(X_{i-t})
\]
converges in $L^2$. Its distance there from $U_{i,j}$ is at most $s r_j^{i-1}\|f_j\|_2/(1-r_j)$. The resulting error in the expected log of factor $i$ is $O_s(\max_j r_j^{i-1})$ by Cauchy–Schwarz. Thus $B_s$ is the stationary expected log factor with these infinite histories, divided by $s$. No infinite history is supplied to the test in (7).

### A.4. Keeping the cross terms

Use $R_j=s(I-r_j Q_s)^{-1}$. The bounded inverse exists by the geometric series. Write
\[
 \lambda_j=(1-r_j)/s,\qquad A_j=r_j(I-Q_s)/s.
\]
Then $A_j$ is positive semidefinite, $R_j=(\lambda_j I+A_j)^{-1}$ and $0<R_j\le I/\lambda_j$. In particular $\lambda_j\to a_j$ and $\|Q_sR_j-R_j\|=O(s)$ by $r_j Q_sR_j=R_j-sI$. For any polynomial $b$ of the current pair,
\[
\begin{aligned}
 \mathbb E[U_j b]&=(f_j,Q_sR_j b)_s,\\
 (1-r_j r_\ell)\mathbb E[U_j U_\ell]
   &=s\{(f_j,R_j f_\ell)_s+(f_\ell,R_\ell f_j)_s-s(f_j,f_\ell)_s\},\\
 \frac{\mathbb E[U_j(X_{i+1}-\rho X_i)]}{s}
   &=\frac{r_j^{-1}-\rho}{s}(f_j,Q_s R_j x)_s
                  -r_j^{-1}(f_j,Q_s x)_s .
\end{aligned}                                                      \tag{9}
\]
The first identity sums the past lags. For the second, expand the product after one memory update and use stationarity. Substitute the first identity into both mixed terms and use $r_j Q_sR_j=R_j-sI$. For the third, condition on the present and apply the first identity to $(Q_s-\rho I)x$. The same resolvent relation removes one power of $Q_s$.

We can now remove the shifted observations from the score exactly, at every step size. Put
\[
 d_j=r_j^{-1},\quad l_j=(d_j-\rho)/s,\quad
 c_{j\ell}=\frac{s}{1-r_jr_\ell},\qquad \kappa_s=\omega^2/(2s).
\]
The scalar $d_j$ is unrelated to the coordinate $d$. Define
\[
\begin{aligned}
 w_{s,j}&=d_j l_j x-2\kappa_s d_j h-2\kappa_s\sum_\ell c_{j\ell}f_\ell,\\
 b_s&=\frac{(h,Q_s x-\rho x)_s}{s}-\kappa_s(h,h)_s\\
 &\quad+\sum_j\left\{-d_j(f_j,Q_s x)_s-sd_j l_j (f_j,x)_s
       +2s\kappa_s d_j(f_j,h)_s+s\kappa_s\sum_\ell c_{j\ell}(f_j,f_\ell)_s\right\}.
\end{aligned}
\]
Then the exact expected score is
\[
                     B_s=b_s+\sum_j(f_j,R_j w_{s,j})_s.             \tag{10}
\]
Indeed, in (9) replace each $Q_s R_j b$ by $d_j(R_j b-sb)$. The quadratic cost of the memories uses the ordered double sum in the middle line of (9). Interchanging the two indices in its second term gives two equal contributions, including on the diagonal. The negative $s(f_j,f_\ell)_s$ in (9) contributes the **positive** last term of $b_s$.

We have $d_j\to1$, $l_j\to1+a_j$, $\kappa_s\to1$ and $c_{j\ell}\to1/(a_j+a_\ell)$. Thus $w_{s,j}$ tends coefficientwise to $w_j$. By (6),
\[
 b_s\longrightarrow\left\langle xh-h'-h^2-x\sum_j f_j\right\rangle ,
\]
since $\Gamma(h(x),x)=h'(x)$. All the polynomials lie in fixed finite-dimensional spaces, so (6) also applies to coefficientwise converging arguments by bilinearity on a fixed monomial basis. We need no convergence of the inverse operators.

### A.5. Two tests for an inverse operator

Temporarily omit the index $j$ and use $(\cdot,\cdot)$ for $(\cdot,\cdot)_s$. Polarization writes $4D(f,Rw)$ as the difference of the quadratic forms of $R$ at $w+Df$ and $v=w-Df$. Here and throughout the finite-step calculation $w=w_{s,j}$, with its coefficientwise limit used only at the end. For any $p$ the first form is at least
\[
               4D(w+Df,p)-4D^2(p,(\lambda I+A)p).
\]
The remainder is the form at $w+Df-2D(\lambda I+A)p$. The second form has the following upper bound for every $u$,
\[
 \lambda(v,Rv)\le (v,v)-2(v,Au)+\lambda(u,Au)+(Au,Au).             \tag{11}
\]
Indeed the right side minus the left is $\lambda(y,Ay)+(Ay,Ay)$ for $y=Rv-u$. Choosing zero would throw away the last three terms. For the specific coefficients below that weaker calculation fails to reach (1).

Equation (6) applies to all terms except $(Au,Au)$. The next lemma is the reason for using the particular kernel tilt in §A.2. It eliminates all divisions by $g$ in the final answer.

**Squared-generator limit**

For each polynomial $u$, even one with nonzero boundary value,
\[
 \lim_{s\downarrow0}\left\|\frac{(I-Q_s)u}{s}\right\|_{\nu_s}^2
       =\frac1{Z_0}\int(\mathcal H_g u)^2\,d\mu.                   \tag{12}
\]
To prove this put $\sigma=\omega/\sqrt2$ and $z'=\rho z+\sigma \xi$ for a standard normal vector $\xi$. Extend $F$ oddly in the second coordinate and $u$ evenly. Use $\widetilde F,\widetilde u$ for these extensions. The left side before taking the limit is
\[
 \frac1{Z_s}\int\frac{F(z)}{K_s F(z)} N_s(z)^2\,d\mu,\qquad
 N_s(z)=s^{-1}\mathbb E[\widetilde F(z')\{u(z)-\widetilde u(z')\}].
                                                                    \tag{13}
\]
Reflection gives this identity. We verify domination of both factors separately for $0<s\le \log 2$.

First, write $g=d\,q$. Restrict the integral for $K_sF(z)$ to $\xi_1\in[-1,1]$ and $\xi_2\in[1,2]$. In this rectangle $d'\ge \rho d+\sigma$. The killed density is the direct density multiplied by $1-\exp(-2\rho dd'/\sigma^2)$. The product of that multiplier with $d'$ is at least $c_0d$ for an absolute $c_0>0$. To see this, if $d\le \sigma$ the multiplier is at least a constant times $d/\sigma$, and if $d>\sigma$ it is bounded below by a constant. Thus $K_s F(z)$ dominates a constant times $d$ times the integral of $|q(\rho z+\sigma\xi)|$ over the fixed rectangle. On polynomials of degree at most $\deg q$, that last integral controls the sum of absolute coefficients in $\xi$ by equivalence of norms. Evaluate at $\xi=(1-\rho)z/\sigma$, of norm at most $2\|z\|$. This proves
\[
                F(z)/K_s F(z)\le C(1+\|z\|)^{\deg q}.              \tag{14}
\]
No lower bound on $q$ at interior points has been used.

Second, for both extended functions a difference is bounded by $C\|z'-z\|(1+\|z\|+\|z'\|)^C$. For $\widetilde F$ on opposite sides of the boundary use $|d|+|d'|=|d-d'|$ and the factor $d$ in $g$. In (13) subtract and add $F(z)$ in the first factor. The product of two differences now has a polynomial bound after taking expectation and dividing by $s$, since $\|z'-z\|\le C\sqrt{s}(\|z\|+\|\xi\|)$. In the term multiplied by $F(z)$ replace $\widetilde u(z')$ by the original polynomial $u(z')$. The error is supported on $d'<0$ and bounded before division by $s$ by $d|d'|$ times a polynomial in $\|z\|+\|z'\|$. Here $d|d'|\le |d-d'|^2/4$. Finally $\mathbb E[u(z)-u(z')]/s$ is polynomially bounded by Taylor expansion, since the mean displacement is $(\rho-1)z$ and $\sigma^2\le s$. This proves the required uniform polynomial bound for $N_s$.

At fixed $d>0$ with $g(z)\ne0$ both functions are smooth in a neighborhood of $z$. The probability of leaving any fixed such neighborhood decays exponentially in $1/s$, so polynomially weighted errors there vanish after the division by $s$. Taylor expansion with $\sigma^2/s\to1$ gives
\[
 N_s(z)\ \longrightarrow\ F(z)(z\cdot\nabla u-\Delta u/2)
                    -\nabla F(z)\cdot\nabla u
          =\operatorname{sgn}(g(z))\,\mathcal H_g u(z).
\]
The ratio in (14) tends to one at these points. The zero set of the nonzero polynomial has measure zero by slicing and the one-variable root bound. Dominated convergence now proves (12).

As $r_j\to1$, (6) and (12) apply to (11) and the preceding lower test. Substitution into (10) yields $\liminf B_s\ge B$. Taking $s$ to zero in (8) with $\alpha\ge0$ and the upper bound on $C_s/s$ proves (4).

### A.6. A rational witness

Use two memories with $a_1=2$, $a_2=14$ and $D=4$. All entries in the table are in units of $10^{-8}$. A row marked x gives the coefficients in increasing powers of $x$. A row marked $j$ gives coefficients of $d^j,cd^{j-1},\ldots,c^j$, in that order. Multiply the first polynomial by $d$ to obtain $g$.

| Polynomial | Row | Integer coefficients |
| --- | --- | --- |
| $g/d$ | 0 | $100000000$ |
| $g/d$ | 1 | $1237350,-12844890$ |
| $g/d$ | 2 | $3083570,1535950,-1862910$ |
| $g/d$ | 3 | $-1197980,683290,218100,17740$ |
| $g/d$ | 4 | $153240,-177100,40890,-61900,28580$ |
| $h$ | x | $-85010316,-62192901,-15733830,-1075489,299352,47011$ |
| $f_1$ | x | $0,34501654,4872853,-741574,-58117,22519$ |
| $f_2$ | x | $0,347490789,176918247,22454436,-4329627,-904122$ |
| $p_1$ | 0 | $-12280193$ |
| $p_1$ | 1 | $-453539,18772530$ |
| $p_1$ | 2 | $-12995770,-125673,867365$ |
| $p_1$ | 3 | $7006053,-1269900,41575,-58207$ |
| $p_1$ | 4 | $-2272437,511734,65977,6436,-10210$ |
| $p_1$ | 5 | $416171,-111370,-44850,25250,-5097,1560$ |
| $p_1$ | 6 | $-32463,11828,3068,-1303,-861,101,-21$ |
| $p_2$ | 0 | $-6495358$ |
| $p_2$ | 1 | $-4393231,21505833$ |
| $p_2$ | 2 | $-20274305,-3701933,4884921$ |
| $p_2$ | 3 | $17866128,-5576056,-993118,715510$ |
| $p_2$ | 4 | $-7602021,4523033,-1396471,320938,-99817$ |
| $p_2$ | 5 | $1594250,-1205644,484587,-148659,97324,-23640$ |
| $p_2$ | 6 | $-132069,113427,-33893,-16171,6109,-191,47$ |
| $u_1$ | 0 | $0$ |
| $u_1$ | 1 | $-477778,81063684$ |
| $u_1$ | 2 | $-57242751,182979,-4077888$ |
| $u_1$ | 3 | $28511849,5663035,-229611,337996$ |
| $u_1$ | 4 | $-10153925,-2087189,-556960,-28716,58402$ |
| $u_1$ | 5 | $2031285,443024,374386,-165386,30930,-11874$ |
| $u_1$ | 6 | $-167722,-52743,-34544,8834,8232,-238,62$ |
| $u_2$ | 0 | $0$ |
| $u_2$ | 1 | $-1771135,40566782$ |
| $u_2$ | 2 | $-54813388,16284233,-36494593$ |
| $u_2$ | 3 | $15064450,61925584,5586917,-5803669$ |
| $u_2$ | 4 | $-3652963,-49471557,13616820,-2057146,735186$ |
| $u_2$ | 5 | $932269,14279998,-5110899,859316,-710545,185087$ |
| $u_2$ | 6 | $-112391,-1493211,480539,196919,-67448,1764,-413$ |

The $(c,d)$ law is a product of a centered normal of variance $1/2$ and an independent half-normal of that variance. For either variable the even moment of order $2j$ is $(2j)!/(4^j j!)$. Odd moments of $c$ vanish and the $d$ moment of order $2j+1$ is $j!/\sqrt\pi$. Write $[r,t]=r+t/\sqrt\pi$. Multiplying out (3) gives
\[
 \begin{aligned}
 Z_0&=[1757938664119567,-81704459933952]/(32\cdot10^{14}),\\
 Z_0 e&=[1780045924703117,-101230377137088]/(32\cdot10^{14}),\\
 Z_0 B&=[-399629300578063128723575541837231782461,\\
       &\hspace{16mm}400\cdot1773649153914038518879354243092739489]/
                      (2809856\cdot10^{30}).
 \end{aligned}
\]
A direct coefficient check uses the convolution of the two degree tables and the derivative $c^i d^j\mapsto i c^{i-1}d^j$ or $j c^i d^{j-1}$. The square in (12) is a polynomial of degree at most 22 after expansion. An independent simplification of its mixed terms is the integration by parts identity $\int g v\mathcal H_g u\,d\mu=\int g^2\Gamma(v,u)\,d\mu$. The boundary term vanishes because of the factor $g^2$.

Using $56418958354775/10^{14}<1/\sqrt\pi<56418958354776/10^{14}$ gives $Z_0>1/2$, $0.42<B<0.43$ and at $\theta=23211/40000$,
\[
                Z_0\{5-7\theta-e+(2\theta-1)B\}>10^{-6}.
\]
At $\theta=580275433/10^9$ the same two endpoint substitutions give a strictly positive lower bound greater than $4\cdot10^{-10}$. Both margin tests are affine in $1/\sqrt\pi$.

The enclosure follows by taking 18 and 19 alternating terms in the two arctangents in $\pi=16\arctan(1/5)-4\arctan(1/239)$ and squaring. The expression in braces decreases strictly in $\theta$, and by (4) is nonpositive at $\gamma$. This proves (1).

This witness uses the same two decay rates for every experiment length. Neither the tilt nor either half-plane test polynomial is observable. The variational estimate supplies no converse for arbitrary optimal forecasting strategies. In particular it leaves the exact exponent open.

### A.7. Matching the checked estimates to the walks

Fix $s>0$. Write $n=m-2$. In this section index the intermediate points by $z_0,\ldots,z_n$, so that $z_i=(X_{i+1},Y_{i+1})$ in the coordinates of (2). When evaluating $F$ or $K_sF$, change to the $(c,d)$ coordinates of A.2. Denote the density of $\nu_s$ in $(x,y)$ by $q_s$, the initial point by $z_*=(-2,2)$ and the final region by $D_*$. Put
\[
 \begin{aligned}
 e(z)&=\log(K_s(z_*,z)/q_s(z))+\log F(z),\\
 t(z)&=\log K_s(z,D_*)-\log F(z),\\
 c_s(z)&=\log(F(z)/K_sF(z)).
 \end{aligned}
\]
Take arbitrary finite values off the interior support where a logarithm is undefined. These changes do not affect the calculations because $g$ is a nonzero polynomial and the densities are absolutely continuous. The integrability checks are in A.2 and A.3.

On the two-sided stationary path space with marginal $\nu_s$ and transition $Q_s$, let $S_i$ be the logarithm of factor $i+1$ in (7) divided by $s$. In particular the predictor starts with zero memories at $z_0$. The logarithm of the ratio of the integrand on the left of (2), with the final step integrated out, to the stationary density of the intermediate positions is
\[
 A_n=e(z_0)+t(z_n)+\sum_{i=0}^{n-1}\big(\alpha s S_i-c_s(z_i)\big).
\]
Indeed each transition contributes $\log K_sF(z_i)-\log F(z_{i+1})$. After adding and subtracting $\log F(z_i)$ the unused terms telescope. The same law therefore gives both the expected scores and, from (2),
\[
             \mathbb E\exp\{A_n+(5-7\gamma)s(n+2)\}\le1.
\]
This inequality for the displayed path functions is the input called `WalkBound` in the formal statement. Its derivation uses the external reduction and the normalization of (7).

For the integral rules in the proof, take a function to have mean $a$ if it is integrable with integral $a$. Take a path observable to represent an $L^2$ vector if it is square integrable and belongs to that equivalence class. Products then have means given by inner products. Use the real $L^2$ spaces of current-state and path observables, the current-state embedding and the time shift. The latter preserves inner products. The Markov property supplies the transition identity, including for infinite-history memories by $L^2$ convergence. The polynomials $x,h,f_j$ read at each time are the specified representatives. These choices verify the interface independently of the numerical exponent.

The checked proof identifies the expected score from these readings, compares the memory started at zero with its stationary version, and takes the limit of the expected one-step score. The inequality $1+u\le e^u$ applied on this same space bounds the partial sums of
\[
              \alpha s\,\mathbb E S_i-C_s+(5-7\gamma)s
\]
by the constant $-\mathbb E e(z_0)-\mathbb E t(z_0)-2(5-7\gamma)s$. A positive limiting summand would contradict this bound. This proves (8) and permits the finite operator estimate of A.4.

The remaining passage $s\downarrow0$ is analytical. The energy numerator in (5) is $\int g(I-K_s)g\,d\mu$. The lower estimate of A.5 tends to $B$ by (6) and (12), including the factors $r_j$ in $A_j$. These are limits of explicit estimates. They require no compactness or convergence of $R_j$ as $s$ varies. Applying the checked numerical inequality to the resulting scalar bound gives the strict lower endpoint.

## B. Computing the exponent with compressed rank histories

Write $\gamma^\star$ for the minimax exponent of cumulative **unbinned** binary calibration error. For every integer $m\ge3$ the procedure below returns a rational $a_m$ satisfying
\[
 a_m\le\gamma^\star\le a_m+\frac{12+\tfrac12\lceil\log_2(m+1)\rceil}{m}.
                                                               \tag{1}
\]
It uses $2^{O(m^4)}$ bit operations. Thus one can approximate the exponent to additive accuracy $\epsilon$ in time
\[
 2^{O((\epsilon^{-1}\log(2/\epsilon))^4)}
\]
plus polynomial time in the length of a rational accuracy input $0<\epsilon<1$. The bound is large. It gives neither a calibrated forecasting runtime nor a competitive numerical interval at small $m$.

Noarov already gives effective approximation by finite search in [Corollary A.2](https://arxiv.org/pdf/2612.31356v1#page=71). Enumerating full histories up to the indicated game sizes can require doubly exponential time in the scale parameter $m$. We give a smaller upper bound for computing an interval, without a complexity lower bound on alternative algorithms. Our construction also approximates the individual weighted prefix and sign games in quasipolynomial time in their two numerical parameters at fixed relative precision. It rests on two facts. Strict record sums are monotone functions of the threshold on subsequent ranks. Rounding these functions when two equal-length blocks merge bounds the number of roundings per contribution by the logarithm of the horizon, even when the adversary stops early.

### B.1. Rank game and pointwise approximation

In [Noarov's Definition 1.5](https://arxiv.org/pdf/2612.31356v1#page=8), the adversary supplies $x_t\in[n]$, then the rule chooses $w_t>0$ as a function of the prefix. At any prefix, a strict positive record is an index $i$ whose rank is smaller than **every** subsequent rank so far. A strict negative record has the reversed inequalities. The final index is both. The adversary may stop after any step up to $h$, taking the larger of the sums of $w_i$ on positive records and $1/w_i$ on negative records. Minimize this worst payoff to define $W_{\rm pre}(n,h)$. We assume $n,h\ge1$.

For the sign game, choose a positive or negative sign in place of a weight. The payoff after $h$ steps is the sum of the counts of matching records of the two signs. Ranks may repeat. This is exactly the value $S(n,h)$ of sign preservation with reuse by [the equivalence in Section 2.4](https://arxiv.org/pdf/2612.31356v1#page=27). We use this arbitrary-rank game for the computation. There is no stopping decision here. Repeating the last rank preserves the number of previous matching records except that it replaces the final matching record by another.

**Finite-game claim.** For either value $V$ and for an integer $D\ge1$, we compute rational bounds $A\le V\le B\le(1+1/D)A$. With $M=1+\lceil\log_2(2nh)\rceil$, the time and storage are bounded by
\[
                       2^{O(DM^4)}.                              \tag{2}
\]
In the weighted game a finite-memory strategy realizes cost at most $B$. It uses $O(DM^4)$ bits of changing state in addition to the precomputed table. The same applies in the arbitrary-rank sign game.

Let $d=\lfloor\log_2 h\rfloor$, $K=2D(d+1)$, $b=1+1/K$, and take the least integer $J\ge0$ with $b^J\ge n$. The grid of allowed weights comprises $b^j$ for $-J\le j\le J$. Choosing unit weights guarantees $n$, because record ranks for each sign are distinct. A strategy ever choosing a weight outside $[1/n,n]$ costs more than $n$, since the adversary can stop there. We can therefore optimize on that compact box, where a minimum exists by continuity and finiteness of the tree. Round each choice up to a grid point. Positive weights increase by a factor of at most $b$, inverse weights cannot increase, and zeros never occur. The exact-payoff grid value $V_g$ thus satisfies
\[
                   V\le V_g\le bV.
\]
For the sign game no restriction is needed and $V_g=V$.

**Two functions per block**

For a nonempty time block $U$ store its minimum rank $l_U$ and maximum rank $r_U$. Let $F_U(k)$ sum the weights of its strict positive records **within the block** with rank $<k$. Let $G_U(k)$ sum inverse weights of its strict negative records with rank $>k$. In the sign game use the zero-one indicators of the corresponding sign as contributions. The domain of both functions is $\{0,\ldots,n+1\}$. They are monotone in opposite directions. For an older block $U$ followed by $V$ we have
\[
\begin{split}
 F_{UV}(k)&=F_U(\min(k,l_V))+F_V(k),\\
 G_{UV}(k)&=G_U(\max(k,r_V))+G_V(k).
\end{split}                                                     \tag{3}
\]
An earlier positive record survives precisely when its rank is strictly less than the new minimum. Equality destroys the record. The analogous test uses the maximum. The two extrema themselves merge exactly. For the whole history evaluate the positive function at $n+1$ and the negative one at zero, using maximum or sum according to the game.

Write the current prefix from left to right in blocks of distinct, decreasing power-of-two lengths. To append a move add a singleton and repeatedly merge the last two blocks if their lengths agree. Keep singleton functions exactly. At each merge, combine the stored functions as in (3), then round down **each resulting value** to zero if zero and otherwise to the largest integer power of $b$ at most that value. Use the same $b$ in the sign game. For a block of length $2^j$ we have at each threshold
\[
  b^{-j} F_U \le \widehat F_U\le F_U,\qquad
  b^{-j} G_U \le \widehat G_U\le G_U.                            \tag{4}
\]
The induction uses nonnegative addition and one rounding per level. The arguments at which either child is evaluated are exact because the extrema never round. In particular, profiles that are zero at a given threshold remain zero there.

To score the current prefix, combine the remaining blocks **without further rounding** by (3). This computation does not alter stored blocks. The displayed score $\widehat C$ satisfies $b^{-d}C\le\widehat C\le C$ for the true prefix score $C$. In the sign game we only need this at the terminal prefix. Nothing here assumes a distribution of future ranks.

**Backward induction on the compressed states**

A state consists of the time and this list of rounded blocks. The next state is determined by the state, next rank and action. The current rounded payoff depends only on the state. In the weighted game assign to a noninitial state $s$ at time $t<h$ the value
\[
 \max\left\{\widehat C(s),\ \max_x\min_w
            \widehat V(\operatorname{append}(s,x,w))\right\}.
\]
At the initial state use only the continuation term. At time $h$ use only the payoff. In the sign game omit the stopping term at every nonterminal state and minimize over signs. These are the exact recursions of the rounded-payoff games, even if a full-history player could distinguish histories leading to the same compressed state. Indeed the two continuations have identical moves, identical displayed payoffs, and identical future states under any given moves. Induction on remaining time supplies an optimal deterministic state rule and a matching adversarial rule.

Write $Z$ for the initial value. On the full grid-action tree the payoff inequalities hold for every play and every stopping decision. They therefore survive minimization and maximization,
\[
 b^{-d} V_g\le Z\le V_g,\qquad
              Z/b \le V \le b^d Z .                              \tag{5}
\]
For the sign game one may use $Z$ on the left. The stored minimizing rule has true worst cost at most $b^d Z$. The interval has ratio at most $b^{d+1}\le \exp(1/(2D))\le1+1/D$, by $\log(1+t)\ge t/2$ on $[0,1]$.

**Size and exact arithmetic**

Every positive entry remains at least $b^{-J}$, since addition of nonnegative entries followed by rounding down cannot fall below either nonzero summand. Entries are at most $hb^J$. Thus all nonzero entries are among the powers indexed from $-J$ through $J+\lceil\log_b h\rceil$. The number of possible levels including zero is $O(KM)=O(DM^2)$. One monotone profile can be stored by the first threshold attaining or exceeding each positive level in its direction of increase, with a sentinel for unattained levels. This costs $O(DM^3)$ bits because a threshold costs $O(M)$ bits. There are at most $d+1$ blocks. Extrema and lengths fit within the claimed state bound. Monotonicity holds after every pointwise rounding.

Enumerate reachable states from the start, storing exact integer codes and deterministic transitions, and solve backwards. There are at most $2^{O(DM^4)}$ states. Even scanning all thresholds and adversarial ranks at each step fits (2). Powers of $(K+1)/K$ with the indicated positive and negative indices have bit size $O(DM^2\log(2K))$. They can be formed by multiplication, with $J$ and the upper index found by comparisons. Each rounded addition works on two such powers. For scoring, sums involve at most two profile evaluations per remaining block. Minima and maxima select an existing score. All intermediate rational arithmetic thus costs polynomial time in $D,M$ per operation. A simple deterministic table search, even linear in the state count, suffices for (2). No real-arithmetic oracle or exact logarithm is required.

### B.2. An interval for the exponent

For $X=2^m$, $L=m+1$, let
\[
 P(X)=\max_{n^2h\le X} nW(n,h)
\]
where the fixed-length game $W$ takes half the sum of its two weighted record sums at the end. We use the quantitative inequality in [Noarov's proof of Proposition 4.1 from Lemma A.1](https://arxiv.org/pdf/2612.31356v1#page=69), and [Proposition 2.3](https://arxiv.org/pdf/2612.31356v1#page=26) with [Theorem 1.6](https://arxiv.org/pdf/2612.31356v1#page=9). They give
\[
 (XL/4)^{\gamma^\star}\le512L P(X),\qquad
 P(X)\le\max_{n^2h\le X} n W_{\rm pre}(n,h)\le X^{\gamma^\star}.   \tag{6}
\]
For the right-hand inequality $n=1$ is harmless since the prefix value is one. The exponent equals that for ordinary oblivious outcomes and for adaptive play by [Noarov's Theorem 1.1](https://arxiv.org/pdf/2612.31356v1#page=5) and the comparison between adversaries.

Compute the weighted prefix bounds in (5) with $D=1$ at every feasible pair. One can use only $h=\lfloor X/n^2\rfloor$ for each $n$, by monotonicity of the true prefix game. Let $Q$ be the maximum of $n Z/b$ over those pairs. We now have
\[
 Q\le X^{\gamma^\star},\qquad P(X)\le2Q .
\]
Let $a_m=\max(1/2,\lfloor\log_2 Q\rfloor/m)$, computed by integer comparisons. Then $a_m\le\gamma^\star$ and $Q<2^{1+ma_m}$. Substitution in (6) gives
\[
 (\gamma^\star-a_m)m
 <11+\log_2 L-\gamma^\star(\log_2 L-2)
 \le12+\tfrac12\log_2 L,
\]
because $L\ge4$ and $\gamma^\star\ge1/2$. This proves (1). The number of games is at most $2^{O(m)}$, and $M=O(m)$ throughout. Starting at $m=3$ and doubling until the rational error in (1) is below the desired tolerance uses $m=O(\epsilon^{-1}\log(2/\epsilon))$, giving the stated complexity.

### B.3. Scope and credit

The rank games, their equivalence to the calibration exponent, the prescribed-size bound (6) and the existence of an effective approximation all come from [Noarov](https://arxiv.org/abs/2612.31356). Sign preservation with reuse builds on [Dagan, Daskalakis, Fishelson, Golowich, Kleinberg and Okoroafor](https://arxiv.org/abs/2406.13668v4). The use of successive binary merges to limit accumulated approximation errors is the standard merge-and-reduce method. See, for example, [*Streaming statistical models via Merge & Reduce*](https://link.springer.com/article/10.1007/s41060-020-00226-0). The proposed contribution is the record profiles, their game-preserving approximate recursion and the resulting bit complexity. The paper does not claim an improvement to the forecasting algorithm or exclude a polynomial approximation algorithm. Human review and priority assessment are pending.

### B.4. Small-game checks

As a finite check, we used rational arithmetic. An independent exhaustive recursion stores full histories and evaluates strict records by looking at every later rank. It compares eight small games with the compressed recursion, including the interval for $W_{\rm pre}(2,2)=\sqrt 2$ in [Noarov, Example 2.4](https://arxiv.org/pdf/2612.31356v1#page=26). Three sign cases have at least three ranks and three moves. Among 2,482 additional threshold comparisons, 295 have nonzero approximation error. These checks use dense arrays for the small profiles. They test (3)–(5) on those inputs and do not establish the asymptotic runtime, general correctness or a bound at $3/5$.

## C. What the rank-game leaf estimate loses

This part concerns an upper-bound method. Its obstruction holds even on binary search trees.

### Two quantities on rank strings

We use [Noarov, Theorem 5.1 and Lemmas 5.2–5.3](https://arxiv.org/pdf/2612.31356v1#page=53). Let $\lambda$ be a finite probability law on nonempty strings of ranks from $[n]$. Use natural logs except where indicated. The relation $u\prec_0 v$ means proper prefix. For $u\prec_+ v$ require also that all ranks appended to $u$ exceed its last rank. For $u\prec_- v$ require they all fall below it. Write $c(u)=\lambda(u)$ and $m_j(u)=\sum_{u\prec_j v}c(v)$. Only positive-mass prefixes are scanned. Set
\[
 r_j(v)=\frac{c(v)}{c(v)+m_j(v)}
 \prod_{u\prec_j v,\ c(u)>0}\frac{m_j(u)}{c(u)+m_j(u)},
 \qquad H_j=\mathbb E_\lambda[-\log r_j(V)],\qquad
 H=\tfrac12(H_++H_-).                                             \tag{1}
\]
Noarov identifies these with extremal conditional entropies. In particular the exponent of unbinned binary calibration is the supremum over $n\ge2$ and such laws of
\[
 \frac{\log n+H}{2\log n+H_0}.                                   \tag{2}
\]
Let $D$ consist of the support points without proper ordinary descendants in the support. For $\tfrac12\le\beta<1$ put
\[
 L_\beta(\lambda)=\sum_{v\in D} c(v)[r_+(v)r_-(v)]^{-\beta},
 \qquad J_\beta(\lambda)=2\beta H-H_0.                            \tag{3}
\]
For fixed $n$ and a fixed length bound, at a maximizer of $J_\beta$, [Noarov's equation (41)](https://arxiv.org/pdf/2612.31356v1#page=56) gives
$r_0(v)[r_+(v)r_-(v)]^{-\beta}=\exp(J_\beta)$ throughout the support. Since $\sum_{v\in D}c(v)/r_0(v)=1$, there $L_\beta=\exp(J_\beta)$. This motivates bounding $L_\beta$ for **every** law. The quantifier matters.

Call a law *separated* if for every pair of support points $u\prec_0 v$, one has $u\prec_+ v$ or $u\prec_- v$. Only supported ancestors impose a constraint. Zero-mass intermediate prefixes may occur, and different children may enter the same side of an interval. Each new supported rank on a path narrows the available interval like a binary search.

### An exact extremum

Write $h(t)=-t\log t-(1-t)\log(1-t)$ with zero terms interpreted by continuity, $h_2=h/\log 2$ and $a_\beta=1-h_2(\beta)$. Then for any separated law
\[
 L_\beta(\lambda)\le \left(\frac{n+1}{2}\right)^{a_\beta}.
                                                                    \tag{4}
\]
Equality is possible whenever $n=2^{k+1}-1$, for every integer $k\ge0$.

**The two-branch inequality.** For $u,v\ge0$ with $u+v\le1$, define
\[
 w_L=u^{1-\beta}(1-v)^\beta,\qquad
 w_R=v^{1-\beta}(1-u)^\beta,\qquad p=1/h_2(\beta).
\]
We claim
\[
 w_L^p+w_R^p\le1.                                                 \tag{5}
\]
For positive weights, the logarithm of the $p$-norm is the maximum over $0\le t\le1$ of
$h(t)/p+t\log w_L+(1-t)\log w_R$. This follows by differentiating in $t$. To bound this expression, maximize separately over $u,v$ in the unit square. The coefficients of $\log u,\log(1-u)$ are $(1-\beta)t,\beta(1-t)$ and those of $\log v,\log(1-v)$ are $(1-\beta)(1-t),\beta t$. Each optimum is the first coefficient divided by the sum in its pair. Substitution gives
\[
 h(t)/p-h(t)-h(\beta)+h(t\star\beta),\qquad
 t\star\beta=(1-\beta)t+\beta(1-t).
\]
This is nonpositive by the upper chord of [Wyner and Ziv's binary entropy convexity lemma](https://cris.technion.ac.il/en/publications/a-theorem-on-the-entropy-of-certain-binary-sequences-and-applicat/),
\[
 1-h_2(t\star\beta)\ \ge\ (1-h_2(t))(1-h_2(\beta)).               \tag{6}
\]
For a direct proof, expand $1-h_2((1-z)/2)=\sum_{i\ge1}a_i z^{2i}$ with
$a_i=1/[2i(2i-1)\log2]$ by integrating the logarithm series. The weights sum to one by taking $z\uparrow1$. For $x=|1-2t|$ and $y=|1-2\beta|$, the sequences $x^{2i}$ and $y^{2i}$ are both nonincreasing in $i$. Their covariance under the weights $a_i$ is nonnegative, as one sees by averaging $(x^{2i}-x^{2j})(y^{2i}-y^{2j})$ over two independent indices. The product of the biases has magnitude $xy$, giving (6). Continuity includes the boundary in (5).

**Induction.** Decompose the support into the subtrees of its minimal ordinary prefixes and average with their masses. Scans below a root depend only on mass ratios inside its component. Thus take a single normalized root. A terminal root gives $L_\beta=1$. Otherwise let $u,v$ be its left and right descendant masses and $1-u-v$ its stopping mass. The root is visited by exactly one of the two sign scans on any ordinary leaf below it. Its continuation probabilities are $u/(1-v)$ on the left and $v/(1-u)$ on the right, omitting absent sides. Accordingly the coefficients on the conditional leaf sums are $w_L,w_R$. The $x$ ranks below the pivot and $y$ above it satisfy $x+y=n-1$. On either side a fixed initial prefix can be removed before using the induction hypothesis, since all appended ranks stay on that side. For a side with no descendants take its contribution to be zero. Hölder and (5) give
\[
 L_\beta\le w_L\left(\frac{x+1}{2}\right)^{a_\beta}
             +w_R\left(\frac{y+1}{2}\right)^{a_\beta}
 \le\left(\frac{n+1}{2}\right)^{a_\beta}.
\]
At $\beta=1/2$ the last step just uses $w_L+w_R\le1$.

**Attainment.** Take the median binary search tree on $2^{k+1}-1$ ranks. At every internal node, conditionally stop with probability $2\beta-1$ and enter each child with probability $1-\beta$. Stop at depth $k$ for certain. The law is on root-to-stop strings. At $\beta=1/2$ only the ordinary leaves have mass, and the claim follows directly. Otherwise each level multiplies the leaf sum by
$2(1-\beta)^{1-\beta}\beta^\beta=2^{a_\beta}$, proving equality.

### A barrier on actual rank trees

Suppose that for a fixed $\beta$ one proves an all-law estimate $L_\beta\le n^{a+o(1)}$ uniformly in the length bound. Even on separated trees one must have $a\ge1-h_2(\beta)$. A **single family**, independent of $\beta$, suffices for the following consequence. Use the median tree with stop mass $3/5$ and child masses $1/5,1/5$ at each fork. Its leaf sum is $((2/5)4^\beta)^k$. Taking $k$ to infinity forces
\[
 \beta-\tfrac a2\le\log_4(5/2).                                  \tag{7}
\]
Over separated laws the optimal value is exactly the right side, attained by (4) at $\beta=4/5$.

Specifically, the interpolation in [the first submission](https://github.com/synth-laboratories/rl/blob/48af3707065b2ab7e265f90f8bece817986b15c0/solutions/FRL-597/v1/manuscript.md) uses
$W_{\rm pre}(n,h)\le\min(n,n^{a/(2\beta)+o(1)} h^{1/(2\beta)})$
from (3), the maximizing law and $H_0\le\log h$. The asymptotic factor disappears for each fixed $n\ge2$ and $h$. Indeed, [Noarov's product lemma](https://arxiv.org/pdf/2612.31356v1#page=25) gives
\[
 W_{\rm pre}(n,h)^m \le W_{\rm pre}(n^m,h^m)
     \le (n^m)^{a/(2\beta)+o(1)} (h^m)^{1/(2\beta)}.
\]
Take $m$th roots and then let $m$ tend to infinity. Uniformity in the length bound is used here. Apply [Corollary 2.8, equation (9)](https://arxiv.org/pdf/2612.31356v1#page=28) with exponents $a/(2\beta)$ and $1/(2\beta)$ on the rank and length parameters. In the regime $0\le a\le2\beta$ and $a\le2(1-\beta)$ its upper endpoint is
\[
 \Gamma=\frac{1}{1+\beta-a/2}\ \ge\ \log_{10}4\ >\ \frac35.        \tag{8}
\]
Here $4^5>10^3$. Equivalently, insert the bound into (2) and maximize over $H_0/\log n$ at the intersection of the two lines. This describes the asymptotic endpoint of that particular argument. The estimate (7) applies for all $\beta>0$ by the same family. It is not a constraint on proofs working only at maximizers or using further structural information. Neither (7) nor (8) is a lower bound on (2).

There is a short independent obstruction for homogeneous interval updates. For $s>0$ let the total volume at length $M$ be $M^s$, reflected about the midpoint and strictly increasing in the upper endpoint of an initial segment. Suppose enlarging by $\Delta=(b-1)D$ moves each endpoint by between zero and $\Delta$ and multiplies volumes inside the initial segment $[0,D]$ by at least $b^{s\beta}$. Use $M=1$, $D=1/2$, $b=4$. The image of the initial half lies in $[0,2]$ at length $5/2$, so
\[
 4^{s\beta}/2<(5/2)^s.
\]
This gives strict inequality in (7) for $a=1/s$ with no large-$D$ regularity assumptions. Homogeneity can even be relaxed. For a positive total volume $T(M)$ with reflected halves at each length, repeating the same test from $M$ to $5M/2$ forces $T((5/2)^k)\ge(4^{s\beta}/2)^kT(1)$. If $T(M)\le M^{s+o(1)}$ as $M$ grows, (7) follows in its non-strict form. The first submission gives a numerically stronger barrier under extra asymptotic hypotheses.

### The entropy has a different scale

On separated laws the sharper statement is
\[
 \sup_\lambda (2H-H_0)=\log\log n+O(1) \qquad(n\longrightarrow\infty).
                                                                    \tag{9}
\]
In particular the same trees that obstruct the all-law leaf argument need not force large entropy ratios.

Let $f(c,m)=(c+m)\log(c+m)-c\log c-m\log m$, extended continuously to the axes. Expanding the scans and summing a continuation cost against all the mass that pays it gives $H_j=\sum_u f(c(u),m_j(u))$. The function is increasing in either coordinate and jointly concave by the perspective formula $f(c,m)=(c+m)h(c/(c+m))$. For **any** choice of a sign $s(u)$ at each support point,
\[
 2H-H_0\le\sum_u f(c(u),m_{s(u)}(u))
 \le f\left(1,\sum_u m_{s(u)}(u)\right)
 \le 1+\log\left(1+\sum_u m_{s(u)}(u)\right).                    \tag{10}
\]
The first inequality discards the other sign against the ordinary scan. The second uses homogeneity and concavity. The last uses $x\log(1+1/x)\le1$.

In a separated tree, start with the entire interval of $n$ ranks. At each supported ancestor, choose the sign of the smaller available side by cardinality, resolving a tie either way. Pass down the interval on the side actually entered. For a realized $V$, each proper ancestor contributing to the chosen sign count cuts the available size by at least a factor two. Thus there are at most $\lfloor\log_2 n\rfloor$ of them. Taking expectations bounds the sum inside (10).

For the converse, on the complete median tree of depth $k$ choose a uniform depth in $\{0,\dots,k\}$ and then follow fair branches to that depth. Each string terminating at depth $d$ has mass $2^{-d}/(k+1)$. The ordinary hazard at depth $d$ is $1/(k+1-d)$, so $r_0=1/(k+1)$ on the support. Also $m_+=m_-=m_0/2$ pointwise. Since $\partial_m f(c,m)=\log(1+c/m)\le c/m$, halving $m$ loses at most $c\log2$. Therefore
\[
 2H-H_0\ge\log(k+1)-2\log2.
\]
Use $k=\lfloor\log_2(n+1)\rfloor-1$ and ignore unused ranks. This proves (9).

**A necessary condition on general laws**

Read just the supported ordinary prefixes along each path in increasing order. Partition this list online into stretches as follows. Begin with interval $[n]$. At a pivot remember its rank and the interval in which it lies. If the next pivot belongs to one of its two strict sides within that interval, continue with that side as the new interval. Otherwise start a new stretch there with interval $[n]$. The sign chosen at each pivot is again that of the smaller side. It depends only on the supported prefixes through that pivot.

For a realized $V$, call a stretch active if it contains some proper supported prefix of $V$ that is a record of either sign on $V$. Let $B$ be the expected number of active stretches. For all but the last pivot within a stretch, a surviving record on its chosen side forces the **next supported pivot** to enter that side. There are at most $\lfloor\log_2 n\rfloor$ such halvings per stretch. The last pivot can contribute at most one more. Zero-mass intermediate prefixes can destroy a record but cannot invalidate that implication. Consequently every finite law satisfies
\[
 2H-H_0\le1+\log\left(1+B(1+\lfloor\log_2 n\rfloor)\right).         \tag{11}
\]
For example, a law with ratio (2) at least $3/5$ must have
\[
 B\ge\frac{e^{-1}n^{2/5}\exp(H_0/5)-1}{1+\lfloor\log_2 n\rfloor}.
\]
It must repeatedly leave the current search interval while preserving many earlier records. The mere presence of a large number of resets is insufficient.

**A constraint at maximizing laws**

There is also a useful pointwise restriction for $1/2<\beta<1$. At a maximizer of $J_\beta$ in (3) for fixed $n$ and length bound, put $C=\exp J_\beta$. At a support point $v$, define $d=c(v)+m_0(v)$, $z=c(v)/d$, $q_\sigma=m_\sigma(v)/d$. Let $F(v)$ denote the product of all **proper** continuation factors in $r_0(v)[r_+(v)r_-(v)]^{-\beta}$, with their indicated powers. The stop factors in (1) give
\[
 C/F(v)=z^{1-2\beta}[(z+q_+)(z+q_-)]^\beta.                      \tag{12}
\]
If $F(v)\le C/K$ for $K\ge1$, then
\[
 z\le\frac{z}{z+q_\sigma}\le K^{-1/(2\beta-1)}
 \qquad(\sigma=+,-).
\]
Indeed $z+q_\tau\le1$ and $\beta\ge2\beta-1$, so the right side of (12) is at most $(z/(z+q_\sigma))^{1-2\beta}$. At ordinary leaves $F=C$. These conditions explain why placing the same high stopping probability at every early fork may be too expensive for a maximizer. They do not yet bound the accumulated contribution of paths with many changes of interval.

### Scope

All extremal statements about $L_\beta$ above are restricted to separated laws except for the necessary conditions (7) and (8) on proposed all-law bounds. The exact unrestricted leaf exponent and the exact minimax exponent remain open here. The binary entropy inequality and the calibration reductions are prior results. These applications to leaf and entropy comparisons are research proposals. Priority is unestablished, and human review is pending.
