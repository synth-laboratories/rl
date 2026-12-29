# How many fractional powers does a stochastic game need?

## 1. The joint scale

Consider a finite zero-sum stochastic game with $S\ge1$ states and at most $m\ge1$ actions for each player at each state. Payoffs and transition probabilities are rational. Players move simultaneously. Write $v(\lambda)$ for the value vector with current stage weight $\lambda$ and continuation weight $1-\lambda$. The **index** of a vector is the least positive integer $M$ for which the vector is analytic in $\lambda^{1/M}$ at zero, on the branch for $\lambda>0$. A coordinate has its own index. Let $M_{\rm one}$ be the maximum over games and single starting states, and $M_{\rm all}$ the maximum over games of the vector index.

Put
\[
 D_j=m^j-(m-1)^j\quad (j\ge1).
\]

**Theorem 1.** Uniformly in both parameters,
\[
 \frac{D_S}{10}\le M_{\rm one}(S,m)\le M_{\rm all}(S,m)\le D_S .
 \tag{1}
\]
Thus both indices have order $m^{S-1}\min(S,m)$. With even $S=2r\ge6$ and $m\ge5$ there are games attaining the exact index
\[
 L=(m-2)m^{r-1}D_r
 \tag{2}
\]
in a single specified coordinate and in the whole vector. With one more state a single coordinate and the vector can have index $(m-1)L$. These examples can use deterministic transitions.

A separate construction attains $m^{S-1}$ with a zero absorbing state, which is optimal under that restriction. For $S=2$ the unrestricted maximum is exactly $m$. The rate statement in the question needs care. For $S=2$ and *every* $m\ge2$ the sharp uniform **power** of convergence over games is $1/2$, with a game-dependent constant. Even within one game the reduced denominator of a first power need not give its reciprocal as the convergence exponent. Equation (1) determines the joint asymptotic order of the index. We do not give the exact integer maximum or the optimal leading power for every $S,m$.

The order equivalence follows from
\[
 1-\exp(-S/m)\le D_S/m^S \le \min(1,S/m)
\]
and $1-\exp(-t)\ge(1-\exp(-1))\min(1,t)$. The factor $\min(S,m)$ is relevant when both parameters grow. One-sided constructions with index $m^{S-1}$ alone would miss it.

## 2. A common upper bound

We use the standard convergent Puiseux expansion of finite stochastic games. See [Attia and Oliu-Barton, Proposition 4.2.1](https://arxiv.org/pdf/1810.08798v2#page=22), who discuss tightness and a one-active-state example in [§5.1](https://arxiv.org/pdf/1810.08798v2#page=23). Their [Theorem 2.3.1 and Proposition 2.3.4](https://arxiv.org/pdf/1810.08798v2#page=10) give the matrix-game facts used here. A degree bound on each coordinate taken separately would require extra care to control the common index. We count conjugate vectors instead.

At each positive discount and each state $i$ take a square Shapley–Snow kernel of the value-zero matrix with entries
\[
 A_{i,ab}=\lambda g_{i,ab}+(1-\lambda)\sum_j P_{i,ab,j}v_j-v_i .
\]
Write $f_i$ for its determinant. The cofactor sum $c_i$ is nonzero and the matrix of cofactors equals $c_i p_i q_i^\top$ for a pair of probability vectors on the kernel. Indeed the kernel has null vectors $q_i$ and $p_i^\top$ on the right and left, and rank one below full since its determinant vanishes and a cofactor is nonzero. This includes the one-by-one case. Differentiating in the $S$ coordinates therefore gives for the Jacobian
\[
 \operatorname{diag}(c_i)\big((1-\lambda)P^*-I\big),
\]
where $P^*$ averages the transition rows under the product distributions. This is invertible by the maximum norm bound on the stochastic matrix.

Take a sequence of positive discounts tending to zero along which all kernels have fixed index sets. There are finitely many choices. Write $z=\lambda^{1/M}$ for the minimal common index. The analytic functions $f_i(z^M,v(z^M))$ vanish identically in the root variable since they vanish on the sequence. The Jacobian determinant is analytic there and not identically zero. Replacing $z$ by $\zeta z$ for all $M$th roots of unity gives $M$ distinct vector germs. Invariance under a nonidentity root of order $d$ would force all nonzero coefficients to have indices divisible by $d$, reducing $M$. Thus for fixed sufficiently small nonzero $z$ we have $M$ distinct simple complex roots of the same system. No optimality property of the other branches is needed.

Use coordinates $w=v_S$ and $u_j=v_j-v_S$ for $j<S$. Each matrix receives the same additive term $-\lambda w$ in every entry. Two columns taken from this term give zero determinant. The $f_i$ have total degree at most $m$ and degree at most one in $w$. After an affine translation avoiding zero coordinates at the finitely many chosen roots, the same degree bounds hold. The Newton polytopes therefore lie in
\[
 \{(a,b)\ge0:\ \textstyle\sum_{j<S} a_j+b\le m,\ b\le1\}.
\]
The normalized volume is $D_S$, by subtracting a translated simplex of side $m-1$. The sparse polynomial root bound gives $M\le D_S$. More explicitly, perturb coefficients within this common support to a generic system. Every selected simple torus root persists in its own neighborhood by the implicit function theorem. The generic count is the normalized volume by [Kushnirenko's theorem](https://homepages.math.uic.edu/~jan/mcs563s14/kushnirenko.pdf). The support includes the origin and every unit vector. If one state has only one action on one side, its kernel is scalar. Ordinary Bézout on the degrees then gives $M\le m^{S-1}$, including when one state is a fixed zero sink.

## 3. A small matrix and a choice of coordinates

Put $\mu=\lambda/(1-\lambda)$, $v_i=\mu t_i$. This analytic change of parameter with nonzero derivative preserves indices and leading exponents in either direction. For example, $\mu^{1/M}=\lambda^{1/M}(1-\lambda)^{-1/M}$, with an analogous inverse. The value equations are equivalent to
\[
 \mu t_i=\operatorname{val}_{a,b}\left(g_{i,ab}+\sum_j P_{i,ab,j}(t_j-t_i)\right).
 \tag{3}
\]
Choose rational offsets $\beta_i$ and write $x_i=t_i-\beta_i$. On an edge from $i$ to $j$ pay $\beta_i-\beta_j$ plus any indicated constant. The corresponding entry on the right is then $x_j-x_i$ plus that constant. For a random move take the expected reward. All unspecified cells are self-loops paying zero. Any solution of (3) gives the value vector by contraction of the original discounted operator.

Write $N$ for the $p$-square matrix with ones exactly on the first upper diagonal and put $W=N+\ell N^2$, with $\ell=0$ or $1$. For $a,b>0$ the matrix $aI-bW$ has value
\[
 H_{p,\ell}(a,b)=\frac{a^p}{\sum_{j=0}^{p-1} c_j a^j b^{p-1-j}},
 \qquad c_j=\mathbf1^\top W^{p-1-j}\mathbf1 .
 \tag{4}
\]
Indeed the finite geometric expansion of the inverse has nonnegative entries and positive row and column sums. Normalizing its product with the ones vector on each side gives probability vectors that equalize every opposing pure action. Hence negating the matrix negates its value as well. Here $c_0=1$ and $c_1=2+(p-2)\ell$ for $p\ge2$, since a walk of length $p-2$ can skip at most one intermediate position. With $\ell=0$ we have $c_j=j+1$ and write $H_p$.

## 4. One chain

For $m\ge2$ and $r=S-1\ge1$ take a zero sink numbered $0$, $r$ ordinary states, all offsets zero, gaps $d_i=t_i-t_{i-1}$ and the convention $d_{r+1}=1$. State $i$ uses $d_{i+1}I-d_i N$ of size $m$. A diagonal entry moves to $i+1$ or, at $i=r$, stays with payment one. The upper off-diagonal moves back one state. Thus for positive gaps the system is $\mu t_i=H_m(d_{i+1},d_i)$.

Set $q=(m-1)/m$, $\delta=q^r$, $p_i=q^{i-1}-\delta$ and $d_i=\mu^{-p_i}y_i$, $y_{r+1}=1$. Since $(m-1)p_i-mp_{i+1}=\delta$, clearing denominators and common powers gives
\[
 \left(\sum_{h\le i,\ h\ge1}\mu^{p_1-p_h}y_h\right)
 \left(\sum_{j=0}^{m-1}(j+1)\mu^{j(p_i-p_{i+1})} y_{i+1}^j y_i^{m-1-j}\right)
 =y_{i+1}^m .
\]
This is polynomial in the unknowns and $\mu^{1/m^r}$. At zero the all-ones solution has linearized equations $u_1+(m-1)u_i=m u_{i+1}$ with $u_{r+1}=0$. They imply $u_i=u_1$ for every $i$, hence a trivial kernel. The real analytic implicit function theorem gives a solution near one for small positive discount, in particular with positive gaps. All live values satisfy
\[
 v_i\sim\mu^\delta\sim\lambda^\delta .
\]
The exponent has reduced denominator $m^r$. This proves equality for the zero-sink subclass and gives the small-parameter cases of (1) since $D_S\le\min(m,S)m^{S-1}$. For $m=1$ or $S=1$ the upper bound is already one.

## 5. Two chains sharing an edge

Suppose $S=2r$, $r\ge3$, $m\ge5$. The lower half $i\le r$ has offset zero. The upper half has offset $-1$. Use gaps $d_i=x_{i+1}-x_i$ for $1\le i<2r$ and fixed boundaries $d_0=d_{2r}=1$. Define $p_{r+1}=m-2$, with $p_i=m$ at every other state. Each state uses $p_i$ actions per player.

| States | Matrix on the right of (3) | Diagonal move | Move on a selected upper diagonal |
| --- | --- | --- | --- |
| $1\le i\le r$ | $d_i I-d_{i-1} W$ | up | down |
| $r<i\le 2r$ | $-d_{i-1} I+d_i W$ | down | up |

Up and down mean a change of one state, including on the second upper diagonal if selected. At the left boundary replace the impossible down move by staying with payment $-1$. At the right boundary replace the impossible up move by staying with payment one. Remember the offset payments across the central edge. Only states $r$ and $r+1$ may use $\ell=1$ and the two switches are independent. For positive gaps we need
\[
 \mu x_i=H_{m,\ell_i}(d_i,d_{i-1})\quad(i\le r),\qquad
 \mu(1-x_i)=H_{p_i,\ell_i}(d_{i-1},d_i)\quad(i>r).
 \tag{5}
\]

Here are the scales. Put
\[
 \begin{split}
 q'&=(m-3)/(m-2),\quad B=(m-2)m^{r-1},\quad C=B-(m-3)(m-1)^{r-1},\\
 b&=1-q^{r-1}q'=C/B,\quad h=b/(1-q^r),\\
 e&=h-1=\frac{2(m-1)^{r-1}}{(m-2)D_r}.
 \end{split}
 \tag{6}
\]
Define $x_1=\mu^e Y$ and $d_i=\mu^{a_i}y_i$, with $y_0=y_{2r}=1$ and
\[
 a_i=h(1-q^i)\quad(0\le i\le r),\qquad
 a_i=1-q^{2r-i}\quad(r<i\le2r).
 \tag{7}
\]
Both ends have power zero. The powers grow strictly toward the shared $a_r=b$ from either side. We need $e$ below every interior exponent. The lower-side minimum is $h/m$. The upper-side minimum is $1/m$. In fact $e<1/m$ if $r(m-2)>2m$, by $D_r\ge r(m-1)^{r-1}$. For $m=5,6$, $r=3$, the direct checks are $e=32/183$ and $50/364$ respectively, both below $1/m$. These cover the remaining cases. In particular $0<e<1/(m-1)$. The scale equations are
\[
 m a_i-(m-1)a_{i-1}=h\quad(i\le r),\qquad
 p_i a_{i-1}-(p_i-1)a_i=1\quad(i>r).
 \tag{8}
\]
The upper equation at $i=r+1$ is exactly where the smaller matrix enters.

Let $L=BD_r$. All exponents in (6)–(8) have denominator dividing $L$. For example $Lh=m^r C$ and $La_i=Cm^{r-i}D_i$ for $1\le i\le r$. After clearing denominators and dividing by the common powers, (5) becomes polynomial in $z=\mu^{1/L}$ and the unknowns. Explicitly set
\[
 U_i=Y+\sum_{1\le j<i}\mu^{a_j-e}y_j,\qquad
 V_i=1-\mu^e U_i.
\]
In a lower row the equation is
\[
 y_i^m=U_i\sum_{j=0}^{m-1} c_j
     \mu^{j(a_i-a_{i-1})} y_i^j y_{i-1}^{m-1-j}.
 \tag{9}
\]
In an upper row it is
\[
 y_{i-1}^{p_i}=V_i\sum_{j=0}^{p_i-1} c_j
    \mu^{j(a_{i-1}-a_i)} y_{i-1}^j y_i^{p_i-1-j}.
 \tag{10}
\]
Here $c_j$ always belongs to that row's matrix size and switch. At zero, $Y=1$ and all $y_i=1$ solve the system. For a kernel vector of the Jacobian let $u_i$ be the variations of $y_i$ and $T$ that of $Y$. Starting with $u_{2r}=0$, the upper equations force
\[
 p_i u_{i-1}=(p_i-1)u_i
\]
and hence $u_r=0$. Starting with $u_0=0$, the lower equations give $m u_i=T+(m-1)u_{i-1}$ and therefore $u_i=(1-q^i)T$. At $r$ this forces $T=0$. Again the analytic implicit function theorem gives solutions tending to one, verifying (5) for positive discount. In particular $x_i\sim\mu^e$ at every state, independently of the switches.

## 6. One coordinate sees the full denominator

Let
\[
 A=a_r-a_{r-1}=\frac{C(m-1)^{r-1}}{BD_r},
 \qquad E=a_r-a_{r+1}=\frac{(m-1)^{r-1}}B .
 \tag{11}
\]
Both are positive. We show a specified $x_j$ can be made to have nonzero coefficients at $e+A$ and $e+E$, in addition to the leading $e$. These are coefficients at named powers. There may be terms in between.

Switch on the second upper diagonal only in the sense of changing the corresponding $\ell$ from zero to one, keeping the other switch fixed. For the switch at $r$, the scaled equations first differ at order $A$. In (9) this changes the right-hand coefficient at the all-ones solution by $m-2$ in that row alone, by (4). At all lower orders the two solutions agree. Indeed for each positive power of $z$ the new coefficient vector is determined by the same invertible Jacobian applied to it, with the rest depending only on earlier coefficients and the displayed powers in the equations. Subtracting the coefficient equations at order $A$, one gets the linear system above with $m-2$ added to the right side in row $r$. The upper rows still force $u_r=0$ and the lower rows now give
\[
 0=(1-q^r)T+(m-2)/m.
\]
In particular $T\ne0$. For the switch at $r+1$, (10) first changes at order $E$, with $m-4$ added on the right at $r+1$. This gives
\[
 (1-q^r)T=u_r=(m-4)/(m-2)\ne0.
\]
Consequently the first change in $x_j$ is at $e+A$ or $e+E$ respectively, with the nonzero coefficient $T$. All changes in the gaps enter strictly later since $a_i>e$ and the scaled gap coefficients also agreed up to the order in question.

Choose the switches in order of increasing affected exponent. For each distinct exponent, at least one setting gives a nonzero coefficient, and later settings preserve it. If exponents coincide, a single nonzero coefficient suffices and the remaining switches for that exponent can be held fixed. The chosen coordinate of $v$ is $\mu(\beta_j+x_j)$. If its index is $M$, the three nonzero coefficients show $MA,ME$ are integers by subtraction.

Here $D_r$ is odd and coprime to $m$ and to $m-1$. The identity
\[
 m C=(m-2)D_r+2(m-1)^{r-1}
 \tag{12}
\]
implies $\gcd(C,D_r)=1$. Also $\gcd(B,m-1)=1$. By (11), $B$ divides $M$ from $ME$, and writing $M=Bk$ in $MA$ shows $D_r$ divides $k$. Thus $L\mid M$. The analytic construction shows the reverse inequality even for the vector, proving (2).

For $S=2r+1$ attach a new state with offset $-1$, with no moves to it from the earlier states. Write $X=x_{2r+1}$, $x=x_{2r}$, $\rho=1/(m-1)$. Give it the matrix $-(X-x)I+K N$ of size $m-1$, implemented by moving down on diagonal matches and staying with reward $K\in\{1,2\}$ on the first upper diagonal. Its equation is
\[
 \mu(1-X)=H_{m-1}(X-x,K).
\]
Substitute $X=x+\mu^\rho Z$. At zero the cleared and scaled equation is $Z^{m-1}=K^{m-2}$ with a simple positive root. Thus the full solution is analytic in $\mu^{1/((m-1)L)}$. The first effect of changing $K$ on $X$ is precisely at $\rho$, with nonzero difference. For fixed $K$ the scaled solution $Z$ depends analytically on $(\mu^\rho,x)$ near $(0,0)$, by the same implicit function argument. Any first change in $x$ therefore enters $X$ unchanged at that first order. Since $e<\rho$, the leading power remains $e$. Set the three switches by the preceding ordered argument to keep all the coefficients at $\rho,e+A,e+E$ nonzero. The single new coordinate forces divisibility by $L$ and by $m-1$, which are coprime. This proves the claimed odd index.

Finally $D_{2r}=D_r(m^r+(m-1)^r)$ and $D_{2r+1}\le 2mD_{2r}$, the latter from $D_{j+1}=mD_j+(m-1)^j$ and $D_j\ge(m-1)^{j-1}$. The even ratio to $D_{2r}$ is at least $(m-2)/(2m)$, and the odd ratio to $D_{2r+1}$ is at least $(m-1)(m-2)/(4m^2)$. For $m\ge5$ both exceed $1/10$. This proves (1).

## 7. Index versus convergence power

In a two-state game put $z=t_2-t_1$ and
\[
 F(z)=\operatorname{val}(g_1+P_{12}z),\qquad
 G(z)=\operatorname{val}(g_2-P_{21}z),\qquad H=G-F .
\]
Equation (3) says $v_1=F(z)$, $v_2=G(z)$ and $\mu z=H(z)$. The continuous function $F$ is nondecreasing, $G$ nonincreasing. If $H(0)=0$ the solution is constant. Otherwise interchange states if needed so $H(0)>0$. The unique positive root increases strictly as $\mu$ decreases to zero and tends to $s\in(0,\infty]$.

On the final one-sided interval in $z$ each value is a rational function with numerator degree at most $m$ and denominator degree at most $m-1$. This follows from the kernel formula (determinant over cofactor sum) and continuity. There are finitely many possible functions and any distinct pair agrees at only finitely many points away from poles. Both functions are bounded along the solution by the largest absolute stage reward.

If $s$ is finite, $H(s)=0$. The two functions are analytic after cancellation at $s$. The difference $H(z)-H(s)$ is the sum of the nonnegative terms $G(z)-G(s)$ and $F(s)-F(z)$. Each nonzero term has vanishing order at most $m$ by clearing the denominator. They cannot cancel. Thus $\mu=H(z)/z$ has a zero of order $k\le m$ in $s-z$. Inverting the positive analytic unit after taking $k$th roots gives analyticity in $\mu^{1/k}$. Each value differs from its limit by at most $H(z)=\mu z=O(\mu)$.

If $s=\infty$, write $y=1/z$. The bounded rational functions are analytic at $y=0$. If $H(\infty)>0$, then $\mu=y H(1/y)$ has a simple zero, so both values are analytic in $\mu$. Otherwise each nonconstant deviation from the limit vanishes to order at most $m-1$, by the denominator degree, and again there is no cancellation in their sum. For its order $k$, $1\le k\le m-1$, inversion gives analyticity in $\mu^{1/(k+1)}$. Both errors are $O(\mu^{k/(k+1)})$, hence $O(\sqrt\mu)$.

This proves the exact two-state maximum by §4. The same construction with two actions gives a square-root error. An action cap of any $m\ge2$ permits that game. Thus the worst leading power stays $1/2$ while the maximum index grows without bound. The implication from an index bound to a valid power remains useful, but it can lose information even after maximizing over games.
