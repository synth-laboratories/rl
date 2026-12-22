# A finite candidate set changes the limit of a contrastive TD update

**No.** In the [specified population iteration](../../../questions/FRL-453/v1), a two-state critic converges from every initial table to an incorrect successor distribution. With two candidates, the limiting maximum row error in $\ell_1$ is exactly $2/99$. The example uses stationary replay and a single action. All maximizers yield the same probabilities at each step.

The [Lean certificate](lean/Solution.lean) treats this entire two-candidate counterexample. Sections 4–7 give further written results. In this example the error is strictly positive for **every** finite candidate count $N\geq2$, and is $2/(81N)+O(N^{-2})$ as $N$ grows. For any fixed finite instance satisfying the support assumptions, sufficiently many candidates give global convergence of the normalized rows. We compute the leading error vector.

## 1. Which iteration is being fitted?

Use a finite state space and a finite action space. Write $x=(s,a)$, let $P_x$ be the law of the next state, and set
$$
 K_{x,(t,b)}=P_x(t)\pi(b\mid t)
$$
for a fixed policy $\pi$. Every entry of $P$ is positive. Draw a row from a positive distribution $d$ and use a positive state distribution $\rho$ for reference draws. Fix $0<\gamma<1$. The target $\mu_x$ is the law of the state reached after an independent geometric number of steps, counting the first transition. Thus
$$
 \mu=(1-\gamma)\sum_{j\geq0}\gamma^j K^jP
     =(1-\gamma)P+\gamma K\mu .
$$
The last equation determines $\mu$ uniquely since $K$ averages rows.

For a real table $f$ and an ordered list $Y$ of $N$ states define
$$
 q_f(x,Y)=\frac{\exp f(x,Y_1)}{\sum_{j=1}^N\exp f(x,Y_j)},\qquad
 C_f(i\mid x)=\frac{\rho_i\exp f(x,i)}{\sum_j\rho_j\exp f(x,j)}.
$$
The first expression assigns probability to the first **slot**. The second is a probability on the state space. A slot can repeat a state already in the list.

At each step freeze the old table $g$. Fit a new table $f$ by maximizing
$$
 \mathbb E\!\left[
 (1-\gamma)\log q_f(x,Y^+)
 +\gamma Nq_g(x',Y^-)\log q_f(x,Y^-)
 \right].
$$
The first slot of $Y^+$ comes from $P_x$, the other slots independently from $\rho$. Draw $x'$ from $K_x$ and all slots of $Y^-$ independently from $\rho$, independent of $x'$ conditional on $x$. The two factors in the second term use the **same** $Y^-$. The row problems separate because $d_x>0$ and all logits are free. We will track probabilities, since adding a constant to a row leaves the objective unchanged.

## 2. Exact solution for two states and two candidates

Take one action, state indices $0,1$, and
$$
 P=K=\begin{pmatrix}2/3&1/3\\1/6&5/6\end{pmatrix},
 \quad d=\rho=(1/3,2/3),\quad \gamma=1/2 .
$$
Indeed, $\rho P=\rho$. In the rest of this section $N=2$. Put $p_s=P_s(0)$. For the mixed list $(0,1)$ let $z_s$ be the old first-slot probability and $z'_s$ the fitted one. On $(1,0)$ the old first-slot probability is $1-z_s$. On either equal-state pair the score is $1/2$ for all tables, so those pairs contribute a constant.

Up to that constant, the objective conditional on row $s$ is
$$
 U_s\log z'_s + V_s\log(1-z'_s),
$$
where
$$
 \begin{aligned}
 U_s&=p_s/3+(2/9)(Pz)_s,\\
 V_s&=(1-p_s)/6+(2/9)(1-(Pz)_s).
 \end{aligned}
$$
For example, $(0,1)$ has immediate probability $p_s(2/3)$ and recursive probability $2/9$. The discount halves the first coefficient and $\gamma N=1$ leaves the second multiplied by the old probability. The reverse pair gives $V_s$.

Both coefficients are positive. The unique maximizing probability is $U_s/(U_s+V_s)$ by strict concavity, and any interior probability is realized by finite logits. The two row sums of coefficients are $1/2$ and $5/12$, respectively. Hence
$$
 z'=\begin{pmatrix}4/9\\2/15\end{pmatrix}
 +\begin{pmatrix}8/27&4/27\\4/45&4/9\end{pmatrix} z .
$$
The largest row sum of the linear part is $8/15$. Substitution gives the fixed point $z^*=(12/17,6/17)^\mathsf T$. Every exact fitting sequence satisfies
$$
 \|z_k-z^*\|_\infty\leq (8/15)^k\|z_0-z^*\|_\infty .
$$
In this inequality the subscripts denote iterations.

## 3. Comparing the prediction to the future law

With these reference masses, the probability assigned to state zero by a mixed-list score $z$ is $z/(2-z)$. Thus the limiting state-zero probabilities are $6/11$ and $3/14$. The target column solves $m=(p+Pm)/2$, giving $5/9$ and $2/9$. For binary distributions the $\ell_1$ distance is twice the absolute difference of their first probabilities.

| Starting state | Fitted limit | Geometric target | Row error |
| --- | --- | --- | --- |
| $0$ | $6/11$ | $5/9$ | $2/99$ |
| $1$ | $3/14$ | $2/9$ | $1/63$ |

For a counterexample requiring no limiting argument, start at the entrywise logarithm of
$$
 \begin{pmatrix}12&5\\6&11\end{pmatrix}.
$$
This gives exactly $z^*$ and is a maximizer of its own update. The constant sequence has error $2/99$ at every iteration. The contraction shows that changing the initialization or choosing different row offsets cannot repair this error.

## 4. Written result for a general candidate count

Return to the finite model of Section 1. Every fit with $N\geq2$ has a finite maximizer. To see this, set the largest logit of a row to zero and call its logit range $R$. The first immediate slot has minimal logit and the second has maximal logit with probability at least $\min_i P_x(i)\min_j\rho_j$. On this event the first log score is at most $-R$. All remaining weighted log scores are nonpositive. The row objective is at most $-(1-\gamma)R\min_i P_x(i)\min_j\rho_j$. The zero row attains $-\log N$, by exchangeability of the old weights in the recursive term. Thus large ranges cannot maximize the objective. Continuity supplies the maximum. The negative Hessian is a weighted average of categorical covariance matrices over candidate lists. Every nonconstant direction takes distinct values on two states, and the immediate list includes those two with positive probability. On the affine slice fixing one specified logit to zero, every nonzero direction is nonconstant. This gives strict concavity modulo row offsets. With one state the claim follows directly.

Let $u=C_f$ and $v=C_g$ be the new and old tables of probabilities. For a single row and independent draws from $\rho$ let $Z_i$ be the fraction of slots occupied by state $i$. For a probability vector $a$, define
$$
 \begin{aligned}
 D_a&=\sum_i Z_i a_i/\rho_i,\qquad
 G_i(Z,u)=\frac{Z_i u_i/\rho_i}{D_u},\\
 F_a(u)&=\mathbb E[D_aG(Z,u)],\qquad
 \Psi(u)=F_\rho(u).
 \end{aligned}
$$
Here $G_i$ is the sum of the fitted probabilities of all slots with label $i$. Both $F$ and $\Psi$ depend on $N$. In particular $\Psi(u)=\mathbb E G(Z,u)$, since $D_\rho=1$.

**Fit equation.** Define $\beta_x=(1-\gamma)P_x+\gamma\rho$. With functions applied to individual rows, the maximizing table satisfies
$$
 F_{\beta_x}(u_x)=(1-\gamma)P_x+\gamma (K\Psi(v))_x . \tag{1}
$$
Differentiate a log score with respect to the new logits. The gradient is the first-slot indicator vector minus $G(Z,u_x)$. To use the independent reference law for the immediate list, multiply by $P_x(Y_1)/\rho(Y_1)$. The indicator then averages to $P_x$. In the denominator term $G$ is invariant under slot permutations, so averaging the multiplier over all choices of the first slot replaces it by $D_{P_x}$.

For the recursive list the multiplier is $Nq_g(x',Y^-)$. Averaging the weighted indicator over permutations gives $G(Z,v_{x'})$. Averaging the multiplier of the symmetric denominator gradient gives one, since the old slot probabilities sum to one on that very list. Setting the gradient to zero gives (1), using linearity of $F_a$ in $a$. Concavity also makes this condition sufficient.

## 5. Written convergence and a general bias formula

Use the maximum row $\ell_1$ norm. Fix the problem data while varying $N$. We first show that one step sends even extremely unbalanced initial rows into a common compact region, once $N$ is large.

Let $b_i=Z_i/\rho_i-1$. On $\max_i|b_i|\leq1/2$, $D_u$ is at least $1/2$, and $\|D_aG(Z,u)-u\|_1$ is bounded by a constant times $\max_i|b_i|$ uniformly in positive $u$ and probability vectors $a$. On the complement, the norm is at most $1+1/\min_i\rho_i$. Each $b_i$ has variance of order at most $1/N$, so the expected maximum absolute deviation is $O(N^{-1/2})$ by summing over finitely many coordinates. Chebyshev's inequality gives probability $O(1/N)$ for the complement. Thus $F_a(u)-u$ tends to zero uniformly. Each entry on the right of (1) is at least
$$
 m=(1-\gamma)\min_{x,i}P_x(i)>0 .
$$
For all large $N$, every new row belongs to $B=\{u\in\Delta:\min_i u_i\geq m/2\}$, where $\Delta$ is the state simplex. The target rows also lie there.

**One-step expansion.** When $a=\rho$, the leading correction below is the classical self-normalized importance sampling bias. The [literature review](review/literature.md) traces that result and the Bellman error identity used below. Uniformly on $B$, in value and first tangential derivatives,
$$
 \begin{aligned}
 F_a(u)&=u+\frac{1}{N}H_a(u)+O(N^{-2}),\\
 H_a(u)_i&=u_i\left(\frac{a_i-u_i}{\rho_i}
 -\sum_j u_j\frac{a_j-u_j}{\rho_j}\right).
 \end{aligned} \tag{2}
$$
To see this, set $X=\sum_j u_j b_j$ and $Y=\sum_j a_j b_j$. The integrand of coordinate $i$ is $u_i(1+b_i)(1+Y)/(1+X)$. Its linear term has mean zero. The quadratic term is $u_i(b_iY-b_iX-XY+X^2)$. Its expectation follows from
$$
 \mathbb E[b_i b_j]=\frac{1}{N}\left(\frac{\mathbf 1\{i=j\}}{\rho_i}-1\right).
$$
This gives exactly $H_a(u)_i/N$. For the cubic term each signed third moment is $O(N^{-2})$ because only triples from a single draw survive centering. The fourth moment of the norm is $O(N^{-2})$ because at most two distinct paired draw indices can survive. Along the segment from zero to the observed $b$, the denominator is at least $m/2$, since $\sum_iZ_i=1$ and $\rho_i\leq1$. The fourth derivatives in $b$ are uniformly bounded there, even after a first tangential derivative in $u$. Taylor expansion through degree three proves (2).

**Contraction.** For tables with rows in $B$, apply the derivative estimate for $F_a-I$ along line segments, where $I$ denotes the identity map. For two updates with old tables $v,\tilde v$ and new tables $u,\tilde u$, equation (1) gives, with a common constant $c$,
$$
 (1-c/N)\|u-\tilde u\|
 \leq\gamma(1+c/N)\|v-\tilde v\|.
$$
Indeed the left side bounds the separation of the two left sides of (1) from below. On the right, averaging by $K$ has norm at most one and $\Psi=F_\rho$. For sufficiently large $N$ the ratio is less than one. The product of the closed sets $B$ is complete in this norm. Hence all normalized iterations converge to one fixed table $u_N$.

**Long-run error.** Write $H_\beta$ for the map that uses $\beta_x$ at row $x$ and $H_\rho$ for the one using $\rho$ at every row. Subtract the target equation from (1) at the fixed point. Equation (2) gives
$$
 (I-\gamma K)(u_N-\mu)
 =\frac{\gamma K H_\rho(u_N)-H_\beta(u_N)}{N}+O(N^{-2}).
$$
The inverse on the left has norm at most $1/(1-\gamma)$ by the geometric series. The numerator is bounded, so $u_N-\mu=O(N^{-1})$. The functions $H$ are Lipschitz on $B$. Replacing $u_N$ by $\mu$ on the right now costs only $O(N^{-2})$. Consequently
$$
 \boxed{\displaystyle
 u_N-\mu=\frac{1}{N}(I-\gamma K)^{-1}
 \big[\gamma K H_\rho(\mu)-H_\beta(\mu)\big]+O(N^{-2}) .} \tag{3}
$$

The coefficient can be zero. For example, if $P_x=\rho$ for all $x$, both terms in brackets vanish. The constants can depend on the model, dimension, reference masses and discount. The limit in the number of fitting iterations is taken **before** the large-candidate limit.

## 6. Written convergence for every candidate count in the example

Return to the stationary example and allow any finite $N\geq2$. Identify a probability row with its first coordinate $u\in(0,1)$. In this section $z=Z_0$ denotes the empirical fraction of slots showing state zero. Write $a=1/3$, $w=z-a$. For a row with first entry $v$,
$$
 D_v=1+\frac{(v-a)w}{a(1-a)},\qquad
 G_0(z,u)=\frac{zu/a}{D_u}.
$$
For $z=0$ or $z=1$, use the constant values zero or one respectively, even when the fitted row tends to an endpoint. For $0<z<1$, $G_0$ is continuous and strictly increasing in $u$ all the way to the endpoints. Thus the scalar function $\Psi(u)=\mathbb E G_0(z,u)$ extends continuously to a strictly increasing function on $[0,1]$ because a mixed list has positive probability. The image has endpoints $a^N$ and $1-(1-a)^N$. Its inverse on that interval is continuous.

For either starting state, $D_{p_s}\geq1/2$, because each likelihood ratio $P_s(i)/\rho_i$ is at least $1/2$. Hence $D_{\beta_s}=(D_{p_s}+1)/2\geq3/4$. For any $u\geq v$,
$$
 F_{\beta_s}(u)-F_{\beta_s}(v)
 \geq \tfrac34\big(\Psi(u)-\Psi(v)\big),
$$
where $F$ also denotes its first coordinate. The scalar equation (1) therefore determines an order-preserving update with Lipschitz constant at most $(1/2)/(3/4)=2/3$ in the maximum difference of the two $\Psi$ coordinates.

For completeness, this update maps the entire closed image into its interior. At the lower endpoint, $G_0$ can be one only for an all-zero list. The immediate derivative $p_s-F_{p_s}(0)$ is strictly positive because the first slot can be zero in a mixed list. At the upper endpoint $p_s-F_{p_s}(1)$ is strictly negative since the first slot can be one in a mixed list containing zero. At the respective endpoints the recursive derivative has the same weak sign because it compares an average of old $\Psi$ coordinates with their possible minimum or maximum. Strict increase gives one interior solution, even for limiting old coordinates. Contraction on the closed image proves convergence from all initial tables for every $N\geq2$.

## 7. Written proof of the nonzero error and its scale

Put $m_s=\mu_s(0)$, so $(m_0,m_1)=(5/9,2/9)$. Let $R_s$ be the right side of (1) minus its left side, evaluated at $u=v=m$ and projected onto the first coordinate. With $L=z(1-z)/(a(1-a))$,
$$
 G_0(z,u)-G_0(z,v)=\frac{(u-v)L}{D_uD_v}.
$$
Since $\mathbb E[D_{p_s}G_0(z,p_s)]=p_s$, the immediate part of $R_s$ is $(1-\gamma)(p_s-m_s)\mathbb E[L/D_{m_s}]$. The recursive part is
$$
 \gamma\sum_t P_{st}(m_t-m_s)\mathbb E\!\left[\frac{L}{D_{m_s}D_{m_t}}\right].
$$
Now $(1-\gamma)(p_s-m_s)+\gamma\sum_tP_{st}(m_t-m_s)=0$. Combining the two parts gives
$$
 R_s=\gamma\sum_tP_{st}(m_t-m_s)
 \mathbb E\!\left[\frac{L}{D_{m_s}}\left(\frac1{D_{m_t}}-1\right)\right].
$$
In this chain $D_{m_0}=1+w$ and $D_{m_1}=1-w/2$. Substitution yields the same residual in both rows,
$$
 R_0=R_1=-\frac{J_N}{36},\qquad
 J_N=\mathbb E\left[\frac{Lw}{(1+w)(1-w/2)}\right].
$$

The product $z(1-z)$ counts ordered pairs of slots with labels zero then one, divided by $N^2$. Conditioning on any such ordered pair leaves $N-2$ independent draws. Thus with $W=(1+\operatorname{Bin}(N-2,a))/N-a$,
$$
 J_N=\frac{N-1}{N}\mathbb E\left[\frac{W}{(1+W)(1-W/2)}\right].
$$
We have $\mathbb E W=1/(3N)$ and $\mathbb E W^2=(2N-3)/(9N^2)$. On $[-1/3,2/3]$ the denominator product is at least $7/9$, so
$$
 \frac{W}{(1+W)(1-W/2)}
 =W-\frac{(1-W)W^2}{2(1+W)(1-W/2)}
 \geq W-\tfrac67 W^2 .
$$
This gives $J_N\geq(N-1)/(7N^2)>0$. Starting at the true law therefore moves both probabilities of state zero strictly down. Order preservation makes the subsequent iterates coordinatewise nonincreasing. Their limit is at most the first fit, strictly below the true law in both first coordinates.

Finally, $\mathbb E W^3=O(N^{-2})$ and $\mathbb E W^4=O(N^{-2})$ by the same centered moment counting used in Section 5, now with an $O(N^{-1})$ shift. Taylor expansion through degree three gives $J_N=2/(9N)+O(N^{-2})$. Both residuals are $-1/(162N)+O(N^{-2})$. By (2) the residual at $\mu$ agrees up to $O(N^{-2})$ with the first-coordinate term in (3) before applying the resolvent. A constant column is multiplied by $1/(1-\gamma)=2$ by the resolvent. The row $\ell_1$ error doubles the absolute first-coordinate error again. Hence
$$
 \max_s\|u_{N,s}-\mu_s\|_1=\frac{2}{81N}+O(N^{-2}).
$$

Here $N$ counts candidates in one expected objective. Independent replication of a fixed-size list improves estimation of that objective while preserving its expectation. The result separates these two ways of increasing the training data budget. See the [literature review](review/literature.md) for earlier finite-pool bias and related Bellman results.
