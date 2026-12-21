# When does predicting actions preserve control?

There are two tests for [FRL-033](../../../questions/FRL-033/v1/). The first works for every finite instance. It asks whether a strict separation appears at some finite resolution. The second checks pairs of states directly when differences in action posteriors dominate differences in behavior. It also bounds how much the code distributions can overlap at a given prediction loss.

## 1. The data and the distinctions that matter

Write $i$ for the present state, $a$ for the action and $j$ for the state $k\ge1$ steps later. Let $P_a$ be the controlled transition matrix, $b_i(a)$ the behavior policy, $T$ its transition matrix and $\mu$ its invariant law. Both $b$ and $\mu$ have full support. Set

$$
\begin{aligned}
L_{iaj}&=\mu_i b_i(a)(P_a T^{k-1})_{ij},\\
t_i(j)&=\sum_a L_{iaj}/\mu_i,\\
w_{ij}(a)&=L_{iaj}/(\mu_i t_i(j)).
\end{aligned}
$$

The last line gives the posterior law of the action on seeing both states. If $t_i(j)=0$, choose any probability row there. Those cells have zero weight.

Let $E$ be a stochastic matrix from states to a finite alphabet with at least as many symbols as states. The present and future codes $X,Y$ are drawn independently given the two states, using the same matrix both times. In particular, even a return to the same state entails two draws. The score in nats is

$$
\begin{aligned}
p_{axy}(E)&=\sum_{i,j}L_{iaj} E_{ix}E_{jy},\\
F(E)&=I(A;Y\mid X)\\
&=H(A,X)+H(X,Y)-H(X)-H(A,X,Y).
\end{aligned}
$$

Two states merge if their entire rows of $E$ are equal. Call a pair **forbidden** if $P_a(i,\cdot)\ne P_a(l,\cdot)$ for some action, where $i,l$ are the two states.

**Control lemma.** A merger changes the optimal value of some initial action for some state reward precisely when the pair is forbidden.

For $0<\gamma<1$ put $Mv(i)=\max_a(P_av)_i$. The reward is paid on arrival. Given a real state reward $r$, the value including that reward solves $v=r+\gamma Mv$. The operator is a contraction. Forcing the first action $a$ gives value $P_av$. Indeed the Bellman inequality telescopes along every continuation, the bounded discounted remainder tends to zero, and a stationary greedy continuation attains equality. Equal transition rows therefore suffice. Conversely, choose any $v$ and set $r=v-\gamma Mv$. Coordinate vectors $v$ distinguish every unequal pair of rows. Subsequent decisions in this argument have access to the original state.

## 2. A universal certificate

**Theorem 1.** Every maximizing encoder avoids forbidden mergers if and only if the following test succeeds for some integer $N\ge1$.

1. Enumerate matrices $C$ of integers from $0$ through $N$ with the shape of $E$. Put $U=(C+1)/N$ and $B=C/N$ entrywise. Retain boxes where every lower row sum is at most one and every upper row sum is at least one.
2. Mark a retained box if $C$ has equal rows at any forbidden pair.
3. Compute the lower and upper bounds below. Check whether one retained box has a lower bound strictly above the upper bound of every marked box. With no marked boxes the comparison is vacuous.

**Bounds.** Each joint cell or marginal mass $p$ in the four entropies is a polynomial in the encoder entries with nonnegative coefficients. Evaluate the same polynomial even at arrays whose row sums differ from one. Write $\mathbf 2$ for the all-twos array, $h(z)=-z\log z$ with $h(0)=0$, and put

$$
\begin{aligned}
d_p&=2\log(2)\,[1+p(\mathbf 2)],\\
J_p(B,U)&=h(p(B))+d_p[p(B)-p(U)].
\end{aligned}
$$

For a lower bound replace each positive entropy summand $h(p)$ by $J_p(B,U)$ and each negative summand by $-J_p(U,B)$. Reverse $B,U$ to get the upper bound. For $0\le x\le y$,

$$
y\log y-x\log x\le(1+y)(y-x).
$$

For positive $x$ this follows from $x\log(y/x)\le y-x$ and $\log y\le y$. The zero endpoint follows directly. Since $2\log 2\ge1$, both $h(z)+d_pz$ and $d_pz$ are nondecreasing up to $p(\mathbf 2)$. Every endpoint lies in the entrywise interval $[0,2]$. This proves the bounds. Both are continuous and equal $F$ when their endpoints coincide at an encoder.

**Why the test is exact.** Every retained box contains an encoder. Add the missing mass in each lower row equally across its entries. Feasibility keeps the result below the upper endpoint, and equal integer rows stay equal. Conversely, flooring $NE$ gives a retained box containing $E$ and preserves all row equalities. A strict separation thus excludes every forbidden maximizer.

For the reverse implication take a maximizer, which exists by compactness and continuity. If the test never succeeds, at every resolution some marked box has upper bound at least the lower bound of this maximizer’s box. Complete those marked boxes as above. Take a convergent subsequence in the compact product of simplices. Its limit still merges a forbidden pair, since that condition is a finite union of closed equalities. Both endpoints converge to the same limit along this subsequence. Passing to the limit in the score comparison proves that this bad encoder also maximizes $F$.

With rational input each comparison is a rational linear combination of logarithms of positive rationals. Clearing denominators and comparing products of integer powers gives an exact finite check. The search halts on positive instances. Failure at a chosen $N$ leaves the answer undecided. No speed guarantee is implicit here.

## 3. A pairwise test and a quantitative bound

Fix positive numbers $u_a,v_a,r_j$ such that for every $i,j,a$,

$$
u_ab_i(a)\ge1,\qquad v_aw_{ij}(a)\le1,\qquad r_jt_i(j)\le1.
$$

One can always use $u_a=1/\min_i b_i(a)$ and $v_a=r_j=1$. Larger admissible $v_a,r_j$ sharpen the test. Define the prior cost $B_{il}$ and posterior gain $G_{il}$ by

$$
\begin{aligned}
B_{il}&=\sum_a u_a[b_i(a)-b_l(a)]^2,\\
G_{il}&=\sum_{a,j}v_ar_j t_i(j)t_l(j)
          [w_{ij}(a)-w_{lj}(a)]^2.
\end{aligned}
$$

Write $F_0=I(A;S_{t+k}\mid S_t)$, the score of encoding every state distinctly. For code $x$ set $q_i=\mu_i E_{ix}$ and $m_x=\sum_i q_i$. The vector $q$ here depends on $x$.

**Theorem 2.** For every encoder,

$$
F_0-F(E)\ \ge\
\sum_{x:m_x>0}
\frac{\sum_{i,l} q_iq_l(G_{il}-B_{il})}{4m_x}.
$$

If **dominance** $G_{il}\ge B_{il}$ holds for all pairs, then $F_0$ is optimal. Every optimizer is described by two requirements.

- Whenever two states can emit the same code, their action priors coincide.
- For every ordered code pair $(x,y)$, all cells $(i,j)$ with $E_{ix}E_{jy}t_i(j)>0$ have the same posterior $w_{ij}$.

This yields a finite decision under dominance. For each forbidden pair $i,l$, merge just those two states and keep every other state separate. Check equal priors within the pair and constant posteriors on each ordered block rectangle, ignoring cells with zero probability. **Every optimum preserves control exactly when each forbidden pair fails at least one check.** State-independent behavior always satisfies dominance. The condition can also cover policies that depend on the state.

**Proof of the bound.** Fix $x$. For a vector $z$ with nonnegative weights $d_i$ let $J(d,z)$ be the unnormalized Jensen gap of $\phi(z)=z\log z$, with $\phi(0)=0$. Thus, for weighted mean $\bar z$,

$$
J(d,z)=\sum_i d_i\phi(z_i)-\Big(\sum_i d_i\Big)\phi(\bar z).
$$

Use zero for an empty group. The gap vanishes exactly when the positive-weight entries agree. If $cz_i\le1$, the gap is at least $c/2$ times the unnormalized variance. If $Cz_i\ge1$, it is at most $C/2$ times that variance, strictly so for nonconstant positive-weight data. Indeed $\phi(z)-cz^2/2$ is convex on $[0,1/c]$ and $Cz^2/2-\phi(z)$ is strictly convex on $[1/C,\infty)$ by the second derivative on the interior and continuity at the endpoints. Here $c,C>0$. The Lean proof derives the inequalities directly from logarithm bounds by bisecting the interval.

For fixed $x,a$ the prior contribution is $J(q,b_{\cdot}(a))$. The posterior contribution is the sum over $y$ of gaps with weights $q_i t_i(j) E_{jy}$ on pairs $(i,j)$ and entries $w_{ij}(a)$. Expanding the four entropies gives $F_0-F(E)$ as the sum of posterior contributions minus prior contributions over $x,a$. In particular, hiding part of the prior can increase the score.

For $m_x>0$, the variance identity

$$
\sum_i q_i(z_i-\bar z)^2=\frac{1}{2m_x}\sum_{i,l}q_iq_l(z_i-z_l)^2
$$

bounds the prior contribution summed over $a$ by $\sum_{i,l}q_iq_lB_{il}/(4m_x)$, strictly if the active priors differ. For the posterior apply the lower variance bound with $c=v_a$. Allow a separate center for each $j$, which can only reduce squared error. Within a fixed column, factor out $E_{jy}$ and apply the same variance identity to weights $q_i t_i(j)$. Their sum is at most $m_x/r_j$. If the sum vanishes all pair terms in that column vanish. Summing over $y$ uses $\sum_y E_{jy}=1$. The result is at least $\sum_{i,l}q_iq_lG_{il}/(4m_x)$ after summing over $a$. Subtraction proves the bound.

**Equality.** Under dominance, equality with $F_0$ forces the active priors to agree for every $x$ by the strict upper bound. The prior gaps vanish. Each posterior gap must then vanish as well, giving the two requirements. Conversely those requirements make all the gaps zero. An injective code attains $F_0$. If an optimum merges a forbidden pair, its identical rows share a symbol. Pick one common symbol for the pair and any possible symbol for each singleton. Each rectangle in the proposed partition inherits the posterior equality. Conversely, a partition passing both checks is itself an optimal deterministic encoder. This proves the decision rule.

## 4. Near-optimality forces separation

The Hellinger affinity $\rho_{il}=\sum_x\sqrt{E_{ix}E_{lx}}$ ranges from zero for disjoint supports to one for identical rows. By Cauchy–Schwarz and $\sum_x m_x=1$,

$$
\rho_{il}^2\le\sum_{x:m_x>0}\frac{E_{ix}E_{lx}}{m_x}.
$$

Under dominance every coefficient is nonnegative. Theorem 2 therefore gives

$$
F_0-F(E)\ge\frac14\sum_{i,l}\mu_i\mu_l(G_{il}-B_{il})\rho_{il}^2.
$$

For a one-step example take two fair initial states and two actions, both labeled $0,1$. The behavior matches the current state with probability $5/8$. The next state is $0$ with probability $7/10$ on a match and $1/6$ otherwise. Both behavior transition rows are fair, so the initial law is stationary. The posterior probabilities of action $0$, by present state and next state, are

$$
\begin{pmatrix}7/8&3/8\\1/8&5/8\end{pmatrix}.
$$

Use $u_a=8/3$, $v_a=1$, $r_j=2$. Then $G_{01}=5/8$ and $B_{01}=1/3$. The two ordered off-diagonal terms give

$$
F_0-F(E)\ge \frac7{192}\rho_{01}^2.
$$

For example, a deficit at most $0.001$ nats implies affinity below $0.166$. Both states must have different code laws even at that tolerance. This is a bound on representations at a given population score. It gives no training time or finite-sample guarantee.

[Scope and Lean correspondence](review/scope.md) · [Prior work](review/literature.md) · [Worked questions](exercise.md)
