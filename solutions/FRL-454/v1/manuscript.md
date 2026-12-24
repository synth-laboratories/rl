# When bootstrapped TD features lock onto a non-leading subspace

**No.** Even when the Markov transition matrix $P$ is real-diagonalizable with a strict spectral gap and the exact least-squares temporal-difference (LSTD) head is globally invertible, the continuous-time feature ODE of [FRL-454](../../../questions/FRL-454/v1) does not converge to the leading transition eigenspace from Lebesgue-almost-every full-column-rank initialization.

We exhibit an explicit three-state Markov reward process ($n = 3$, $d = 2$, $\gamma = 4/5$) with distinct real eigenvalues $1 > 19/20 > 0$ and strictly positive-definite symmetric part $\frac{1}{2}(L + L^T) \succ 0$. Along every trajectory of the ODE, the feature Gram matrix $\Phi(t)^T \Phi(t)$ is conserved, so unique smooth solutions exist globally on $\mathbb{R}$ and never lose rank. Nevertheless, an explicit nonempty open neighborhood $\mathcal{U} \subset \mathbb{R}^{3 \times 2}$ of the orthonormal frame $\Phi_* = [e_1, e_2]$ — spanning the **non-leading** invariant subspace $V$ associated with eigenvalues $\{19/20, 0\}$ — is positively invariant and exponentially attracted to $V$. Every trajectory starting in $\mathcal{U}$ remains at Euclidean operator-norm distance $\sqrt{761/762} \approx 0.9993$ from the leading eigenspace $U$.

[Lean](lean/Solution.lean) verifies the $(3, 2)$ model, Assumption 1, Gram conservation, global rank-preserving existence, positive $6$-dimensional Lebesgue measure of $\mathcal{U}$, exponential Lyapunov contraction to $V$, and non-convergence to $U$ in Sections 2–6; see the [scope review](review/scope.md). Section 1 establishes universal Gram conservation and global existence for arbitrary $(n, d, P, \gamma)$, Section 7 proves that $d = 1$ always converges (making $(3, 2)$ strictly minimal in both $n$ and $d$), Section 8 explains how state-dependent LSTD preconditioning and the conserved Gram matrix reconcile this attractor with Theorem 1 of Le Lan et al. (2023), and Section 9 establishes robustness under strictly positive ergodic chains $P_\varepsilon$ and derives the exact discount-factor stability threshold $\gamma_* = (580 - \sqrt{16780})/761 \approx 0.5919$. The [literature audit](review/literature.md) records no prior resolution through December 22, 2026.

---

## Frozen problem and main theorem

Let $n \ge 2$ and $1 \le d \le n - 1$ be integers, let $P \in \mathbb{R}^{n \times n}$ be row-stochastic ($P_{ij} \ge 0$ and $\sum_{j=1}^n P_{ij} = 1$ for all $i$), let $\gamma \in (0, 1)$, and set $\Xi := \frac{1}{n} I_n$, $G := I_n$, and $L := I_n - \gamma P$. Suppose that:
1. $P$ is diagonalizable over $\mathbb{R}$ with eigenvalues $\lambda_1 \ge \lambda_2 \ge \cdots \ge \lambda_n$ satisfying a strict spectral gap $\lambda_d > \lambda_{d+1}$.
2. (**Assumption 1**) For every full-column-rank matrix $\Phi \in \mathbb{R}^{n \times d}$, the $d \times d$ matrix $\Phi^T \Xi L \Phi$ is invertible.

For full-column-rank $\Phi \in \mathbb{R}^{n \times d}$, define the exact LSTD head
$$
W(\Phi) := (\Phi^T \Xi L \Phi)^{-1} \Phi^T \Xi \in \mathbb{R}^{d \times n},
$$
and the continuous-time feature ODE
$$
\frac{d\Phi}{dt} = -2\Xi\big(L \Phi W(\Phi) - I_n\big) W(\Phi)^T.
\tag{1}
$$
Let $U \subset \mathbb{R}^n$ be the unique $d$-dimensional subspace spanned by the leading $d$ right eigenvectors of $P$, and let $\Pi_E \in \mathbb{R}^{n \times n}$ denote the Euclidean orthogonal projector onto $E \subseteq \mathbb{R}^n$. The frozen question asks whether, for every admissible tuple $(n, d, P, \gamma)$ and Lebesgue-almost-every full-column-rank $\Phi(0) \in \mathbb{R}^{n \times d}$, the solution $\Phi(t)$ exists and retains rank $d$ for all $t \ge 0$ and satisfies
$$
\lim_{t \to \infty} \big\|\Pi_{\operatorname{col}(\Phi(t))} - \Pi_U\big\|_{\mathrm{op}} = 0.
\tag{2}
$$

**Theorem 1 (Counterexample to FRL-454 v1).**
*Take $n = 3$, $d = 2$, $\gamma = \frac{4}{5}$, $\Xi = \frac{1}{3} I_3$, $G = I_3$, and the row-stochastic transition matrix*
$$
P := \begin{pmatrix} 0 & 1 & 0 \\ 0 & \frac{19}{20} & \frac{1}{20} \\ 0 & 0 & 1 \end{pmatrix}.
$$
*Then:*
1. *$P$ is real-diagonalizable with eigenvalues $\lambda_1 = 1 > \lambda_2 = \frac{19}{20} > \lambda_3 = 0$ (strict gap $\lambda_2 - \lambda_3 = \frac{19}{20} > 0$), and $L = I_3 - \frac{4}{5} P$ satisfies $z^T L z > 0$ for all $z \in \mathbb{R}^3 \setminus \{0\}$, so $\Phi^T \Xi L \Phi$ is invertible for every full-column-rank $\Phi \in \mathbb{R}^{3 \times 2}$ (Assumption 1).*
2. *Let $U = \operatorname{span}\big((1, 1, 1)^T, (20, 19, 0)^T\big)$ be the leading $2$-dimensional $P$-invariant subspace and $V = \operatorname{span}(e_1, e_2)$ be the non-leading $2$-dimensional $P$-invariant subspace for eigenvalues $\big\{\frac{19}{20}, 0\big\}$. Then $\|\Pi_V - \Pi_U\|_{\mathrm{op}} = \sqrt{\frac{761}{762}} > 0$.*
3. *For every full-column-rank $\Phi(0) \in \mathbb{R}^{3 \times 2}$, the ODE (1) admits a unique global rank-preserving solution $\Phi : \mathbb{R} \to \mathbb{R}^{3 \times 2}$.*
4. *There exists an explicit nonempty open subset $\mathcal{U} \subset \mathbb{R}^{3 \times 2}$ (hence of strictly positive $6$-dimensional Lebesgue measure) consisting of full-column-rank matrices and containing the orthonormal frame $\Phi_* = [e_1, e_2]$ such that for every $\Phi(0) \in \mathcal{U}$,*
$$
\lim_{t \to \infty} \big\|\Pi_{\operatorname{col}(\Phi(t))} - \Pi_V\big\|_{\mathrm{op}} = 0,
\qquad\text{and hence}\qquad
\lim_{t \to \infty} \big\|\Pi_{\operatorname{col}(\Phi(t))} - \Pi_U\big\|_{\mathrm{op}} = \sqrt{\frac{761}{762}} > 0.
$$

Because $\mathcal{U} \cap V_2(\mathbb{R}^3)$ is also a nonempty relatively open neighborhood of $\Phi_*$ in the Stiefel manifold $V_2(\mathbb{R}^3) = \{\Phi \in \mathbb{R}^{3\times 2} : \Phi^T \Phi = I_2\}$, convergence (2) fails on a positive-measure set under both $6$-dimensional Lebesgue initialization on $\mathbb{R}^{3\times 2}$ and Haar/surface initialization on $V_2(\mathbb{R}^3)$.

---

## 1. Structural reduction, universal Gram conservation, and global existence

Let $(n, d, P, \gamma)$ be any model in the setup, and let $\Omega := \{\Phi \in \mathbb{R}^{n \times d} : \operatorname{rank}(\Phi) = d\}$, which is open in $\mathbb{R}^{n \times d}$. For $\Phi \in \Omega$, define $A(\Phi) := \Phi^T L \Phi \in \mathbb{R}^{d \times d}$ and $M(\Phi) := \Phi^T \Phi \in \mathbb{R}^{d \times d}$. Since $\Xi = \frac{1}{n} I_n$, Assumption 1 states that $\Phi^T \Xi L \Phi = \frac{1}{n} A(\Phi)$ is invertible on $\Omega$; thus $A(\Phi)$ is invertible on $\Omega$, the factors of $1/n$ cancel inside $W(\Phi)$, and
$$
W(\Phi) = \left(\frac{1}{n} A(\Phi)\right)^{-1}\!\left(\frac{1}{n}\Phi^T\right) = A(\Phi)^{-1} \Phi^T,
\qquad
W(\Phi)^T = \Phi A(\Phi)^{-T}.
$$
Substituting these expressions into (1) gives the simplified rational vector field on $\Omega$:
$$
\dot{\Phi} = -\frac{2}{n}\big(L \Phi A(\Phi)^{-1} \Phi^T - I_n\big)\Phi A(\Phi)^{-T}
= \frac{2}{n}\big(\Phi - L \Phi A(\Phi)^{-1} M(\Phi)\big) A(\Phi)^{-T}.
\tag{3}
$$

**Lemma 1 (Universal Gram conservation, global existence, and rank preservation).**
*For every model $(n, d, P, \gamma)$ in the setup and every $\Phi(0) \in \Omega$, the ODE (1) has a unique global $C^\infty$ solution $\Phi : \mathbb{R} \to \Omega$, and $\Phi(t)^T \Phi(t) = \Phi(0)^T \Phi(0)$ for all $t \in \mathbb{R}$.*

*Proof.*
By Assumption 1, $\Phi \mapsto A(\Phi)^{-1}$ is $C^\infty$ on the open set $\Omega$, so the right-hand side of (3) is $C^\infty$ on $\Omega$. By Picard–Lindelöf, there is a unique maximal solution $\Phi : (t_-, t_+) \to \Omega$ with $0 \in (t_-, t_+)$. Multiplying (3) on the left by $\Phi^T$ yields
$$
\Phi^T \dot{\Phi}
= \frac{2}{n}\big(\Phi^T \Phi - (\Phi^T L \Phi) A(\Phi)^{-1} M(\Phi)\big) A(\Phi)^{-T}
= \frac{2}{n}\big(M(\Phi) - A(\Phi) A(\Phi)^{-1} M(\Phi)\big) A(\Phi)^{-T} = 0.
$$
Therefore $\frac{d}{dt}(\Phi^T \Phi) = \dot{\Phi}^T \Phi + \Phi^T \dot{\Phi} = 0$, so $\Phi(t)^T \Phi(t) = M_0 := \Phi(0)^T \Phi(0)$ for all $t \in (t_-, t_+)$.

Consider the Gram fiber $\mathcal{M}_{M_0} := \{\Psi \in \mathbb{R}^{n \times d} : \Psi^T \Psi = M_0\}$. Since $\Phi(0) \in \Omega$, $M_0$ is symmetric positive definite; hence every $\Psi \in \mathcal{M}_{M_0}$ satisfies $\operatorname{rank}(\Psi) = \operatorname{rank}(\Psi^T \Psi) = \operatorname{rank}(M_0) = d$, so $\mathcal{M}_{M_0} \subset \Omega$. Moreover, $\mathcal{M}_{M_0}$ is closed and bounded ($\|\Psi\|_F^2 = \operatorname{tr}(\Psi^T \Psi) = \operatorname{tr}(M_0)$), hence compact. Because $\Phi(t)$ stays in the compact subset $\mathcal{M}_{M_0} \subset \Omega$, it cannot reach $\partial \Omega$ or blow up in finite time, forcing $(t_-, t_+) = \mathbb{R}$. $\square$

Using the Euclidean orthogonal projector $\Pi_{\operatorname{col}(\Phi)} = \Phi M_0^{-1} \Phi^T$, we note that
$$
\big(I_n - \Pi_{\operatorname{col}(\Phi)}\big) L \Phi A^{-1} M_0
= \big(L \Phi - \Phi M_0^{-1} \Phi^T L \Phi\big) A^{-1} M_0
= \big(L \Phi - \Phi M_0^{-1} A\big) A^{-1} M_0
= L \Phi A^{-1} M_0 - \Phi.
$$
Hence along any solution with conserved Gram matrix $M_0 = \Phi(0)^T \Phi(0)$, the ODE (3) takes the projected form
$$
\dot{\Phi} = -\frac{2}{n}\big(I_n - \Pi_{\operatorname{col}(\Phi)}\big) L \Phi \, A(\Phi)^{-1} M_0 A(\Phi)^{-T}.
\tag{4}
$$
Notice that the first half of the frozen question — global existence and rank preservation for all $t \ge 0$ — actually holds **universally**; any refutation must therefore arise from non-convergence of $\Pi_{\operatorname{col}(\Phi(t))}$ to $\Pi_U$.

---

## 2. The explicit $(n, d) = (3, 2)$ model and subspace separation

Set $n = 3$, $d = 2$, $\gamma = \frac{4}{5}$, $\Xi = \frac{1}{3} I_3$, $G = I_3$, and
$$
P = \begin{pmatrix} 0 & 1 & 0 \\ 0 & \frac{19}{20} & \frac{1}{20} \\ 0 & 0 & 1 \end{pmatrix},
\qquad
L = I_3 - \frac{4}{5} P = \begin{pmatrix} 1 & -\frac{4}{5} & 0 \\ 0 & \frac{6}{25} & -\frac{1}{25} \\ 0 & 0 & \frac{1}{5} \end{pmatrix}.
$$
We check every requirement of the frozen setup:

1. **Row-stochasticity and discount:** $\gamma = \frac{4}{5} \in (0, 1)$, all entries of $P$ are nonnegative, and the row sums are $0 + 1 + 0 = 1$, $0 + \frac{19}{20} + \frac{1}{20} = 1$, and $0 + 0 + 1 = 1$.
2. **Real diagonalizability and strict gap:** Being upper triangular, $P$ has eigenvalues $\lambda_1 = 1 > \lambda_2 = \frac{19}{20} > \lambda_3 = 0$, all real and nonnegative (so algebraic and modulus orderings agree), with strict gap $\lambda_2 - \lambda_3 = \frac{19}{20} > 0$. Explicit right eigenvectors are
$$
v_1 = \begin{pmatrix} 1 \\ 1 \\ 1 \end{pmatrix},
\qquad
v_2 = \begin{pmatrix} 20 \\ 19 \\ 0 \end{pmatrix},
\qquad
v_3 = \begin{pmatrix} 1 \\ 0 \\ 0 \end{pmatrix},
$$
satisfying $P v_1 = v_1$, $P v_2 = \left(19, \frac{361}{20}, 0\right)^T = \frac{19}{20} v_2$, $P v_3 = 0$, and $\det([v_1, v_2, v_3]) = -19 \ne 0$.
3. **Assumption 1:** For every $z = (z_1, z_2, z_3)^T \in \mathbb{R}^3$, completing the square yields the exact identity
$$
z^T L z
= z_1^2 - \frac{4}{5} z_1 z_2 + \frac{6}{25} z_2^2 - \frac{1}{25} z_2 z_3 + \frac{1}{5} z_3^2
= \left(z_1 - \frac{2}{5} z_2\right)^2 + \frac{2}{25}\left(z_2 - \frac{1}{4} z_3\right)^2 + \frac{39}{200} z_3^2.
\tag{5}
$$
Hence $z^T L z \ge 0$, and $z^T L z = 0 \implies z_3 = 0 \implies z_2 = 0 \implies z_1 = 0$, so $z^T L z > 0$ for all $z \ne 0$. For any full-column-rank $\Phi \in \mathbb{R}^{3 \times 2}$, if $(\Phi^T \Xi L \Phi) w = 0$ then $0 = w^T (\Phi^T \Xi L \Phi) w = \frac{1}{3} (\Phi w)^T L (\Phi w)$, forcing $\Phi w = 0$ by (5) and hence $w = 0$ by injectivity of $\Phi$. Thus $\Phi^T \Xi L \Phi$ is invertible for every $\Phi \in \Omega$.
4. **Subspaces $U$ and $V$:** The leading $2$-dimensional invariant subspace $U = \operatorname{span}(v_1, v_2)$ has unit normal
$$
u_U := \frac{1}{\sqrt{762}}\begin{pmatrix} -19 \\ 20 \\ -1 \end{pmatrix}
\qquad \big((-19)^2 + 20^2 + (-1)^2 = 762,\;\; u_U^T v_1 = u_U^T v_2 = 0\big),
$$
so $\Pi_U = I_3 - u_U u_U^T$. The competing non-leading invariant subspace $V = \operatorname{span}(v_2, v_3) = \operatorname{span}(e_1, e_2)$ has unit normal $e_3 = (0, 0, 1)^T$, so $\Pi_V = I_3 - e_3 e_3^T$.

**Lemma 2 (Operator-norm distance between $2$-planes in $\mathbb{R}^3$).**
*If $E_1, E_2 \subset \mathbb{R}^3$ are $2$-dimensional subspaces with unit normals $u_1, u_2 \in S^2$, then*
$$
\|\Pi_{E_1} - \Pi_{E_2}\|_{\mathrm{op}} = \sqrt{1 - (u_1^T u_2)^2}.
$$

*Proof.*
Set $D := \Pi_{E_1} - \Pi_{E_2} = u_2 u_2^T - u_1 u_1^T$, $c := u_1^T u_2 \in [-1, 1]$, and $s := \sqrt{1 - c^2}$. If $s = 0$, then $u_1 = \pm u_2$ and $D = 0$, so $\|D\|_{\mathrm{op}} = 0 = s$. If $s > 0$, define the orthonormal basis $q_1 := u_2$, $q_2 := (u_1 - c u_2)/s$, $q_3 := q_1 \times q_2$ of $\mathbb{R}^3$, in which $u_1 = c q_1 + s q_2$ and
$$
D = \begin{pmatrix} 1 - c^2 & -cs & 0 \\ -cs & -s^2 & 0 \\ 0 & 0 & 0 \end{pmatrix}
= s \begin{pmatrix} s & -c & 0 \\ -c & -s & 0 \\ 0 & 0 & 0 \end{pmatrix}.
$$
Since $\begin{pmatrix} s & -c \\ -c & -s \end{pmatrix}$ is symmetric and squares to $(s^2 + c^2) I_2 = I_2$, the eigenvalues of $D$ are $+s, -s, 0$, so $\|D\|_{\mathrm{op}} = s$. $\square$

Applying Lemma 2 to $V$ and $U$ gives the exact separation
$$
\|\Pi_V - \Pi_U\|_{\mathrm{op}} = \sqrt{1 - (u_U^T e_3)^2} = \sqrt{1 - \frac{1}{762}} = \sqrt{\frac{761}{762}} > 0.
\tag{6}
$$

---

## 3. Exact reduced ODE for the unit normal vector

Let $\Phi : \mathbb{R} \to \Omega$ be any solution of (1) for our $(3, 2)$ model with conserved Gram matrix $M_0 = \Phi(0)^T \Phi(0)$, let $c_1(t), c_2(t) \in \mathbb{R}^3$ be its columns, and define the smooth unit normal
$$
u(t) := \frac{c_1(t) \times c_2(t)}{\sqrt{\det(M_0)}} \in \mathbb{R}^3.
$$
By Lagrange's identity, $\|c_1 \times c_2\|_2^2 = \|c_1\|_2^2 \|c_2\|_2^2 - (c_1^T c_2)^2 = \det(\Phi^T \Phi) = \det(M_0) > 0$, so $\|u(t)\|_2 \equiv 1$ and $u(t)^T \Phi(t) \equiv 0$. Consequently, $\Pi_{\operatorname{col}(\Phi(t))} = I_3 - u(t) u(t)^T$ and $I_3 - \Pi_{\operatorname{col}(\Phi(t))} = u(t) u(t)^T$. Partitioning $u(t) = \begin{pmatrix} x(t) \\ u_3(t) \end{pmatrix}$ with $x(t) = (u_1(t), u_2(t))^T \in \mathbb{R}^2$, Lemma 2 gives
$$
\big\|\Pi_{\operatorname{col}(\Phi(t))} - \Pi_V\big\|_{\mathrm{op}} = \sqrt{1 - u_3(t)^2} = \|x(t)\|_2.
\tag{7}
$$

**Lemma 3 (Exact normal-vector ODE).**
*Write $L$ in block form*
$$
L = \begin{pmatrix} L_{11} & L_{12} \\ 0 & \mu_1 \end{pmatrix},
\qquad
L_{11} = \begin{pmatrix} 1 & -\frac{4}{5} \\ 0 & \frac{6}{25} \end{pmatrix},\quad
L_{12} = \begin{pmatrix} 0 \\ -\frac{1}{25} \end{pmatrix},\quad
\mu_1 = \frac{1}{5}.
$$
*Partition $\Phi(t) = \begin{pmatrix} B(t) \\ r(t)^T \end{pmatrix}$ with $B(t) \in \mathbb{R}^{2 \times 2}$ and $r(t) \in \mathbb{R}^2$. At every time $t$ where $u_3(t) > 0$, the matrices $B(t)$ and*
$$
\widetilde{L}(x) := L_{11} - \frac{1}{u_3} L_{12} x^T + \frac{\mu_1}{u_3^2} x x^T
$$
*are invertible, and $x(t)$ obeys the exact differential equation*
$$
\dot{x} = \frac{2}{3} E_1(\Phi)\, \widetilde{L}(x)^{-1}\, E_2(x)\, \widetilde{L}(x)^{-T}\, f(x),
\tag{8}
$$
*where*
$$
E_1(\Phi) := B M_0^{-1} B^{-1} = I_2 + B(M_0^{-1} - I_2) B^{-1},
\qquad
E_2(x) := I_2 + \frac{1}{u_3^2} x x^T,
$$
$$
f(x) := (L_{11}^T - \mu_1 I_2) x - \frac{L_{12}^T x}{u_3} x.
$$

*Proof.*
Substituting $I_3 - \Pi_{\operatorname{col}(\Phi)} = u u^T$ into (4) (with $n = 3$) gives $\dot{\Phi} = -\frac{2}{3} u (u^T L \Phi) A^{-1} M_0 A^{-T}$. Differentiating $u^T \Phi = 0$ and using $u^T u = 1$ yields $\dot{u}^T \Phi = -u^T \dot{\Phi} = \frac{2}{3} (u^T L \Phi) A^{-1} M_0 A^{-T}$. Since $A^{-1} M_0 A^{-T}$ is symmetric, transposing gives $\Phi^T \dot{u} = \frac{2}{3} A^{-1} M_0 A^{-T} \Phi^T L^T u$. Differentiating $u^T u = 1$ gives $u^T \dot{u} = 0$, so $\dot{u} = \Pi_{\operatorname{col}(\Phi)} \dot{u} = \Phi M_0^{-1} \Phi^T \dot{u}$, and hence
$$
\dot{u} = \frac{2}{3} \Phi M_0^{-1} A^{-1} M_0 A^{-T} \Phi^T L^T u.
\tag{9}
$$
Assume $u_3 > 0$. Then $\det(B) = (c_1 \times c_2)_3 = u_3 \sqrt{\det(M_0)} > 0$, so $B$ is invertible. From $\Phi^T u = B^T x + u_3 r = 0$ we obtain
$$
r = -\frac{1}{u_3} B^T x.
\tag{10}
$$
Comparing the top-left $2 \times 2$ blocks of $\Phi M_0^{-1} \Phi^T = I_3 - u u^T$ gives
$$
B M_0^{-1} B^T = I_2 - x x^T.
\tag{11}
$$
Since $u_3^2 = 1 - \|x\|_2^2 > 0$, direct multiplication shows $(I_2 - x x^T)\big(I_2 + \frac{1}{u_3^2} x x^T\big) = I_2$; inverting (11) yields
$$
B^{-T} M_0 B^{-1} = I_2 + \frac{1}{u_3^2} x x^T = E_2(x).
\tag{12}
$$
Expanding $A = \Phi^T L \Phi$ via (10) and the block form of $L$ gives
$$
A = B^T L_{11} B + B^T L_{12} r^T + \mu_1 r r^T
= B^T \left(L_{11} - \frac{1}{u_3} L_{12} x^T + \frac{\mu_1}{u_3^2} x x^T\right) B
= B^T \widetilde{L}(x) B.
$$
Because $A$ and $B$ are invertible, $\widetilde{L}(x)$ is invertible, with $A^{-1} = B^{-1} \widetilde{L}(x)^{-1} B^{-T}$ and $A^{-T} = B^{-1} \widetilde{L}(x)^{-T} B^{-T}$. Likewise, $L^T u = \begin{pmatrix} L_{11}^T x \\ L_{12}^T x + \mu_1 u_3 \end{pmatrix}$ and (10) give
$$
\Phi^T L^T u = B^T L_{11}^T x + r(L_{12}^T x + \mu_1 u_3)
= B^T \left((L_{11}^T - \mu_1 I_2) x - \frac{L_{12}^T x}{u_3} x\right)
= B^T f(x).
$$
Taking the top two coordinates of (9) and substituting $A^{-1}$, $A^{-T}$, $\Phi^T L^T u$, and (12) yields
$$
\dot{x}
= \frac{2}{3} B M_0^{-1}\big(B^{-1} \widetilde{L}(x)^{-1} B^{-T}\big) M_0 \big(B^{-1} \widetilde{L}(x)^{-T} B^{-T}\big) B^T f(x)
= \frac{2}{3} (B M_0^{-1} B^{-1}) \widetilde{L}(x)^{-1} (B^{-T} M_0 B^{-1}) \widetilde{L}(x)^{-T} f(x),
$$
which is (8). $\square$

---

## 4. Linearization at $V$ and explicit integer Lyapunov matrix

Set $G_0 := L_{11}^T - \mu_1 I_2$ and $A_V^T := L_{11}^{-1} L_{11}^{-T} G_0 = L_{11}^{-1}(I_2 - \mu_1 L_{11}^{-T})$, the linear part of $\frac{3}{2}\dot{x}$ at $(M_0, x) = (I_2, 0)$. Exact rational arithmetic yields
$$
L_{11}^{-1} = \begin{pmatrix} 1 & \frac{10}{3} \\ 0 & \frac{25}{6} \end{pmatrix},
\qquad
G_0 = \begin{pmatrix} \frac{4}{5} & 0 \\ -\frac{4}{5} & \frac{1}{25} \end{pmatrix},
\qquad
I_2 - \mu_1 L_{11}^{-T} = \begin{pmatrix} \frac{4}{5} & 0 \\ -\frac{2}{3} & \frac{1}{6} \end{pmatrix},
$$
and therefore
$$
A_V^T = L_{11}^{-1}(I_2 - \mu_1 L_{11}^{-T}) = \begin{pmatrix} -\frac{64}{45} & \frac{5}{9} \\ -\frac{25}{9} & \frac{25}{36} \end{pmatrix}.
$$
Its invariants are $\operatorname{tr}(A_V^T) = -\frac{131}{180} < 0$ and $\det(A_V^T) = \frac{5}{9} > 0$, so both eigenvalues of $\frac{2}{3} A_V^T$ lie strictly in the open left half-plane ($\frac{-131 \pm i\sqrt{54839}}{540} \approx -0.2426 \pm 0.4337\,i$).

Define the explicit integer symmetric matrix
$$
K := \begin{pmatrix} 6 & -3 \\ -3 & 2 \end{pmatrix},
\qquad
\widetilde{K} := \begin{pmatrix} 6 & -3 & 0 \\ -3 & 2 & 0 \\ 0 & 0 & 0 \end{pmatrix},
$$
and the smooth function $\mathcal{V} : \Omega \to \mathbb{R}$,
$$
\mathcal{V}(\Phi) := \operatorname{tr}\!\Big(\widetilde{K}\big(I_3 - \Phi(\Phi^T \Phi)^{-1} \Phi^T\big)\Big)
= u(\Phi)^T \widetilde{K} u(\Phi) = x(\Phi)^T K x(\Phi).
$$
Direct multiplication gives
$$
K A_V^T = \begin{pmatrix} -\frac{1}{5} & \frac{5}{4} \\ -\frac{58}{45} & -\frac{5}{18} \end{pmatrix},
\qquad
Q_{\mathrm{lyap}} := -\big(K A_V^T + A_V K\big) = \begin{pmatrix} \frac{2}{5} & \frac{7}{180} \\ \frac{7}{180} & \frac{5}{9} \end{pmatrix}.
$$

**Lemma 4 (Sum-of-squares quadratic bounds and norm bounds).**
*For every $x = (x_1, x_2)^T \in \mathbb{R}^2$:*
1. $\frac{1}{3}\|x\|_2^2 \le x^T K x \le 8\|x\|_2^2$.
2. $x^T Q_{\mathrm{lyap}} x \ge \frac{13}{36}\|x\|_2^2$.
3. $\|L_{11}^{-1}\|_{\mathrm{op}} \le \frac{11}{2}$, $\|G_0\|_{\mathrm{op}} \le \frac{6}{5}$, $\|A_V^T\|_{\mathrm{op}} \le \frac{7}{2}$, and $\|K\|_{\mathrm{op}} \le 8$.

*Proof.*
Items 1 and 2 follow from three exact polynomial sum-of-squares identities:
$$
x^T K x - \frac{1}{3}(x_1^2 + x_2^2) = \frac{17}{3} x_1^2 - 6 x_1 x_2 + \frac{5}{3} x_2^2 = \frac{1}{51}\big((17 x_1 - 9 x_2)^2 + 4 x_2^2\big) \ge 0,
$$
$$
8(x_1^2 + x_2^2) - x^T K x = 2 x_1^2 + 6 x_1 x_2 + 6 x_2^2 = 2\left(x_1 + \frac{3}{2} x_2\right)^2 + \frac{3}{2} x_2^2 \ge 0,
$$
$$
x^T Q_{\mathrm{lyap}} x - \frac{13}{36}(x_1^2 + x_2^2) = \frac{7}{180} x_1^2 + \frac{7}{90} x_1 x_2 + \frac{7}{36} x_2^2 = \frac{7}{180}(x_1 + x_2)^2 + \frac{7}{45} x_2^2 \ge 0.
$$
For Item 3, apply $\|M\|_{\mathrm{op}} \le \|M\|_F$:
- $\|L_{11}^{-1}\|_F^2 = 1 + \frac{100}{9} + \frac{625}{36} = \frac{1061}{36} < \frac{1089}{36} = \left(\frac{11}{2}\right)^2$,
- $\|G_0\|_F^2 = \frac{16}{25} + \frac{16}{25} + \frac{1}{625} = \frac{801}{625} < \frac{900}{625} = \left(\frac{6}{5}\right)^2$,
- $\|A_V^T\|_F^2 = \frac{4096}{2025} + \frac{25}{81} + \frac{625}{81} + \frac{625}{1296} = \frac{341161}{32400} < \frac{396900}{32400} = \left(\frac{7}{2}\right)^2$,
- $\|K\|_F^2 = 36 + 9 + 9 + 4 = 58 < 64 = 8^2$. $\square$

---

## 5. Explicit perturbation bounds on the Lyapunov derivative

Fix the explicit rational thresholds
$$
\delta := \frac{1}{2000},
\qquad
r := \frac{1}{4000},
\qquad
\rho := \frac{r^2}{3} = \frac{1}{48{,}000{,}000}.
$$

**Lemma 5 (Differential contraction of $\mathcal{V}$).**
*Let $\Phi(t)$ be a solution of (1) with conserved Gram matrix $M_0 = \Phi(0)^T \Phi(0)$ satisfying $\|M_0 - I_2\|_F \le \delta$. At every time $t$ where $u_3(t) > 0$ and $\|x(t)\|_2 \le r$,*
$$
\frac{d}{dt}\mathcal{V}(\Phi(t)) \le -\frac{1}{9}\|x(t)\|_2^2 \le -\frac{1}{72}\mathcal{V}(\Phi(t)).
\tag{13}
$$

*Proof.*
Suppress $t$. Since $u_3 > 0$ and $\|x\|_2 \le r = \frac{1}{4000}$, we have $u_3^2 = 1 - \|x\|_2^2 \ge 1 - \frac{1}{16{,}000{,}000} > \frac{81}{100}$, so $u_3 \ge \frac{9}{10}$ and $\frac{\|x\|_2}{u_3} \le \frac{r}{9/10} = \frac{1}{3600}$. We bound each factor in (8):

1. *Bound on $\|E_1(\Phi) - I_2\|_{\mathrm{op}}$:* Put $\Delta M := M_0 - I_2$, so $\|\Delta M\|_{\mathrm{op}} \le \|\Delta M\|_F \le \delta = \frac{1}{2000}$ and
   $$
   (1 - \delta)\|v\|_2^2 \le v^T M_0 v \le (1 + \delta)\|v\|_2^2 \qquad \forall v \in \mathbb{R}^2.
   $$
   In particular $\|M_0 y\|_2 \ge (1 - \delta)\|y\|_2$, so $\|M_0^{-1}\|_{\mathrm{op}} \le \frac{1}{1 - \delta}$ and $\|M_0^{-1} - I_2\|_{\mathrm{op}} = \|-M_0^{-1}\Delta M\|_{\mathrm{op}} \le \frac{\delta}{1 - \delta}$. Applying Cauchy–Schwarz in the positive-definite inner product $\langle a, b\rangle_{M_0} := a^T M_0 b$ with $a = M_0^{-1} w$ and $b = w$ gives $\|w\|_2^4 \le (w^T M_0^{-1} w)(w^T M_0 w) \le (w^T M_0^{-1} w)(1 + \delta)\|w\|_2^2$, hence (trivially at $w = 0$ and dividing by $(1+\delta)\|w\|_2^2$ for $w \ne 0$)
   $$
   \frac{1}{1 + \delta}\|w\|_2^2 \le w^T M_0^{-1} w \le \frac{1}{1 - \delta}\|w\|_2^2 \qquad \forall w \in \mathbb{R}^2.
   $$
   For any $v \in \mathbb{R}^2$, set $w := B^T v$. By (11) and Cauchy–Schwarz $(x^T v)^2 \le \|x\|_2^2 \|v\|_2^2 = (1 - u_3^2)\|v\|_2^2$, we obtain $w^T M_0^{-1} w = v^T (I_2 - x x^T) v = \|v\|_2^2 - (x^T v)^2 \in [u_3^2 \|v\|_2^2, \|v\|_2^2]$. Therefore
   $$
   \frac{1}{1 + \delta}\|B^T v\|_2^2 \le \|v\|_2^2 \implies \|B\|_{\mathrm{op}} = \|B^T\|_{\mathrm{op}} \le \sqrt{1 + \delta},
   $$
   $$
   u_3^2 \|v\|_2^2 \le \frac{1}{1 - \delta}\|B^T v\|_2^2 \implies \|B^{-1}\|_{\mathrm{op}} = \|B^{-T}\|_{\mathrm{op}} \le \frac{1}{u_3 \sqrt{1 - \delta}}.
   $$
   Using $u_3^2 \ge \frac{81}{100}$ and $\delta = \frac{1}{2000}$,
   $$
   \|E_1 - I_2\|_{\mathrm{op}}^2
   = \|B(M_0^{-1} - I_2) B^{-1}\|_{\mathrm{op}}^2
   \le \frac{1 + \delta}{(1 - \delta) u_3^2}\left(\frac{\delta}{1 - \delta}\right)^2
   \le \frac{2001/2000}{(1999/2000)(81/100)}\left(\frac{1}{1999}\right)^2
   < \frac{1}{1{,}000{,}000},
   $$
   so $\|E_1 - I_2\|_{\mathrm{op}} \le \frac{1}{1000}$.

2. *Bound on $\|\widetilde{L}(x)^{-1} - L_{11}^{-1}\|_{\mathrm{op}}$:* Set $\Delta_L := \widetilde{L}(x) - L_{11} = -\frac{1}{u_3} L_{12} x^T + \frac{\mu_1}{u_3^2} x x^T$. Since $\|a b^T\|_{\mathrm{op}} \le \|a\|_2 \|b\|_2$, $\|L_{12}\|_2 = \frac{1}{25}$, and $\mu_1 = \frac{1}{5}$,
   $$
   \|\Delta_L\|_{\mathrm{op}} \le \frac{1}{25}\cdot\frac{\|x\|_2}{u_3} + \frac{1}{5}\left(\frac{\|x\|_2}{u_3}\right)^2
   \le \frac{1}{90{,}000} + \frac{1}{64{,}800{,}000} < \frac{1}{80{,}000}.
   $$
   By Lemma 4(3), $\eta := \|L_{11}^{-1}\|_{\mathrm{op}}\|\Delta_L\|_{\mathrm{op}} \le \frac{11}{160{,}000} < \frac{1}{10{,}000} < 1$. From the resolvent identity $\widetilde{L}^{-1} - L_{11}^{-1} = -L_{11}^{-1}\Delta_L \widetilde{L}^{-1}$,
   $$
   \|\widetilde{L}^{-1} - L_{11}^{-1}\|_{\mathrm{op}}
   \le \eta\big(\|L_{11}^{-1}\|_{\mathrm{op}} + \|\widetilde{L}^{-1} - L_{11}^{-1}\|_{\mathrm{op}}\big)
   \implies
   \|\widetilde{L}^{-1} - L_{11}^{-1}\|_{\mathrm{op}}
   \le \frac{(11/2)^2 / 80{,}000}{1 - 11/160{,}000}
   < \frac{1}{2500},
   $$
   and hence $\|\widetilde{L}^{-T} - L_{11}^{-T}\|_{\mathrm{op}} \le \frac{1}{2500}$ and $\|\widetilde{L}^{-1}\|_{\mathrm{op}} = \|\widetilde{L}^{-T}\|_{\mathrm{op}} \le \frac{11}{2} + \frac{1}{2500} < 6$.

3. *Bounds on $E_2(x)$ and $f(x)$:* We have $\|E_2(x) - I_2\|_{\mathrm{op}} = \frac{\|x\|_2^2}{u_3^2} \le \frac{1}{3600^2} < 10^{-7}$, so $\|E_2(x)\|_{\mathrm{op}} \le \frac{101}{100}$. Moreover,
   $$
   \|f(x) - G_0 x\|_2 = \left|\frac{L_{12}^T x}{u_3}\right|\|x\|_2 \le \frac{1}{25}\cdot\frac{\|x\|_2}{u_3}\|x\|_2 \le \frac{1}{90{,}000}\|x\|_2,
   \qquad
   \|f(x)\|_2 \le \left(\frac{6}{5} + \frac{1}{90{,}000}\right)\|x\|_2 \le \frac{5}{4}\|x\|_2.
   $$

4. *Telescoping remainder bound:* Put $g(x) := \widetilde{L}(x)^{-1} E_2(x) \widetilde{L}(x)^{-T} f(x)$. Expanding $g(x) - A_V^T x = g(x) - L_{11}^{-1} L_{11}^{-T} G_0 x$ into four telescoping terms gives
   $$
   \begin{aligned}
   \|g(x) - A_V^T x\|_2
   &\le \left(\frac{1}{2500}\cdot\frac{101}{100}\cdot 6\cdot\frac{5}{4}
      + \frac{11}{2}\cdot 10^{-7}\cdot 6\cdot\frac{5}{4}
      + \frac{11}{2}\cdot\frac{1}{2500}\cdot\frac{5}{4}
      + \left(\frac{11}{2}\right)^2\cdot\frac{1}{90{,}000}\right)\|x\|_2 \\
   &= \left(\frac{303}{100{,}000} + \frac{33}{8{,}000{,}000} + \frac{11}{4000} + \frac{121}{360{,}000}\right)\|x\|_2
   < \frac{7}{1000}\|x\|_2.
   \end{aligned}
   $$
   Writing $\frac{3}{2}\dot{x} - A_V^T x = (E_1 - I_2)\big(A_V^T x + (g(x) - A_V^T x)\big) + (g(x) - A_V^T x)$ and using $\|E_1 - I_2\|_{\mathrm{op}} \le \frac{1}{1000}$ and $\|A_V^T\|_{\mathrm{op}} \le \frac{7}{2}$ gives
   $$
   \left\|\frac{3}{2}\dot{x} - A_V^T x\right\|_2
   \le \left(\frac{1}{1000}\left(\frac{7}{2} + \frac{7}{1000}\right) + \frac{7}{1000}\right)\|x\|_2
   = \frac{10{,}507}{1{,}000{,}000}\|x\|_2
   < \frac{11}{1000}\|x\|_2.
   \tag{14}
   $$

5. *Concluding the Lyapunov contraction:* Because $K = K^T$ and $x^T K A_V^T x = -\frac{1}{2} x^T Q_{\mathrm{lyap}} x$, Lemma 4(2–3) and (14) yield
   $$
   \begin{aligned}
   \frac{d}{dt}\mathcal{V}(\Phi)
   = 2 x^T K \dot{x}
   &= \frac{2}{3}\left(-x^T Q_{\mathrm{lyap}} x + 2 x^T K\left(\frac{3}{2}\dot{x} - A_V^T x\right)\right) \\
   &\le \frac{2}{3}\left(-\frac{13}{36} + 2\cdot 8\cdot\frac{11}{1000}\right)\|x\|_2^2
   = -\frac{2}{3}\cdot\frac{833}{4500}\|x\|_2^2
   \le -\frac{1}{9}\|x\|_2^2.
   \end{aligned}
   $$
   Finally, Lemma 4(1) gives $\|x\|_2^2 \ge \frac{1}{8}\mathcal{V}(\Phi)$, so $\frac{d}{dt}\mathcal{V}(\Phi) \le -\frac{1}{72}\mathcal{V}(\Phi)$. $\square$

---

## 6. Positive invariance of $\mathcal{U}$, exponential convergence to $V$, and refutation

Define the subset of $\mathbb{R}^{3 \times 2}$:
$$
\mathcal{U} := \left\{\Phi \in \mathbb{R}^{3 \times 2} : \det(\Phi_{\mathrm{top}}) > 0,\;\; \|\Phi^T \Phi - I_2\|_F < \delta,\;\; \mathcal{V}(\Phi) < \rho\right\},
$$
where $\Phi_{\mathrm{top}} \in \mathbb{R}^{2 \times 2}$ denotes the top two rows of $\Phi$, $\delta = \frac{1}{2000}$, and $\rho = \frac{r^2}{3} = \frac{1}{48{,}000{,}000}$.

1. **Openness and strictly positive measure:** Every $\Phi$ with $\det(\Phi_{\mathrm{top}}) > 0$ has full column rank $2$, so $\mathcal{U} \subset \Omega$. On the open set $\{\det(\Phi_{\mathrm{top}}) > 0\}$, the three defining functions are continuous, so $\mathcal{U}$ is open in $\mathbb{R}^{3 \times 2}$. The orthonormal frame $\Phi_* := \begin{pmatrix} 1 & 0 \\ 0 & 1 \\ 0 & 0 \end{pmatrix}$ satisfies $\det((\Phi_*)_{\mathrm{top}}) = 1 > 0$, $\|\Phi_*^T \Phi_* - I_2\|_F = 0 < \delta$, and $\mathcal{V}(\Phi_*) = 0 < \rho$, so $\Phi_* \in \mathcal{U}$. As a nonempty open set in $\mathbb{R}^{3 \times 2} \cong \mathbb{R}^6$, $\mathcal{U}$ has strictly positive $6$-dimensional Lebesgue measure.

2. **Positive invariance and exponential convergence to $V$:** Fix $\Phi(0) \in \mathcal{U}$, let $\Phi : \mathbb{R} \to \Omega$ be the global solution of (1) from Lemma 1, and put $v(t) := \mathcal{V}(\Phi(t))$. By Lemma 1, $\|M(\Phi(t)) - I_2\|_F = \|M_0 - I_2\|_F < \delta$ for all $t \ge 0$; also $u_3(0) = \det(\Phi(0)_{\mathrm{top}})/\sqrt{\det(M_0)} > 0$ and $v(0) < \rho$.

   Suppose for contradiction that the closed set $S := \{t \ge 0 : v(t) \ge \rho \text{ or } u_3(t) \le 0\}$ is nonempty, and let $t_* := \inf S$. Since $S$ is closed, $t_* \in S$; since $v(0) < \rho$ and $u_3(0) > 0$, we have $t_* > 0$, and continuity yields $v(t) \le \rho$ and $u_3(t) \ge 0$ for all $t \in [0, t_*]$. By Lemma 4(1), $\|x(t)\|_2^2 \le 3 v(t) \le 3\rho = r^2$, so $\|x(t)\|_2 \le r$ and $u_3(t)^2 = 1 - \|x(t)\|_2^2 \ge 1 - r^2 > 0$ on $[0, t_*]$. Because $u_3$ is continuous, nonvanishing on $[0, t_*]$, and positive at $0$, we have $u_3(t) > 0$ for all $t \in [0, t_*]$. In particular $u_3(t_*) > 0$, so $t_* \in S$ forces $v(t_*) = \rho$. Yet Lemma 5 applies on all of $[0, t_*]$ and yields $v'(t) \le -\frac{1}{72} v(t) \le 0$, so the mean value theorem gives $v(t_*) \le v(0) < \rho$, a contradiction.

   Hence $S = \emptyset$: for all $t \ge 0$, $u_3(t) > 0$, $\|x(t)\|_2 \le r$, and $v'(t) \le -\frac{1}{72} v(t)$. Differentiating $e^{t/72} v(t)$ yields $0 \le v(t) \le e^{-t/72} v(0)$ for all $t \ge 0$. Combining Lemma 4(1) and (7) gives
   $$
   \big\|\Pi_{\operatorname{col}(\Phi(t))} - \Pi_V\big\|_{\mathrm{op}}
   = \|x(t)\|_2
   \le \sqrt{3 v(t)}
   \le \sqrt{3 v(0)}\, e^{-t/144} \xrightarrow[t \to \infty]{} 0.
   $$

3. **Non-convergence to $U$:** By the reverse triangle inequality and (6), for every $\Phi(0) \in \mathcal{U}$,
   $$
   \lim_{t \to \infty} \big\|\Pi_{\operatorname{col}(\Phi(t))} - \Pi_U\big\|_{\mathrm{op}}
   = \|\Pi_V - \Pi_U\|_{\mathrm{op}} = \sqrt{\frac{761}{762}} > 0.
   $$
   This completes the proof of Theorem 1 and refutes FRL-454 v1. $\square$

---

## 7. Minimality of $(n, d) = (3, 2)$: universal convergence for $d = 1$

Because $1 \le d \le n - 1$, the only strictly smaller dimension pair is $d = 1$ (with $n \ge 2$). We show that the affirmative claim (2) **always holds** when $d = 1$, proving that $(n, d) = (3, 2)$ is strictly minimal in both $n$ and $d$.

**Theorem 2 (Universal convergence in rank $1$).**
*For every admissible model $(n, d, P, \gamma)$ in the setup with $n \ge 2$ and $d = 1$, the unique global solution $\Phi(t) = v(t) \in \mathbb{R}^n \setminus \{0\}$ of (1) satisfies $\lim_{t \to \infty} \|\Pi_{\operatorname{span}(v(t))} - \Pi_U\|_{\mathrm{op}} = 0$ for Lebesgue-almost-every $v(0) \in \mathbb{R}^n \setminus \{0\}$.*

*Proof.*
For $d = 1$, $\Phi = v \in \mathbb{R}^n \setminus \{0\}$ and Assumption 1 requires the scalar $v^T L v$ to be nonzero on $\mathbb{R}^n \setminus \{0\}$. Since $\mathbb{R}^n \setminus \{0\}$ is connected for $n \ge 2$ and $\mathbf{1}^T L \mathbf{1} = n(1 - \gamma) > 0$, continuity forces $v^T L v > 0$ for all $v \ne 0$. Equation (3) becomes
$$
\dot{v} = \frac{2}{n (v^T L v)^2}\big((v^T L v) v - \|v\|_2^2 L v\big).
$$
By Lemma 1, $\|v(t)\|_2 = r_0 := \|v(0)\|_2 > 0$ is constant. On the compact sphere $\{v : \|v\|_2 = r_0\}$, the continuous positive function $v^T L v$ attains positive bounds $0 < c_{\min} \le v^T L v \le c_{\max} < \infty$. Therefore the smooth time reparametrization
$$
\tau(t) := \int_0^t \frac{2 r_0^2}{n\big(v(s)^T L v(s)\big)^2}\, ds
$$
satisfies $\tau'(t) \ge \frac{2 r_0^2}{n c_{\max}^2} > 0$, so $\tau : [0, \infty) \to [0, \infty)$ is a bijection with $\tau(t) \to \infty$ as $t \to \infty$. Putting $\tilde{v}(\tau) := v(t(\tau))$ and $y(\tau) := \exp\!\left(-\int_0^\tau \frac{\tilde{v}(s)^T L \tilde{v}(s)}{r_0^2}\, ds\right) \tilde{v}(\tau)$ yields
$$
\frac{d\tilde{v}}{d\tau} = -L \tilde{v} + \frac{\tilde{v}^T L \tilde{v}}{r_0^2}\tilde{v}
\implies
\frac{dy}{d\tau} = -L y(\tau)
\implies
y(\tau) = e^{-\tau} e^{\gamma \tau P} v(0).
$$
Expanding $v(0) = \sum_{i=1}^n \alpha_i w_i$ in a real eigenbasis of $P$ with $\lambda_1 > \lambda_2 \ge \cdots \ge \lambda_n$, the hyperplane $\{\alpha_1 = 0\}$ has $n$-dimensional Lebesgue measure zero. Whenever $\alpha_1 \ne 0$,
$$
e^{(1 - \gamma\lambda_1)\tau} y(\tau) = \alpha_1 w_1 + \sum_{i=2}^n \alpha_i e^{-\gamma(\lambda_1 - \lambda_i)\tau} w_i \xrightarrow[\tau \to \infty]{} \alpha_1 w_1 \ne 0,
$$
so $\operatorname{span}(v(t)) = \operatorname{span}(y(\tau(t))) \to \operatorname{span}(w_1) = U$ and $\|\Pi_{\operatorname{span}(v(t))} - \Pi_U\|_{\mathrm{op}} \to 0$. $\square$

---

## 8. Mechanism and the Gram-matrix twist reconciling Le Lan et al. (2023), Theorem 1

Why does a non-leading invariant subspace become an attractor here, even though standard Oja flow converges globally for non-symmetric matrices (Tsuzuki & Ohki, 2025), symmetric TD representation dynamics admit a Lyapunov spectral trace (Tang & Munos, 2023), and Theorem 1 of Le Lan et al. (2023) proves that non-leading eigenvector equilibria are linearly unstable? Three structural mechanisms interact:

### 8.1 State-dependent LSTD preconditioning versus Oja flow

On the Stiefel manifold ($Q^T Q = I_d$), equation (4) reads
$$
\dot{Q} = -\frac{2}{n}\big(I_n - Q Q^T\big) L Q\, (Q^T L Q)^{-1} (Q^T L Q)^{-T},
$$
whereas the standard Oja flow is $\dot{Q}_{\mathrm{Oja}} = -(I_n - Q Q^T) L Q$. Consider any $2$-dimensional $L$-invariant subspace $V$ of $\mathbb{R}^3$ whose real Schur restriction is $L_{11} = \begin{pmatrix} \mu_3 & \alpha \\ 0 & \mu_2 \end{pmatrix}$ and whose external eigenvalue is $\mu_1 < \mu_2 \le \mu_3$ (corresponding to $\lambda_1 > \lambda_2 \ge \lambda_3$). Under Oja's flow, the normal linearization at $V$ is $L_{11} - \mu_1 I_2$, which has strictly positive eigenvalues $\mu_3 - \mu_1 > 0$ and $\mu_2 - \mu_1 > 0$ regardless of $\alpha$, so $V$ is always repelling. Under the exact LSTD ODE, right-multiplication by $(Q^T L Q)^{-1}(Q^T L Q)^{-T}$ transforms the normal linearization (up to transpose and factor $2/3$) into $A_V^T = L_{11}^{-1}(I_2 - \mu_1 L_{11}^{-T})$, whose determinant and trace are
$$
\det(A_V^T) = \frac{(\mu_2 - \mu_1)(\mu_3 - \mu_1)}{\mu_2^2 \mu_3^2} > 0,
\qquad
\operatorname{tr}(A_V^T) = \frac{\mu_2 - \mu_1}{\mu_2^2} + \frac{\mu_3 - \mu_1}{\mu_3^2} - \frac{\mu_1 \alpha^2}{\mu_2^2 \mu_3^2}.
\tag{15}
$$
When $P$ is symmetric ($P = P^T$, Tang & Munos, 2023), $L_{11}$ is diagonal so $\alpha = 0$ and $\operatorname{tr}(A_V^T) > 0$ always. When $d = 1$, $L_{11}$ is a scalar so the LSTD preconditioning only rescales time (Section 7). Only when **$d \ge 2$ and $P$ is non-normal ($\alpha \ne 0$)** does the negative term $-\mu_1 \alpha^2 / (\mu_2^2 \mu_3^2)$ appear. Crucially, $\operatorname{Sym}(L_{11}) \succ 0$ allows $\alpha^2$ to approach $4 \mu_2 \mu_3$, whereas making $\operatorname{tr}(A_V^T) < 0$ requires only
$$
\alpha^2 > \frac{(\mu_2 - \mu_1)\mu_3^2 + (\mu_3 - \mu_1)\mu_2^2}{\mu_1},
$$
which falls comfortably below $4 \mu_2 \mu_3$ whenever $\mu_2 - \mu_1$ is small relative to $\mu_1$ and $\mu_3$. In our example ($\mu_1 = \frac{1}{5}$, $\mu_2 = \frac{6}{25}$, $\mu_3 = 1$, $\alpha = -\frac{4}{5}$), $\alpha^2 = \frac{16}{25} = 0.64$ lies well between the stability threshold $\frac{269}{625} = 0.4304$ and the positive-definiteness ceiling $4\mu_2\mu_3 = \frac{24}{25} = 0.96$.

### 8.2 Symmetry breaking from $GL(d)$ to $O(d)$ and Theorem 1 of Le Lan et al. (2023)

Although the LSTD head $W(\Phi) = (\Phi^T L \Phi)^{-1} \Phi^T$ is $GL(d)$-equivariant ($W(\Phi R) = R^{-1} W(\Phi)$) — so the TD projection residual $L \Phi W(\Phi) - I_n$ depends solely on the column space $\operatorname{col}(\Phi)$ — the feature update (1) multiplies on the right by $W(\Phi)^T$, which transforms as $W(\Phi R)^T = W(\Phi)^T R^{-T}$. Thus the ODE (1) is equivariant under orthogonal column rotations $R \in O(d)$, **not** under general basis changes $R \in GL(d)$.

Concretely, Lemma 3 shows that at any equilibrium $\Phi = \begin{pmatrix} B \\ 0 \end{pmatrix}$ spanning $V$ (where $x = 0$, $u_3 = 1$, and $M_0 = B^T B$), $E_1(\Phi) = B(B^T B)^{-1} B^{-1} = (B B^T)^{-1}$ and $E_2(0) = I_2$, so the exact normal Jacobian of $x(t)$ at $\Phi$ is
$$
J(B) = \frac{2}{3} (B B^T)^{-1} A_V^T.
\tag{16}
$$
The positive-definite matrix $B B^T \in \mathbb{R}^{2 \times 2}$ is the restriction of the state-space feature outer product $\Phi \Phi^T$ to $V$. Changing the basis $B$ of the *exact same subspace $V$* multiplies $A_V^T$ by $(B B^T)^{-1}$ and can reverse the sign of $\operatorname{tr}(J(B))$ while preserving $\det(J(B)) > 0$:

- **Orthonormal bases ($M_0 = I_2$, $B \in O(2)$):** Every orthonormal basis of $V$ satisfies $B B^T = I_2$, independent of rotation in $O(2)$, giving
  $$
  J_{\mathrm{ortho}} = \frac{2}{3} A_V^T = \begin{pmatrix} -\frac{128}{135} & \frac{10}{27} \\ -\frac{50}{27} & \frac{25}{54} \end{pmatrix},
  \qquad
  \operatorname{tr}(J_{\mathrm{ortho}}) = -\frac{131}{270} \approx -0.4852,
  \qquad
  \det(J_{\mathrm{ortho}}) = \frac{20}{81} \approx 0.2469,
  $$
  with complex conjugate eigenvalues $-0.2426 \pm 0.4337\,i$ (uniformly exponentially attracting around the entire $O(2)$ fiber).
- **Eigenvector basis of Le Lan et al., Theorem 1:** Taking $\Phi_{\mathrm{eig}} = \left[v_3, \frac{1}{20} v_2\right] = \begin{pmatrix} 1 & 1 \\ 0 & 19/20 \\ 0 & 0 \end{pmatrix}$ spans the exact same subspace $V$, with conserved Gram matrix $M_{\mathrm{eig}} = B_{\mathrm{eig}}^T B_{\mathrm{eig}} = \begin{pmatrix} 1 & 1 \\ 1 & 761/400 \end{pmatrix}$ and state-space covariance $B_{\mathrm{eig}} B_{\mathrm{eig}}^T = \begin{pmatrix} 2 & 19/20 \\ 19/20 & 361/400 \end{pmatrix}$. Substituting $(B_{\mathrm{eig}} B_{\mathrm{eig}}^T)^{-1} = \begin{pmatrix} 1 & -20/19 \\ -20/19 & 800/361 \end{pmatrix}$ into (16) gives
  $$
  J_{\mathrm{eig}} = \begin{pmatrix} \frac{856}{855} & -\frac{20}{171} \\ -\frac{30272}{9747} & \frac{6200}{9747} \end{pmatrix},
  \qquad
  \operatorname{tr}(J_{\mathrm{eig}}) = \frac{79792}{48735} \approx +1.6373,
  \qquad
  \det(J_{\mathrm{eig}}) = \frac{8000}{29241} \approx 0.2736,
  $$
  with two strictly positive real eigenvalues $+1.4484$ and $+0.1889$.

Thus Theorem 1 of Le Lan et al. (2023) holds verbatim at the eigenvector basis $\Phi_{\mathrm{eig}}$: its instability hypothesis fixes an anisotropic basis whose covariance matrix $(B_{\mathrm{eig}} B_{\mathrm{eig}}^T)^{-1}$ pushes both normal eigenvalues into the right half-plane. Notice an even subtler geometric consequence of (16): on an anisotropic Gram fiber $M_0 = B_{\mathrm{eig}}^T B_{\mathrm{eig}}$, rotating the columns inside $V$ via $B(\phi) = R(\phi) B_{\mathrm{eig}}$ preserves $M_0$ while rotating $B B^T$, so $\operatorname{tr}(J(B(\phi)))$ varies over $[-3.2673, +1.7069]$ — repelling at the eigenvector alignment $\phi = 0$, yet strongly attracting at $\phi = \pi/2$ ($\operatorname{tr} = -3.1977$). Only for isotropic Gram matrices ($M_0 = c I_2$) is stability uniform across the entire equilibrium circle over $V$.

---

## 9. Robustness under strict positivity, discount-factor transition, and basin size

### 9.1 Strictly positive, irreducible, aperiodic ergodic perturbations

The frozen specification of FRL-454 v1 does not require $P$ to be irreducible or strictly positive. Nevertheless, the counterexample does **not** rely on reducibility or zero transition probabilities. Consider the strictly positive row-stochastic perturbation
$$
P_\varepsilon := (1 - \varepsilon) P + \frac{\varepsilon}{3} \mathbf{1}\mathbf{1}^T
\qquad \text{at } \varepsilon = \frac{1}{100},
$$
whose entries are all at least $\frac{1}{300} > 0$:
$$
P_{1/100} = \begin{pmatrix} \frac{1}{300} & \frac{149}{150} & \frac{1}{300} \\ \frac{1}{300} & \frac{5663}{6000} & \frac{317}{6000} \\ \frac{1}{300} & \frac{1}{300} & \frac{149}{150} \end{pmatrix}.
$$
Hence $P_{1/100}$ is irreducible and aperiodic with a unique strictly positive stationary distribution. Exact rational calculation confirms every hypothesis and the attraction of the perturbed non-leading subspace:

- **Spectrum and eigenbasis:** $P_{1/100}$ is real-diagonalizable with distinct nonnegative eigenvalues $\lambda_1 = 1 > \lambda_2 = \frac{1881}{2000} > \lambda_3 = 0$ and exact rational right eigenvectors
  $$
  w_1 = \begin{pmatrix} 1 \\ 1 \\ 1 \end{pmatrix},
  \qquad
  w_2 = \frac{1}{119}\begin{pmatrix} 2120 \\ 2001 \\ -260 \end{pmatrix},
  \qquad
  w_3 = \frac{1}{300}\begin{pmatrix} 299 \\ -1 \\ -1 \end{pmatrix}.
  $$
- **Assumption 1:** For $L_{1/100} = I_3 - \frac{4}{5} P_{1/100}$, the leading principal minors of the symmetric part $\frac{1}{2}(L_{1/100} + L_{1/100}^T)$ are
  $$
  D_1 = \frac{374}{375} \approx 0.9973,
  \qquad
  D_2 = \frac{80{,}011}{937{,}500} \approx 0.08535,
  \qquad
  D_3 = \frac{26{,}517{,}611}{1{,}562{,}500{,}000} \approx 0.01697 > 0,
  $$
  so $\frac{1}{2}(L_{1/100} + L_{1/100}^T) \succ 0$ and Assumption 1 holds globally on $\Omega$.
- **Attraction of $V_{1/100} = \operatorname{span}(w_2, w_3)$ and separation from $U_{1/100} = \operatorname{span}(w_1, w_2)$:** For any orthonormal basis of $V_{1/100}$, the normal linearization $A_{V_{1/100}}^T$ has exact rational invariants
  $$
  \operatorname{tr}(A_{V_{1/100}}^T) = -\frac{284{,}202{,}627{,}941{,}131}{647{,}847{,}189{,}609{,}470} \approx -0.43869 < 0,
  \qquad
  \det(A_{V_{1/100}}^T) = \frac{238{,}000}{383{,}161} \approx 0.62115 > 0,
  $$
  so both eigenvalues of $\frac{2}{3} A_{V_{1/100}}^T$ have strictly negative real part, while
  $$
  \big\|\Pi_{V_{1/100}} - \Pi_{U_{1/100}}\big\|_{\mathrm{op}}
  = \sqrt{\frac{21{,}415{,}002{,}500}{21{,}473{,}112{,}629}} \approx 0.99865 > 0.
  $$
  By the same local quadratic Lyapunov argument (Sections 4–6), an open positive-measure neighborhood of every orthonormal basis of $V_{1/100}$ converges exponentially to $V_{1/100}$ and remains bounded away from $U_{1/100}$.

### 9.2 Exact discount-factor admissibility and stability threshold

Keep our chain $P$ fixed and vary $\gamma \in (0, 1)$, so $L(\gamma) = I_3 - \gamma P$ has $\mu_1 = 1 - \gamma$, $\mu_2 = 1 - \frac{19}{20}\gamma$, $\mu_3 = 1$, and Schur coupling $\alpha = -\gamma$.

1. **Exact Assumption 1 range:** For any invertible $3 \times 3$ matrix $L$ and any full-column-rank $\Phi = [c_1, c_2] \in \mathbb{R}^{3 \times 2}$ with cross product $w = c_1 \times c_2 \in \mathbb{R}^3 \setminus \{0\}$, the Cauchy–Binet / adjugate identity gives
   $$
   \det(\Phi^T L \Phi) = w^T \operatorname{adj}(L) w = \det(L)\, w^T L^{-1} w = \det(L)\, (L^{-1} w)^T L (L^{-1} w).
   $$
   As $\Phi$ ranges over $\Omega$, $z := L^{-1} w$ ranges over all of $\mathbb{R}^3 \setminus \{0\}$. Since $e_3^T L(\gamma) e_3 = 1 - \gamma > 0$, Assumption 1 holds for $(n, d) = (3, 2)$ **if and only if** $\operatorname{Sym}(L(\gamma)) \succ 0$. Computing the leading principal minors of $\operatorname{Sym}(L(\gamma))$ gives $D_1 = 1 > 0$, $D_2(\gamma) = 1 - \frac{19}{20}\gamma - \frac{1}{4}\gamma^2$, and
   $$
   D_3(\gamma) = \frac{400\gamma^3 + 1119\gamma^2 - 3120\gamma + 1600}{1600}.
   $$
   Thus Assumption 1 holds precisely on $0 < \gamma < \gamma_{\mathrm{A1}}$, where $\gamma_{\mathrm{A1}} \approx 0.856310$ is the unique root of $400\gamma^3 + 1119\gamma^2 - 3120\gamma + 1600 = 0$ in $(0, 1)$ (while $D_2$ stays positive up to $\approx 0.858623$).

2. **Exact stability transition on $(0, \gamma_{\mathrm{A1}})$:** Substituting $\mu_1 = 1 - \gamma$, $\mu_2 = 1 - \frac{19}{20}\gamma$, $\mu_3 = 1$, and $\alpha = -\gamma$ into (15) gives, for $J_{\mathrm{ortho}}(\gamma) = \frac{2}{3} A_V^T(\gamma)$,
   $$
   \det\big(J_{\mathrm{ortho}}(\gamma)\big) = \frac{\gamma^2}{45\left(1 - \frac{19}{20}\gamma\right)^2} > 0,
   \qquad
   \operatorname{tr}\big(J_{\mathrm{ortho}}(\gamma)\big) = \frac{\gamma\,(761\gamma^2 - 1160\gamma + 420)}{600\left(1 - \frac{19}{20}\gamma\right)^2}.
   \tag{17}
   $$
   The quadratic $761\gamma^2 - 1160\gamma + 420$ has two roots in $(0, 1)$:
   $$
   \gamma_* := \frac{580 - \sqrt{16780}}{761} \approx 0.591935,
   \qquad
   \gamma_+ := \frac{580 + \sqrt{16780}}{761} \approx 0.932375.
   $$
   Because $\gamma_+ > \gamma_{\mathrm{A1}}$, there is a **unique** stability transition inside the admissible Assumption 1 interval $(0, \gamma_{\mathrm{A1}})$:
   - For $0 < \gamma < \gamma_*$, $\operatorname{tr}(J_{\mathrm{ortho}}(\gamma)) > 0$ and $\det(J_{\mathrm{ortho}}(\gamma)) > 0$, so the orthonormal equilibrium $\Phi_* = [e_1, e_2]$ is locally **repelling**.
   - For $\gamma_* < \gamma < \gamma_{\mathrm{A1}}$, $\operatorname{tr}(J_{\mathrm{ortho}}(\gamma)) < 0$ and $\det(J_{\mathrm{ortho}}(\gamma)) > 0$, so $\Phi_*$ is locally **exponentially attracting**, producing a positive-measure basin of convergence to the non-leading subspace $V$.
   - Our certified choice $\gamma = \frac{4}{5} = 0.80$ sits well inside the attracting admissible window $(\gamma_*, \gamma_{\mathrm{A1}}) \approx (0.5919, 0.8563)$.

### 9.3 Global basin size and scope boundaries

While the certified proof constructs an explicit conservative trapping neighborhood $\mathcal{U}$ ($\delta = 1/2000$, $r = 1/4000$), direct RK4 integration of the verbatim ODE (1) at $\gamma = 4/5$ illustrates that the actual basin of attraction of $V$ is macroscopic rather than a thin sliver: across independent random draws from the uniform (Haar) measure on $V_2(\mathbb{R}^3)$, roughly $27\%$–$38\%$ of orthonormal initializations converged to $V$ rather than $U$ ($27/100$ in one sample and $19/50$ in an independent referee sample); across $200$ i.i.d. standard Gaussian initializations in $\mathbb{R}^{3 \times 2}$, $58$ ($29\%$) converged to $V$, $141$ converged to $U$, and $1$ remained transient at $t = 500$. These simulations are illustrative only and are not used in any theorem above.

Finally, these results settle the exact continuous-time LSTD representation ODE of FRL-454 v1 with uniform weighting $\Xi = I_n / n$ and identity cumulants $G = I_n$. Changing the update to a fixed output head, restricting to symmetric/reversible transition matrices, replacing the exact LSTD head by stochastic finite-step semi-gradient TD updates, or coupling the flow with nonlinear neural feature encoders defines distinct mathematical problems outside the scope of this disproof.
