# Non-Convergence and Empty Fixed-Point Sets for Forward–Backward Representations Under Exact Refitting

**No.** Forward–backward (FB) representations do **not** necessarily converge under exact joint least-squares refitting with closest-minimizer selection. We disprove the universal convergence statement of FRL-527 unconditionally for **every** discount factor $\gamma \in (0, 1)$ in two complementary ways:

1. **Empty fixed-point set and exact period-6 limit cycle on a 3-state cyclic MDP (Theorems 1A and 1B).** On the 3-state deterministic cyclic MDP ($|\mathcal{S}| = 3$, $|\mathcal{A}| = 1$, $r = 2 < 3 = |X|$, uniform weights $d = \rho = \frac{1}{3}$, arbitrary $\gamma \in (0, 1)$, and any finite nonempty task set $Z \subset \mathbb{R}^2$ with positive weights $q$ summing to $1$), the refitting operator $\mathcal{R}$ has **no fixed points at all**: $(F, B) \notin \mathcal{R}(F, B)$ for every admissible pair $(F, B) \in \mathcal{U}$. Moreover, an explicit admissible initialization produces a unique allowed trajectory ($\mathcal{R}(F_k, B_k) = \{(F_{k+1}, B_{k+1})\}$ at every step) that is periodic of exact minimal period $6$ with constant step $\|B_{k+1} - B_k\|_F = \sqrt{3}$ and non-convergent prediction tensor $G_k = F_k B_k^\top$ of exact minimal period $3$.
2. **Multi-action disproof with distinct actions, spanning tasks, and strict action maximization (Theorem 2).** On a 4-state, 2-action MDP ($|\mathcal{S}| = 4$, $|\mathcal{A}| = 2$, $r = 2 < 8 = |X|$, uniform weights $d = \rho = \frac{1}{8}$, arbitrary $\gamma \in (0, 1)$, genuinely distinct transition kernels on the 3-cycle states $\{0, 1, 2\}$, and spanning task set $Z = \{(1, 0)^\top, (1, \frac{1}{2})^\top\}$ with $q = (\frac{1}{2}, \frac{1}{2})$), an explicit admissible initialization yields a unique allowed trajectory on which action $0$ is the **strict** maximizer at every cycle state $s \in \{0, 1, 2\}$ for all $z \in Z$ (while the sink $s = 3$ is tie-invariant), $\mathcal{R}(F_k, B_k)$ is a singleton at every step, and the orbit is periodic of exact minimal period $6$ with constant step $\|B_{k+1} - B_k\|_F = 2\sqrt{2}$ and non-convergent period-3 predictions $G_k$.

Every definition, reduction lemma (Lemmas 1–4), and main theorem (Theorems 1A, 1B, and 2, together with the direct negation of universal convergence) is formally machine-checked in standalone Lean 4.24.0 (`Solution.lean`, 4 certified targets, standard axioms only); see [the correspondence audit](review/scope.md).

---

## 1. Exact Problem Statement and Notation

We follow the frozen specification of FRL-527 (Revision 1, Edition 2026.20), derived from Section 3.3, Definition 1, and the discussion following Proposition 3 (with Equations (5)–(6) on pp. 4–5) of Chongyi Zheng, Royina Karegoudra Jayanth, and Benjamin Eysenbach, *Can We Really Learn One Representation to Optimize All Rewards?* (arXiv:2602.11399v2, July 2026), alongside Touati and Ollivier (2021, arXiv:2103.07945v3) and Blier, Tallec, and Ollivier (2021, arXiv:2101.07123v1).

### 1.1. Model and Exact Refitting Rule

Let $(\mathcal{S}, \mathcal{A}, P, \gamma)$ be a finite discounted Markov Decision Process (MDP) with:
- finite nonempty state space $\mathcal{S}$ and finite nonempty action space $\mathcal{A}$ equipped with a fixed linear order $<$ on $\mathcal{A}$;
- state–action pair set $X := \mathcal{S} \times \mathcal{A}$ of cardinality $N := |X|$;
- transition kernel $P : X \times \mathcal{S} \to [0, 1]$ satisfying $\sum_{s' \in \mathcal{S}} P(s' \mid x) = 1$ for every $x \in X$;
- discount factor $\gamma \in (0, 1)$;
- strictly positive probability weights $d, \rho : X \to (0, 1]$ satisfying $\sum_{x \in X} d(x) = 1$ and $\sum_{y \in X} \rho(y) = 1$;
- positive representation dimension $r \in \mathbb{Z}$ satisfying $1 \le r < N$;
- finite nonempty set $Z \subset \mathbb{R}^r$ of $M := |Z| \ge 1$ distinct $r$-dimensional task vectors with strictly positive probability weights $q : Z \to (0, 1]$ satisfying $\sum_{z \in Z} q(z) = 1$.

Write $D_d := \operatorname{diag}(d) \in \mathbb{R}^{N \times N}$, $D_\rho := \operatorname{diag}(\rho) \in \mathbb{R}^{N \times N}$, and $D_q := \operatorname{diag}(q) \in \mathbb{R}^{M \times M}$. Identify a backward table $B : X \to \mathbb{R}^r$ with the matrix $B \in \mathbb{R}^{N \times r}$ whose $y$-th row is $B(y)^\top$, and for each $z \in Z$ identify $F(\cdot, z) : X \to \mathbb{R}^r$ with $F_z \in \mathbb{R}^{N \times r}$ whose $x$-th row is $F(x, z)^\top$. The **admissible set** is
$$\mathcal{U} := \left\{ (F, B) \in \mathbb{R}^{(X \times Z) \times r} \times \mathbb{R}^{X \times r} : \sum_{y \in X} \rho(y)\, B(y) B(y)^\top = I_r \right\}.$$
Setting $\tilde{B} := D_\rho^{1/2} B \in \mathbb{R}^{N \times r}$, admissibility is equivalent to column orthonormality $\tilde{B}^\top \tilde{B} = I_r$ (so $\tilde{B}$ lies on the real Stiefel manifold $\mathrm{St}(N, r)$).

At iteration $k \ge 0$, given an admissible pair $(F_k, B_k) \in \mathcal{U}$:
1. **Greedy policy:** For each $(s, z) \in \mathcal{S} \times Z$, let
   $$\pi_k(s, z) := \min \arg\max_{a \in \mathcal{A}} F_k((s, a), z)^\top z$$
   be the first maximizing action under the fixed order $<$ on $\mathcal{A}$. Define the row-stochastic transition matrix $P^{\pi_k}_z \in \mathbb{R}^{N \times N}$ by $(P^{\pi_k}_z)_{x, (s', a')} := P(s' \mid x)\,\mathbf{1}\{a' = \pi_k(s', z)\}$.
2. **Current prediction and Bellman target:** Define
   $$G_k(x, z, y) := F_k(x, z)^\top B_k(y),$$
   $$H_k(x, z, y) := \frac{(1 - \gamma)\mathbf{1}\{x = y\}}{\rho(y)} + \gamma \sum_{s' \in \mathcal{S}} P(s' \mid x)\, G_k\big((s', \pi_k(s', z)), z, y\big).$$
3. **Joint least-squares refitting:** Define the weighted mean-square loss and global minimizer set
   $$\mathcal{L}_k(F, B) := \sum_{x \in X} \sum_{z \in Z} \sum_{y \in X} d(x)\, q(z)\, \rho(y)\, \big(F(x, z)^\top B(y) - H_k(x, z, y)\big)^2,$$
   $$\mathcal{M}_k := \arg\min_{(F, B) \in \mathcal{U}} \mathcal{L}_k(F, B).$$
4. **Closest-minimizer selection:** Define the unweighted sum of squared entrywise changes and the set-valued refitting operator
   $$\Delta_k(F, B) := \sum_{x \in X} \sum_{z \in Z} \|F(x, z) - F_k(x, z)\|_2^2 + \sum_{y \in X} \|B(y) - B_k(y)\|_2^2,$$
   $$\mathcal{R}(F_k, B_k) := \arg\min_{(F, B) \in \mathcal{M}_k} \Delta_k(F, B).$$

An **allowed sequence** is a sequence $(F_k, B_k)_{k \ge 0}$ with $(F_0, B_0) \in \mathcal{U}$ and $(F_{k+1}, B_{k+1}) \in \mathcal{R}(F_k, B_k)$ for every $k \ge 0$.

**Question (FRL-527).** *For every such instance, admissible initialization $(F_0, B_0) \in \mathcal{U}$, and sequence of allowed refits $(F_k, B_k)_{k \ge 0}$, do the factors converge to a pair fixed by the rule:*
$$(F_k, B_k) \longrightarrow (F_\infty, B_\infty) \quad \text{with} \quad (F_\infty, B_\infty) \in \mathcal{R}(F_\infty, B_\infty)\text{?}$$

---

### 1.2. Structural Mechanism: Compactness and Real Spectral Obstruction

Before proving our main theorems, it is illuminating to observe *why* convergence fails and *what* kind of non-convergence occurs.

**Remark (A Priori Compactness — Unbounded Divergence Is Impossible).**
By Lemma 1(1) below, every global minimizer $(F_{k+1}, B_{k+1}) \in \mathcal{M}_k$ satisfies
$$F_{k+1}(x, z) = (1 - \gamma)\, B_{k+1}(x) + \gamma\, (\tilde{B}_{k+1}^\top \tilde{B}_k) \sum_{s' \in \mathcal{S}} P(s' \mid x)\, F_k\big((s', \pi_k(s', z)), z\big).$$
Since $\tilde{B}_{k+1}^\top \tilde{B}_{k+1} = \tilde{B}_k^\top \tilde{B}_k = I_r$, we have $\|\tilde{B}_{k+1}^\top \tilde{B}_k\|_{\mathrm{op}} \le 1$; moreover, $\tilde{B}_{k+1} \tilde{B}_{k+1}^\top$ is an orthogonal projection in $\mathbb{R}^N$, so its $(x, x)$ diagonal entry satisfies $\rho(x)\|B_{k+1}(x)\|_2^2 \le 1$, giving $\|B_{k+1}(x)\|_2 \le \rho(x)^{-1/2} \le (\min_{y \in X} \rho(y))^{-1/2}$. By the triangle inequality and stochasticity of $P(\cdot \mid x)$,
$$\max_{x, z} \|F_{k+1}(x, z)\|_2 \;\le\; (1 - \gamma) \Big(\min_{y \in X} \rho(y)\Big)^{-1/2} + \gamma \max_{x, z} \|F_k(x, z)\|_2.$$
Thus every allowed trajectory remains uniformly bounded inside a compact subset of $\mathcal{U}$: Baird-style divergence to infinity is impossible. *(This structural remark is conceptual context and is not needed by the certified disproof theorems.)*

Instead, non-convergence arises from a **real spectral obstruction on non-reversible Markov chains**. On a finite state space with uniform weights $d = \rho$ and fixed policy matrix $P$, any fixed point $(F, B) \in \mathcal{R}(F, B)$ forces $\operatorname{im}(\tilde{B})$ to be a real $r$-dimensional $P$-invariant subspace whose singular values under $M = (1 - \gamma)(I - \gamma P)^{-1}$ dominate $1 - \gamma$. When $P$ is symmetric (reversible), all eigenvalues of $P$ are real and such an $r$-dimensional eigenspace always exists (matching Blier, Tallec, and Ollivier 2021, Theorem 41). When $P$ is **non-reversible**—as on a deterministic 3-cycle $0 \to 1 \to 2 \to 0$, whose transition matrix decomposes $\mathbb{R}^3 = \operatorname{span}(\mathbf{1}) \oplus \mathbf{1}^\perp$ into a 1D real eigenspace and an irreducible 2D real rotation plane (complex eigenvalues $e^{\pm 2\pi i / 3}$)—choosing $r = 2$ leaves $\mathbf{1}^\perp$ as the *unique* real 2D $P$-invariant subspace. On $\mathbf{1}^\perp$, however, $M$ contracts vectors to norm $\frac{1-\gamma}{\sqrt{1+\gamma+\gamma^2}} < 1 - \gamma$, losing strictly to $\mathbf{1}$. Hence **no fixed point exists**, and exact refitting precesses indefinitely by half the cycle angle ($\pi/3$) at every step. Crucially, this obstruction persists even with a single action (fixed policy), showing that fixing the policy as in one-step FB does not by itself guarantee fixed-point existence or convergence under rank-$r$ exact refitting on non-reversible dynamics.

---

## 2. Core Elementary Reduction Lemmas

All three lemmas below rely solely on finite-dimensional inner products and Pythagoras, requiring neither the general spectral theorem nor the singular value decomposition.

### Lemma 1 (Exact Elimination of $F$ via Pythagoras)

Fix $(F_k, B_k) \in \mathcal{U}$. Define the weighted target matrix $\tilde{H}_k \in \mathbb{R}^{(X \times Z) \times X}$ with entries
$$(\tilde{H}_k)_{(x, z), y} := \sqrt{d(x)\, q(z)\, \rho(y)}\, H_k(x, z, y),$$
and its symmetric Gram matrix $M_k := \tilde{H}_k^\top \tilde{H}_k \in \mathbb{R}^{X \times X}$. For any admissible $B$ (with $\tilde{B} = D_\rho^{1/2} B$ satisfying $\tilde{B}^\top \tilde{B} = I_r$), define $F_B : X \times Z \to \mathbb{R}^r$ by
$$F_B(x, z) := \sum_{y \in X} \rho(y)\, H_k(x, z, y)\, B(y) = (1 - \gamma)\, B(x) + \gamma\, (\tilde{B}^\top \tilde{B}_k) \sum_{s' \in \mathcal{S}} P(s' \mid x)\, F_k\big((s', \pi_k(s', z)), z\big). \tag{1}$$
Then for every admissible pair $(F, B) \in \mathcal{U}$,
$$\mathcal{L}_k(F, B) = \sum_{x \in X} \sum_{z \in Z} d(x)\, q(z)\, \|F(x, z) - F_B(x, z)\|_2^2 + \|\tilde{H}_k\|_F^2 - \operatorname{tr}\!\big(\tilde{B}^\top M_k \tilde{B}\big). \tag{2}$$
Consequently, $(F, B) \in \mathcal{M}_k$ if and only if:
1. $F = F_B$ (in matrix form, $(F_B)_z = (1 - \gamma)\, B + \gamma\, P^{\pi_k}_z (F_k)_z \tilde{B}_k^\top \tilde{B}$ for every $z \in Z$), and
2. $\tilde{B} = D_\rho^{1/2} B$ maximizes $\operatorname{tr}(\tilde{B}^\top M_k \tilde{B})$ over all $\tilde{B} \in \mathbb{R}^{N \times r}$ satisfying $\tilde{B}^\top \tilde{B} = I_r$.

**Proof.**
For each $(x, z) \in X \times Z$, define $h_{x, z} \in \mathbb{R}^N$ by $(h_{x, z})_y := \sqrt{\rho(y)}\, H_k(x, z, y)$. Then
$$\sum_{y \in X} \rho(y)\,\big(F(x, z)^\top B(y) - H_k(x, z, y)\big)^2 = \|\tilde{B} F(x, z) - h_{x, z}\|_2^2.$$
Moreover, $\tilde{B}^\top h_{x, z} = \sum_{y \in X} \rho(y)\, H_k(x, z, y)\, B(y) = F_B(x, z)$. Substituting the definition of $H_k(x, z, y)$ gives
$$\begin{aligned}
F_B(x, z)
&= \sum_{y \in X} \rho(y) \left[ \frac{(1 - \gamma)\mathbf{1}\{x = y\}}{\rho(y)} + \gamma \sum_{s' \in \mathcal{S}} P(s' \mid x)\, F_k\big((s', \pi_k(s', z)), z\big)^\top B_k(y) \right] B(y) \\
&= (1 - \gamma)\, B(x) + \gamma \left(\sum_{y \in X} \rho(y)\, B(y) B_k(y)^\top\right) \sum_{s' \in \mathcal{S}} P(s' \mid x)\, F_k\big((s', \pi_k(s', z)), z\big),
\end{aligned}$$
which yields (1) because $\sum_y \rho(y)\, B(y) B_k(y)^\top = B^\top D_\rho B_k = \tilde{B}^\top \tilde{B}_k$.

Since $\tilde{B}^\top \tilde{B} = I_r$, we have $\tilde{B}^\top(\tilde{B} F_B(x, z) - h_{x, z}) = F_B(x, z) - \tilde{B}^\top h_{x, z} = 0$, so $\tilde{B}(F(x, z) - F_B(x, z)) \perp (\tilde{B} F_B(x, z) - h_{x, z})$. Applying Pythagoras and $\|\tilde{B} u\|_2^2 = u^\top \tilde{B}^\top \tilde{B} u = \|u\|_2^2$,
$$\begin{aligned}
\|\tilde{B} F(x, z) - h_{x, z}\|_2^2
&= \|\tilde{B}(F(x, z) - F_B(x, z))\|_2^2 + \|\tilde{B} F_B(x, z) - h_{x, z}\|_2^2 \\
&= \|F(x, z) - F_B(x, z)\|_2^2 + \|h_{x, z}\|_2^2 - 2\, F_B(x, z)^\top \tilde{B}^\top h_{x, z} + \|\tilde{B} F_B(x, z)\|_2^2 \\
&= \|F(x, z) - F_B(x, z)\|_2^2 + \|h_{x, z}\|_2^2 - \|\tilde{B}^\top h_{x, z}\|_2^2.
\end{aligned}$$
Multiplying by $d(x)\, q(z)$ and summing over $(x, z) \in X \times Z$ yields (2), since
$$\sum_{x, z} d(x)\, q(z)\, \|h_{x, z}\|_2^2 = \|\tilde{H}_k\|_F^2, \qquad \sum_{x, z} d(x)\, q(z)\, \|\tilde{B}^\top h_{x, z}\|_2^2 = \|\tilde{H}_k \tilde{B}\|_F^2 = \operatorname{tr}\!\big(\tilde{B}^\top M_k \tilde{B}\big).$$
Because $d(x)\, q(z) > 0$ for every $(x, z)$, $F$ is unconstrained in $\mathcal{U}$, and $\|\tilde{H}_k\|_F^2$ does not depend on $(F, B)$, the global minimality characterization follows immediately. $\square$

---

### Lemma 2 (Unique Top-$r$ Subspace Maximizer for an Explicit Eigenbasis)

Let $M \in \mathbb{R}^{N \times N}$ be symmetric, and suppose $u_1, \dots, u_N \in \mathbb{R}^N$ is an orthonormal basis such that $M u_i = \lambda_i u_i$ for each $i \in \{1, \dots, N\}$, with
$$\lambda_1 \ge \dots \ge \lambda_r > \lambda_{r+1} \ge \dots \ge \lambda_N.$$
Let $U_r := [u_1, \dots, u_r] \in \mathbb{R}^{N \times r}$. Then for every $\tilde{B} \in \mathbb{R}^{N \times r}$ satisfying $\tilde{B}^\top \tilde{B} = I_r$,
$$\operatorname{tr}\!\big(\tilde{B}^\top M \tilde{B}\big) \;\le\; \sum_{i=1}^r \lambda_i,$$
with equality **if and only if** there exists an orthogonal matrix $Q \in O(r)$ such that $\tilde{B} = U_r Q$.

**Proof.**
Write the orthonormal columns of $\tilde{B}$ as $b_1, \dots, b_r \in \mathbb{R}^N$, and set $p_i := \sum_{j=1}^r \langle u_i, b_j \rangle^2$ for each $i \in \{1, \dots, N\}$.
1. By Bessel's inequality applied to the orthonormal set $\{b_1, \dots, b_r\}$, $0 \le p_i \le \|u_i\|_2^2 = 1$ for every $i$.
2. By Parseval's identity in the orthonormal basis $\{u_1, \dots, u_N\}$,
   $$\sum_{i=1}^N p_i = \sum_{j=1}^r \sum_{i=1}^N \langle u_i, b_j \rangle^2 = \sum_{j=1}^r \|b_j\|_2^2 = r,$$
   whence $\sum_{i=1}^r (1 - p_i) = r - \sum_{i=1}^r p_i = \sum_{i=r+1}^N p_i$.
3. Expanding each $b_j = \sum_{i=1}^N \langle u_i, b_j \rangle u_i$ gives $\operatorname{tr}(\tilde{B}^\top M \tilde{B}) = \sum_{j=1}^r \langle b_j, M b_j \rangle = \sum_{i=1}^N \lambda_i p_i$.

Adding $0 = \lambda_r\big(\sum_{i=r+1}^N p_i - \sum_{i=1}^r (1 - p_i)\big)$ yields the exact identity
$$\sum_{i=1}^r \lambda_i - \operatorname{tr}\!\big(\tilde{B}^\top M \tilde{B}\big) = \sum_{i=1}^r (\lambda_i - \lambda_r)(1 - p_i) + \sum_{i=r+1}^N (\lambda_r - \lambda_i)\, p_i. \tag{3}$$
Every term on the right-hand side of (3) is nonnegative, so $\operatorname{tr}(\tilde{B}^\top M \tilde{B}) \le \sum_{i=1}^r \lambda_i$. Since $\lambda_r - \lambda_i > 0$ strictly for every $i > r$, equality holds if and only if $p_i = 0$ for all $i > r$ (which forces $\sum_{i=1}^r (1 - p_i) = 0$, hence $p_i = 1$ for $i \le r$). Now $p_i = 0$ for all $i > r$ means $\langle u_i, b_j \rangle = 0$ for all $i > r$ and $j \le r$, i.e., $b_j = \sum_{i=1}^r \langle u_i, b_j \rangle u_i$ for every $j$. Setting $Q := U_r^\top \tilde{B} \in \mathbb{R}^{r \times r}$, this is equivalent to $\tilde{B} = U_r Q$; since $U_r^\top U_r = I_r$, $Q^\top Q = \tilde{B}^\top U_r U_r^\top \tilde{B} = \tilde{B}^\top \tilde{B} = I_r$, so $Q \in O(r)$. Conversely, if $\tilde{B} = U_r Q$ with $Q \in O(r)$, then $p_i = 0$ for $i > r$ and $p_i = 1$ for $i \le r$, attaining equality in (3). $\square$

---

### Lemma 3 (Unique Orthogonal Procrustes Alignment for Positive Diagonal Cross-Gramian)

Suppose $(F_*, B_*) \in \mathcal{M}_k$ and $\mathcal{M}_k = \{ (F_* Q, B_* Q) : Q \in O(r) \}$, where right multiplication on row matrices acts on rows as $(F_* Q)(x, z) := Q^\top F_*(x, z)$ and $(B_* Q)(y) := Q^\top B_*(y)$. Define the $r \times r$ cross-Gramian
$$C_k := \sum_{x \in X} \sum_{z \in Z} F_*(x, z) F_k(x, z)^\top + \sum_{y \in X} B_*(y) B_k(y)^\top \in \mathbb{R}^{r \times r}.$$
If $C_k = \operatorname{diag}(c_1, \dots, c_r)$ with $c_1 > 0, \dots, c_r > 0$, then $Q = I_r$ is the **unique** minimizer of $\Delta_k(F_* Q, B_* Q)$ over $Q \in O(r)$, and consequently
$$\mathcal{R}(F_k, B_k) = \{ (F_*, B_*) \}.$$

**Proof.**
Orthogonal invariance of the Euclidean norm gives $\|Q^\top F_*(x, z)\|_2^2 = \|F_*(x, z)\|_2^2$ and $\|Q^\top B_*(y)\|_2^2 = \|B_*(y)\|_2^2$ for every $Q \in O(r)$. Expanding the squares in $\Delta_k$,
$$\Delta_k(F_* Q, B_* Q) = \|F_*\|_F^2 + \|F_k\|_F^2 + \|B_*\|_F^2 + \|B_k\|_F^2 - 2\operatorname{tr}(Q^\top C_k),$$
where $\|F_*\|_F^2 := \sum_{x, z} \|F_*(x, z)\|_2^2$ and $\|B_*\|_F^2 := \sum_y \|B_*(y)\|_2^2$. Subtracting at $Q = I_r$ gives
$$\Delta_k(F_* Q, B_* Q) - \Delta_k(F_*, B_*) = 2\operatorname{tr}\!\big((I_r - Q^\top) C_k\big) = 2 \sum_{i=1}^r c_i (1 - Q_{ii}).$$
For any $Q \in O(r)$, every column has unit norm ($\sum_{j=1}^r Q_{ji}^2 = 1$), so $Q_{ii} \le 1$, with equality if and only if $Q_{ii} = 1$ and $Q_{ji} = 0$ for all $j \ne i$. Because every $c_i > 0$, we obtain $\Delta_k(F_* Q, B_* Q) \ge \Delta_k(F_*, B_*)$, with equality if and only if $Q_{ii} = 1$ for all $i$, i.e., $Q = I_r$. $\square$

---

## 3. Primary Disproof: Empty Fixed-Point Set (Theorem 1A)

### Theorem 1A (Non-Existence of Fixed Points on the 3-State Cyclic MDP)

Consider the following instance of FRL-527:
- state space $\mathcal{S} = \{0, 1, 2\}$, action space $\mathcal{A} = \{0\}$ (so $X = \mathcal{S} \times \{0\} \cong \{0, 1, 2\}$, $|X| = 3$);
- deterministic cyclic transition law $P(s' \mid (s, 0)) = \mathbf{1}\{s' = (s + 1) \bmod 3\}$;
- any discount factor $\gamma \in (0, 1)$;
- uniform positive weights $d(x) = \rho(x) = \frac{1}{3}$ for all $x \in X$;
- representation dimension $r = 2 < 3 = |X|$;
- any finite nonempty task set $Z \subset \mathbb{R}^2$ ($M = |Z| \ge 1$) with any positive weights $q : Z \to (0, 1]$ satisfying $\sum_{z \in Z} q(z) = 1$.

Then **no admissible pair $(F, B) \in \mathcal{U}$ is a fixed point of $\mathcal{R}$**:
$$\forall (F, B) \in \mathcal{U}, \qquad (F, B) \notin \mathcal{R}(F, B).$$
Consequently, for **every** admissible initialization $(F_0, B_0) \in \mathcal{U}$ and **every** allowed sequence $(F_k, B_k)_{k \ge 0}$, it is impossible that $(F_k, B_k) \to (F_\infty, B_\infty)$ with $(F_\infty, B_\infty) \in \mathcal{R}(F_\infty, B_\infty)$.

### Proof of Theorem 1A

Suppose for contradiction that $(F, B) \in \mathcal{U}$ satisfies $(F, B) \in \mathcal{R}(F, B) \subseteq \mathcal{M}(F, B)$. Since $|\mathcal{A}| = 1$, $\pi(s, z) = 0$ identically, and the transition matrix on $X \cong \{0, 1, 2\}$ is the cyclic permutation matrix
$$P = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ 1 & 0 & 0 \end{pmatrix}, \qquad (P w)_s = w_{(s+1)\bmod 3}.$$

**Step 1 (Exact fixed-point formula for $F$).**
Set $\tilde{B} := D_\rho^{1/2} B = \frac{1}{\sqrt{3}} B \in \mathbb{R}^{3 \times 2}$, so $\tilde{B}^\top \tilde{B} = I_2$. By Lemma 1(1) applied at $(F_k, B_k) = (F, B)$, every $z \in Z$ satisfies
$$F_z = (1 - \gamma)\, B + \gamma\, P F_z (\tilde{B}^\top \tilde{B}) = (1 - \gamma)\, B + \gamma\, P F_z \implies (I_3 - \gamma P) F_z = (1 - \gamma)\, B.$$
Define the explicit matrix
$$M := \frac{1}{1 + \gamma + \gamma^2}\big(I_3 + \gamma P + \gamma^2 P^2\big) \in \mathbb{R}^{3 \times 3}.$$
Because $P^3 = I_3$, we have $(I_3 - \gamma P)(I_3 + \gamma P + \gamma^2 P^2) = (1 - \gamma^3) I_3 = (1 - \gamma)(1 + \gamma + \gamma^2) I_3$, so $(I_3 - \gamma P) M = M(I_3 - \gamma P) = (1 - \gamma) I_3$. Multiplying $(I_3 - \gamma P) F_z = (1 - \gamma) B$ on the left by $\frac{1}{1 - \gamma} M$ gives
$$F_z = M B \qquad \forall z \in Z,$$
so $\frac{1}{\sqrt{3}} F_z = M \tilde{B}$ is independent of $z$.

**Step 2 (Exact form of the Gram matrix $M_{(F, B)} = \tilde{H}^\top \tilde{H}$).**
Set $\Pi := \tilde{B}\tilde{B}^\top$ and $\Pi^\perp := I_3 - \Pi$. Since $d(x) = \rho(y) = \frac{1}{3}$, the $z$-th $3 \times 3$ block of $\tilde{H}$ is
$$\tilde{H}_z = \sqrt{q(z)}\Big((1 - \gamma) I_3 + \gamma P \big(\tfrac{1}{\sqrt{3}} F_z\big) \tilde{B}^\top\Big) = \sqrt{q(z)}\big((1 - \gamma) I_3 + \gamma P M \Pi\big).$$
Since $(I_3 - \gamma P) M = (1 - \gamma) I_3$ gives $(1 - \gamma) I_3 + \gamma P M = M$, we have
$$(1 - \gamma) I_3 + \gamma P M \Pi = (1 - \gamma)(\Pi^\perp + \Pi) + \big(M - (1 - \gamma) I_3\big)\Pi = M \Pi + (1 - \gamma)\Pi^\perp =: A.$$
Because $\sum_{z \in Z} q(z) = 1$,
$$M_{(F, B)} = \tilde{H}^\top \tilde{H} = \sum_{z \in Z} \tilde{H}_z^\top \tilde{H}_z = \left(\sum_{z \in Z} q(z)\right) A^\top A = A^\top A.$$

**Step 3 (Derivative-free algebraic variational conditions on $\tilde{B}$).**
Write $\tilde{B} = [b_1, b_2]$ with orthonormal columns $b_1, b_2 \in \mathbb{R}^3$, and define their cross product $u := b_1 \times b_2 \in \mathbb{R}^3$. By Lagrange's identity, $\{b_1, b_2, u\}$ is an orthonormal basis of $\mathbb{R}^3$, with $\Pi b_i = b_i$, $\Pi^\perp b_i = 0$ ($i = 1, 2$), and $\Pi u = 0$, $\Pi^\perp u = u$. Hence
$$A b_1 = M b_1, \qquad A b_2 = M b_2, \qquad A u = (1 - \gamma)\, u.$$
For any $t \in \mathbb{R}$, set $b_1(t) := \frac{b_1 + t u}{\sqrt{1 + t^2}}$. Then $\{b_1(t), b_2\}$ is orthonormal, so $\tilde{B}(t) := [b_1(t), b_2]$ satisfies $\tilde{B}(t)^\top \tilde{B}(t) = I_2$. By Lemma 1(2), global optimality of $\tilde{B}$ gives
$$\|A b_1(t)\|_2^2 + \|A b_2\|_2^2 = \operatorname{tr}\!\big(\tilde{B}(t)^\top A^\top A \tilde{B}(t)\big) \le \operatorname{tr}\!\big(\tilde{B}^\top A^\top A \tilde{B}\big) = \|A b_1\|_2^2 + \|A b_2\|_2^2.$$
Multiplying by $1 + t^2 > 0$ and expanding $\|A(b_1 + t u)\|_2^2$ yields
$$2\alpha_1 t + \beta_1 t^2 \le 0 \qquad \forall t \in \mathbb{R}, \tag{4}$$
where $\alpha_1 := \langle A b_1, A u \rangle$ and $\beta_1 := \|A u\|_2^2 - \|A b_1\|_2^2$.
- If $\alpha_1 \ne 0$, substituting $t = \frac{\alpha_1}{|\beta_1| + 1}$ into (4) gives
  $$2\alpha_1 t + \beta_1 t^2 = \frac{\alpha_1^2}{|\beta_1| + 1}\left(2 + \frac{\beta_1}{|\beta_1| + 1}\right) \ge \frac{\alpha_1^2}{|\beta_1| + 1}(2 - 1) > 0,$$
  a contradiction. Hence $\alpha_1 = 0$.
- Setting $\alpha_1 = 0$ and $t = 1$ in (4) yields $\beta_1 \le 0$, i.e., $\|A u\|_2^2 \le \|A b_1\|_2^2$.

Applying the identical perturbation $b_2(t) := \frac{b_2 + t u}{\sqrt{1 + t^2}}$ gives $\langle A b_2, A u \rangle = 0$.

**Step 4 (Forcing $u = \pm \frac{1}{\sqrt{3}}(1, 1, 1)^\top$).**
Since $A b_i = M b_i$, $A u = (1 - \gamma) u$, and $1 - \gamma > 0$, the equalities $\langle A b_i, A u \rangle = 0$ imply
$$\langle b_1, M^\top u \rangle = \langle M b_1, u \rangle = 0, \qquad \langle b_2, M^\top u \rangle = \langle M b_2, u \rangle = 0.$$
Because $\{b_1, b_2, u\}$ is an orthonormal basis of $\mathbb{R}^3$, it follows that $M^\top u = \lambda u$ with $\lambda := \langle u, M^\top u \rangle \in \mathbb{R}$. Applying $(I_3 - \gamma P^\top)$ and using $(I_3 - \gamma P^\top) M^\top = (M(I_3 - \gamma P))^\top = (1 - \gamma) I_3$,
$$(1 - \gamma)\, u = \lambda (I_3 - \gamma P^\top) u = \lambda u - \gamma \lambda P^\top u.$$
Since $1 - \gamma > 0$ and $\|u\|_2 = 1$, we have $\lambda \ne 0$. Since $\gamma > 0$, dividing by $\gamma \lambda$ yields
$$P^\top u = \mu u, \qquad \mu := \frac{\lambda - (1 - \gamma)}{\gamma \lambda} \in \mathbb{R}.$$
In coordinates $u = (u_0, u_1, u_2)^\top$, $P^\top u = (u_2, u_0, u_1)^\top$, so $u_2 = \mu u_0$, $u_0 = \mu u_1$, $u_1 = \mu u_2$, whence $u_j = \mu^3 u_j$ for all $j \in \{0, 1, 2\}$. Because $\|u\|_2 = 1$, some $u_j \ne 0$, forcing $\mu^3 = 1$. Factoring over $\mathbb{R}$,
$$0 = \mu^3 - 1 = (\mu - 1)\!\left(\left(\mu + \frac{1}{2}\right)^2 + \frac{3}{4}\right),$$
whose second factor is at least $\frac{3}{4} > 0$. Thus $\mu = 1$ and $u_0 = u_1 = u_2 \ne 0$, so $u = \pm\frac{1}{\sqrt{3}}(1, 1, 1)^\top$.

**Step 5 (Strict norm contradiction).**
Write $b_1 = (x_0, x_1, x_2)^\top$. From $\langle b_1, u \rangle = 0$ and $u_0 = u_1 = u_2 \ne 0$, we obtain $x_0 + x_1 + x_2 = 0$. Setting $w := M b_1 = (w_0, w_1, w_2)^\top$, cyclic permutations preserve coordinate sums, so $w_0 + w_1 + w_2 = x_0 + x_1 + x_2 = 0$. Squaring yields
$$0 = (w_0 + w_1 + w_2)^2 = \|w\|_2^2 + 2(w_0 w_1 + w_1 w_2 + w_2 w_0) = \|w\|_2^2 + 2\langle w, P w \rangle,$$
so $-2\langle w, P w \rangle = \|w\|_2^2$. Using $(I_3 - \gamma P) w = (1 - \gamma) b_1$, $\|b_1\|_2^2 = 1$, and $\|P w\|_2^2 = \|w\|_2^2$,
$$(1 - \gamma)^2 = \|w - \gamma P w\|_2^2 = \|w\|_2^2 - 2\gamma\langle w, P w \rangle + \gamma^2 \|P w\|_2^2 = (1 + \gamma + \gamma^2)\|w\|_2^2.$$
Hence $\|A b_1\|_2^2 = \|w\|_2^2 = \frac{(1 - \gamma)^2}{1 + \gamma + \gamma^2}$, while $\|A u\|_2^2 = (1 - \gamma)^2$. Substituting into $\beta_1 = \|A u\|_2^2 - \|A b_1\|_2^2 \le 0$ gives
$$(1 - \gamma)^2 \le \frac{(1 - \gamma)^2}{1 + \gamma + \gamma^2} \implies 1 + \gamma + \gamma^2 \le 1,$$
contradicting $\gamma \in (0, 1)$. $\square$

---

## 4. Core 3-Cycle Rotation Step and Exact Period-6 Orbit (Theorem 1B)

To establish both **non-vacuity** (an allowed sequence actually exists on the instance of Theorem 1A) and the failure of convergence of the product predictions $G_k = F_k B_k^\top$, we now construct the exact periodic orbit explicitly for general $\gamma \in (0, 1)$.

### 4.1. Exact Constants and Eigenvalue Chain

For any $\gamma \in (0, 1)$, define
$$c := 1 - \gamma \in (0, 1), \qquad D := \frac{4 - 2\gamma + \gamma^2}{4} = \frac{3}{4} + \left(\frac{\gamma - 1}{2}\right)^2 \in \left(\frac{3}{4}, 1\right),$$
$$x_* := \frac{c(4 - \gamma)}{4 D}, \qquad y_* := \frac{\sqrt{3}\, c \gamma}{4 D},$$
$$\lambda_1 := 1, \qquad \lambda_2 := \frac{c^2}{D} = \frac{4(1 - \gamma)^2}{4 - 2\gamma + \gamma^2}, \qquad \lambda_{\min} := \frac{c^4}{D} = \frac{4(1 - \gamma)^4}{4 - 2\gamma + \gamma^2}.$$
Direct expansion verifies
$$x_*^2 + y_*^2 = \frac{c^2\big((4 - \gamma)^2 + 3\gamma^2\big)}{16 D^2} = \frac{4 c^2 (4 - 2\gamma + \gamma^2)}{16 D^2} = \frac{c^2}{D} = \lambda_2, \tag{5}$$
and since $\gamma(2 - \gamma) > 0$ and $D > 0$ on $\gamma \in (0, 1)$, the strict spectral chain
$$1 = \lambda_1 \;>\; \lambda_2 \;>\; c^2 \;>\; \lambda_{\min} \;>\; 0 \tag{6}$$
holds with exact factored gaps
$$\lambda_1 - \lambda_2 = \frac{3\gamma(2 - \gamma)}{4 D} > 0, \qquad \lambda_2 - c^2 = \frac{c^2\gamma(2 - \gamma)}{4 D} > 0, \qquad c^2 - \lambda_{\min} = \frac{3 c^2\gamma(2 - \gamma)}{4 D} > 0.$$
*(Concrete illustration at $\gamma = \frac{1}{2}$: $c = \frac{1}{2}$, $D = \frac{13}{16}$, $x_* = \frac{7}{13}$, $y_* = \frac{\sqrt{3}}{13}$, $\lambda_1 = 1$, $\lambda_2 = \frac{4}{13}$, $c^2 = \frac{1}{4}$, $\lambda_{\min} = \frac{1}{13}$.)*

### Lemma 4 (The Core 3-Cycle Rotation Step)

Let $P \in \mathbb{R}^{3 \times 3}$ be the 3-cycle matrix $(P w)_s = w_{(s+1)\bmod 3}$, and define the orthonormal basis of $\mathbb{R}^3$:
$$e_0 := \frac{1}{\sqrt{3}}\begin{pmatrix} 1 \\ 1 \\ 1 \end{pmatrix}, \qquad e_1 := \frac{1}{\sqrt{6}}\begin{pmatrix} 2 \\ -1 \\ -1 \end{pmatrix}, \qquad e_2 := \frac{1}{\sqrt{2}}\begin{pmatrix} 0 \\ -1 \\ 1 \end{pmatrix}.$$
For any angle $\theta \in \mathbb{R}$, set
$$v(\theta) := \cos\theta\, e_1 + \sin\theta\, e_2, \qquad v^\perp(\theta) := -\sin\theta\, e_1 + \cos\theta\, e_2, \qquad w(\theta) := x_* v(\theta) + y_* v^\perp(\theta),$$
$$\tilde{B}(\theta) := [e_0, \, v(\theta)] \in \mathbb{R}^{3 \times 2}, \qquad \tilde{F}(\theta) := [e_0, \, w(\theta)] \in \mathbb{R}^{3 \times 2}, \qquad K(\theta) := c I_3 + \gamma P \tilde{F}(\theta) \tilde{B}(\theta)^\top.$$
Let $\theta' := \theta + \frac{\pi}{3}$. Then:
1. $K(\theta)\tilde{B}(\theta') = \tilde{F}(\theta')$.
2. The orthonormal basis $\{e_0, v(\theta'), v^\perp(\theta')\}$ consists of exact eigenvectors of $K(\theta)^\top K(\theta)$:
   $$K(\theta)^\top K(\theta)\, e_0 = 1 \cdot e_0, \qquad K(\theta)^\top K(\theta)\, v(\theta') = \lambda_2\, v(\theta'), \qquad K(\theta)^\top K(\theta)\, v^\perp(\theta') = \lambda_{\min}\, v^\perp(\theta').$$
3. The cross-Gramians satisfy
   $$\tilde{B}(\theta')^\top \tilde{B}(\theta) = \begin{pmatrix} 1 & 0 \\ 0 & \frac{1}{2} \end{pmatrix}, \qquad \tilde{F}(\theta')^\top \tilde{F}(\theta) = \begin{pmatrix} 1 & 0 \\ 0 & \frac{\lambda_2}{2} \end{pmatrix}.$$
4. The squared Frobenius steps are constant and strictly positive:
   $$\|\tilde{B}(\theta') - \tilde{B}(\theta)\|_F^2 = 1, \qquad \|\tilde{F}(\theta') - \tilde{F}(\theta)\|_F^2 = \lambda_2, \qquad \|\tilde{F}(\theta')\tilde{B}(\theta')^\top - \tilde{F}(\theta)\tilde{B}(\theta)^\top\|_F^2 = \frac{3\lambda_2}{2}.$$

**Proof.**
Direct computation confirms orthonormality of $\{e_0, e_1, e_2\}$, $P e_0 = e_0$, and
$$P e_1 = -\frac{1}{2} e_1 + \frac{\sqrt{3}}{2} e_2, \qquad P e_2 = -\frac{\sqrt{3}}{2} e_1 - \frac{1}{2} e_2.$$
In the rotated orthonormal basis $\mathcal{B}(\theta) := (e_0, v(\theta), v^\perp(\theta))$, angle-addition formulas give $P v(\theta) = -\frac{1}{2} v(\theta) + \frac{\sqrt{3}}{2} v^\perp(\theta)$ and $P v^\perp(\theta) = -\frac{\sqrt{3}}{2} v(\theta) - \frac{1}{2} v^\perp(\theta)$. Consequently, $\gamma P w(\theta) = \alpha v(\theta) + \beta v^\perp(\theta)$ with
$$\alpha = \gamma\!\left(-\frac{1}{2} x_* - \frac{\sqrt{3}}{2} y_*\right) = -\frac{c\gamma(2 + \gamma)}{4 D}, \qquad \beta = \gamma\!\left(\frac{\sqrt{3}}{2} x_* - \frac{1}{2} y_*\right) = \frac{\sqrt{3}\, c\gamma(2 - \gamma)}{4 D},$$
and $c + \alpha = \frac{c(4 - 2\gamma + \gamma^2) - c\gamma(2 + \gamma)}{4 D} = \frac{c(4 - 4\gamma)}{4 D} = \frac{c^2}{D} = \lambda_2$. Since $K(\theta) = c I_3 + \gamma e_0 e_0^\top + (\gamma P w(\theta)) v(\theta)^\top$, its matrix in the orthonormal basis $\mathcal{B}(\theta)$ is block lower-triangular:
$$[K(\theta)]_{\mathcal{B}(\theta)} = \begin{pmatrix} 1 & 0 \\ 0 & T \end{pmatrix}, \qquad T := \begin{pmatrix} \frac{c^2}{D} & 0 \\ \frac{\sqrt{3}\, c\gamma(2 - \gamma)}{4 D} & c \end{pmatrix}.$$
In coordinates of $(v(\theta), v^\perp(\theta))$, the vectors $v(\theta')$, $v^\perp(\theta')$, and $w(\theta') = x_* v(\theta') + y_* v^\perp(\theta')$ are
$$\hat{v}_+ := \begin{pmatrix} \frac{1}{2} \\ \frac{\sqrt{3}}{2} \end{pmatrix}, \qquad \hat{v}_- := \begin{pmatrix} -\frac{\sqrt{3}}{2} \\ \frac{1}{2} \end{pmatrix}, \qquad \hat{w}_+ := \begin{pmatrix} \frac{1}{2} x_* - \frac{\sqrt{3}}{2} y_* \\ \frac{\sqrt{3}}{2} x_* + \frac{1}{2} y_* \end{pmatrix} = \begin{pmatrix} \frac{c^2}{2 D} \\ \frac{\sqrt{3}\, c}{2 D} \end{pmatrix}.$$

*(1)* Multiplying directly:
$$T \hat{v}_+ = \begin{pmatrix} \frac{c^2}{2 D} \\ \frac{\sqrt{3}\, c(\gamma(2 - \gamma) + 4 - 2\gamma + \gamma^2)}{8 D} \end{pmatrix} = \begin{pmatrix} \frac{c^2}{2 D} \\ \frac{\sqrt{3}\, c}{2 D} \end{pmatrix} = \hat{w}_+.$$
Together with $K(\theta) e_0 = e_0$, this gives $K(\theta)\tilde{B}(\theta') = \tilde{F}(\theta')$.

*(2)* Clearly $K(\theta)^\top K(\theta) e_0 = e_0$. Next,
$$T^\top (T \hat{v}_+) = T^\top \hat{w}_+ = \begin{pmatrix} \frac{c^2(4(1 - 2\gamma + \gamma^2) + 3(2\gamma - \gamma^2))}{8 D^2} \\ \frac{\sqrt{3}\, c^2}{2 D} \end{pmatrix} = \begin{pmatrix} \frac{c^2(4 D)}{8 D^2} \\ \frac{\sqrt{3}\, c^2}{2 D} \end{pmatrix} = \frac{c^2}{D} \hat{v}_+ = \lambda_2 \hat{v}_+.$$
Similarly,
$$T \hat{v}_- = \begin{pmatrix} -\frac{\sqrt{3}\, c^2}{2 D} \\ \frac{c(-3(2\gamma - \gamma^2) + 4 - 2\gamma + \gamma^2)}{8 D} \end{pmatrix} = \begin{pmatrix} -\frac{\sqrt{3}\, c^2}{2 D} \\ \frac{c^3}{2 D} \end{pmatrix},$$
$$T^\top (T \hat{v}_-) = \begin{pmatrix} \frac{\sqrt{3}\, c^4(-4 + 2\gamma - \gamma^2)}{8 D^2} \\ \frac{c^4}{2 D} \end{pmatrix} = \begin{pmatrix} -\frac{\sqrt{3}\, c^4 (4 D)}{8 D^2} \\ \frac{c^4}{2 D} \end{pmatrix} = \frac{c^4}{D} \hat{v}_- = \lambda_{\min} \hat{v}_-.$$

*(3)* Since $e_0 \perp v(\theta), v(\theta'), w(\theta), w(\theta')$, off-diagonal entries vanish, $e_0^\top e_0 = 1$, $v(\theta')^\top v(\theta) = \cos(\frac{\pi}{3}) = \frac{1}{2}$, and by (5),
$$w(\theta')^\top w(\theta) = \left(\frac{1}{2} x_* - \frac{\sqrt{3}}{2} y_*\right) x_* + \left(\frac{\sqrt{3}}{2} x_* + \frac{1}{2} y_*\right) y_* = \frac{1}{2}(x_*^2 + y_*^2) = \frac{\lambda_2}{2}.$$

*(4)* Using $\|v(\theta)\|_2^2 = \|v(\theta')\|_2^2 = 1$, $\|w(\theta)\|_2^2 = \|w(\theta')\|_2^2 = \lambda_2$, and (3):
$$\|\tilde{B}(\theta') - \tilde{B}(\theta)\|_F^2 = \|v(\theta') - v(\theta)\|_2^2 = 1 + 1 - 2\cdot\frac{1}{2} = 1,$$
$$\|\tilde{F}(\theta') - \tilde{F}(\theta)\|_F^2 = \|w(\theta') - w(\theta)\|_2^2 = \lambda_2 + \lambda_2 - 2\cdot\frac{\lambda_2}{2} = \lambda_2,$$
$$\|\tilde{F}(\theta')\tilde{B}(\theta')^\top - \tilde{F}(\theta)\tilde{B}(\theta)^\top\|_F^2 = \|w(\theta')v(\theta')^\top - w(\theta)v(\theta)^\top\|_F^2 = \lambda_2 + \lambda_2 - 2\left(\frac{\lambda_2}{2}\right)\left(\frac{1}{2}\right) = \frac{3\lambda_2}{2}. \qquad \square$$

---

### Theorem 1B (Exact Unique Period-6 Limit Cycle on the 3-Cycle)

In the instance of Theorem 1A (any $\gamma \in (0, 1)$, any finite nonempty task set $Z \subset \mathbb{R}^2$ of size $M = |Z| \ge 1$ with positive weights $q$ summing to $1$), define for every integer $k \ge 0$ the angle $\theta_k := \frac{k\pi}{3}$ and the pair $(F_k, B_k)$ by
$$B_k := \sqrt{3}\,\tilde{B}(\theta_k), \qquad (F_k)_z := \sqrt{3}\,\tilde{F}(\theta_k) \quad \forall z \in Z.$$
Then:
1. $(F_k, B_k) \in \mathcal{U}$ is admissible for every $k \ge 0$.
2. For every $k \ge 0$, $\mathcal{R}(F_k, B_k) = \{(F_{k+1}, B_{k+1})\}$ is a **singleton**.
3. The unique allowed sequence $(F_k, B_k)_{k \ge 0}$ starting from $(F_0, B_0)$ is periodic of **exact minimal period $6$** (i.e., $(F_{k+6}, B_{k+6}) = (F_k, B_k)$ and $(F_{k+p}, B_{k+p}) \ne (F_k, B_k)$ for all $1 \le p \le 5$), while the prediction tensor $G_k$ is periodic of **exact minimal period $3$** (i.e., $G_{k+3} = G_k$ and $G_{k+p} \ne G_k$ for $p \in \{1, 2\}$).
4. For every $k \ge 0$, the step sizes are strictly positive constants:
   $$\|B_{k+1} - B_k\|_F = \sqrt{3}, \qquad \|F_{k+1} - F_k\|_F = \sqrt{3 M \lambda_2} > 0, \qquad \|G_{k+1} - G_k\|_F = 3\sqrt{\frac{3 M \lambda_2}{2}} > 0.$$
   Hence **neither** $(F_k, B_k)$ **nor** the prediction tensor $G_k$ converges.

**Proof.**
1. $\sum_{y=0}^2 \rho(y)\, B_k(y) B_k(y)^\top = \frac{1}{3} B_k^\top B_k = \tilde{B}(\theta_k)^\top \tilde{B}(\theta_k) = I_2$.
2. Because $d(x) = \rho(y) = \frac{1}{3}$ and $|\mathcal{A}| = 1$, each $z$-block of $\tilde{H}_k$ is $\sqrt{q(z)}\, K(\theta_k)$, so
   $$M_k = \tilde{H}_k^\top \tilde{H}_k = \left(\sum_{z \in Z} q(z)\right) K(\theta_k)^\top K(\theta_k) = K(\theta_k)^\top K(\theta_k).$$
   By Lemma 4(2) and (6), the orthonormal basis $\{e_0, v(\theta_{k+1}), v^\perp(\theta_{k+1})\}$ diagonalizes $M_k$ with eigenvalues $1 > \lambda_2 > \lambda_{\min}$ and strict spectral gap $\lambda_2 - \lambda_{\min} = \frac{c^2\gamma(2 - \gamma)}{D} > 0$. By Lemmas 1 and 2 ($r = 2$), $(F, B) \in \mathcal{M}_k$ if and only if $\tilde{B} = \tilde{B}(\theta_{k+1}) Q$ (so $B = B_{k+1} Q$) for some $Q \in O(2)$ and, for every $z \in Z$,
   $$\frac{1}{\sqrt{3}} F_z = K(\theta_k)\tilde{B}(\theta_{k+1}) Q = \tilde{F}(\theta_{k+1}) Q \iff F_z = (F_{k+1})_z Q,$$
   by Lemma 4(1). Hence $\mathcal{M}_k = \{(F_{k+1} Q, B_{k+1} Q) : Q \in O(2)\}$. By Lemma 4(3), the cross-Gramian of Lemma 3 is
   $$C_k = \sum_{z \in Z} (F_{k+1})_z^\top (F_k)_z + B_{k+1}^\top B_k = 3 M\, \tilde{F}(\theta_{k+1})^\top \tilde{F}(\theta_k) + 3\,\tilde{B}(\theta_{k+1})^\top \tilde{B}(\theta_k) = \operatorname{diag}\!\left(3(M + 1),\; \frac{3}{2}(1 + M\lambda_2)\right).$$
   Both diagonal entries are strictly positive ($3(M + 1) \ge 6$ and $\frac{3}{2}(1 + M\lambda_2) > \frac{3}{2}$), so Lemma 3 yields $\mathcal{R}(F_k, B_k) = \{(F_{k+1}, B_{k+1})\}$.
3. Since $\theta_{k+6} = \theta_k + 2\pi$, $(F_{k+6}, B_{k+6}) = (F_k, B_k)$. For $1 \le p \le 5$, $\langle v(\theta_{k+p}), v(\theta_k) \rangle = \cos(p\pi/3) \in \{\frac{1}{2}, -\frac{1}{2}, -1\} \ne 1 = \|v(\theta_k)\|_2^2$, so $v(\theta_{k+p}) \ne v(\theta_k)$ and hence $B_{k+p} \ne B_k$. For the prediction tensor, $\theta_{k+3} = \theta_k + \pi$ gives $v(\theta_{k+3}) = -v(\theta_k)$ and $w(\theta_{k+3}) = -w(\theta_k)$, whence $(G_{k+3})_z = 3(e_0 e_0^\top + w(\theta_{k+3})v(\theta_{k+3})^\top) = (G_k)_z$; minimality of period $3$ follows immediately from $\|G_{k+1} - G_k\|_F > 0$ (which rules out $p = 1$, and together with $G_{k+3} = G_k$ rules out $G_{k+2} = G_k$).
4. Scaling Lemma 4(4) by $\sqrt{3}$ for $B$, $\sqrt{3 M}$ for $F$, and $3\sqrt{M}$ for $G_k$ yields the exact constant step sizes (squared steps $3$, $3 M \lambda_2$, and $\frac{27}{2} M \lambda_2$). Since every convergent sequence in finite-dimensional Euclidean space has consecutive differences tending to $0$, neither $(F_k, B_k)$ nor $G_k$ converges. $\square$

---

## 5. Multi-Action Disproof with Spanning Tasks and Strict Action Maximization (Theorem 2)

To rule out any implicit convention requiring multiple actions with distinct transition laws, a task set $Z$ spanning $\mathbb{R}^r$, and strict greedy maximization $\arg\max_a F_k((s, a), z)^\top z$, we embed the 3-cycle into a 4-state, 2-action MDP.

### Theorem 2 (Multi-Action Disproof, $|\mathcal{S}| = 4, |\mathcal{A}| = 2, r = 2$)

Consider the following multi-action instance of FRL-527:
- state space $\mathcal{S} = \{0, 1, 2, 3\}$ and action space $\mathcal{A} = \{0, 1\}$ with fixed order $0 < 1$, so $X = \mathcal{S} \times \mathcal{A}$ has $|X| = 8$; partition $X = X_{\mathrm{cyc}} \sqcup X_{\mathrm{rest}}$ where $X_{\mathrm{cyc}} := \{(0, 0), (1, 0), (2, 0)\}$ ($|X_{\mathrm{cyc}}| = 3$) and $X_{\mathrm{rest}} := X \setminus X_{\mathrm{cyc}}$ ($|X_{\mathrm{rest}}| = 5$);
- deterministic transition law $P$ with **genuinely distinct actions** at every cycle state $s \in \{0, 1, 2\}$ ($P(\cdot \mid (s, 0)) \ne P(\cdot \mid (s, 1))$):
  - $P(s' \mid (s, 0)) = \mathbf{1}\{s' = (s + 1) \bmod 3\}$ for $s \in \{0, 1, 2\}$, and $P(s' \mid (3, 0)) = \mathbf{1}\{s' = 3\}$;
  - $P(s' \mid (s, 1)) = \mathbf{1}\{s' = 3\}$ for all $s \in \{0, 1, 2, 3\}$;
- any discount factor $\gamma \in (0, 1)$;
- uniform positive probability weights $d(x) = \rho(x) = \frac{1}{8}$ for all $x \in X$;
- representation dimension $r = 2 < 8 = |X|$;
- task set $Z := \{z^{(1)}, z^{(2)}\} \subset \mathbb{R}^2$ **spanning $\mathbb{R}^2$**, with
  $$z^{(1)} := \begin{pmatrix} 1 \\ 0 \end{pmatrix}, \qquad z^{(2)} := \begin{pmatrix} 1 \\ \frac{1}{2} \end{pmatrix}, \qquad q(z^{(1)}) = q(z^{(2)}) = \frac{1}{2}.$$

Let $\iota : \mathbb{R}^3 \hookrightarrow \mathbb{R}^8$ be the isometric embedding placing coordinates $(0, 1, 2)$ on $X_{\mathrm{cyc}} = \{(0, 0), (1, 0), (2, 0)\}$ and zeros on $X_{\mathrm{rest}}$. Using $\tilde{B}(\theta), \tilde{F}(\theta) \in \mathbb{R}^{3 \times 2}$ from Lemma 4 and $\theta_k := \frac{k\pi}{3}$, define for all $k \ge 0$:
$$B_k := \sqrt{8}\,\iota\big(\tilde{B}(\theta_k)\big), \qquad (F_k)_z := \sqrt{8}\,\iota\big(\tilde{F}(\theta_k)\big) \quad \forall z \in Z.$$
Then:
1. $(F_k, B_k) \in \mathcal{U}$ is admissible for all $k \ge 0$.
2. For every $k \ge 0$, every $s \in \{0, 1, 2\}$, and every $z \in Z$, action $0$ is the **strict** maximizer of $F_k((s, a), z)^\top z$ with an explicit uniform positive margin:
   $$F_k((s, 0), z)^\top z \;>\; \sqrt{\frac{8}{3}}\left(1 - \frac{\sqrt{2}}{2}\right) \;>\; 0 \;=\; F_k((s, 1), z)^\top z.$$
   At the sink state $s = 3$, $F_k((3, 0), z) = F_k((3, 1), z) = (0, 0)^\top$, so $\pi_k(3, z) = 0$ by the action order $0 < 1$, and moreover the Bellman target $H_k$ is completely **invariant** to any policy choice at $s = 3$.
3. For every $k \ge 0$, $\mathcal{R}(F_k, B_k) = \{(F_{k+1}, B_{k+1})\}$ is a **singleton**.
4. The unique allowed trajectory starting from $(F_0, B_0)$ is periodic of **exact minimal period $6$** (with $G_k$ of **exact minimal period $3$**), with strictly positive constant step sizes for all $k \ge 0$:
   $$\|B_{k+1} - B_k\|_F = 2\sqrt{2}, \qquad \|F_{k+1} - F_k\|_F = \frac{8(1 - \gamma)}{\sqrt{4 - 2\gamma + \gamma^2}} > 0, \qquad \|G_{k+1} - G_k\|_F = \frac{16\sqrt{3}(1 - \gamma)}{\sqrt{4 - 2\gamma + \gamma^2}} > 0.$$
   Hence neither $(F_k, B_k)$ nor $G_k = F_k B_k^\top$ converges.

### Proof of Theorem 2

1. **Admissibility and spanning tasks.** Every $v = (v_0, v_1)^\top \in \mathbb{R}^2$ writes as $v = (v_0 - 2v_1) z^{(1)} + (2v_1) z^{(2)}$, so $\operatorname{span}(Z) = \mathbb{R}^2$. Because $\iota$ is isometric, $\sum_{y \in X} \frac{1}{8} B_k(y) B_k(y)^\top = \tilde{B}(\theta_k)^\top \tilde{B}(\theta_k) = I_2$.

2. **Strict action maximization on $\{0, 1, 2\}$ and sink tie-invariance.** Fix $k \ge 0$ and $s \in \{0, 1, 2\}$. Since $(s, 1) \in X_{\mathrm{rest}}$, $F_k((s, 1), z) = (0, 0)^\top$, so $F_k((s, 1), z)^\top z = 0$. On $(s, 0) \in X_{\mathrm{cyc}}$, the two coordinates of $F_k((s, 0), z)$ are $\sqrt{8}(e_0)_s = \sqrt{\frac{8}{3}}$ and $\sqrt{8}\, w_k(s)$, where $w_k := w(\theta_k) \in \mathbb{R}^3$ satisfies $w_k(0) + w_k(1) + w_k(2) = 0$ (since $e_0^\top w_k = 0$) and $\|w_k\|_2^2 = \lambda_2 < 1$ (by (5)–(6)).
   For any $w = (w_0, w_1, w_2)^\top \in \mathbb{R}^3$ with $w_0 + w_1 + w_2 = 0$, letting $a, b$ be the two coordinates other than $w_s$ gives $a + b = -w_s$ and $a^2 + b^2 = \frac{1}{2}(a + b)^2 + \frac{1}{2}(a - b)^2 \ge \frac{1}{2} w_s^2$, so $\|w\|_2^2 \ge \frac{3}{2} w_s^2$. Thus $w_k(s)^2 \le \frac{2}{3}\lambda_2 < \frac{2}{3}$, i.e., $|w_k(s)| < \sqrt{\frac{2}{3}}$. Therefore:
   - for $z^{(1)} = (1, 0)^\top$: $F_k((s, 0), z^{(1)})^\top z^{(1)} = \sqrt{\frac{8}{3}} > \sqrt{\frac{8}{3}}\big(1 - \frac{\sqrt{2}}{2}\big) > 0$;
   - for $z^{(2)} = (1, \frac{1}{2})^\top$:
     $$F_k((s, 0), z^{(2)})^\top z^{(2)} = \sqrt{\frac{8}{3}} + \frac{1}{2}\sqrt{8}\, w_k(s) > \sqrt{\frac{8}{3}} - \frac{1}{2}\sqrt{8}\sqrt{\frac{2}{3}} = \sqrt{\frac{8}{3}}\left(1 - \frac{\sqrt{2}}{2}\right) > 0.$$
   Hence $\pi_k(s, z) = 0$ strictly for all $s \in \{0, 1, 2\}$ and all $z \in Z$. At $s = 3$, both $(3, 0)$ and $(3, 1)$ lie in $X_{\mathrm{rest}}$, so $F_k((3, 0), z) = F_k((3, 1), z) = (0, 0)^\top$; hence $\pi_k(3, z) = 0$ by the action order $0 < 1$, and any policy $\pi$ agreeing with $\pi_k$ on $\{0, 1, 2\}$ satisfies $F_k((3, \pi(3, z)), z) = 0$, producing the exact same target $H_k$.

3. **Block-diagonal target matrix and singleton $\mathcal{R}(F_k, B_k)$.**
   Evaluating $P^{\pi_k}_z (F_k)_z$ row by row:
   - for $x = (s, 0) \in X_{\mathrm{cyc}}$: $P(\cdot \mid x) = \delta_{(s+1)\bmod 3}$ and $\pi_k((s+1)\bmod 3, z) = 0$, so $(P^{\pi_k}_z (F_k)_z)(s, 0) = (F_k)_z((s+1)\bmod 3, 0)$;
   - for $x \in X_{\mathrm{rest}}$: $P(\cdot \mid x) = \delta_3$ and $F_k((3, \pi_k(3, z)), z) = (0, 0)^\top$, so $(P^{\pi_k}_z (F_k)_z)(x) = (0, 0)^\top$.
   Because $d(x) = \rho(y) = \frac{1}{8}$ and $B_k|_{X_{\mathrm{rest}}} = 0$, each $z$-block of $\tilde{H}_k$ in the orthogonal decomposition $\mathbb{R}^8 = \mathbb{R}^{X_{\mathrm{cyc}}} \oplus \mathbb{R}^{X_{\mathrm{rest}}}$ is block-diagonal:
   $$\tilde{H}_{k, z} = \sqrt{q(z)} \begin{pmatrix} K(\theta_k) & 0 \\ 0 & c I_5 \end{pmatrix}, \qquad M_k = \tilde{H}_k^\top \tilde{H}_k = \begin{pmatrix} K(\theta_k)^\top K(\theta_k) & 0 \\ 0 & c^2 I_5 \end{pmatrix}.$$
   By Lemma 4(2), the explicit 8-vector orthonormal basis of $\mathbb{R}^8$ given by
   $$u_1 := \iota(e_0), \qquad u_2 := \iota\big(v(\theta_{k+1})\big), \qquad \{u_3, \dots, u_7\} := \{\mathbf{e}_x : x \in X_{\mathrm{rest}}\}, \qquad u_8 := \iota\big(v^\perp(\theta_{k+1})\big)$$
   diagonalizes $M_k$ with eigenvalues
   $$\lambda_1 = 1 \;>\; \lambda_2 = \frac{c^2}{D} \;>\; \lambda_3 = \dots = \lambda_7 = c^2 \;>\; \lambda_8 = \frac{c^4}{D} > 0,$$
   where every strict inequality holds by (6) with spectral gap $\lambda_2 - c^2 = \frac{c^2\gamma(2 - \gamma)}{4 D} > 0$. By Lemmas 1 and 2 ($r = 2$), $(F, B) \in \mathcal{M}_k$ if and only if $\tilde{B} = \iota(\tilde{B}(\theta_{k+1})) Q$ (so $B = B_{k+1} Q$) for some $Q \in O(2)$ and, for each $z \in Z$,
   $$\frac{1}{\sqrt{8}} F_z = \begin{pmatrix} K(\theta_k) & 0 \\ 0 & c I_5 \end{pmatrix} \begin{pmatrix} \tilde{B}(\theta_{k+1}) Q \\ 0 \end{pmatrix} = \begin{pmatrix} \tilde{F}(\theta_{k+1}) Q \\ 0 \end{pmatrix} \iff F_z = (F_{k+1})_z Q,$$
   using Lemma 4(1). Hence $\mathcal{M}_k = \{(F_{k+1} Q, B_{k+1} Q) : Q \in O(2)\}$.
   By Lemma 4(3) with $N = 8$ and $M = 2$, the Procrustes cross-Gramian is
   $$C_k = \sum_{z \in Z} (F_{k+1})_z^\top (F_k)_z + B_{k+1}^\top B_k = 16\,\tilde{F}(\theta_{k+1})^\top \tilde{F}(\theta_k) + 8\,\tilde{B}(\theta_{k+1})^\top \tilde{B}(\theta_k) = \operatorname{diag}\!\big(24,\; 4 + 8\lambda_2\big).$$
   Both diagonal entries are strictly positive ($24 > 0$ and $4 + 8\lambda_2 > 4$), so Lemma 3 gives $\mathcal{R}(F_k, B_k) = \{(F_{k+1}, B_{k+1})\}$.

4. **Minimal periodicity and non-convergence.** Exact minimal period $6$ for $(F_k, B_k)$ and exact minimal period $3$ for $G_k$ follow identically to Theorem 1B from $\theta_{k+6} = \theta_k + 2\pi$, $\cos(p\pi/3) \ne 1$ ($1 \le p \le 5$), $\theta_{k+3} = \theta_k + \pi$, and $\|G_{k+1} - G_k\|_F > 0$. Since $\iota$ is isometric with $N = 8$ and $M = 2$, Lemma 4(4) gives the squared step sizes
   $$\|B_{k+1} - B_k\|_F^2 = 8, \qquad \|F_{k+1} - F_k\|_F^2 = 16\lambda_2 = \frac{64(1 - \gamma)^2}{4 - 2\gamma + \gamma^2}, \qquad \|G_{k+1} - G_k\|_F^2 = 192\lambda_2 = \frac{768(1 - \gamma)^2}{4 - 2\gamma + \gamma^2}.$$
   Taking square roots yields the positive constant step sizes stated in Theorem 2(4), so neither $(F_k, B_k)$ nor $G_k$ converges. $\square$

---

## 6. Direct Resolution of FRL-527

**Corollary (Negative Resolution of FRL-527).**
*The universal convergence statement of FRL-527 is **false**. For every discount factor $\gamma \in (0, 1)$, there exist explicit valid instances—both the 3-state cyclic MDP of Theorems 1A–1B (whose fixed-point set is empty) and the 4-state, 2-action spanning-task MDP of Theorem 2—together with explicit admissible initializations whose unique allowed trajectories fail to converge both in $(F_k, B_k)$ and in the prediction tensor $G_k = F_k B_k^\top$.*

**Proof.**
Immediate from Theorems 1A, 1B (instantiated e.g. with $Z = \{(1, 0)^\top\}$, $q = 1$), and 2. $\square$
