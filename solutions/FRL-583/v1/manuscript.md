# Joint Optimization of Peer Audits and Scoring Rules Is NP-Hard

**Question:** FRL-583 — *"Can a peer audit and its scoring rule be optimized together?"*  
**Source:** Fang-Yi Yu and Yuang Zhang, *"Speakeasy: Auditing Cheap Signals in Peer Prediction"*, `arXiv:2612.31719v1` (Section 6, p. 11, 2026)  
**Resolution:** **NO (Disproof assuming $\mathrm{P} \neq \mathrm{NP}$)**

---

## Abstract

In the Speakeasy peer-audit framework of Yu and Zhang (2026), a principal audits two reviewers who may either purchase a costly high-quality signal or report one of $d \ge 1$ cheap signals. When the symmetric bounded scoring rule $s : \Omega \times \Omega \to [0, 1]$ is fixed, computing an audit distribution $r \in \Delta_C$ maximizing the strong-truthfulness cost tolerance $\Lambda(s, r)$ reduces to a linear program solvable in polynomial time. Yu and Zhang ask whether the scoring rule $s$ and the audit distribution $r$ can be optimized *jointly* in polynomial time.

We resolve this question in the negative assuming $\mathrm{P} \neq \mathrm{NP}$. Specifically, unless $\mathrm{P} = \mathrm{NP}$, no deterministic algorithm can take rational pairwise marginals $\{P_{ij}\}$ satisfying the exchangeable joint-law promise (input bit length $L$) and a rational tolerance $\varepsilon \in (0, 1)$, and return an exactly admissible pair $(s, r)$ with $\Lambda(s, r) \ge \Lambda^* - \varepsilon$ in time $\mathrm{poly}(L, 1/\varepsilon)$ — even when outputs may contain real algebraic numbers encoded by dense integer polynomials and rational isolating intervals. (By the same reduction, no bounded-error randomized $\mathrm{poly}(L, 1/\varepsilon)$-time algorithm exists unless $\mathrm{NP} \subseteq \mathrm{BPP}$.)

Our proof establishes a stronger **polynomial-gap NP-hardness theorem** via an explicit exchangeable latent-mixture reduction from $\mathrm{CLIQUE}$. Given a simple undirected graph $G = (V, E)$ on $n \ge 3$ vertices and $2 \le k \le n - 1$, we construct in time $O(n^6 \log n)$ a valid exchangeable rational instance $\mathcal{I}(G, k)$ with $|\Omega| = 4n + 2$, $d = 2n + |\overline{E}| + 1 \le (n^2 + 3n + 2)/2$, an explicit rational threshold $T_{\mathrm{YES}} \in (0, 1) \cap \mathbb{Q}$, and an explicit rational gap $\Delta \in (0, 1) \cap \mathbb{Q}$ satisfying $\Delta > \frac{1}{9600 n^2 k} > \frac{1}{9600 n^3}$ such that:

1. **(Completeness)** If $G$ contains a clique of size $k$, then there exists an *exactly admissible* rational design $(s^*, r^*)$ with $s^* \in \{0, 1\}^{\Omega \times \Omega}$ diagonal and $A(s^*) \succeq 0$ achieving $\Lambda(s^*, r^*) = T_{\mathrm{YES}}$; hence $\Lambda^* \ge T_{\mathrm{YES}}$.
2. **(Soundness)** If $G$ contains no clique of size $k$, then for *every* symmetric score $s : \Omega \times \Omega \to [0, 1]$ and *every* audit distribution $r \in \Delta_C$ — even without imposing the positive semidefiniteness constraint $A(s) \succeq 0$ — we have $\Lambda(s, r) \le T_{\mathrm{YES}} - \frac{1}{4}\Delta$; hence $\Lambda^* \le T_{\mathrm{YES}} - \frac{1}{4}\Delta$.

Combining this separation with exact Lipschitz continuity of $\Lambda$ and polynomial-time dyadic approximation of rational and real-algebraic entries yields a polynomial-time decision procedure for $\mathrm{CLIQUE}$. We also show via Maurey's empirical method why inverse-polynomial additive hardness is the natural complexity scale: constant-$\varepsilon$ value approximation admits a quasipolynomial-time enumeration over sparse audits. Every algebraic, probabilistic, combinatorial, dyadic-rounding, and separation step of the proof is machine-checked in Lean 4.24.0 (`Solution.lean`).

---

## 1. Exact Problem Statement

Let $\Omega$ be a nonempty finite signal alphabet, let $0$ denote one costly source, and let $C = \{1, \dots, d\}$ ($d \ge 1$) denote the finite set of cheap sources. Set $S := \{0\} \cup C = \{0, 1, \dots, d\}$.

- **Input and exchangeable joint-law promise.** The input consists of rational matrices $P_{ij} \in \mathbb{Q}_{\ge 0}^{\Omega \times \Omega}$ for all pairs $(i, j) \in S \times S$, specifying the joint marginal distribution of $(X_i, Y_j)$, promised to arise from a single probability law $\mathbb{P}$ on the tuple
  $$\bigl(X_0, Y_0, (X_k, Y_k, Z_k)_{k \in C}\bigr) \in \Omega^{2 + 3d}$$
  satisfying both single-source exchangeability invariances:
  1. For every $i \in S$, swapping $X_i$ with $Y_i$ while fixing all other coordinates preserves $\mathbb{P}$.
  2. For every $k \in C$, swapping $Y_k$ with $Z_k$ while fixing all other coordinates preserves $\mathbb{P}$.

  In particular, every $P_{ij}$ sums to $1$ and satisfies $P_{ji}(\omega', \omega) = P_{ij}(\omega, \omega')$. The input also includes a rational accuracy parameter $\varepsilon \in (0, 1) \cap \mathbb{Q}$.

- **Admissible designs.** A design $(s, r)$ consists of a symmetric score function $s : \Omega \times \Omega \to [0, 1]$ ($s(\omega, \omega') = s(\omega', \omega)$ for all $\omega, \omega' \in \Omega$) and a probability distribution $r \in \Delta_C := \{r \in \mathbb{R}_{\ge 0}^C : \sum_{k \in C} r_k = 1\}$. Define the expected-score matrix $A(s) \in \mathbb{R}^{S \times S}$ by
  $$A(s)_{ij} := \langle P_{ij}, s \rangle = \sum_{\omega, \omega' \in \Omega} P_{ij}(\omega, \omega') \, s(\omega, \omega').$$
  Since $P_{ji} = P_{ij}^\top$ and $s = s^\top$, $A(s)$ is automatically symmetric. A design $(s, r)$ is **exactly admissible** if $s : \Omega \times \Omega \to [0, 1]$ is symmetric, $r \in \Delta_C$, and $A(s)$ is positive semidefinite ($A(s) \succeq 0$, i.e., $u^\top A(s) u \ge 0$ for all $u \in \mathbb{R}^S$).

- **Objective.** For $i \in S$ and $r \in \Delta_C$, define $A(i, r) := \sum_{k \in C} r_k A(s)_{ik}$. For each cheap source $i \in C$, define the margin
  $$M_i(s, r) := A(0, 0) - A(0, r) + A(i, r) - \max\{A(i, 0), A(i, i)\},$$
  the tolerance
  $$\Lambda(s, r) := \min_{i \in C} M_i(s, r),$$
  and the optimal tolerance
  $$\Lambda^* := \sup_{(s, r) \text{ admissible}} \Lambda(s, r).$$
  Strong truthfulness holds at $(s, r)$ for all costly-signal costs $\lambda$ with $0 \le \lambda < \Lambda(s, r)$ (Yu and Zhang, 2026, Section 3.1).

- **Target algorithmic question.** Does there exist an algorithm that returns an exactly admissible pair $(s, r)$ satisfying
  $$\Lambda(s, r) \ge \Lambda^* - \varepsilon$$
  for every valid input and every rational $\varepsilon \in (0, 1)$, in time polynomial in the input bit length $L$ and $1/\varepsilon$? Outputs may use rationals or real algebraic numbers encoded by nonzero integer polynomials and rational isolating intervals, and output length counts toward the time bound.

---

## 2. Structural Overview of the Reduction

For any symmetric expected-score matrix $A \in \mathbb{R}^{S \times S}$, the margin $M_i(s, r)$ splits cleanly into a bilinear term and an $r$-independent hinge penalty:
$$M_i(s, r) = (B(s) r)_i + c_i(s),$$
where $B(s)_{ij} = A(0, 0) - A(0, i) - A(0, j) + A(i, j)$ and $c_i(s) = \min\{0, \, A(i, 0) - A(i, i)\} \le 0$.

This decomposition exposes the exact non-convexity of joint design:
- The term $(B(s) r)_i$ couples the score $s$ and the audit distribution $r$ **bilinearly**.
- The hinge term $c_i(s) = \min\{0, A(i, 0) - A(i, i)\}$ depends **only on $s$**: it vanishes whenever $A(i, 0) \ge A(i, i)$ and penalizes linearly whenever $A(i, 0) < A(i, i)$.

To encode $\mathrm{CLIQUE}(G, k)$ on $G = (V, E)$ ($|V| = n \ge 3$, $2 \le k \le n - 1$), we partition $\Omega$ into $1 + 2n$ disjoint binary "worlds" (one guard world $\Omega_G$, $n$ cap worlds $\Omega_{\mathrm{cap}, u}$, and $n$ symmetric vertex worlds $\Omega_{\mathrm{var}, v}$), and take cheap sources $C = V \sqcup P \sqcup \overline{E} \sqcup \{i^*\}$:
1. **Guard world $\Omega_G$** forces $r$ to concentrate almost all its mass on vertex sources $V$ ($p_V := \sum_{v \in V} r_v \approx 1$), while making vertex rows $v \in V$ strictly slack.
2. **Cap worlds $\Omega_{\mathrm{cap}, u}$ ($u \in V$)** paired with cap sources $p_u \in P$ enforce the uniform cap $r_u \lesssim 1/k$ for every vertex $u \in V$.
3. **Symmetric fair-coin vertex worlds $\Omega_{\mathrm{var}, v}$ ($v \in V$)** contribute one bounded contrast scalar $x_v \in [-2, 2]$ per vertex $v$:
   - a pure bilinear objective $\pi_{\mathrm{var}} \alpha \beta \sum_{v \in V} r_v x_v$ on the objective row $i^*$ (and cap rows $p_u$), and
   - a self-comparison hinge penalty $A(e, 0) - A(e, e) \approx \pi_{\mathrm{var}} \rho^2 (2 - x_a - x_b)$ on each non-edge row $e = \{a, b\} \in \overline{E}$, enforcing $x_a + x_b < \frac{11}{5}$ for every non-edge $\{a, b\} \notin E$.

When $G$ has a $k$-clique $K$, choosing $s = I_2$ on $\Omega_G$, all $\Omega_{\mathrm{cap}, u}$, and $\Omega_{\mathrm{var}, v}$ for $v \in K$ (and $0$ elsewhere), with $r$ uniform on $K$, satisfies $A(s) \succeq 0$ exactly (since $s \succeq 0$ is diagonal with entries in $\{0, 1\}$) and achieves $\sum_{v \in V} r_v x_v = 2$, yielding $\Lambda(s, r) = T_{\mathrm{YES}}$. When $\omega(G) \le k - 1$, the high-contrast set $S = \{v \in V : x_v \ge \frac{11}{10}\}$ must be a clique of size at most $k - 1$, so $\sum_{v \in S} r_v \lesssim (k - 1)/k$, forcing $\sum_{v \in V} r_v x_v \le 2 - \frac{81}{100 k}$ and producing an $\Omega(1/n^3)$ additive gap without using $A(s) \succeq 0$.

---

## 3. Preliminary Algebraic and Probabilistic Lemmas

### Lemma 1 (Exact Margin Decomposition)
Let $A \in \mathbb{R}^{S \times S}$ be any symmetric matrix and let $r \in \Delta_C$. Define the $C \times C$ symmetric matrix $B$ and vector $c \in \mathbb{R}_{\le 0}^C$ by
$$B(i, j) := A(0, 0) - A(0, i) - A(0, j) + A(i, j), \qquad c_i := \min\bigl\{0, \, A(i, 0) - A(i, i)\bigr\} \qquad (i, j \in C).$$
Then for every $i \in C$:
$$M_i = (B r)_i + c_i,$$
where $(B r)_i := \sum_{j \in C} r_j B(i, j)$. In particular:
1. $M_i \le (B r)_i$ and $M_i \le (B r)_i + A(i, 0) - A(i, i)$ for all $i \in C$.
2. If $A(i, 0) - A(i, i) \ge 0$, then $c_i = 0$ and $M_i = (B r)_i$.

**Proof.** Since $\sum_{j \in C} r_j = 1$ and $A(0, i) = A(i, 0)$,
$$(B r)_i = \sum_{j \in C} r_j \bigl(A(0, 0) - A(0, i) - A(0, j) + A(i, j)\bigr) = A(0, 0) - A(i, 0) - A(0, r) + A(i, r).$$
For any $u, v \in \mathbb{R}$, $-\max\{u, v\} = -u + \min\{0, u - v\}$. Applying this identity with $u = A(i, 0)$ and $v = A(i, i)$ gives
$$M_i = A(0, 0) - A(0, r) + A(i, r) - A(i, 0) + \min\{0, A(i, 0) - A(i, i)\} = (B r)_i + c_i.$$
Because $c_i \le 0$ and $c_i \le A(i, 0) - A(i, i)$, claims (1) and (2) follow immediately. $\blacksquare$

---

### Lemma 2 (Conditionally Independent Latent-Mixture Joint Law and PSD Preservation)
Let $\mathcal{T}$ be a finite latent state space with rational distribution $\mu \in \mathbb{Q}_{\ge 0}^{\mathcal{T}}$ ($\sum_{\theta \in \mathcal{T}} \mu(\theta) = 1$). For each $\theta \in \mathcal{T}$ and $i \in S$, let $q_i(\cdot \mid \theta) \in \mathbb{Q}_{\ge 0}^{\Omega}$ satisfy $\sum_{\omega \in \Omega} q_i(\omega \mid \theta) = 1$. Define a joint distribution $\mathbb{P}$ on $\Omega^{2 + 3d}$ by
$$\mathbb{P}\bigl(x_0, y_0, (x_k, y_k, z_k)_{k \in C}\bigr) := \sum_{\theta \in \mathcal{T}} \mu(\theta) \, q_0(x_0 \mid \theta) q_0(y_0 \mid \theta) \prod_{k \in C} q_k(x_k \mid \theta) q_k(y_k \mid \theta) q_k(z_k \mid \theta).$$
Then:
1. $\mathbb{P}$ is a valid rational probability distribution on $\Omega^{2 + 3d}$ satisfying both exchangeability requirements: swapping $X_i \leftrightarrow Y_i$ for any single $i \in S$ preserves $\mathbb{P}$, and swapping $Y_k \leftrightarrow Z_k$ for any single $k \in C$ preserves $\mathbb{P}$.
2. For every pair $(i, j) \in S \times S$, the marginal distribution $P_{ij}$ of $(X_i, Y_j)$ under $\mathbb{P}$ is
   $$P_{ij}(\omega, \omega') = \sum_{\theta \in \mathcal{T}} \mu(\theta) \, q_i(\omega \mid \theta) q_j(\omega' \mid \theta) \in \mathbb{Q}_{\ge 0}.$$
3. For any symmetric score $s : \Omega \times \Omega \to \mathbb{R}$,
   $$A(s)_{ij} = \sum_{\theta \in \mathcal{T}} \mu(\theta) \, q_i(\cdot \mid \theta)^\top s \, q_j(\cdot \mid \theta).$$
   In particular, if $s \succeq 0$ as an $\Omega \times \Omega$ matrix, then $A(s) \succeq 0$.

**Proof.**
1. Every summand in $\mathbb{P}$ is nonnegative, and summing over $\Omega^{2 + 3d}$ factors inside each $\theta \in \mathcal{T}$ into products of $\sum_{\omega \in \Omega} q_\ell(\omega \mid \theta) = 1$, giving $\sum_{\theta \in \mathcal{T}} \mu(\theta) = 1$. Swapping $x_0 \leftrightarrow y_0$ leaves $q_0(x_0 \mid \theta) q_0(y_0 \mid \theta)$ invariant; for any $k \in C$, swapping $x_k \leftrightarrow y_k$ or $y_k \leftrightarrow z_k$ leaves $q_k(x_k \mid \theta) q_k(y_k \mid \theta) q_k(z_k \mid \theta)$ invariant.
2. Fix $i, j \in S$ and $\omega, \omega' \in \Omega$. Because $X_i$ and $Y_j$ occupy distinct coordinates of the tuple even when $i = j$, summing $\mathbb{P}$ over all remaining $3d$ coordinates replaces every other factor by $\sum_{\omega'' \in \Omega} q_\ell(\omega'' \mid \theta) = 1$, leaving $\sum_{\theta \in \mathcal{T}} \mu(\theta) q_i(\omega \mid \theta) q_j(\omega' \mid \theta)$.
3. By bilinearity,
   $$A(s)_{ij} = \sum_{\omega, \omega' \in \Omega} \sum_{\theta \in \mathcal{T}} \mu(\theta) q_i(\omega \mid \theta) q_j(\omega' \mid \theta) s(\omega, \omega') = \sum_{\theta \in \mathcal{T}} \mu(\theta) \, q_i(\cdot \mid \theta)^\top s \, q_j(\cdot \mid \theta).$$
   For any $u \in \mathbb{R}^S$, setting $v_\theta := \sum_{i \in S} u_i q_i(\cdot \mid \theta) \in \mathbb{R}^\Omega$ yields $u^\top A(s) u = \sum_{\theta \in \mathcal{T}} \mu(\theta) \, v_\theta^\top s \, v_\theta \ge 0$ whenever $s \succeq 0$. $\blacksquare$

---

### Lemma 3 (Asymmetric Binary World)
Fix a $2$-element alphabet $\{a, b\}$, a symmetric matrix $s_w = \begin{pmatrix} \alpha_w & \gamma_w \\ \gamma_w & \beta_w \end{pmatrix} \in [0, 1]^{2 \times 2}$, and vectors $q_i = (1 - \lambda_i, \lambda_i)^\top$ for $i \in S$ with $\lambda_0 = 0$ and $\lambda_i \in [0, 1]$ for $i \in C$. Let $A^{(w)}(i, j) := q_i^\top s_w q_j$, $B^{(w)}(i, j) := A^{(w)}(0,0) - A^{(w)}(0,i) - A^{(w)}(0,j) + A^{(w)}(i,j)$, and $x_w := \alpha_w - 2\gamma_w + \beta_w$. Then:
1. $x_w \in [-2, 2]$.
2. For all $i, j \in C$, $B^{(w)}(i, j) = \lambda_i \lambda_j \, x_w$.
3. For all $i \in C$,
   $$A^{(w)}(i, 0) - A^{(w)}(i, i) = \lambda_i (1 - \lambda_i) (\alpha_w - \gamma_w) + \lambda_i^2 (\gamma_w - \beta_w).$$
   In particular, when $s_w = I_2$ ($\alpha_w = \beta_w = 1, \gamma_w = 0$), we have $x_w = 2$ and $A^{(w)}(i, 0) - A^{(w)}(i, i) = \lambda_i (1 - 2\lambda_i)$.
4. For any $r \in \Delta_C$, setting $D_r := \sum_{j \in C} r_j \lambda_j \ge 0$, we have for every $i \in C$:
   $$(B^{(w)} r)_i + \bigl(A^{(w)}(i, 0) - A^{(w)}(i, i)\bigr) = \lambda_i \Bigl[ (D_r + 1 - \lambda_i)\alpha_w + (D_r - \lambda_i)\beta_w - (2 D_r + 1 - 2\lambda_i)\gamma_w \Bigr].$$
   In particular, if $\lambda_i = \frac{1}{5}$ and $0 \le \lambda_j \le \frac{2}{5}$ for all $j \in C$, then for *every* symmetric $s_w \in [0, 1]^{2 \times 2}$ and *every* $r \in \Delta_C$:
   $$(B^{(w)} r)_i + \bigl(A^{(w)}(i, 0) - A^{(w)}(i, i)\bigr) \le \frac{7}{25}.$$

**Proof.**
1. From $\alpha_w, \beta_w, \gamma_w \in [0, 1]$, $-2 \le \alpha_w - 2\gamma_w + \beta_w \le 2$.
2. Since $q_0 - q_i = \lambda_i (1, -1)^\top$, $B^{(w)}(i, j) = (q_0 - q_i)^\top s_w (q_0 - q_j) = \lambda_i \lambda_j (\alpha_w - 2\gamma_w + \beta_w) = \lambda_i \lambda_j x_w$.
3. Expanding $q_i^\top s_w (q_0 - q_i) = (1 - \lambda_i, \lambda_i) s_w (\lambda_i, -\lambda_i)^\top$ yields $\lambda_i(1 - \lambda_i)(\alpha_w - \gamma_w) + \lambda_i^2(\gamma_w - \beta_w)$; setting $\alpha_w = \beta_w = 1, \gamma_w = 0$ gives $\lambda_i(1 - 2\lambda_i)$.
4. Adding (2) summed against $r$ and (3) yields the displayed identity. When $\lambda_i = \frac{1}{5}$ and $\lambda_j \in [0, \frac{2}{5}]$ for all $j$, we have $D_r \in [0, \frac{2}{5}]$, $D_r + \frac{4}{5} > 0$, and $2 D_r + \frac{3}{5} > 0$. Using $\alpha_w \le 1$ and $\gamma_w \ge 0$:
   - If $D_r \ge \frac{1}{5}$, then $(D_r - \frac{1}{5})\beta_w \le D_r - \frac{1}{5}$, so the bracket is at most $2 D_r + \frac{3}{5} \le \frac{7}{5}$; multiplying by $\frac{1}{5}$ gives $\le \frac{7}{25}$.
   - If $D_r < \frac{1}{5}$, then $(D_r - \frac{1}{5})\beta_w \le 0$, so the bracket is at most $D_r + \frac{4}{5} < 1 < \frac{7}{5}$; multiplying by $\frac{1}{5}$ gives $< \frac{5}{25} < \frac{7}{25}$. $\blacksquare$

---

### Lemma 4 (Symmetric Fair-Coin Binary World)
Fix a $2$-element alphabet $\{a, b\}$, a symmetric matrix $s_w = \begin{pmatrix} \alpha_w & \gamma_w \\ \gamma_w & \beta_w \end{pmatrix} \in [0, 1]^{2 \times 2}$, and real numbers $\Delta_i \in [-\frac{1}{2}, \frac{1}{2}]$ for $i \in S$ with $\Delta_0 = 0$. For $\sigma \in \{-1, +1\}$, set $q_i^{(\sigma)} := (\frac{1}{2} + \sigma \Delta_i, \, \frac{1}{2} - \sigma \Delta_i)^\top$, and define
$$A^{(w)}(i, j) := \frac{1}{2} (q_i^{(+)})^\top s_w q_j^{(+)} + \frac{1}{2} (q_i^{(-)})^\top s_w q_j^{(-)}.$$
Let $m_w := \frac{\alpha_w + 2\gamma_w + \beta_w}{4}$ and $x_w := \alpha_w - 2\gamma_w + \beta_w \in [-2, 2]$. Then:
1. For all $i, j \in S$, $A^{(w)}(i, j) = m_w + \Delta_i \Delta_j \, x_w$.
2. For all $i, j \in C$, $B^{(w)}(i, j) := A^{(w)}(0,0) - A^{(w)}(0,i) - A^{(w)}(0,j) + A^{(w)}(i,j) = \Delta_i \Delta_j \, x_w$.
3. For all $i \in C$, $A^{(w)}(i, 0) - A^{(w)}(i, i) = -\Delta_i^2 \, x_w$.

**Proof.** Writing $q_i^{(\sigma)} = \frac{1}{2}\mathbf{1}_2 + \sigma \Delta_i \mathbf{d}$ where $\mathbf{1}_2 = (1, 1)^\top$ and $\mathbf{d} = (1, -1)^\top$, averaging $(q_i^{(\sigma)})^\top s_w q_j^{(\sigma)}$ over $\sigma \in \{+1, -1\}$ cancels the linear-in-$\sigma$ cross terms while preserving $\sigma^2 = 1$, yielding $m_w + \Delta_i \Delta_j x_w$. Since $\Delta_0 = 0$, $A^{(w)}(0,0) = A^{(w)}(0,i) = A^{(w)}(i,0) = m_w$, so (2) and (3) follow immediately. $\blacksquare$

---

## 4. Explicit Construction of the Reduction Instance $\mathcal{I}(G, k)$

Let $G = (V, E)$ be an undirected simple graph with $V = \{1, \dots, n\}$, $n \ge 3$, and let $k \in \mathbb{Z}$ satisfy $2 \le k \le n - 1$. (Deciding whether $G$ contains a $k$-clique on this restricted domain is NP-complete, since all cases with $n \le 2$, $k \le 1$, or $k \ge n$ are decidable in polynomial time.)

Let $\overline{E} := \bigl\{\{a, b\} \subseteq V : a \neq b \text{ and } \{a, b\} \notin E\bigr\}$ be the set of non-edges of $G$.

### 4.1 Sources, Alphabet, and Rational Parameters

- **Sources.** Set $C := V \sqcup P \sqcup \overline{E} \sqcup \{i^*\}$, where $P := \{p_u : u \in V\}$ ($|P| = n$) and $i^*$ is one distinguished objective source. Thus
  $$d := |C| = 2n + |\overline{E}| + 1 \le 2n + \frac{n(n - 1)}{2} + 1 = \frac{n^2 + 3n + 2}{2}.$$
  Write $S := \{0\} \cup C$.

- **Signal alphabet.** Let $\Omega$ be the disjoint union of $W := 1 + 2n$ binary sub-alphabets (so $|\Omega| = 4n + 2$):
  $$\Omega := \Omega_G \;\sqcup\; \bigsqcup_{u \in V} \Omega_{\mathrm{cap}, u} \;\sqcup\; \bigsqcup_{v \in V} \Omega_{\mathrm{var}, v},$$
  where each $\Omega_w = \{a_w, b_w\}$ has cardinality $2$.

- **Exact rational parameters.** Set
  $$\rho := \frac{1}{2}, \qquad \alpha := \frac{1}{40}, \qquad \beta := \frac{1}{40 n}.$$
  Define the unnormalized rational weights
  $$\tilde{\pi}_{\mathrm{var}} := 1, \qquad \tilde{\pi}_G := \frac{50}{3}\bigl(\rho^2 + k \beta^2\bigr), \qquad \tilde{\pi}_{\mathrm{cap}} := \frac{9 k}{25(k - 1)} \tilde{\pi}_G = \frac{6 k}{k - 1}\bigl(\rho^2 + k \beta^2\bigr),$$
  normalization constant
  $$Z := \tilde{\pi}_G + n \tilde{\pi}_{\mathrm{cap}} + n \tilde{\pi}_{\mathrm{var}},$$
  and normalized world probabilities
  $$\pi_G := \frac{\tilde{\pi}_G}{Z}, \qquad \pi_{\mathrm{cap}} := \frac{\tilde{\pi}_{\mathrm{cap}}}{Z}, \qquad \pi_{\mathrm{var}} := \frac{1}{Z}.$$
  Define the target threshold and gap parameter:
  $$T_{\mathrm{YES}} := \frac{4}{25} \pi_G + 2 \pi_{\mathrm{var}} \alpha \beta, \qquad \Delta := \frac{\pi_{\mathrm{var}} \alpha \beta}{k}.$$

### Lemma 5 (Parameter Identities and Bounds)
For all integers $n \ge 3$ and $2 \le k \le n - 1$:
1. $\pi_G, \pi_{\mathrm{cap}}, \pi_{\mathrm{var}} \in \mathbb{Q}_{> 0}$ and $\pi_G + n \pi_{\mathrm{cap}} + n \pi_{\mathrm{var}} = 1$.
2. $\frac{3}{25} \pi_G = 2 \pi_{\mathrm{var}} (\rho^2 + k \beta^2)$ and $\frac{2}{9} \pi_{\mathrm{cap}} \left(1 - \frac{1}{k}\right) = \frac{2}{25} \pi_G$.
3. $\frac{2}{25} \pi_G > \frac{1}{3} \pi_{\mathrm{var}}$ and $\frac{2}{9} \pi_{\mathrm{cap}} > \frac{1}{3} \pi_{\mathrm{var}}$.
4. $Z < 6 n$, and hence $\pi_{\mathrm{var}} > \frac{1}{6 n}$ and $\Delta > \frac{1}{9600 n^2 k} > \frac{1}{9600 n^3}$.
5. $T_{\mathrm{YES}} \in (0, 1) \cap \mathbb{Q}$ and $\Delta \in (0, 1) \cap \mathbb{Q}$.

**Proof.**
1. Immediate from $\tilde{\pi}_G, \tilde{\pi}_{\mathrm{cap}}, \tilde{\pi}_{\mathrm{var}} > 0$ and the definition of $Z$.
2. Direct algebraic cancellation: $\frac{3}{25} \tilde{\pi}_G = 2(\rho^2 + k\beta^2)$ and $\frac{2}{9} \tilde{\pi}_{\mathrm{cap}} \frac{k - 1}{k} = \frac{2}{25} \tilde{\pi}_G$; dividing by $Z$ yields both identities.
3. From (2), $\frac{2}{25}\pi_G = \frac{4}{3}\pi_{\mathrm{var}}(\rho^2 + k\beta^2) > \frac{4}{3}\pi_{\mathrm{var}} \cdot \frac{1}{4} = \frac{1}{3}\pi_{\mathrm{var}}$, and $\frac{2}{9}\pi_{\mathrm{cap}} = \frac{k}{k - 1}\cdot\frac{2}{25}\pi_G > \frac{2}{25}\pi_G > \frac{1}{3}\pi_{\mathrm{var}}$.
4. Since $k < n$ and $n \ge 3$, $k\beta^2 = \frac{k}{1600 n^2} < \frac{1}{4800}$, so $\rho^2 + k\beta^2 < \frac{1201}{4800} < \frac{13}{50}$. Hence $\tilde{\pi}_G < \frac{13}{3} < 5$. Since $k \ge 2$, $\frac{k}{k - 1} \le 2$, so $\tilde{\pi}_{\mathrm{cap}} < 12 \cdot \frac{13}{50} = \frac{78}{25} < \frac{16}{5}$. Using $5 \le \frac{5}{3} n$,
   $$Z = \tilde{\pi}_G + n \tilde{\pi}_{\mathrm{cap}} + n < 5 + \frac{16}{5} n + n \le \frac{88}{15} n < 6 n.$$
   Therefore $\pi_{\mathrm{var}} = \frac{1}{Z} > \frac{1}{6 n}$ and $\Delta = \frac{\pi_{\mathrm{var}} \alpha \beta}{k} > \frac{1}{9600 n^2 k} > \frac{1}{9600 n^3}$.
5. By (1), $0 < \pi_G < 1$ and $0 < \pi_{\mathrm{var}} < 1$. Since $\alpha \beta = \frac{1}{1600 n} \le \frac{1}{4800}$ and $k \ge 2$, we have $0 < \Delta < \frac{1}{9600} < 1$ and $0 < T_{\mathrm{YES}} < \frac{4}{25} + \frac{1}{2400} < 1$. $\blacksquare$

### 4.2 Exchangeable Joint Law and Pairwise Marginals

Define the latent state space $\mathcal{T}$ of cardinality $3n + 1$:
$$\mathcal{T} := \{\theta_G\} \;\sqcup\; \{\theta_{\mathrm{cap}, u} : u \in V\} \;\sqcup\; \{\theta_{\mathrm{var}, v, \sigma} : v \in V, \, \sigma \in \{-1, +1\}\},$$
with state probabilities
$$\mu(\theta_G) := \pi_G, \qquad \mu(\theta_{\mathrm{cap}, u}) := \pi_{\mathrm{cap}}, \qquad \mu(\theta_{\mathrm{var}, v, \sigma}) := \frac{1}{2} \pi_{\mathrm{var}}.$$
By Lemma 5(1), $\sum_{\theta \in \mathcal{T}} \mu(\theta) = 1$.

For each state $\theta \in \mathcal{T}$ and source $i \in S$, define $q_i(\cdot \mid \theta) \in \mathbb{Q}_{\ge 0}^{\Omega}$ supported solely on the corresponding world's $2$-element sub-alphabet $\Omega_w = \{a_w, b_w\}$:

1. **Guard state $\theta_G$ (on $\Omega_G = \{a_G, b_G\}$):**
   $q_i(a_G \mid \theta_G) := 1 - \delta_i$ and $q_i(b_G \mid \theta_G) := \delta_i$, where
   $$\delta_0 := 0, \qquad \delta_v := \frac{2}{5} \;(v \in V), \qquad \delta_{p_u} := \frac{1}{10} \;(u \in V), \qquad \delta_e := \frac{1}{5} \;(e \in \overline{E}), \qquad \delta_{i^*} := \frac{1}{5}.$$

2. **Cap state $\theta_{\mathrm{cap}, u}$ for each $u \in V$ (on $\Omega_{\mathrm{cap}, u} = \{a_{\mathrm{cap}, u}, b_{\mathrm{cap}, u}\}$):**
   $q_i(a_{\mathrm{cap}, u} \mid \theta_{\mathrm{cap}, u}) := 1 - \gamma_i^{(u)}$ and $q_i(b_{\mathrm{cap}, u} \mid \theta_{\mathrm{cap}, u}) := \gamma_i^{(u)}$, where
   $$\gamma_i^{(u)} := \begin{cases} \frac{1}{3} & \text{if } i \in (V \setminus \{u\}) \cup \{p_u\}, \\ 0 & \text{otherwise.} \end{cases}$$

3. **Vertex state $\theta_{\mathrm{var}, v, \sigma}$ for each $v \in V, \sigma \in \{-1, +1\}$ (on $\Omega_{\mathrm{var}, v} = \{a_{\mathrm{var}, v}, b_{\mathrm{var}, v}\}$):**
   $q_i(a_{\mathrm{var}, v} \mid \theta_{\mathrm{var}, v, \sigma}) := \frac{1}{2} + \sigma \Delta_i^{(v)}$ and $q_i(b_{\mathrm{var}, v} \mid \theta_{\mathrm{var}, v, \sigma}) := \frac{1}{2} - \sigma \Delta_i^{(v)}$, where
   $$\Delta_0^{(v)} := 0, \quad \Delta_u^{(v)} := \begin{cases} \alpha & \text{if } u = v, \\ 0 & \text{if } u \in V \setminus \{v\}, \end{cases} \quad \Delta_{p_u}^{(v)} := \beta \;(u \in V), \quad \Delta_{i^*}^{(v)} := \beta, \quad \Delta_e^{(v)} := \begin{cases} \rho & \text{if } v \in e, \\ \beta & \text{if } v \notin e \end{cases} \;(e \in \overline{E}).$$

Since every $\delta_i, \gamma_i^{(u)} \in [0, 1]$ and every $\Delta_i^{(v)} \in [0, \frac{1}{2}]$, all $q_i(\cdot \mid \theta)$ are valid rational probability distributions on $\Omega$. Define $\mathbb{P}$ and $\{P_{ij}\}_{i, j \in S}$ via Lemma 2.

### Lemma 6 (Validity, Polynomial Size, and Bit Length)
The constructed marginals $\{P_{ij}\}_{i, j \in S}$ satisfy the exact exchangeable joint-law promise. Moreover, $\{P_{ij}\}_{i, j \in S}$ can be computed from $(G, k)$ in time $O(n^6 \log n)$ with total input bit length $L = O(n^6 \log n)$, and every entry of every $P_{ij}$ is a rational number in $[0, 1]$ whose denominator divides $14400 n^2 N_Z$ (for an explicit positive integer $N_Z < 14400 n^4$) and whose reduced numerator and denominator are strictly less than $3 \times 10^7 n^6$.

**Proof.** Validity of the exchangeable joint law $\mathbb{P}$ and pairwise marginals $P_{ij}$ is immediate from Lemma 2. For the bit-length bound, write $\rho^2 + k\beta^2 = \frac{400 n^2 + k}{1600 n^2}$ and multiply $\tilde{\pi}_G, \tilde{\pi}_{\mathrm{cap}}, \tilde{\pi}_{\mathrm{var}}$ by the positive integer $D_Z := 2400 n^2 (k - 1) < 2400 n^3$ to obtain positive integers
$$D_Z \tilde{\pi}_G = 25(k - 1)(400 n^2 + k), \qquad D_Z \tilde{\pi}_{\mathrm{cap}} = 9 k (400 n^2 + k), \qquad D_Z \tilde{\pi}_{\mathrm{var}} = 2400 n^2 (k - 1),$$
with weighted integer sum $N_Z := D_Z Z = D_Z \tilde{\pi}_G + n D_Z \tilde{\pi}_{\mathrm{cap}} + n D_Z \tilde{\pi}_{\mathrm{var}} < 6n \cdot 2400 n^3 = 14400 n^4$ by Lemma 5(4). Hence $\pi_G = (D_Z \tilde{\pi}_G)/N_Z$, $\pi_{\mathrm{cap}} = (D_Z \tilde{\pi}_{\mathrm{cap}})/N_Z$, and $\pi_{\mathrm{var}} = D_Z / N_Z$ each have denominator dividing $N_Z$.
- On $\Omega_G \times \Omega_G$, every $q_i(\omega \mid \theta_G)$ has denominator dividing $10$, so $P_{ij}(\omega, \omega')$ has denominator dividing $100 N_Z < 1.5 \times 10^6 n^4 < 3 \times 10^7 n^6$.
- On $\Omega_{\mathrm{cap}, u} \times \Omega_{\mathrm{cap}, u}$, every $q_i(\omega \mid \theta_{\mathrm{cap}, u})$ has denominator dividing $3$, so $P_{ij}(\omega, \omega')$ has denominator dividing $9 N_Z < 1.3 \times 10^5 n^4 < 3 \times 10^7 n^6$.
- On $\Omega_{\mathrm{var}, v} \times \Omega_{\mathrm{var}, v}$, $P_{ij}(\omega, \omega') = \pi_{\mathrm{var}}(\frac{1}{4} \pm \Delta_i^{(v)} \Delta_j^{(v)})$, and each $\Delta_i^{(v)} \in \{0, \frac{1}{40n}, \frac{1}{40}, \frac{1}{2}\}$ has denominator dividing $40n$, so $P_{ij}(\omega, \omega')$ has denominator dividing $1600 n^2 N_Z < 2.304 \times 10^7 n^6 < 3 \times 10^7 n^6$.
- For $\omega, \omega'$ in distinct sub-alphabets, $P_{ij}(\omega, \omega') = 0$.

Since each of $100$, $9$, and $1600 n^2$ divides $14400 n^2$, every entry of every $P_{ij}$ has denominator dividing $14400 n^2 N_Z$, and in reduced form lies in $[0, 1]$ with numerator and denominator strictly less than $3 \times 10^7 n^6$, requiring $O(\log n)$ bits. Since $(d + 1)^2 |\Omega|^2 = O(n^4 \cdot n^2) = O(n^6)$, the entire input is constructed in time and bit length $L = O(n^6 \log n)$. $\blacksquare$

---

## 5. Completeness (YES Case: $\omega(G) \ge k$)

### Proposition 7 (Completeness)
If $G$ contains a clique $K \subseteq V$ of size $|K| = k$, then there exists an **exactly admissible** rational design $(s^*, r^*)$ for $\mathcal{I}(G, k)$ with $s^* \in \{0, 1\}^{\Omega \times \Omega}$ such that $\Lambda(s^*, r^*) = T_{\mathrm{YES}}$. Consequently, $\Lambda^* \ge T_{\mathrm{YES}}$.

**Proof.** Define $s^* : \Omega \times \Omega \to \{0, 1\}$ to be block-diagonal across the $1 + 2n$ sub-alphabets $\Omega_w$ ($s^*(\omega, \omega') = 0$ across distinct sub-alphabets), with $2 \times 2$ diagonal blocks:
$$s^{*(G)} := I_2, \qquad s^{*(\mathrm{cap}, u)} := I_2 \;(\forall u \in V), \qquad s^{*(\mathrm{var}, v)} := \begin{cases} I_2 & \text{if } v \in K, \\ 0 & \text{if } v \in V \setminus K. \end{cases}$$
Define $r^* \in \Delta_C$ by $r^*_v := \frac{1}{k}$ for $v \in K$ and $r^*_i := 0$ for all $i \in C \setminus K$.

**1. Exact admissibility.** Clearly $s^*$ is symmetric with entries in $\{0, 1\} \subset [0, 1]$ and $r^* \in \Delta_C$. Since $s^*$ is a diagonal matrix with nonnegative entries, $s^* \succeq 0$. By Lemma 2(3), $A(s^*) \succeq 0$ holds exactly.

**2. Verification that $A(i, 0) - A(i, i) > 0$ (hence $c_i(s^*) = 0$) for every $i \in C$.**
Because the sub-alphabets $\Omega_w$ are pairwise disjoint, $A(s^*)$ decomposes additively across worlds:
$$A(s^*) = \pi_G A^{(G)}(s^{*(G)}) + \pi_{\mathrm{cap}} \sum_{u \in V} A^{(\mathrm{cap}, u)}(s^{*(\mathrm{cap}, u)}) + \pi_{\mathrm{var}} \sum_{v \in V} A^{(\mathrm{var}, v)}(s^{*(\mathrm{var}, v)}).$$
Here $x_G = 2$, $x_{\mathrm{cap}, u} = 2$ for all $u \in V$, and $x_v = 2 \cdot \mathbf{1}_{v \in K}$ for all $v \in V$. By Lemma 3(3) and Lemma 4(3):

- *Objective source $i^*$:* $\delta_{i^*} = \frac{1}{5}$, $\gamma_{i^*}^{(u)} = 0$, and $\Delta_{i^*}^{(v)} = \beta$, so by Lemma 5(2),
  $$A(i^*, 0) - A(i^*, i^*) = \frac{3}{25} \pi_G - 2 k \pi_{\mathrm{var}} \beta^2 = 2 \pi_{\mathrm{var}} \rho^2 = \frac{1}{2} \pi_{\mathrm{var}} > 0.$$
- *Non-edge source $e = \{a, b\} \in \overline{E}$:* Because $K$ is a clique and $\{a, b\} \notin E$, $|e \cap K| \in \{0, 1\}$. Using $\delta_e = \frac{1}{5}$, $\gamma_e^{(u)} = 0$, and Lemma 5(2) yields the exact identity
  $$A(e, 0) - A(e, e) = \frac{3}{25} \pi_G - 2|e \cap K|\pi_{\mathrm{var}}\rho^2 - 2(k - |e \cap K|)\pi_{\mathrm{var}}\beta^2 = 2(1 - |e \cap K|)\pi_{\mathrm{var}}\rho^2 + 2|e \cap K|\pi_{\mathrm{var}}\beta^2 > 0,$$
  which equals $2\pi_{\mathrm{var}}\rho^2 > 0$ when $|e \cap K| = 0$ and $2\pi_{\mathrm{var}}\beta^2 > 0$ when $|e \cap K| = 1$.
- *Cap source $p_u$ ($u \in V$):* $\delta_{p_u} = \frac{1}{10}$, $\gamma_{p_u}^{(u)} = \frac{1}{3}$ (and $0$ for $u' \neq u$), and $\Delta_{p_u}^{(v)} = \beta$, so by Lemma 5(3),
  $$A(p_u, 0) - A(p_u, p_u) = \frac{2}{25}\pi_G + \frac{1}{9}\pi_{\mathrm{cap}} - 2 k \pi_{\mathrm{var}}\beta^2 > \left(\frac{1}{3} - \frac{1}{800}\right)\pi_{\mathrm{var}} > 0.$$
- *Vertex source $v \in V$:* $\delta_v = \frac{2}{5}$, $\gamma_v^{(u)} = \frac{1}{3}$ for $u \neq v$, and $\Delta_v^{(v')} = \alpha \mathbf{1}_{v' = v}$, so by Lemma 5(3),
  $$A(v, 0) - A(v, v) = \frac{2}{25}\pi_G + (n - 1)\frac{1}{9}\pi_{\mathrm{cap}} - \pi_{\mathrm{var}} \alpha^2 x_v > \left(\frac{1}{3} - \frac{1}{800}\right)\pi_{\mathrm{var}} > 0.$$

Hence $c_i(s^*) = 0$ and $M_i(s^*, r^*) = (B(s^*) r^*)_i$ for every $i \in C$ by Lemma 1(2).

**3. Exact evaluation of $M_i(s^*, r^*)$ for every $i \in C$.**
Since $r^*_v = \frac{1}{k}\mathbf{1}_{v \in K}$ is supported on $K \subseteq V$, we have $D_{r^*} = \sum_{j \in C} r^*_j \delta_j = \frac{2}{5}$ and
$$y_v^* := \sum_{j \in C} r^*_j \Delta_j^{(v)} = \frac{\alpha}{k}\mathbf{1}_{v \in K}, \qquad \sum_{v \in V} x_v y_v^* = 2\alpha.$$
Applying Lemma 3(2) and Lemma 4(2) to each source class:
- *Objective source $i^*$:*
  $$M_{i^*}(s^*, r^*) = \pi_G \cdot \frac{1}{5} \cdot 2 \cdot \frac{2}{5} + \pi_{\mathrm{var}} \beta (2\alpha) = \frac{4}{25} \pi_G + 2 \pi_{\mathrm{var}} \alpha \beta = T_{\mathrm{YES}}.$$
- *Cap source $p_u$ ($u \in V$):* Since $r^*_u \le \frac{1}{k}$ and $r^*_{p_u} = 0$, $\sum_{j \in C} r^*_j \gamma_j^{(u)} = \frac{1}{3}(1 - r^*_u) \ge \frac{1}{3}(1 - \frac{1}{k})$. By Lemma 5(2),
  $$M_{p_u}(s^*, r^*) = \frac{2}{25}\pi_G + \frac{2}{9}\pi_{\mathrm{cap}}(1 - r^*_u) + 2\pi_{\mathrm{var}}\alpha\beta \ge \frac{2}{25}\pi_G + \frac{2}{9}\pi_{\mathrm{cap}}\left(1 - \frac{1}{k}\right) + 2\pi_{\mathrm{var}}\alpha\beta = T_{\mathrm{YES}}.$$
- *Non-edge source $e = \{a, b\} \in \overline{E}$:* Since $\rho > \beta$ and $x_a, y_a^*, x_b, y_b^* \ge 0$,
  $$M_e(s^*, r^*) = \frac{4}{25}\pi_G + 2\pi_{\mathrm{var}}\alpha\beta + \pi_{\mathrm{var}}(\rho - \beta)(x_a y_a^* + x_b y_b^*) \ge T_{\mathrm{YES}}.$$
- *Vertex source $v \in V$:* All cap-world and vertex-world contributions are nonnegative, and by Lemma 5(3), $\frac{4}{25}\pi_G > \frac{2}{3}\pi_{\mathrm{var}} > 2\pi_{\mathrm{var}}\alpha\beta$, so
  $$M_v(s^*, r^*) \ge \frac{8}{25}\pi_G = \frac{4}{25}\pi_G + \frac{4}{25}\pi_G > \frac{4}{25}\pi_G + 2\pi_{\mathrm{var}}\alpha\beta = T_{\mathrm{YES}}.$$

Therefore $\Lambda(s^*, r^*) = \min_{i \in C} M_i(s^*, r^*) = T_{\mathrm{YES}}$, proving $\Lambda^* \ge T_{\mathrm{YES}}$. $\blacksquare$

---

## 6. Soundness (NO Case: $\omega(G) \le k - 1$)

### Proposition 8 (Soundness)
Assume $G$ contains no clique of size $k$ (i.e., every clique $K \subseteq V$ has $|K| < k$). Then for **every** symmetric score $s : \Omega \times \Omega \to [0, 1]$ and **every** distribution $r \in \Delta_C$ (even without assuming $A(s) \succeq 0$),
$$\Lambda(s, r) \le T_{\mathrm{YES}} - \frac{1}{4}\Delta.$$
In particular, $\Lambda^* \le T_{\mathrm{YES}} - \frac{1}{4}\Delta$.

**Proof.** Suppose for contradiction that there exist a symmetric score $s : \Omega \times \Omega \to [0, 1]$ and a distribution $r \in \Delta_C$ such that
$$\Lambda(s, r) > T_{\mathrm{YES}} - \frac{1}{4}\Delta. \tag{0}$$
For each world $w$, let $s^{(w)} = \begin{pmatrix} \alpha_w & \gamma_w \\ \gamma_w & \beta_w \end{pmatrix} \in [0, 1]^{2 \times 2}$ be the restriction of $s$ to $\Omega_w \times \Omega_w$, and let $x_w := \alpha_w - 2\gamma_w + \beta_w \in [-2, 2]$. Write $x_v := x_{\mathrm{var}, v}$ for $v \in V$. (Cross-world entries of $s$ multiply $0$ in every $P_{ij}$.)

Set
$$p_V := \sum_{v \in V} r_v \in [0, 1], \qquad D_r := \sum_{j \in C} r_j \delta_j, \qquad y_v := \sum_{j \in C} r_j \Delta_j^{(v)} \ge 0 \quad (v \in V).$$
Two global bounds hold for every $(s, r)$:
- Because $\delta_v = \frac{2}{5}$ for $v \in V$ and $\delta_j \in \{\frac{1}{10}, \frac{1}{5}\}$ for $j \in C \setminus V$,
  $$\frac{1}{10} \le D_r \le \frac{2}{5} p_V + \frac{1}{5}(1 - p_V) = \frac{2}{5} - \frac{1}{5}(1 - p_V). \tag{1}$$
- Splitting $y_v = \alpha r_v + y_v^{\mathrm{ext}}$ with
  $$y_v^{\mathrm{ext}} := \rho \sum_{e \in \overline{E} : v \in e} r_e + \beta \left(r_{i^*} + \sum_{u \in V} r_{p_u} + \sum_{e \in \overline{E} : v \notin e} r_e\right) \ge 0,$$
  double-counting $\sum_{v \in V} \sum_{e \ni v} r_e = 2\sum_{e \in \overline{E}} r_e \le 2(1 - p_V)$ gives $\sum_{v \in V} y_v^{\mathrm{ext}} \le (2\rho + n\beta)(1 - p_V)$. Since $|x_v| \le 2$ and $4\rho + 2n\beta = \frac{41}{20}$,
  $$\sum_{v \in V} x_v y_v \le \alpha \sum_{v \in V} r_v x_v + \frac{41}{20}(1 - p_V). \tag{2}$$

We now deduce four successive inequalities from rows $i^*$, $p_u$, and $e \in \overline{E}$.

#### Step A: Bounding $M_{i^*}(s, r)$ and $1 - p_V$
By Lemma 1(1), $M_{i^*}(s, r) \le (B r)_{i^*}$. Using Lemmas 3(2) and 4(2) with $\gamma_{i^*}^{(u)} = 0$, $x_G \le 2$, $D_r > 0$, (1), and (2):
$$M_{i^*}(s, r) \le \frac{4}{25}\pi_G - \frac{2}{25}\pi_G(1 - p_V) + \pi_{\mathrm{var}}\alpha\beta \sum_{v \in V} r_v x_v + \frac{41}{20}\pi_{\mathrm{var}}\beta(1 - p_V).$$
By Lemma 5(3) and $n \ge 3$, $\frac{2}{25}\pi_G - \frac{41}{20}\pi_{\mathrm{var}}\beta > (\frac{1}{3} - \frac{41}{2400})\pi_{\mathrm{var}} > \frac{1}{4}\pi_{\mathrm{var}}$, hence
$$M_{i^*}(s, r) \le \frac{4}{25}\pi_G + \pi_{\mathrm{var}}\alpha\beta \sum_{v \in V} r_v x_v - \frac{1}{4}\pi_{\mathrm{var}}(1 - p_V). \tag{3}$$
Since $\sum_{v \in V} r_v x_v \le 2 p_V \le 2$, the first two terms are at most $T_{\mathrm{YES}}$. Combining (0) with (3) gives
$$1 - p_V < \frac{\Delta}{\pi_{\mathrm{var}}} = \frac{\alpha \beta}{k}. \tag{4}$$

#### Step B: Bounding $r_u - \frac{1}{k}$ for every $u \in V$
Fix $u \in V$. By Lemma 1(1), $M_{p_u}(s, r) \le (B r)_{p_u}$, which we bound world by world:
- *Guard world:* $\pi_G \cdot \frac{1}{10} x_G D_r \le \frac{2}{25}\pi_G$.
- *Cap worlds:* Only $u' = u$ contributes, with $0 \le \sum_{j \in C} r_j \gamma_j^{(u)} \le \frac{1}{3}(1 - r_u)$. By $x_{\mathrm{cap}, u} \le 2$ and Lemma 5(2),
  $$\pi_{\mathrm{cap}}(B^{(\mathrm{cap}, u)} r)_{p_u} \le \frac{2}{9}\pi_{\mathrm{cap}}(1 - r_u) = \frac{2}{25}\pi_G - \frac{2}{9}\pi_{\mathrm{cap}}\left(r_u - \frac{1}{k}\right).$$
- *Vertex worlds:* Using (2), $\sum_{v \in V} r_v x_v \le 2$, (4), and $\frac{41}{20}\beta \le \frac{41}{2400} < \frac{1}{4}$,
  $$\pi_{\mathrm{var}}\beta \sum_{v \in V} x_v y_v \le 2\pi_{\mathrm{var}}\alpha\beta + \frac{41}{20}\pi_{\mathrm{var}}\beta (1 - p_V) < 2\pi_{\mathrm{var}}\alpha\beta + \frac{1}{4}\Delta. \tag{5}$$

Summing these bounds and applying (0) gives $\frac{2}{9}\pi_{\mathrm{cap}}(r_u - \frac{1}{k}) < \frac{1}{2}\Delta$. Since $\frac{2}{9}\pi_{\mathrm{cap}} > \frac{1}{3}\pi_{\mathrm{var}}$ by Lemma 5(3), every $u \in V$ satisfies
$$r_u < \frac{1}{k} + \frac{3\alpha\beta}{2 k}. \tag{6}$$
Consequently, for $n \ge 3$ and $2 \le k \le n - 1$,
$$(k - 1)\frac{3\alpha\beta}{2 k} < \frac{3}{3200 k} < \frac{1}{10 k}, \qquad \text{and} \qquad r_u < \frac{11}{10 k}. \tag{7}$$

#### Step C: Bounding $x_a + x_b$ for every non-edge $e = \{a, b\} \in \overline{E}$
Fix $e = \{a, b\} \in \overline{E}$. By Lemma 1(1), $M_e(s, r) \le (B r)_e + (A(e, 0) - A(e, e))$.
- *Guard world:* Since $\delta_e = \frac{1}{5}$ and $\max_{j \in C} \delta_j = \frac{2}{5}$, Lemma 3(4) and Lemma 5(2) give
  $$\pi_G\Bigl((B^{(G)} r)_e + A^{(G)}(e, 0) - A^{(G)}(e, e)\Bigr) \le \frac{7}{25}\pi_G = \frac{4}{25}\pi_G + 2\pi_{\mathrm{var}}(\rho^2 + k\beta^2).$$
- *Cap worlds:* $\gamma_e^{(u)} = 0$ for all $u \in V$, so every cap world contributes $0$.
- *Vertex worlds:* By Lemma 4(2)–(3),
  $$\pi_{\mathrm{var}} \sum_{v \in V} (B^{(\mathrm{var}, v)} r)_e = \pi_{\mathrm{var}}\beta \sum_{v \in V} x_v y_v + \pi_{\mathrm{var}}(\rho - \beta)(x_a y_a + x_b y_b),$$
  $$\pi_{\mathrm{var}} \sum_{v \in V} \bigl(A^{(\mathrm{var}, v)}(e, 0) - A^{(\mathrm{var}, v)}(e, e)\bigr) = -\pi_{\mathrm{var}}\rho^2(x_a + x_b) - \pi_{\mathrm{var}}\beta^2 \sum_{v \in V \setminus \{a, b\}} x_v.$$
  The first term is bounded by (5). Since $y_u^{\mathrm{ext}} \le \rho(1 - p_V)$, bounds (4) and (7) give
  $$y_a \le \alpha r_a + \rho(1 - p_V) < \frac{11\alpha}{10 k} + \frac{\alpha\beta}{2 k} < \frac{3\alpha}{2 k}$$
  (and identically for $y_b$). Using $|x_a|, |x_b| \le 2$, $0 < \rho - \beta < \frac{1}{2}$, and $k \ge 2$ yields $\pi_{\mathrm{var}}(\rho - \beta)(x_a y_a + x_b y_b) < \frac{3\alpha}{2}\pi_{\mathrm{var}}$. Also $-\pi_{\mathrm{var}}\beta^2 \sum_{v \in V \setminus \{a, b\}} x_v \le 2 n \pi_{\mathrm{var}}\beta^2$.

Combining all three contributions with (0):
$$T_{\mathrm{YES}} - \frac{1}{4}\Delta < M_e(s, r) < T_{\mathrm{YES}} + \frac{1}{4}\Delta + \pi_{\mathrm{var}}\left[\rho^2(2 - x_a - x_b) + 2(k + n)\beta^2 + \frac{3\alpha}{2}\right].$$
Subtracting $T_{\mathrm{YES}}$ and dividing by $\pi_{\mathrm{var}}\rho^2 = \frac{1}{4}\pi_{\mathrm{var}}$ gives
$$x_a + x_b - 2 < 4\left(\frac{\Delta}{2\pi_{\mathrm{var}}} + 2(k + n)\beta^2 + \frac{3\alpha}{2}\right) < 4\left(\frac{1}{1000} + \frac{1}{1000} + \frac{3}{80}\right) = 4 \cdot \frac{395}{10000} < \frac{1}{5},$$
and hence
$$x_a + x_b < \frac{11}{5} \qquad \text{for every } \{a, b\} \in \overline{E}. \tag{8}$$

#### Step D: Contradiction via the Clique Bound
Let $S := \{v \in V : x_v \ge \frac{11}{10}\}$. For any distinct $a, b \in S$, $x_a + x_b \ge \frac{11}{5}$, so $\{a, b\} \in E$ by (8). Thus $S$ is a clique in $G$, so $|S| \le k - 1$ by hypothesis. By (6) and (7),
$$\sum_{v \in S} r_v \le (k - 1)\left(\frac{1}{k} + \frac{3\alpha\beta}{2 k}\right) \le 1 - \frac{9}{10 k}.$$
Because $x_v \le 2$ on $S$, $x_v < \frac{11}{10}$ on $V \setminus S$, and $\sum_{v \in V} r_v = p_V \le 1$,
$$\sum_{v \in V} r_v x_v \le 2 \sum_{v \in S} r_v + \frac{11}{10}\left(1 - \sum_{v \in S} r_v\right) = \frac{11}{10} + \frac{9}{10}\sum_{v \in S} r_v \le 2 - \frac{81}{100 k}.$$
Substituting into (3) and dropping $-\frac{1}{4}\pi_{\mathrm{var}}(1 - p_V) \le 0$ yields
$$M_{i^*}(s, r) \le \frac{4}{25}\pi_G + \pi_{\mathrm{var}}\alpha\beta\left(2 - \frac{81}{100 k}\right) = T_{\mathrm{YES}} - \frac{81}{100}\Delta < T_{\mathrm{YES}} - \frac{1}{4}\Delta,$$
contradicting (0). $\blacksquare$

---

## 7. Complexity-Theoretic Disproof (Assuming $\mathrm{P} \neq \mathrm{NP}$)

### Lemma 9 (Lipschitz Continuity of $\Lambda$)
Let $\{P_{ij}\}_{i, j \in S}$ be probability distributions on $\Omega \times \Omega$, let $(s, r)$ be any design with $s \in [0, 1]^{\Omega \times \Omega}$ and $r \in \Delta_C$, and let $\tilde{s} \in \mathbb{R}^{\Omega \times \Omega}$, $\tilde{r} \in \mathbb{R}^C$ satisfy
$$\max_{\omega, \omega' \in \Omega} |\tilde{s}(\omega, \omega') - s(\omega, \omega')| \le \eta \qquad \text{and} \qquad \max_{k \in C} |\tilde{r}_k - r_k| \le \eta$$
for some $\eta \in [0, 1]$. Define $\tilde{A}(i, j) := \langle P_{ij}, \tilde{s} \rangle$, $\tilde{A}(i, \tilde{r}) := \sum_{k \in C} \tilde{r}_k \tilde{A}(i, k)$, and
$$\tilde{\Lambda}(\tilde{s}, \tilde{r}) := \min_{i \in C} \Bigl(\tilde{A}(0, 0) - \tilde{A}(0, \tilde{r}) + \tilde{A}(i, \tilde{r}) - \max\{\tilde{A}(i, 0), \tilde{A}(i, i)\}\Bigr).$$
Then $|\tilde{\Lambda}(\tilde{s}, \tilde{r}) - \Lambda(s, r)| \le 4(d + 1)\eta$.

**Proof.** For every $(i, j) \in S \times S$, $|\tilde{A}(i, j) - A(i, j)| \le \eta$ since $P_{ij}$ is a probability distribution, and $|\tilde{A}(i, j)| \le 1 + \eta \le 2$ since $A(i, j) \in [0, 1]$. For every $i \in S$, using $r \in \Delta_C$,
$$|\tilde{A}(i, \tilde{r}) - A(i, r)| \le \sum_{k \in C} |\tilde{r}_k - r_k| \cdot |\tilde{A}(i, k)| + \sum_{k \in C} r_k |\tilde{A}(i, k) - A(i, k)| \le (2d + 1)\eta.$$
Moreover $|\max\{\tilde{A}(i, 0), \tilde{A}(i, i)\} - \max\{A(i, 0), A(i, i)\}| \le \eta$. By the triangle inequality, each margin changes by at most $\eta + (2d + 1)\eta + (2d + 1)\eta + \eta = 4(d + 1)\eta$, and taking the minimum over $i \in C$ preserves this bound. $\blacksquare$

---

### Lemma 10 (Polynomial-Time Dyadic Approximation of Real Algebraic Entries)
Suppose $\xi \in [0, 1]$ is given either as a rational number or as a real algebraic number encoded by a nonzero integer polynomial $p(t) \in \mathbb{Z}[t]$ in standard dense coefficient representation and a rational isolating interval $I$ with endpoints $a \le b$ ($a, b \in \mathbb{Q}$) — of any type $[a, b], (a, b), (a, b], [a, b)$ — containing $\xi$ as the unique real root of $p$ in $I$. Let $B$ be the bit length of this encoding (so $\deg(p) \le B$ and $\|p\|_\infty \le 2^B$). Then for any rational $\eta \in (0, 1)$ with bit length $\mathrm{bitlen}(\eta)$, letting $T := \lceil \log_2 \lceil 1/\eta \rceil \rceil + 1$, one can compute a dyadic rational $\tilde{\xi} = m / 2^T \in [0, 1]$ ($m \in \mathbb{Z}$, $0 \le m \le 2^T$) satisfying $0 \le \xi - \tilde{\xi} \le \eta$ and $2^T < 4/\eta$ in time $\mathrm{poly}\bigl(B, \mathrm{bitlen}(\eta), \log(1/\eta)\bigr)$.

**Proof.** Compute $T := \lceil \log_2 \lceil 1/\eta \rceil \rceil + 1 \ge 2$ in time $O(\mathrm{bitlen}(\eta))$; by construction $2^{-(T-1)} \le \eta$ and $2^T < 4/\eta$. If $\xi = u/v \in \mathbb{Q} \cap [0, 1]$, set $m := \lfloor 2^T u / v \rfloor$ and return $\tilde{\xi} := m / 2^T \in [0, 1]$, satisfying $0 \le \xi - \tilde{\xi} < 2^{-T} < \eta$. Otherwise:
1. Compute the primitive square-free part $q(t) := \mathrm{pp}\bigl(p(t)/\gcd(p(t), p'(t))\bigr) \in \mathbb{Z}[t]$ via Collins' subresultant polynomial GCD algorithm in time $\mathrm{poly}(B)$. By the Landau–Mignotte factor bound, every divisor $f \in \mathbb{Z}[t]$ of $p$ satisfies $\|f\|_\infty \le 2^{\deg(f)} \|p\|_2 \le 2^B \sqrt{B + 1}\, 2^B$, so $q$ has dense bit length $\mathrm{poly}(B)$, the exact same real roots as $p$, and only simple real roots.
2. Remove excluded endpoint roots: if $a \notin I$ and $q(a) = 0$, write $a = u_a/v_a$ in lowest terms ($v_a > 0$) and divide $q(t)$ by $v_a t - u_a$ in $\mathbb{Z}[t]$ (exact by Gauss's lemma); similarly for $b$ if $b \notin I$ and the resulting polynomial vanishes at $b$. The resulting square-free primitive integer polynomial $\tilde{q}(t) \in \mathbb{Z}[t]$ divides $p$ (so $\mathrm{bitlen}(\tilde{q}) = \mathrm{poly}(B)$), has no root at any excluded endpoint of $I$, and has $\xi$ as its unique real root in the closed interval $[a, b]$.
3. Clamp to $[0, 1]$: set $a_0 := \max(a, 0)$ and $b_0 := \min(b, 1)$. Then $\xi \in [a_0, b_0] \subseteq [0, 1]$, $b_0 - a_0 \le 1$, and $\xi$ is the unique real root of $\tilde{q}$ in $[a_0, b_0]$.
4. Check endpoints: if $\tilde{q}(a_0) = 0$ (resp. $\tilde{q}(b_0) = 0$), then $\xi = a_0$ (resp. $\xi = b_0$) and we return $\lfloor 2^T a_0 \rfloor / 2^T$ (resp. $\lfloor 2^T b_0 \rfloor / 2^T$). Otherwise $\xi \in (a_0, b_0)$ is a simple unique root of $\tilde{q}$ in $[a_0, b_0]$, so by the Intermediate Value Theorem $\tilde{q}(a_0)\tilde{q}(b_0) < 0$.
5. Run $T$ bisection steps ($t = 0, \dots, T - 1$): set $m_t := (a_t + b_t)/2$; if $\tilde{q}(m_t) = 0$, collapse to $[m_t, m_t]$; else take $[a_t, m_t]$ if $\tilde{q}(a_t)\tilde{q}(m_t) < 0$ and $[m_t, b_t]$ otherwise. After $T$ steps, $\xi \in [a_T, b_T] \subseteq [0, 1]$ with $b_T - a_T \le (b_0 - a_0) 2^{-T} \le 2^{-T}$. Returning $\tilde{\xi} := \lfloor 2^T a_T \rfloor / 2^T \in [0, 1]$ satisfies
   $$0 \le \xi - \tilde{\xi} = (\xi - a_T) + (a_T - \tilde{\xi}) \le 2^{-T} + 2^{-T} = 2^{-(T-1)} \le \eta.$$

For every $t$, the denominators of $a_t, b_t$ divide $2^t \cdot \mathrm{lcm}(\mathrm{denom}(a_0), \mathrm{denom}(b_0))$, which has bit length $O(B + T) = O(B + \log(1/\eta))$. Hence all $T = O(\log(1/\eta))$ exact integer evaluations take time $\mathrm{poly}\bigl(B, \mathrm{bitlen}(\eta), \log(1/\eta)\bigr)$. $\blacksquare$

---

### Theorem 11 (Main Disproof Theorem)
Suppose there exists a deterministic algorithm $\mathcal{A}$ that, on every valid exchangeable rational instance $\{P_{ij}\}_{i, j \in S}$ (of bit length $L$) and every rational $\varepsilon \in (0, 1)$, returns an exactly admissible design $(s, r)$ (encoded by rationals or real algebraic numbers via dense integer polynomials and rational isolating intervals) satisfying $\Lambda(s, r) \ge \Lambda^* - \varepsilon$ in time $\mathrm{poly}(L, 1/\varepsilon)$ (with output length counted toward the time bound). Then $\mathrm{P} = \mathrm{NP}$. (By the same reduction, no bounded-error randomized $\mathrm{poly}(L, 1/\varepsilon)$-time algorithm exists unless $\mathrm{NP} \subseteq \mathrm{BPP}$.)

**Proof.** We decide $\mathrm{CLIQUE}$ on graphs $(G, k)$ with $n = |V(G)| \ge 3$ and $2 \le k \le n - 1$ in polynomial time:
1. Construct the rational instance $\mathcal{I}(G, k) = \{P_{ij}\}_{i, j \in S}$ of Section 4 in time $O(n^6 \log n)$ (Lemma 6, bit length $L = O(n^6 \log n)$).
2. Compute the exact rational parameters
   $$\varepsilon_0 := \frac{\Delta}{8} \in (0, 1) \cap \mathbb{Q}, \qquad \tau := T_{\mathrm{YES}} - \frac{3}{2}\varepsilon_0 = T_{\mathrm{YES}} - \frac{3}{16}\Delta \in \mathbb{Q}, \qquad \eta := \frac{\varepsilon_0}{16(d + 1)} \in (0, 1) \cap \mathbb{Q}.$$
   By Lemma 6, $\pi_{\mathrm{var}} = D_Z / N_Z$ and $\pi_G = (D_Z \tilde{\pi}_G)/N_Z$ with $D_Z < 2400 n^3$, $D_Z \tilde{\pi}_G < 1.1 \times 10^4 n^3$, and $N_Z < 14400 n^4$, so $\varepsilon_0, \tau, \eta$ have $O(\log n)$-bit numerators and denominators and are computed in $O(\log^2 n)$ time. By Lemma 5(4) and $d \le (n^2 + 3n + 2)/2$,
   $$\frac{1}{\varepsilon_0} = \frac{8}{\Delta} < 76800 n^3, \qquad \frac{1}{\eta} = \frac{16(d + 1)}{\varepsilon_0} < 2 \times 10^6 n^5.$$
3. Run $\mathcal{A}$ on $(\mathcal{I}(G, k), \varepsilon_0)$. Since $L = O(n^6 \log n)$ and $1/\varepsilon_0 = O(n^3)$, $\mathcal{A}$ runs in $\mathrm{poly}(n)$ time and outputs an exactly admissible $(s, r)$ with $\Lambda(s, r) \ge \Lambda^* - \varepsilon_0$ and encoding length $B_{\mathrm{out}} = \mathrm{poly}(n)$.
4. Apply Lemma 10 to each of the $|\Omega|^2 + d = O(n^2)$ entries of $(s, r)$ at precision $\eta$, with $T = \lceil \log_2 \lceil 1/\eta \rceil \rceil + 1 = O(\log n)$. This produces dyadic rationals $(\tilde{s}, \tilde{r}) \in [0, 1]^{\Omega \times \Omega} \times [0, 1]^C$ with common denominator $2^T < 4/\eta < 8 \times 10^6 n^5$, $\sum_{k \in C} \tilde{r}_k \le \sum_{k \in C} r_k = 1$, and entrywise errors $|\tilde{s}(\omega, \omega') - s(\omega, \omega')| \le \eta$ and $|\tilde{r}_k - r_k| \le \eta$, in $\mathrm{poly}(n)$ time.
5. Compute $\tilde{\Lambda}(\tilde{s}, \tilde{r}) \in \mathbb{Q}$ exactly and output **YES** if $\tilde{\Lambda}(\tilde{s}, \tilde{r}) \ge \tau$, else **NO**. Since every entry of every $P_{ij}$ has denominator dividing $14400 n^2 N_Z$ (Lemma 6) and every entry of $(\tilde{s}, \tilde{r})$ lies in $[0, 1]$ with denominator dividing $2^T$ (and $\sum_{k \in C} \tilde{r}_k \le 1$), every intermediate value $\tilde{A}(i, j), \tilde{A}(i, \tilde{r}) \in [0, 1]$ and $\tilde{M}_i, \tilde{\Lambda}(\tilde{s}, \tilde{r}) \in [-4, 4]$ has denominator dividing $14400 n^2 N_Z \cdot 2^{2T} = O(n^{16})$ (bit length $O(\log n)$). Thus Step 5 runs in $O(n^6 \log^2 n) = \mathrm{poly}(n)$ time.

**Correctness.** By Lemma 9, $|\tilde{\Lambda}(\tilde{s}, \tilde{r}) - \Lambda(s, r)| \le 4(d + 1)\eta = \frac{1}{4}\varepsilon_0$.
- If $\omega(G) \ge k$, then Proposition 7 gives $\Lambda^* \ge T_{\mathrm{YES}}$, hence
  $$\tilde{\Lambda}(\tilde{s}, \tilde{r}) \ge \Lambda(s, r) - \frac{1}{4}\varepsilon_0 \ge T_{\mathrm{YES}} - \frac{5}{4}\varepsilon_0 > T_{\mathrm{YES}} - \frac{3}{2}\varepsilon_0 = \tau,$$
  so the algorithm outputs **YES**.
- If $\omega(G) \le k - 1$, then Proposition 8 gives $\Lambda^* \le T_{\mathrm{YES}} - \frac{1}{4}\Delta = T_{\mathrm{YES}} - 2\varepsilon_0$, hence
  $$\tilde{\Lambda}(\tilde{s}, \tilde{r}) \le \Lambda(s, r) + \frac{1}{4}\varepsilon_0 \le T_{\mathrm{YES}} - \frac{7}{4}\varepsilon_0 < T_{\mathrm{YES}} - \frac{3}{2}\varepsilon_0 = \tau,$$
  so the algorithm outputs **NO**.

Thus $\mathrm{CLIQUE} \in \mathrm{P}$, implying $\mathrm{P} = \mathrm{NP}$. $\blacksquare$

---

## 8. Structural Remark: Why a $1/\mathrm{poly}(L)$ Gap Is Natural

For any admissible design $(s^*, r^*)$, every entry $A(s^*)_{ij}$ lies in $[0, 1]$, so $A(i, k) - A(0, k) \in [-1, 1]$ for all $i, k \in C$. By Maurey's empirical method (Hoeffding's inequality plus a union bound over the $d$ cheap sources $i \in C$), drawing $T = \lceil 2\varepsilon^{-2} \ln(d + 1) \rceil$ i.i.d. samples $k_1, \dots, k_T \sim r^*$ produces an empirical $T$-uniform audit $\hat{r} = \frac{1}{T}\sum_{t=1}^T e_{k_t} \in \Delta_C$ satisfying $\Lambda(s^*, \hat{r}) \ge \Lambda(s^*, r^*) - \varepsilon$ with positive probability. Since fixing $\hat{r}$ reduces optimization over $s$ to a semidefinite program, enumerating the $\binom{d + T - 1}{T} = d^{O((\log d)/\varepsilon^2)}$ candidate $T$-uniform audits places constant-$\varepsilon$ value approximation inside quasipolynomial time (up to standard SDP approximation). Consequently, constant-$\varepsilon$ NP-hardness would contradict the Exponential Time Hypothesis, whereas the $1/\mathrm{poly}(L)$ additive gap established in Propositions 7–8 cleanly rules out any $\mathrm{poly}(L, 1/\varepsilon)$-time algorithm under $\mathrm{P} \neq \mathrm{NP}$.

---

## 9. Formal Machine Verification Note

The standalone Lean 4.24.0 + Mathlib formalization `Solution.lean` (`4,780` lines, `249,279` bytes, SHA-256 `7dc26c222840892891263e387573d626ba006bede5813f8ec98b146b205d5b4e`) compiles with zero errors and zero warnings under `lean --trust=0 -M3600 -j2 -DwarningAsError=true Solution.lean` using only the three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`). It exports five certified theorems in `FrontierRL.PeerAudit583.Certificate`:

1. `checkedModelAndWorldLemmas`: exact peer-audit model and Lemmas 1–4.
2. `checkedReductionInstanceAndBounds`: reduction instance $\mathcal{I}(G, k)$, sizes, Lemma 5, and Lemma 6 (exchangeable promise and rational denominator/numerator bounds).
3. `checkedCompletenessYes`: Proposition 7 (YES completeness with explicit $\{0, 1\}$-diagonal score $s^*$ satisfying $A(s^*) \succeq 0$ and $\Lambda(s^*, r^*) = T_{\mathrm{YES}}$).
4. `checkedSoundnessNo`: Proposition 8 (NO soundness $\Lambda(s, r) \le T_{\mathrm{YES}} - \frac{1}{4}\Delta$ over all symmetric $s \in [0, 1]^{\Omega \times \Omega}$ and $r \in \Delta_C$, without assuming $A(s) \succeq 0$).
5. `checkedLipschitzDyadicAndCliqueReduction`: Lemma 9, Lemma 10 (rational and real-algebraic dyadic approximation across all four interval types), Theorem 11 parameter bounds, Step 5 rational evaluation range/denominator bounds, and the exact $\mathrm{CLIQUE}$ decision equivalence (`HasClique G k ↔ tauQ n k ≤ LambdaQ (redMarginals G k) sQ rQ`).

Standard Turing-machine/RAM runtime accounting (construction time $O(n^6 \log n)$, Collins' subresultant polynomial GCD with the Landau–Mignotte bit-length bound in $\mathbb{Z}[t]$, Step 5 arithmetic complexity, and NP-completeness of $\mathrm{CLIQUE}$ on $n \ge 3, 2 \le k \le n - 1$) is proved in Sections 4 and 7 above, with every quantitative size, denominator, precision, and decision-separation bound verified in `Solution.lean`.

---

## References

- Yiling Chen and Fang-Yi Yu (2024). *Optimal Scoring Rule Design under Partial Knowledge*. WINE 2024; `arXiv:2107.07420v3`.
- Richard M. Karp (1972). *Reducibility among Combinatorial Problems*. In *Complexity of Computer Computations*, pp. 85–103.
- Fang-Yi Yu and Yuang Zhang (2026). *Speakeasy: Auditing Cheap Signals in Peer Prediction*. NeurIPS 2026; `arXiv:2612.31719v1`.
- Yichi Zhang, Jinlong Pang, Zhaowei Zhu, and Yang Liu (2025). *Evaluating LLM-Contaminated Crowdsourcing Data Without Ground Truth*. NeurIPS 2025.
