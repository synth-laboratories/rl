# Necessary and Sufficient Geometric Conditions for Benign vs. Harmful Sample Replay in Continual Linear Regression

*Resolution of FrontierRL open question `FRL-812` (Mahdaviyeh, Lucas, Ren, Tolias, Zemel, & Pitassi, CoLLAs 2025, `arXiv:2506.04377v1`, Sec. 3.3 p. 6 & Sec. 6 p. 9). Human technical review is pending; no priority claim is made.*

---

## Abstract

Mahdaviyeh et al. (CoLLAs 2025) proved that in noiseless, jointly realizable, overparameterized continual linear regression, sample replay can provably increase forgetting—both adversarially (Theorem 3.2) and under uniformly random sample replay (Theorems 3.5 and C.1). Conversely, they established a single sufficient condition for benign replay at $T = 2$ under isotropic targets $w^\star \sim \mathcal{N}(0, I_d)$ (Proposition 3.6): $\|P_2 P_1\|_{\mathrm{op}} \le \frac{\sqrt{2}}{2}$.

We characterize the sharp benign-versus-harmful replay boundary across isotropic, pointwise ($w^\star$-uniform), worst-case ($F_{\max}$), and random replay regimes for $T = 2$, and extend the operator theory to arbitrary horizons $T \ge 3$ and empirical Gram-matrix forgetting $F_S(w_T)$. Using Halmos's Two-Projections Theorem, Cauchy interlacing, constructive 2D spectral pairings, Sherman–Morrison/Beta distributional analysis, and a general bilinear trace reduction, we establish eight sharp theorems:

| Regime | Main Result | Exact Criterion / Guarantee | Relation to Mahdaviyeh et al. (2025) |
| :--- | :--- | :--- | :--- |
| **$T=2$, isotropic $w^\star \sim \mathcal{N}(0, I_d)$, all replay $R \subseteq V_1$** | **Theorem 1** | Universal benignness (all ranks $m$ $\iff$ rank 1) **iff** $k \le 1$ or $\theta_{\max} - \theta_{\min} \le \frac{\pi}{4}$ on $H = P_2(V_1)$. Exact $\max_{\dim=m}\Delta\bar{F}$ closed form. | Identifies **3 gaps** in Prop. 3.6 ($M_{11}$, all-small-angle, tight-straddling). Proves refined Prop. 3.6 is N&S **iff** $V_1 \cap V_2^\perp \neq \{0\}$. |
| **$T=2$, optimal rank-$m$ coreset** | **Theorem 2** | Invariant principal-vector coreset (top $m$ values of $\sin^2(2\theta_i)$) is **globally optimal** over $\mathrm{Gr}(m, H)$ and **pointwise benign** $\forall w^\star$. | Guaranteed $\Delta\bar{F} \le 0$ even when $\|P_2 P_1\|_{\mathrm{op}} > \frac{\sqrt{2}}{2}$. |
| **$T=2$, pointwise $\forall w^\star \in \mathbb{R}^d$** | **Theorem 3A** | Universal benignness **iff** $r=0$, or ($d_{01}=0$ and isoclinic $\theta_1 = \dots = \theta_r$), or ($d_{01}\ge 1$ and $\theta_1 = \dots = \theta_r \ge \frac{\pi}{4}$). | **Prop. 3.6 fails pointwise**: explicit counterexample at $\theta_1 = 60^\circ, \theta_2 = 70^\circ$ ($\|P_2 P_1\|_{\mathrm{op}} = 0.5$). |
| **$T=2$, worst-case $F_{\max} = \sup_{\|w^\star\|\le 1} F$** | **Theorem 3B** | Universal benignness **iff** $\frac{1}{2} \notin (\lambda_{\min}(A_0), \lambda_{\max}(A_0)) \setminus \mathrm{spec}(A_0)$ (i.e., $k = 0$, $\theta_1 \ge \frac{\pi}{4}$, $\theta_k \le \frac{\pi}{4}$, or $\frac{\pi}{4} \in \{\theta_i\}$). | Strictly incomparable with isotropic benignness; both strictly weaker than Thm. 3A. |
| **$T=2$, Haar-random replay of size $m$** | **Theorem 4A** | $\mathbb{E}_{U \sim \mathrm{Haar}}[\Delta\bar{F}(U)] = m\big[\frac{k(k-m)}{(k-1)(k+2)} V_\lambda - \frac{1}{k}\bar{F}\big]$ (exact concave parabola in $m$). | Explains the exact non-monotonic hump in Fig. 1b and gives exact benign threshold in $m$. |
| **$T=2$, true Gaussian Task-1 replay** | **Theorems 4B & 4C** | Exact $k=2$ closed form; exact Beta–Sherman–Morrison spike law $Y \stackrel{d}{=} \frac{\epsilon^2 B}{1-(1-\epsilon^2)B}$ for **all** $d \ge 3$ and **all** $1 \le m \le d-2$. | Sharpens Thm. C.1 to exact threshold $\theta_1 < \frac{\pi}{6}$ ($\epsilon < \frac{1}{2}$), Claim C.3 to exact $\frac{\sqrt{63}}{2}$, removes all $d, m$ restrictions of Thm. 3.5, and proves high-$d$ threshold $\to \frac{\pi}{4}$. |
| **$T \ge 3$, last-step & intermediate replay** | **Theorems 5, 6, 7** | Master identity $\Delta_t\bar{F}_T(U) = \mathrm{tr}(\Pi_U C_t \Pi_U D_t) - \mathrm{tr}(\Pi_U(C_t D_t + D_t C_t))$; universal **Rank-1 Reduction**; **no pairwise angle threshold exists** for $T \ge 3, d \ge T + 1$ (sharp: $d \le T$ impossible); necessary $C_t D_t + D_t C_t \succeq 0$; Loewner sufficient condition; exact commuting IFF. | Proves Prop. 3.6 cannot generalize via pairwise $\|P_s P_t\|_{\mathrm{op}} \le \varepsilon$ for any $\varepsilon > 0$ (chained $d \ge T + 1$ family has $\Delta_T \bar{F}_T = \frac{\varepsilon^{2T+2}}{4(T-1)^2}(1 + \sqrt{2}\varepsilon + O(\varepsilon^2)) > 0$). Also covers empirical $F_S(w_T)$. |
| **$T \ge 2$, guaranteed-benign replay algorithms** | **Theorem 8** | **Algorithm A** ($C_T$-spectral coreset: pointwise benign $\forall w^\star$ whenever $\ker(\bar{M}_{<T}) \supseteq M_{\le T}$, covering $F_{S'}$, $F_S$, and $I_d$); **Algorithm B** (causal online $D_t$-spectral coreset: Loewner-monotone $\tilde{\Sigma}_t \preceq \Sigma_t$ at every step $t$, future-proof for any unknown $V_{t+1}, \dots, V_T$ and any PSD $\bar{M}_{<T}$). | Both reduce to globally optimal Thm. 2 at $T=2$; unconditionally prevent harmful replay at every $T \ge 2$ and every budget $m$. |

The core flagship results—Proposition 1.2 (exact $T=2$ master identity and rank-1 variance–forgetting decomposition), Theorem 1(3) (exact $T=2$ all-rank $\iff$ rank-1 $\iff$ $\theta_{\max} - \theta_{\min} \le \frac{\pi}{4}$ $\iff$ pairwise algebraic IFF plus explicit harmful rank-1 witness), Theorem 2 (globally optimal rank-$m$ coreset and pointwise $w^\star$-benignness), Theorem 5 (multi-task master identity, spectral decomposition, and universal rank-1 reduction), and Theorem 8(2) (commuting-projection and eigenvector Loewner dominance, congruence, and PSD trace monotonicity)—are machine-checked in standalone Lean 4.24.0 + Mathlib (`lean/Solution.lean`, 11 certified declarations, standard axioms only; see `review/scope.md` for the exact formal-to-informal boundary).

---

## 1. Exact Setup and Halmos Two-Projections Reduction ($T = 2$)

### 1.1 Model and Forgetting Definitions

Following Mahdaviyeh et al. (2025, Sec. 2.2 & Sec. 3.2.1), consider $T \ge 2$ linear regression tasks $(X_t, y_t)_{t=1}^T$ in $\mathbb{R}^d$, where $X_t \in \mathbb{R}^{n_t \times d}$ and $y_t \in \mathbb{R}^{n_t}$ satisfy:
- **Assumption 2.1 (Overparameterized linear tasks):** $k_t := \mathrm{rank}(X_t) < d$ for each $t \in [T]$. Let $V_t := \mathrm{row}(X_t) \subseteq \mathbb{R}^d$ be the $k_t$-dimensional row space of $X_t$ with orthonormal basis $W_t \in \mathbb{R}^{d \times k_t}$, orthogonal projection $\Pi_t := W_t W_t^\top = X_t^+ X_t$ onto $V_t$, and null-space orthogonal projection $P_t := I_d - \Pi_t$ onto $V_t^\perp = \ker(X_t)$.
- **Assumption 2.2 (Joint realizability):** There exists a shared parameter vector $w^\star \in \mathbb{R}^d$ (with $\|w^\star\|_2 \le 1$ in worst-case analyses, or $w^\star \sim \mathcal{N}(0, I_d)$ in Proposition 3.6) such that $y_t = X_t w^\star$ for all $t \in [T]$.
- **Minimum-norm sequential interpolation:** Initializing $w_0 = 0$, each task update solves $w_t = \arg\min_w \|w - w_{t-1}\|_2$ subject to $X_t w = y_t$, yielding the exact error recursion
  $$w_t - w^\star = P_t(w_{t-1} - w^\star) = -P_t P_{t-1} \cdots P_1 w^\star.$$
- **Forgetting metrics:**
  1. *Empirical (training-sample) forgetting on $S = ((X_t, y_t))_{t=1}^T$:*
     $$F_S(w_T) = \frac{1}{T-1} \sum_{t=1}^{T-1} \|X_t(w_T - w^\star)\|_2^2 = \frac{1}{T-1} \sum_{t=1}^{T-1} \|X_t P_T \cdots P_1 w^\star\|_2^2.$$
  2. *Average-case (subspace) forgetting on test samples $S'$* (Mahdaviyeh et al., Sec. 3.2.1, Assumption 3.3 $n_t \ge k_t$): task-$t$ samples have rows $X_{tj} = W_t Z_{tj}$ with $Z_{tj} \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}(0, \frac{1}{k_t} I_{k_t})$, so $k_t$ independent test rows $X'_t$ satisfy $\mathbb{E}[X_t'^\top X'_t] = \Pi_t$. By Proposition 3.4 (and Claim C.2 with replay), for any fixed $w^\star$,
     $$F(w_T; w^\star) := \mathbb{E}_{S'}[F_{S'}(w_T)] = \frac{1}{T-1} \sum_{t=1}^{T-1} \|\Pi_t P_T \cdots P_1 w^\star\|_2^2.$$
  3. *Isotropic expected forgetting* (Proposition 3.6, $w^\star \sim \mathcal{N}(0, I_d)$):
     $$\bar{F}(P_1, \dots, P_T) := \mathbb{E}_{w^\star \sim \mathcal{N}(0, I_d)}[F(w_T; w^\star)] = \frac{1}{T-1} \sum_{t=1}^{T-1} \|\Pi_t P_T \cdots P_1\|_F^2.$$
  4. *Worst-case (operator-norm) forgetting over $\|w^\star\|_2 \le 1$:*
     $$F_{\max}(P_1, \dots, P_T) := \sup_{\|w^\star\|_2 \le 1} F(w_T; w^\star).$$

**Sample Replay Model.** During task $t$ ($t \ge 2$), the learner augments $X_t$ with a memory buffer $(X_{\mathrm{mem}}, y_{\mathrm{mem}})$ whose rows span a replay subspace $R \subseteq \sum_{s=1}^{t-1} V_s$ (for $T = 2$, $R \subseteq V_1$). Because training on $(X_t, y_t)$ together with $(X_{\mathrm{mem}}, y_{\mathrm{mem}})$ converges to the minimum-norm interpolant of the combined linear system, the effective task-$t$ row space becomes $\tilde{V}_t = V_t + R$, with orthogonal null-space projection
$$\tilde{P}_t = P_t - \Pi_U, \qquad U := P_t(R) \subseteq P_t\!\left(\sum_{s=1}^{t-1} V_s\right) \subseteq V_t^\perp,$$
where $\Pi_U$ is the orthogonal projection onto $U$. We denote the resulting iterate by $\tilde{w}_T$ and the forgetting change by $\Delta \bar{F}(R) := \bar{F}(P_1, \dots, \tilde{P}_t, \dots, P_T) - \bar{F}(P_1, \dots, P_t, \dots, P_T)$ (or $\Delta \bar{F}(U)$ when parametrized by $U = P_t(R)$). Replay $R$ is **benign** if $\Delta \bar{F}(R) \le 0$ and **strictly harmful** if $\Delta \bar{F}(R) > 0$.

---

### 1.2 Halmos Two-Projections Decomposition and the Active Replay Operator

For $T = 2$, apply **Halmos's Two-Projections Theorem** (CS decomposition) to the pair of subspaces $(V_1, V_2)$ in $\mathbb{R}^d$. The ambient space decomposes into five mutually orthogonal invariant subspaces of the algebra generated by $\{\Pi_1, \Pi_2\}$:
$$\mathbb{R}^d = M_{00} \oplus M_{11} \oplus M_{01} \oplus M_{10} \oplus M_{\mathrm{gen}}, \qquad M_{\mathrm{gen}} = \bigoplus_{i=1}^r H_i,$$
where:
- $M_{00} := V_1 \cap V_2$ (dimension $d_{00}$; $\Pi_1 = I, \Pi_2 = I, P_1 = 0, P_2 = 0$),
- $M_{11} := V_1^\perp \cap V_2^\perp$ (dimension $d_{11}$; $\Pi_1 = 0, \Pi_2 = 0, P_1 = I, P_2 = I$),
- $M_{01} := V_1 \cap V_2^\perp$ (dimension $d_{01}$; $\Pi_1 = I, \Pi_2 = 0, P_1 = 0, P_2 = I$),
- $M_{10} := V_1^\perp \cap V_2$ (dimension $d_{10}$; $\Pi_1 = 0, \Pi_2 = I, P_1 = I, P_2 = 0$),
- Each $H_i = \mathrm{span}(e_i, f_i)$ ($i = 1, \dots, r$) is a $2$-dimensional plane with orthonormal basis $\{e_i, f_i\}$ and nontrivial principal angle $\theta_i \in (0, \frac{\pi}{2})$, ordered $0 < \theta_1 \le \theta_2 \le \dots \le \theta_r < \frac{\pi}{2}$. Setting $c_i := \cos\theta_i \in (0, 1)$ and $s_i := \sin\theta_i \in (0, 1)$, and defining orthonormal vectors $p_i := c_i e_i + s_i f_i$ and $q_i := -s_i e_i + c_i f_i$, the subspaces intersect $H_i$ as
  $$V_1 \cap H_i = \mathrm{span}(e_i), \quad V_1^\perp \cap H_i = \mathrm{span}(f_i), \quad V_2 \cap H_i = \mathrm{span}(p_i), \quad V_2^\perp \cap H_i = \mathrm{span}(q_i).$$
  Hence on $H_i$ in the basis $(e_i, f_i)$:
  $$\Pi_1|_{H_i} = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}, \quad P_1|_{H_i} = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}, \quad P_2|_{H_i} = q_i q_i^\top = \begin{pmatrix} s_i^2 & -s_i c_i \\ -s_i c_i & c_i^2 \end{pmatrix}.$$

**Lemma 1.1 (Exact Decoupling and Effective Replay Space).** *Define the **active replay space** $H := P_2(V_1)$ and its dimension $k := \dim(H) = r + d_{01} = \dim(V_1) - \dim(V_1 \cap V_2)$.*
1. *In the Halmos basis, $V_2^\perp = M_{11} \oplus H$ with*
   $$H = P_2(V_1) = M_{01} \oplus \bigoplus_{i=1}^r \mathrm{span}(q_i).$$
2. *The restriction $P_2|_{V_1 \cap M_{00}^\perp} : M_{01} \oplus \bigoplus_{i=1}^r \mathrm{span}(e_i) \to H$ is a linear isomorphism ($P_2 b = b$ for $b \in M_{01}$ and $P_2 e_i = -s_i q_i$ with $s_i > 0$). Consequently, the map $R \mapsto U = P_2(R)$ is surjective onto the set of all subspaces of $H$, and every $m$-dimensional subspace $U \subseteq H$ is realized by a unique $m$-dimensional replay subspace $R \subseteq V_1 \cap M_{00}^\perp \subseteq V_1$.*
3. *(Invariance of $M_{11}$, $M_{00}$, $M_{10}$.) For every replay subspace $R \subseteq V_1$, $R \perp M_{11}$, hence $\tilde{P}_2|_{M_{11}} = I_{M_{11}}$, $\tilde{P}_2|_{M_{00}} = 0$, and $\tilde{P}_2|_{M_{10}} = 0$. In particular, $M_{11} = V_1^\perp \cap V_2^\perp$ is completely untouched by replay and contributes zero to forgetting both before and after replay.*
4. *(Active Operator $A_0$.) Define the self-adjoint contraction $A_0 := (P_2 P_1 P_2)|_H : H \to H$. In the orthonormal basis $\{q_1, \dots, q_r\} \cup \{b_1, \dots, b_{d_{01}}\}$ of $H$, $A_0$ is diagonal:*
   $$A_0 q_i = c_i^2 q_i = (\cos^2\theta_i) q_i \quad (i = 1, \dots, r), \qquad A_0 b_\ell = 0 \quad (\ell = 1, \dots, d_{01}).$$
   *Thus the eigenvalues of $A_0$, ordered descending as $1 > \lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_k \ge 0$, are $\lambda_i = \cos^2\theta_i$ for the **active principal angles** $0 < \theta_1 \le \dots \le \theta_r < \theta_{r+1} = \dots = \theta_k = \frac{\pi}{2}$ (with $\frac{\pi}{2}$ repeated $d_{01}$ times).*

*Proof.* Since $V_1 = M_{00} \oplus M_{01} \oplus \bigoplus_{i=1}^r \mathrm{span}(e_i)$ and $P_2|_{M_{00}} = 0$, $P_2|_{M_{01}} = I$, $P_2 e_i = q_i (q_i^\top e_i) = -s_i q_i$, parts (1) and (2) follow immediately. For (3), $R \subseteq V_1 \perp V_1^\perp \supseteq M_{11}$, so $U = P_2(R) \perp M_{11}$, giving $\tilde{P}_2 = P_2 - \Pi_U = I_{M_{11}} \oplus (I_H - \Pi_U)$ on $V_2^\perp = M_{11} \oplus H$. Since $\Pi_1|_{M_{11}} = 0$, $M_{11}$ contributes $0$ to both $\|\Pi_1 P_2 P_1 w^\star\|_2^2$ and $\|\Pi_1 \tilde{P}_2 P_1 w^\star\|_2^2$. For (4), $P_1 b_\ell = 0$ (as $b_\ell \in V_1$) and $P_1 q_i = c_i f_i$, whence $P_2 P_1 q_i = c_i (q_i^\top f_i) q_i = c_i^2 q_i$. $\blacksquare$

---

### 1.3 Exact Master Formula for $\Delta \bar{F}(U)$ and Pointwise Forgetting ($T = 2$)

Let $U \subseteq H$ be any projected replay subspace with orthogonal projection $\Pi_U$ on $H$, and let $S := H \ominus U$ be its orthogonal complement in $H$ with orthogonal projection $Q_S := I_H - \Pi_U$. Denote the block decomposition of $A_0$ with respect to $H = U \oplus S$ by
$$A_0 = \begin{pmatrix} M_U & B_U^\top \\ B_U & M_S \end{pmatrix}, \qquad M_U := \Pi_U A_0 \Pi_U, \quad M_S := Q_S A_0 Q_S, \quad B_U := Q_S A_0 \Pi_U.$$

**Proposition 1.2 (Exact Closed-Form Forgetting Change at $T = 2$).** *Let $f(x) := x(1 - x)$. For any replay subspace $R \subseteq V_1$ with $U = P_2(R) \subseteq H$ and $Q_S = I_H - \Pi_U$:*
1. *(Pointwise $w^\star$.) For every $w^\star \in \mathbb{R}^d$, define $y := P_2 P_1 P_{M_{11}^\perp} w^\star = \sum_{i=1}^r (c_i f_i^\top w^\star) q_i \in \mathrm{ran}(A_0) \subseteq H$. Then*
   $$F(w_2; w^\star) = y^\top (I_H - A_0) y, \qquad F(\tilde{w}_2; w^\star) = y^\top Q_S (I_H - A_0) Q_S y.$$
2. *(Isotropic $w^\star \sim \mathcal{N}(0, I_d)$.)*
   $$\bar{F}(P_1, P_2) = \mathrm{tr}_H(A_0 - A_0^2) = \sum_{i=1}^k f(\lambda_i) = \frac{1}{4}\sum_{i=1}^r \sin^2(2\theta_i), \qquad \bar{F}(P_1, \tilde{P}_2) = \mathrm{tr}_H(M_S - M_S^2),$$
   *and the exact change in isotropic expected forgetting is*
   $$\Delta \bar{F}(U) = 2\mathrm{tr}(\Pi_U A_0^2) - \mathrm{tr}(\Pi_U A_0) - \mathrm{tr}((\Pi_U A_0 \Pi_U)^2) = 2\|B_U\|_F^2 - \mathrm{tr}(M_U - M_U^2) = \|B_U\|_F^2 - \mathrm{tr}\big(\Pi_U A_0 (I_H - A_0) \Pi_U\big).$$
3. *(Rank-1 Variance–Forgetting Decomposition.) For a single replay direction $U = \mathrm{span}(u)$ with $u \in H$, $\|u\|_2 = 1$, let $\Lambda$ be the discrete random variable taking value $\lambda_i$ with probability $p_i := \langle u, q_i\rangle^2$ ($i=1,\dots,k$, where $q_{r+\ell} := b_\ell$). Then*
   $$\Delta \bar{F}(u) = 2\mathbb{E}[\Lambda^2] - \mathbb{E}[\Lambda] - (\mathbb{E}[\Lambda])^2 = \mathrm{Var}(\Lambda) - \mathbb{E}[\Lambda(1 - \Lambda)].$$

*Proof.*
(1) Since $\tilde{P}_2 = \tilde{P}_2 P_2$ and $P_2 P_1 w^\star = P_{M_{11}} w^\star + y$ with $P_{M_{11}} w^\star \in M_{11} \subseteq \ker(\Pi_1)$ and $\tilde{P}_2|_{M_{11}} = I_{M_{11}}$, we have $\Pi_1 \tilde{P}_2 P_1 w^\star = \Pi_1 Q_S y$. For any $v \in H \subseteq V_2^\perp$, $\|\Pi_1 v\|_2^2 = v^\top (I - P_1) v = v^\top (I_H - P_2 P_1 P_2) v = v^\top (I_H - A_0) v$, yielding (1).

(2) Since $\Pi_1 = I - P_1$ and $\tilde{P}_2^2 = \tilde{P}_2$, cyclicity of trace gives
$$\bar{F}(P_1, \tilde{P}_2) = \mathrm{tr}(P_1 \tilde{P}_2 (I - P_1) \tilde{P}_2 P_1) = \mathrm{tr}(\tilde{P}_2 P_1 \tilde{P}_2 - (\tilde{P}_2 P_1 \tilde{P}_2)^2).$$
On $M_{11}$, $\tilde{P}_2 P_1 \tilde{P}_2 = I_{M_{11}}$ contributes $\mathrm{tr}(I - I^2) = 0$; on $H$, $\tilde{P}_2 P_1 \tilde{P}_2|_H = Q_S A_0 Q_S = M_S$, giving $\bar{F}(P_1, \tilde{P}_2) = \mathrm{tr}_H(M_S - M_S^2)$. Writing $A_0 = \begin{pmatrix} M_U & B_U^\top \\ B_U & M_S \end{pmatrix}$, the diagonal blocks of $A_0 - A_0^2$ are $M_U - M_U^2 - B_U^\top B_U$ and $M_S - M_S^2 - B_U B_U^\top$, so
$$\mathrm{tr}_H(A_0 - A_0^2) = \mathrm{tr}(M_U - M_U^2) + \mathrm{tr}(M_S - M_S^2) - 2\|B_U\|_F^2.$$
Subtracting from $\mathrm{tr}(M_S - M_S^2)$ yields $\Delta \bar{F}(U) = 2\|B_U\|_F^2 - \mathrm{tr}(M_U - M_U^2)$. Using $\mathrm{tr}(\Pi_U A_0^2) = \mathrm{tr}(M_U^2) + \|B_U\|_F^2$ produces both remaining forms.

(3) Setting $\Pi_U = u u^\top$ gives $\mathrm{tr}(\Pi_U A_0) = u^\top A_0 u = \mathbb{E}[\Lambda]$, $\mathrm{tr}(\Pi_U A_0^2) = u^\top A_0^2 u = \mathbb{E}[\Lambda^2]$, and $\mathrm{tr}((\Pi_U A_0 \Pi_U)^2) = (\mathbb{E}[\Lambda])^2$. $\blacksquare$

**Geometric Mechanism of Harmful Replay.** Proposition 1.2(2)–(3) reveals the exact mechanism behind harmful replay: replaying $U$ removes direct forgetting $-\mathrm{tr}(\Pi_U A_0 (I - A_0) \Pi_U) \le 0$, but simultaneously injects a **cross-block spectral coupling** $+\|B_U\|_F^2 \ge 0$ (variance $\mathrm{Var}(\Lambda)$ in the rank-1 case). If $U$ lies inside a single eigenspace of $A_0$ (a single Halmos angle), then $B_U = 0$ and replay can *never* hurt; replay can increase forgetting *only* by coupling distinct active principal angles across the $\frac{\pi}{4}$ boundary so that cross-block variance dominates the removed forgetting.

---

## 2. Exact Necessary and Sufficient Condition for Universal Benign Replay ($T = 2$, Isotropic $w^\star$)

Let $1 > \lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_k \ge 0$ be the eigenvalues of $A_0 = (P_2 P_1 P_2)|_H$ (active angles $0 < \theta_1 \le \dots \le \theta_k \le \frac{\pi}{2}$ with $\lambda_i = \cos^2\theta_i$). Partition $[k]$ relative to $\frac{1}{2}$ (angle $\frac{\pi}{4}$):
$$p := \#\big\{i \in [k] : \lambda_i > \tfrac{1}{2}\big\}, \qquad z := \#\big\{i \in [k] : \lambda_i = \tfrac{1}{2}\big\}, \qquad q := \#\big\{i \in [k] : \lambda_i < \tfrac{1}{2}\big\},$$
so $p + z + q = k$. For each $j \in \{1, \dots, \min(p, q)\}$, define the $j$-th extremal pairing gain
$$\delta_j := \frac{1}{4} - f(\lambda_j) - f(\lambda_{k+1-j}) = \frac{1}{4}\Big(\cos^2(2\theta_j) - \sin^2(2\theta_{k+1-j})\Big).$$
Observe that since $\theta_j \in (0, \frac{\pi}{4})$ is nondecreasing in $j$ and $\theta_{k+1-j} \in (\frac{\pi}{4}, \frac{\pi}{2}]$ is nonincreasing in $j$, we have $\delta_1 \ge \delta_2 \ge \dots \ge \delta_{\min(p, q)}$.

**Theorem 1 (Exact Worst-Case Replay Increase & N&S Characterization for $T = 2$, Isotropic $w^\star$).** *Assume $T = 2$ and $w^\star \sim \mathcal{N}(0, I_d)$.*
1. *(Exact Rank-$m$ Maximum.) For every effective replay rank $m \in \{1, \dots, k-1\}$:*
   $$\max_{\substack{R \subseteq V_1 \\ \dim(P_2(R)) = m}} \Delta \bar{F}(R) = \sum_{j=1}^{k-m} f\!\left(\mathrm{clip}\!\left(\tfrac{1}{2};\, \lambda_{j+m},\, \lambda_j\right)\right) - \sum_{i=1}^k f(\lambda_i) = \frac{\min(p, m) - \max(0, m - q)}{4} - \sum_{i=1}^{\min(p, m)} f(\lambda_i) - \sum_{j=1}^{\min(q, m)} f(\lambda_{k+1-j}),$$
   *where $\mathrm{clip}(x; a, b) := \min(b, \max(a, x))$. In particular, for all $m \le \min(p, q)$, $\max_{\dim(P_2(R))=m} \Delta \bar{F}(R) = \sum_{j=1}^m \delta_j$.*
2. *(Exact Global Maximum Over All Replay Subspaces.)*
   $$\max_{R \subseteq V_1} \Delta \bar{F}(R) = \sum_{j=1}^{\min(p, q)} \max(\delta_j, 0) = \frac{1}{4}\sum_{\substack{1 \le j \le \min(p, q) \\ \theta_{k+1-j} - \theta_j > \pi/4}} \Big(\cos^2(2\theta_j) - \sin^2(2\theta_{k+1-j})\Big),$$
   *attained at effective replay rank $m^\star = \#\{1 \le j \le \min(p, q) : \theta_{k+1-j} - \theta_j > \frac{\pi}{4}\}$.*
3. *(Exact Necessary and Sufficient Condition for Universal Benign Replay.) The following four conditions are equivalent:*
   - *(a) Every replay subspace $R \subseteq V_1$ of any dimension is benign: $\bar{F}(P_1, \tilde{P}_2) \le \bar{F}(P_1, P_2)$ for all $R \subseteq V_1$.*
   - *(b) Every rank-1 replay vector $v \in V_1$ is benign: $\bar{F}(P_1, \tilde{P}_2) \le \bar{F}(P_1, P_2)$ for all $v \in V_1$.*
   - *(c) Either $k \le 1$, or the **active principal angle spread** is at most $\frac{\pi}{4}$:*
     $$\theta_{\max} - \theta_{\min} \le \frac{\pi}{4} \qquad \big(\text{i.e., } \theta_k - \theta_1 \le \tfrac{\pi}{4}\big).$$
   - *(d) Either $k \le 1$, or $\lambda_1 \le \frac{1}{2}$, or $\lambda_k \ge \frac{1}{2}$, or $f(\lambda_1) + f(\lambda_k) \ge \frac{1}{4}$.*

*Proof.*
**Step 1 (Upper bound via Cauchy Interlacing).** Let $U \subseteq H$ have $\dim(U) = m \in \{1, \dots, k-1\}$ and let $S = H \ominus U$ have $\dim(S) = s := k - m$. Let $\mu_1 \ge \dots \ge \mu_s$ be the eigenvalues of the compression $M_S = Q_S A_0 Q_S|_S$. By Cauchy's Interlacing Theorem,
$$\lambda_{j+m} \le \mu_j \le \lambda_j \qquad \forall j \in \{1, \dots, s\}.$$
Since $f(x) = x(1-x)$ is strictly concave on $[0, 1]$ with unique maximizer $x = \frac{1}{2}$, for every $j \in [s]$,
$$f(\mu_j) \le \max_{x \in [\lambda_{j+m}, \lambda_j]} f(x) = f\!\left(\mathrm{clip}\!\left(\tfrac{1}{2};\, \lambda_{j+m},\, \lambda_j\right)\right).$$
Summing over $j = 1, \dots, s$ and subtracting $\bar{F}(P_1, P_2) = \sum_{i=1}^k f(\lambda_i)$ gives the first upper bound. To simplify into the $(p, z, q)$ form, partition $j \in \{1, \dots, k-m\}$ into three disjoint regimes:
- $\lambda_{j+m} > \frac{1}{2} \iff 1 \le j \le p - m$: here $\mathrm{clip}(\frac{1}{2}; \lambda_{j+m}, \lambda_j) = \lambda_{j+m}$, so $j + m$ ranges over $\{m+1, \dots, p\}$, cancelling all $f(\lambda_i)$ for $i \in \{m+1, \dots, p\}$ and leaving $\sum_{i=1}^{\min(p, m)} f(\lambda_i)$ uncancelled.
- $\lambda_j < \frac{1}{2} \iff p + z + 1 \le j \le k - m$: here $\mathrm{clip}(\frac{1}{2}; \lambda_{j+m}, \lambda_j) = \lambda_j$, cancelling all $f(\lambda_i)$ for $i \in \{p+z+1, \dots, k-m\}$ and leaving $\sum_{j=1}^{\min(q, m)} f(\lambda_{k+1-j})$ uncancelled.
- Remaining indices $\max(1, p-m+1) \le j \le \min(k-m, p+z)$: here $\lambda_{j+m} \le \frac{1}{2} \le \lambda_j$, so each index contributes $f(\frac{1}{2}) = \frac{1}{4}$. Using $k - m = p + z + q - m$, the exact count of such indices is
  $$N_m = \min(k - m, p + z) - \max(1, p - m + 1) + 1 = \big(p + z - \max(0, m - q)\big) - \big(p + 1 - \min(p, m)\big) + 1 = z + \min(p, m) - \max(0, m - q).$$
  Subtracting the $z$ baseline terms $f(\frac{1}{2}) = \frac{1}{4}$ yields the exact $(p, z, q)$ expression.

**Step 2 (Exact Matching Lower Bound via Constructive Orthogonal 2D Pairings).** Let $\{q_1, \dots, q_k\}$ be the orthonormal eigenbasis of $A_0$ corresponding to $\lambda_1 \ge \dots \ge \lambda_k$, and let $r_0 := \min(p, q)$. For each $j \in \{1, \dots, r_0\}$, we have $\lambda_{k+1-j} < \frac{1}{2} < \lambda_j$; inside the $2$-dimensional plane $\mathrm{span}(q_j, q_{k+1-j})$, define
$$t_j^\star := \frac{\lambda_j - \frac{1}{2}}{\lambda_j - \lambda_{k+1-j}} \in (0, 1), \qquad w_j^\star := \sqrt{1 - t_j^\star}\, q_j - \sqrt{t_j^\star}\, q_{k+1-j}, \qquad u_j^\star := \sqrt{t_j^\star}\, q_j + \sqrt{1 - t_j^\star}\, q_{k+1-j}.$$
Direct calculation gives $(w_j^\star)^\top A_0 w_j^\star = (1 - t_j^\star)\lambda_j + t_j^\star \lambda_{k+1-j} = \frac{1}{2}$, and because the planes $\mathrm{span}(q_j, q_{k+1-j})$ are mutually orthogonal for distinct $j$, the vectors $\{w_j^\star\}$ are mutually orthogonal and satisfy $(w_j^\star)^\top A_0 w_\ell^\star = 0$ for $j \neq \ell$. We now explicitly specify an $s = (k-m)$-dimensional subspace $S^\star \subseteq H$ (and set $U^\star := H \ominus S^\star$, pulled back to $R^\star \subseteq V_1$ by Lemma 1.1(2)):
- *Case $m \le r_0$:* $S^\star = \mathrm{span}\big(\{w_1^\star, \dots, w_m^\star\} \cup \{q_{m+1}, \dots, q_{k-m}\}\big)$. Then $M_{S^\star}$ is diagonal in this orthonormal basis with $m$ eigenvalues equal to $\frac{1}{2}$ plus $\lambda_{m+1}, \dots, \lambda_{k-m}$, giving $\Delta \bar{F}(U^\star) = \sum_{j=1}^m \delta_j$.
- *Case $p < m \le q$:* $S^\star = \mathrm{span}\big(\{w_1^\star, \dots, w_p^\star\} \cup \{q_{p+1}, \dots, q_{k-m}\}\big)$, giving $\Delta \bar{F}(U^\star) = \sum_{j=1}^p \delta_j - \sum_{j=p+1}^m f(\lambda_{k+1-j})$.
- *Case $q < m \le p$:* $S^\star = \mathrm{span}\big(\{w_1^\star, \dots, w_q^\star\} \cup \{q_{m+1}, \dots, q_{k-q}\}\big)$, giving $\Delta \bar{F}(U^\star) = \sum_{j=1}^q \delta_j - \sum_{j=q+1}^m f(\lambda_j)$.
- *Case $m > \max(p, q)$:* Since $s = k - m = p + z + q - m \le \min(p, q) + z = r_0 + z$, select $\min(r_0, s)$ vectors from $\{w_1^\star, \dots, w_{r_0}^\star\}$ together with $s - \min(r_0, s)$ eigenvectors from the $z$-block $\{q_{p+1}, \dots, q_{p+z}\}$. Then $M_{S^\star} = \frac{1}{2} I_s$, so $\bar{F}(P_1, \tilde{P}_2) = \frac{k-m}{4}$, matching $\frac{p+q-m}{4} - \sum_{i=1}^p f(\lambda_i) - \sum_{j=1}^q f(\lambda_{k+1-j}) = \frac{k-m}{4} - \bar{F}(P_1, P_2)$.

In all four cases, $\Delta \bar{F}(U^\star)$ achieves the Cauchy interlacing upper bound identically. This proves (1).

**Step 3 (Global Maximum & Equivalence).** From (1), for $m \le r_0$ we get $\sum_{j=1}^m \delta_j$; for $p < m \le q$ we subtract nonnegative terms from $\sum_{j=1}^p \delta_j$; for $q < m \le p$ we subtract nonnegative terms from $\sum_{j=1}^q \delta_j$; and for $m > \max(p, q)$ we have $p + q - m \le r_0$, so the bound is $\le \sum_{j=1}^{r_0} \delta_j$. Since $\delta_1 \ge \dots \ge \delta_{r_0}$ and $m^\star := \#\{j \le r_0 : \delta_j > 0\} \le r_0$, the global maximum over all $R \subseteq V_1$ (including $R = \{0\}$ if $\delta_1 \le 0$) is $\sum_{j=1}^{r_0} \max(\delta_j, 0)$, proving (2).

For (3): (a) $\implies$ (b) is trivial. If $k \le 1$, any nonzero $U = H$ gives $\bar{F}_{\mathrm{new}} = 0 \le \bar{F}_{\mathrm{old}}$. Assume $k \ge 2$. By (1) and (2), (a) $\iff$ (b) $\iff$ either $\min(p, q) = 0$ (i.e., $\lambda_1 \le \frac{1}{2}$ or $\lambda_k \ge \frac{1}{2}$) or $\delta_1 \le 0$ (i.e., $f(\lambda_1) + f(\lambda_k) \ge \frac{1}{4}$), giving (a) $\iff$ (b) $\iff$ (d). Finally, to prove (d) $\iff$ (c):
- If $\lambda_1 \le \frac{1}{2}$ ($\theta_1 \ge \frac{\pi}{4}$), then $\theta_k - \theta_1 \le \frac{\pi}{2} - \frac{\pi}{4} = \frac{\pi}{4}$.
- If $\lambda_k \ge \frac{1}{2}$ ($\theta_k \le \frac{\pi}{4}$), then $\theta_k - \theta_1 < \frac{\pi}{4} - 0 = \frac{\pi}{4}$.
- If $\lambda_k < \frac{1}{2} < \lambda_1$, i.e. $0 < \theta_1 < \frac{\pi}{4} < \theta_k \le \frac{\pi}{2}$, then $2\theta_1 \in (0, \frac{\pi}{2})$ has $\cos(2\theta_1) > 0$ and $2\theta_k \in (\frac{\pi}{2}, \pi]$ has $\sin(2\theta_k) = \cos(2\theta_k - \frac{\pi}{2}) \ge 0$ with $2\theta_k - \frac{\pi}{2} \in (0, \frac{\pi}{2}]$. Since $\cos$ is strictly decreasing on $[0, \frac{\pi}{2}]$,
  $$\delta_1 \le 0 \iff \cos^2(2\theta_1) \le \sin^2(2\theta_k) \iff \cos(2\theta_1) \le \cos\!\left(2\theta_k - \tfrac{\pi}{2}\right) \iff 2\theta_1 \ge 2\theta_k - \tfrac{\pi}{2} \iff \theta_k - \theta_1 \le \tfrac{\pi}{4}. \quad \blacksquare$$

---

### 2.1 Exact Diagnosis of Proposition 3.6 of Mahdaviyeh et al. (2025)

Proposition 3.6 of Mahdaviyeh et al. (2025) states that $\|P_2 P_1\|_{\mathrm{op}} \le \frac{\sqrt{2}}{2}$ is sufficient for universal benign replay at $T = 2$ under $w^\star \sim \mathcal{N}(0, I_d)$. Theorem 1 exposes **three distinct gaps** where Proposition 3.6 is strictly stronger than necessary, and characterizes exactly when its refined version is necessary:

1. **Gap 1 (Shared null space $M_{11} = V_1^\perp \cap V_2^\perp$):** Whenever $V_1 + V_2 \neq \mathbb{R}^d$ (in particular, whenever $k_1 + k_2 < d$), $M_{11} \neq \{0\}$ contributes an eigenvalue $1$ to $P_1 P_2 P_1$, so $\|P_2 P_1\|_{\mathrm{op}} = 1 > \frac{\sqrt{2}}{2}$ even if $V_1 \perp V_2$. Projecting out the replay-invariant subspace $M_{11}$ yields the *refined* Proposition 3.6 condition $\|(P_2 P_1)|_{V_1 + V_2}\|_{\mathrm{op}} = \sqrt{\lambda_{\max}(A_0)} = \cos\theta_1 \le \frac{\sqrt{2}}{2}$ ($\theta_1 \ge \frac{\pi}{4}$).
2. **Gap 2 (All-small-angle regime, $V_1 \cap V_2^\perp = \{0\}$ and $\theta_k \le \frac{\pi}{4}$):** Even when $\|P_2 P_1\|_{\mathrm{op}} = \cos\theta_1$ is arbitrarily close to $1$ (e.g., $\theta_1 = 0.1, \theta_2 = 0.2$, $\|P_2 P_1\|_{\mathrm{op}} \approx 0.995$), if $d_{01} = 0$ and all angles are $\le \frac{\pi}{4}$, then $\theta_k - \theta_1 < \frac{\pi}{4}$ and **every** replay is benign.
3. **Gap 3 (Tight straddling regime, $\theta_1 < \frac{\pi}{4} < \theta_k$ with $\theta_k - \theta_1 \le \frac{\pi}{4}$):** For example, $d_{01} = 0$ with $\theta_1 = \frac{\pi}{6}, \theta_2 = \frac{\pi}{3}$ has $\|P_2 P_1\|_{\mathrm{op}} = \frac{\sqrt{3}}{2} > \frac{\sqrt{2}}{2}$, yet $\max_R \Delta\bar{F}(R) = -\frac{1}{8} < 0$.

**Corollary 1.3 (Exact Necessity Criterion for Refined Proposition 3.6).** *Over the class of task pairs $(V_1, V_2)$ with fixed Halmos counts $(r, d_{01})$ satisfying $k = r + d_{01} \ge 2$, the refined Proposition 3.6 condition $\|(P_2 P_1)|_{V_1 + V_2}\|_{\mathrm{op}} \le \frac{\sqrt{2}}{2}$ (equivalently $\theta_1 \ge \frac{\pi}{4}$) is equivalent to universal benign replay across all spectra in that class **if and only if** $d_{01} = \dim(V_1 \cap V_2^\perp) \ge 1$ (which holds automatically whenever $\dim(V_1) > \dim(V_2)$, including all constructions in Theorems 3.5 and C.1 of Mahdaviyeh et al., 2025).*

*Proof.* If $d_{01} \ge 1$, then $\theta_{\max} = \frac{\pi}{2}$, so $\theta_{\max} - \theta_{\min} \le \frac{\pi}{4} \iff \theta_1 \ge \frac{\pi}{4}$. Conversely, if $d_{01} = 0$, then $\theta_{\max} < \frac{\pi}{2}$, so choosing $\theta_1 \in (\max(0, \theta_{\max} - \frac{\pi}{4}), \frac{\pi}{4})$ gives a universally benign pair with $\|(P_2 P_1)|_{V_1+V_2}\|_{\mathrm{op}} > \frac{\sqrt{2}}{2}$. $\blacksquare$

---

## 3. Globally Optimal Rank-$m$ Replay Coreset ($T = 2$)

Even when $\theta_{\max} - \theta_{\min} > \frac{\pi}{4}$ (so worst-case or random replay hurts), choosing replay directions aligned with the eigenbasis of $A_0$ eliminates the cross-block coupling $B_U = 0$ completely. We now prove that this invariant principal-vector coreset is **globally optimal** across the entire Grassmannian $\mathrm{Gr}(m, H)$.

**Theorem 2 (Globally Optimal Rank-$m$ Coreset at $T = 2$).** *For any $(V_1, V_2)$ with active eigenvalues $\lambda_1 \ge \dots \ge \lambda_k$ of $A_0 = (P_2 P_1 P_2)|_H$ and any effective replay budget $m \in \{1, \dots, k\}$, let $I^\star \subseteq [k]$ be any $m$-element subset maximizing $\sum_{i \in I} f(\lambda_i)$ (equivalently, choosing the $m$ active principal angles $\theta_i$ closest to $\frac{\pi}{4}$, maximizing $\sin^2(2\theta_i)$). Define the replay subspace*
$$R^\star := \mathrm{span}\{e_i : i \in I^\star \cap [r]\} \oplus \mathrm{span}\{b_{i - r} : i \in I^\star \setminus [r]\} \subseteq V_1, \qquad U^\star := P_2(R^\star) = \mathrm{span}\{q_i : i \in I^\star\}.$$
*Then:*
1. *(Global Isotropic Optimality.) For every replay subspace $R \subseteq V_1$ with $\dim(P_2(R)) = m$,*
   $$\Delta \bar{F}(R) \ge \Delta \bar{F}(R^\star) = -\sum_{i \in I^\star} f(\lambda_i) = -\frac{1}{4}\sum_{i \in I^\star \cap [r]} \sin^2(2\theta_i) \le 0.$$
2. *(Pointwise $w^\star$-Benignness.) For every $w^\star \in \mathbb{R}^d$ simultaneously,*
   $$F(\tilde{w}_2(R^\star); w^\star) \le F(w_2; w^\star).$$

*Proof.*
(1) By Proposition 1.2(2), for any orthogonal projection $\Pi_U$ on $H$ of rank $m$,
$$\Delta \bar{F}(U) = \|B_U\|_F^2 - \mathrm{tr}\!\big(\Pi_U(A_0 - A_0^2)\big) \ge -\mathrm{tr}\!\big(\Pi_U(A_0 - A_0^2)\big) = -\sum_{i=1}^k (\Pi_U)_{ii}\, f(\lambda_i),$$
in the eigenbasis $\{q_1, \dots, q_k\}$ of $A_0$, where $0 \le (\Pi_U)_{ii} \le 1$ and $\sum_{i=1}^k (\Pi_U)_{ii} = \mathrm{tr}(\Pi_U) = m$. By the Ky Fan extremal trace inequality (for any $w \in [0, 1]^k$ with $\sum_i w_i = m$ and $I^\star$ picking the $m$ largest values of $f(\lambda_i)$, letting $t := \min_{i \in I^\star} f(\lambda_i)$, we have $\sum_i w_i f(\lambda_i) - \sum_{i \in I^\star} f(\lambda_i) = \sum_{i \in I^\star} (w_i - 1)(f(\lambda_i) - t) + \sum_{j \notin I^\star} w_j(f(\lambda_j) - t) \le 0$),
$$\Delta \bar{F}(U) \ge -\sum_{i \in I^\star} f(\lambda_i) = \Delta \bar{F}(U^\star).$$
(Equivalently, Cauchy interlacing on a contiguous unimodal block $I^\star$ yields the identical lower bound.)

(2) Because $U^\star$ is an invariant subspace of $A_0$, $Q_{S^\star}$ commutes with $I_H - A_0 \succeq 0$, so $Q_{S^\star}(I_H - A_0)Q_{S^\star} = Q_{S^\star}(I_H - A_0) \preceq I_H - A_0$. By Proposition 1.2(1), $F(\tilde{w}_2(R^\star); w^\star) = y^\top Q_{S^\star}(I_H - A_0)Q_{S^\star} y \le y^\top (I_H - A_0) y = F(w_2; w^\star)$ for all $w^\star \in \mathbb{R}^d$. $\blacksquare$

*Remark (Condensed vs. raw-sample realization).* Given a finite Task-1 training set $(X_1, y_1)$ with $\mathrm{row}(X_1) = V_1$, each basis vector $r \in R^\star \subseteq V_1$ is realized as a **condensed** linear combination $r = X_1^\top c$ with label $y_r = c^\top y_1 = r^\top w^\star$ (requiring no oracle access to $w^\star$ by linearity), rather than restricting to a subset of raw rows of $X_1$.

---

## 4. Pointwise ($w^\star$-Uniform) and Worst-Case ($F_{\max}$) Benign Replay ($T = 2$)

A striking consequence of Proposition 1.2(1) is that **Proposition 3.6 does not hold pointwise for fixed $w^\star$**—even when $\|P_2 P_1\|_{\mathrm{op}} \le \frac{\sqrt{2}}{2}$, replay can strictly increase $F(\tilde{w}_2; w^\star)$ for a specific target $w^\star$ whenever $r \ge 2$ and the nontrivial principal angles are not all equal.

**Theorem 3A (Exact N&S Condition for Pointwise $w^\star$-Uniform Benign Replay, $T = 2$).** *For two task subspaces $(V_1, V_2)$, the inequality $F(\tilde{w}_2; w^\star) \le F(w_2; w^\star)$ holds for **every** $w^\star \in \mathbb{R}^d$ and **every** replay subspace $R \subseteq V_1$ **if and only if** one of the following three rigid geometric conditions holds:*
1. $r = 0$ *(compatible projections $\Pi_1 \Pi_2 = \Pi_2 \Pi_1$, zero forgetting without replay);*
2. $d_{01} = \dim(V_1 \cap V_2^\perp) = 0$ *and $(V_1, V_2)$ are **isoclinic** (all $r$ nontrivial principal angles are equal: $\theta_1 = \dots = \theta_r \in (0, \frac{\pi}{2})$);*
3. $d_{01} \ge 1$ *and all $r$ nontrivial principal angles are equal to a single angle $\theta \in [\frac{\pi}{4}, \frac{\pi}{2})$.*

*Proof.* Let $R_{\mathrm{act}} := \mathrm{ran}(A_0) = \mathrm{span}(q_1, \dots, q_r) \subseteq H$ and $M := I_H - A_0 \succ 0$. As $w^\star$ ranges over $\mathbb{R}^d$, $y = \sum_{i=1}^r (c_i f_i^\top w^\star) q_i$ ranges over all of $R_{\mathrm{act}}$. Thus by Proposition 1.2(1), pointwise universal benignness is equivalent to:
$$P_{R_{\mathrm{act}}} (M - Q_S M Q_S) P_{R_{\mathrm{act}}} \succeq 0 \qquad \text{for every orthogonal projection } Q_S \text{ on } H.$$
- *Necessity of isoclinicity when $r \ge 2$:* Suppose $r \ge 2$ and $\theta_1, \dots, \theta_r$ are not all equal, so $M|_{R_{\mathrm{act}}}$ is not a scalar multiple of $I_{R_{\mathrm{act}}}$. Choose a unit vector $u \in R_{\mathrm{act}}$ that is not an eigenvector of $M$, and set $Q_S = I_H - u u^\top$. Writing $M u = \alpha u + \beta w$ with $w \in R_{\mathrm{act}}$, $w \perp u$, $\|w\|_2 = 1$, $\alpha = u^\top M u > 0$, and $\beta = \|M u - \alpha u\|_2 > 0$, the restriction of $K(u) := M - Q_S M Q_S = u(Mu)^\top + (Mu)u^\top - (u^\top M u) u u^\top$ to $\mathrm{span}(u, w) \subseteq R_{\mathrm{act}}$ is $\begin{pmatrix} \alpha & \beta \\ \beta & 0 \end{pmatrix}$, which has determinant $-\beta^2 < 0$, hence a strictly negative eigenvalue. Taking $y \in \mathrm{span}(u, w) \subseteq R_{\mathrm{act}}$ as its negative eigenvector (and pulling back to $w^\star \in \mathbb{R}^d$) yields $F(\tilde{w}_2; w^\star) > F(w_2; w^\star)$.
- *Remaining case: $r \ge 1$ and $\theta_1 = \dots = \theta_r = \theta$ ($c = \cos\theta \in (0, 1)$).*
  - If $d_{01} = 0$, then $H = R_{\mathrm{act}}$ and $M = (1 - c^2) I_H$, so $Q_S M Q_S = (1 - c^2) Q_S \preceq (1 - c^2) I_H = M$ for every $Q_S$ (always benign).
  - If $d_{01} \ge 1$, then $H = R_{\mathrm{act}} \oplus M_{01}$ with $M|_{R_{\mathrm{act}}} = (1-c^2)I$ and $M|_{M_{01}} = I$.
    - *Necessity of $\theta \ge \frac{\pi}{4}$:* Pick unit vectors $y \in R_{\mathrm{act}}$, $v \in M_{01}$, and $u = \sqrt{t}\, y + \sqrt{1-t}\, v$ ($t \in (0, 1)$). Then $Q_S y = (1-t)y - \sqrt{t(1-t)}\,v$, so $y^\top Q_S M Q_S y - y^\top M y = t\big[-(2-t)(1-c^2) + (1-t)\big] = t\big[(2c^2 - 1) - c^2 t\big]$, which is strictly positive for small $t > 0$ whenever $2c^2 - 1 > 0 \iff \theta < \frac{\pi}{4}$.
    - *Sufficiency of $\theta \ge \frac{\pi}{4}$ ($c^2 \le \frac{1}{2}$):* For any orthogonal projection $Q_S$ on $H$ and any unit vector $y \in R_{\mathrm{act}}$, decompose $Q_S y = z_1 + z_2$ with $z_1 \in R_{\mathrm{act}}$ and $z_2 \in M_{01}$. Let $\tau := \|Q_S y\|_2^2 = \|z_1\|_2^2 + \|z_2\|_2^2 \in [0, 1]$. Since $y \in R_{\mathrm{act}}$, $\tau = y^\top Q_S y = y^\top z_1 \le \|y\|_2 \|z_1\|_2 = \|z_1\|_2$, hence $\|z_1\|_2^2 \ge \tau^2$ and $\|z_2\|_2^2 = \tau - \|z_1\|_2^2 \le \tau(1 - \tau)$. Therefore,
      $$y^\top Q_S M Q_S y = (1 - c^2)\|z_1\|_2^2 + \|z_2\|_2^2 = (1 - c^2)\tau + c^2 \|z_2\|_2^2 \le (1 - c^2)\tau + c^2 \tau(1 - \tau) = \tau(1 - c^2 \tau).$$
      Finally, $(1 - c^2) - \tau(1 - c^2 \tau) = (1 - \tau)\big(1 - c^2(1 + \tau)\big) \ge (1 - \tau)(1 - 2c^2) \ge 0$ for all $\tau \in [0, 1]$ whenever $c^2 \le \frac{1}{2}$. $\blacksquare$

**Explicit Counterexample to Pointwise Proposition 3.6.** Take $d = 4$, $k_1 = k_2 = 2$, $d_{01} = 0$, $\theta_1 = 60^\circ$, $\theta_2 = 70^\circ$. Then $\|P_2 P_1\|_{\mathrm{op}} = \cos 60^\circ = 0.5 < \frac{\sqrt{2}}{2}$ (Proposition 3.6 holds), yet choosing $u = \frac{1}{\sqrt{2}}(q_1 + q_2)$ and $y = 0.05 u + \frac{1}{\sqrt{2}}(q_1 - q_2)$ strictly increases forgetting from $F(w_2; w^\star) = 0.811901$ to $F(\tilde{w}_2; w^\star) = 0.816511$.

**Theorem 3B (Exact N&S Condition for Worst-Case Operator-Norm Forgetting $F_{\max}$, $T = 2$).** *For any $(V_1, V_2)$ and any replay subspace $R \subseteq V_1$ of effective rank $m = \dim(P_2(R)) \in \{0, \dots, k\}$, $F_{\max}(P_1, \tilde{P}_2) = \max_{1 \le j \le k-m} f(\mu_j)$ (with the empty maximum at $m = k$ equal to $0$). Consequently, $F_{\max}(P_1, \tilde{P}_2) \le F_{\max}(P_1, P_2)$ for all replay subspaces $R \subseteq V_1$ **if and only if** either $k = 0$ (trivially benign, zero forgetting), or $k \ge 1$ and*
$$\frac{1}{2} \notin \big(\lambda_{\min}(A_0),\, \lambda_{\max}(A_0)\big) \setminus \mathrm{spec}(A_0),$$
*i.e., if and only if either $k = 0$, or $\theta_1 \ge \frac{\pi}{4}$, or $\theta_k \le \frac{\pi}{4}$, or $\frac{\pi}{4} \in \{\theta_1, \dots, \theta_k\}$.*

*Proof.* Since $F(\tilde{w}_2; w^\star) = \|\Pi_1 \tilde{P}_2 P_1 w^\star\|_2^2$, its supremum over $\|w^\star\|_2 \le 1$ is $\|\Pi_1 \tilde{P}_2 P_1\|_{\mathrm{op}}^2 = \lambda_{\max}(P_1 \tilde{P}_2 \Pi_1 \tilde{P}_2 P_1) = \lambda_{\max}(M_S - M_S^2) = \max_{j} f(\mu_j)$. By Cauchy interlacing, $\mu_j \in [\lambda_k, \lambda_1]$ for all $j$, so if $\lambda_1 \le \frac{1}{2}$ or $\lambda_k \ge \frac{1}{2}$, $f$ is monotone on $[\lambda_k, \lambda_1]$ and $f(\mu_j) \le \max(f(\lambda_1), f(\lambda_k)) = F_{\max}(P_1, P_2)$; if $\frac{1}{2} \in \mathrm{spec}(A_0)$, then $F_{\max}(P_1, P_2) = \frac{1}{4}$ is already the global maximum of $f$. Conversely, if $\lambda_k < \frac{1}{2} < \lambda_1$ and $\frac{1}{2} \notin \mathrm{spec}(A_0)$, then $F_{\max}(P_1, P_2) < \frac{1}{4}$, whereas the rank-1 pairing $u_1^\star \in \mathrm{span}(q_1, q_k)$ from Theorem 1 creates an eigenvalue $\mu = \frac{1}{2}$ of $M_S$, raising $F_{\max}(P_1, \tilde{P}_2)$ to $\frac{1}{4} > F_{\max}(P_1, P_2)$. $\blacksquare$

**Three-Way Hierarchy.** Pointwise benignness (Theorem 3A) strictly implies both isotropic benignness (Theorem 1) and worst-case $F_{\max}$ benignness (Theorem 3B), whereas Theorems 1 and 3B are **strictly incomparable**:
- $(\theta_1, \theta_2) = (\frac{\pi}{6}, \frac{\pi}{3})$ ($d_{01} = 0$): **isotropic benign** ($\theta_2 - \theta_1 = \frac{\pi}{6} \le \frac{\pi}{4}$), but **$F_{\max}$-harmful** ($F_{\max}$ jumps from $\frac{3}{16}$ to $\frac{1}{4}$).
- $(\theta_1, \theta_2, \theta_3) = (\frac{\pi}{12}, \frac{\pi}{4}, \frac{\pi}{2})$: **$F_{\max}$-benign** (already $\frac{1}{4}$), but **isotropic-harmful** ($\theta_3 - \theta_1 = \frac{5\pi}{12} > \frac{\pi}{4}$).

---

## 5. Random Sample Replay: Exact Closed Forms and Sharp Phase Transitions ($T = 2$)

We now characterize random replay of $m$ samples under both (a) Haar-random subspaces in $H = P_2(V_1)$ (isotropic/whitened replay) and (b) Mahdaviyeh et al.'s exact Gaussian Task-1 sample replay model (Sec. 3.2.1, Eq. 5).

### 5.1 Haar-Random Rank-$m$ Replay (Exact Closed Form for All $k, m$)

Let $\bar{\lambda} := \frac{1}{k}\sum_{i=1}^k \lambda_i$ and $V_\lambda := \frac{1}{k}\sum_{i=1}^k (\lambda_i - \bar{\lambda})^2$ denote the spectral mean and variance of $A_0$ on $H$ ($k \ge 2$). Note that $\frac{1}{k}\bar{F}(P_1, P_2) = \bar{\lambda}(1 - \bar{\lambda}) - V_\lambda$.

**Theorem 4A (Exact Haar-Random Replay Law).** *For $U \sim \mathrm{Haar}(\mathrm{Gr}(m, H))$ ($1 \le m \le k$, $k \ge 2$),*
$$\mathbb{E}_{U \sim \mathrm{Haar}}[\Delta \bar{F}(U)] = m \left[ \frac{k(k - m)}{(k - 1)(k + 2)}\, V_\lambda - \frac{1}{k}\, \bar{F}(P_1, P_2) \right].$$
*Consequently:*
1. *$\mathbb{E}_{U \sim \mathrm{Haar}}[\Delta \bar{F}(U)] \le 0$ **if and only if** either $V_\lambda = 0$ (all active eigenvalues coincide, in which case $\mathbb{E}[\Delta\bar{F}(U)] = -\frac{m}{k}\bar{F}(P_1, P_2) \le 0$ for every $m \in [k]$) or $V_\lambda > 0$ and*
   $$m \ge k - \frac{(k - 1)(k + 2)}{k^2}\, \frac{\bar{F}(P_1, P_2)}{V_\lambda}.$$
2. *$\mathbb{E}_{U \sim \mathrm{Haar}}[\Delta \bar{F}(U)]$ is an exact concave parabola in $m$ passing through $0$ at $m = 0$ and $-\bar{F}(P_1, P_2)$ at $m = k$, so Haar-random replay is benign for **all** $m \in [k]$ iff it is benign at $m = 1$, i.e., iff $\frac{2k + 2}{k + 2} V_\lambda \le \bar{\lambda}(1 - \bar{\lambda})$.*

*Proof.* Write $\Pi_U = O D_m O^\top$ with $O \sim \mathrm{Haar}(O(k))$ and $D_m = \mathrm{diag}(I_m, 0_{k-m})$, and let $T_1 = \mathrm{tr}(A_0) = k\bar{\lambda}$, $T_2 = \mathrm{tr}(A_0^2) = k(V_\lambda + \bar{\lambda}^2)$, $B = O^\top A_0 O$. By $O(k)$-invariance, $\mathbb{E}[\mathrm{tr}(\Pi_U A_0)] = \frac{m}{k} T_1$ and $\mathbb{E}[\mathrm{tr}(\Pi_U A_0^2)] = \frac{m}{k} T_2$. For $B_{aa} = u^\top A_0 u$ with $u \sim \mathrm{Unif}(\mathbb{S}^{k-1})$, using $\mathbb{E}[u_i^4] = \frac{3}{k(k+2)}$ and $\mathbb{E}[u_i^2 u_j^2] = \frac{1}{k(k+2)}$ ($i \neq j$),
$$\mathbb{E}[B_{aa}^2] = \frac{2 T_2 + T_1^2}{k(k+2)}.$$
Since $\sum_{a,b=1}^k B_{ab}^2 = \mathrm{tr}(B^2) = T_2$, off-diagonal symmetry yields $\mathbb{E}[B_{ab}^2] = \frac{k T_2 - T_1^2}{k(k-1)(k+2)}$ ($a \neq b$). Summing over $1 \le a, b \le m$,
$$\mathbb{E}[\mathrm{tr}((\Pi_U A_0 \Pi_U)^2)] = m \mathbb{E}[B_{aa}^2] + m(m-1)\mathbb{E}[B_{ab}^2] = \frac{m\big((km + k - 2) T_2 + (k - m) T_1^2\big)}{k(k-1)(k+2)}.$$
Substituting into Proposition 1.2(2) and rewriting $(T_1, T_2)$ in terms of $(\bar{\lambda}, V_\lambda)$ simplifies identically to the stated formula. $\blacksquare$

---

### 5.2 True Gaussian Task-1 Sample Replay (Exact $k = 2$ Phase Transition & Schwinger Integral)

Under Mahdaviyeh et al. (2025, Sec. 3.2.1, Eq. 5), each replayed sample from Task 1 has the form $x_j = W_1 z_j$ with $z_j \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}(0, \frac{1}{k_1} I_{k_1})$. Projecting $x_j$ into $H = P_2(V_1)$ annihilates $M_{00}$, preserves $M_{01}$ with scale $1 = \sin(\frac{\pi}{2})$, and maps $e_i \mapsto -s_i q_i$ with scale $s_i = \sin\theta_i$. Hence, up to the irrelevant common scalar $k_1^{-1/2}$ and coordinate signs, the $m$ projected replay vectors $\tilde{z}_1, \dots, \tilde{z}_m \in H$ are **exact i.i.d. Gaussians**:
$$\tilde{z}_j \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}(0, \Sigma), \qquad \Sigma := I_H - A_0 = \mathrm{diag}(s_1^2, \dots, s_k^2), \quad s_i = \sin\theta_i \in (0, 1].$$

**Theorem 4B (Exact Gaussian Rank-1 Replay: Closed Form for $k = 2$ & General-$k$ Schwinger Integral).**
1. *(Exact $k = 2$ Closed Form.) For any two active principal angles $\theta_1, \theta_2 \in (0, \frac{\pi}{2}]$ ($s_i = \sin\theta_i$), rank-1 Gaussian Task-1 replay satisfies*
   $$\mathbb{E}_{\mathrm{Gauss},\, m=1}[\Delta \bar{F}] = s_1^4 + s_2^4 - \frac{1}{2} s_1 s_2 (s_1^2 + s_2^2) - (s_1^2 - s_1 s_2 + s_2^2).$$
   *In particular, for Mahdaviyeh et al.'s $d = 3$ setting (Theorem C.1, where $s_1 = \epsilon = \sin\theta_1$ and $s_2 = 1$ from $V_1 \cap V_2^\perp \neq \{0\}$),*
   $$\mathbb{E}_{\mathrm{Gauss},\, m=1}[\Delta \bar{F}] = \frac{1}{2}\epsilon(1 - \epsilon^2)(1 - 2\epsilon), \qquad \frac{\mathbb{E}_{\mathrm{Gauss},\, m=1}[\bar{F}(\tilde{w}_2)]}{\bar{F}(w_2)} = \frac{1}{2\epsilon}.$$
   *Hence random rank-1 replay is strictly harmful **if and only if** $0 < \epsilon < \frac{1}{2}$ (i.e., $0 < \theta_1 < \frac{\pi}{6}$). At $\epsilon = \frac{1}{\sqrt{63}}$ (Claim C.3 of Mahdaviyeh et al.), the exact expectation in Eq. (58) is $\frac{\sqrt{63}}{2} \approx 3.968627$ (sharpening their lower bound of $1.4$).*
2. *(Exact General-$k$ Schwinger Integral.) For arbitrary $k \ge 2$ and active angles $\theta_1, \dots, \theta_k \in (0, \frac{\pi}{2}]$ ($c_i^2 = 1 - s_i^2$), defining $\Phi(t) := \prod_{j=1}^k (1 + 2 t s_j^2)^{-1/2}$ and $r_i(t) := \frac{s_i^2}{1 + 2 t s_i^2}$,*
   $$\mathbb{E}_{\mathrm{Gauss},\, m=1}[\Delta \bar{F}] = \int_0^\infty \left[\sum_{i=1}^k (2 c_i^4 - c_i^2) r_i(t) - t\left(\left(\sum_{i=1}^k c_i^2 r_i(t)\right)^2 + 2\sum_{i=1}^k c_i^4 r_i(t)^2\right)\right] \Phi(t)\, dt.$$

*Proof.*
(1) For $k = 2$, $u = \frac{\Sigma^{1/2} g}{\|\Sigma^{1/2} g\|_2}$ with $g = (g_1, g_2) \sim \mathcal{N}(0, I_2)$. Writing $(g_1, g_2) = (R\cos\phi, R\sin\phi)$ with $\phi \sim \mathrm{Unif}[0, 2\pi]$, set $W := u_1^2 = \frac{s_1^2 \cos^2\phi}{s_1^2 \cos^2\phi + s_2^2 \sin^2\phi}$. By the standard contour integral $\frac{1}{2\pi}\int_0^{2\pi} \frac{a\cos^2\phi}{a\cos^2\phi + b\sin^2\phi}\,d\phi = \frac{\sqrt{a}}{\sqrt{a}+\sqrt{b}}$ ($a, b > 0$) and differentiation with respect to $a$,
$$\mathbb{E}[W] = \frac{s_1}{s_1 + s_2}, \qquad \mathbb{E}[1-W] = \frac{s_2}{s_1 + s_2}, \qquad \mathbb{E}[W(1-W)] = \frac{s_1 s_2}{2(s_1 + s_2)^2}.$$
Substituting into $\Delta \bar{F}(W) = W(1-W)(s_2^2 - s_1^2)^2 - W s_1^2(1-s_1^2) - (1-W) s_2^2(1-s_2^2)$ cancels $(s_1 + s_2)$ identically (via $s_1^3 + s_2^3 = (s_1+s_2)(s_1^2 - s_1 s_2 + s_2^2)$ and $s_1^5 + s_2^5 = (s_1+s_2)(s_1^4 - s_1^3 s_2 + s_1^2 s_2^2 - s_1 s_2^3 + s_2^4)$), yielding the stated polynomial. Setting $s_1 = \epsilon, s_2 = 1$ gives $\frac{1}{2}\epsilon(1 - \epsilon^2)(1 - 2\epsilon)$.

(2) Write $X := \sum_{j=1}^k s_j^2 g_j^2$ and apply the Schwinger identities $X^{-1} = \int_0^\infty e^{-t X}\, dt$ and $X^{-2} = \int_0^\infty t e^{-t X}\, dt$. By Tonelli's theorem and the Gaussian moments $\mathbb{E}[e^{-t s^2 g^2}] = (1 + 2 t s^2)^{-1/2}$, $\mathbb{E}[g^2 e^{-t s^2 g^2}] = (1 + 2 t s^2)^{-3/2}$, $\mathbb{E}[g^4 e^{-t s^2 g^2}] = 3(1 + 2 t s^2)^{-5/2}$, we obtain $\mathbb{E}[p_i] = \int_0^\infty r_i(t) \Phi(t)\, dt$, $\mathbb{E}[p_i p_\ell] = \int_0^\infty t r_i(t) r_\ell(t) \Phi(t)\, dt$ ($i \neq \ell$), and $\mathbb{E}[p_i^2] = 3\int_0^\infty t r_i(t)^2 \Phi(t)\, dt$. Substituting into Proposition 1.2(3) gives the integral. $\blacksquare$

---

### 5.3 Exact Beta–Sherman–Morrison Law for the Spike Model (Sharpening Theorem 3.5 to All $d, m$)

Consider the rank-1 spike geometry of Mahdaviyeh et al.'s Theorem 3.5: $r = 1$ nontrivial principal angle $\theta_1 = \arcsin\epsilon \in (0, \frac{\pi}{2})$ ($\lambda_1 = 1 - \epsilon^2$) and $d_{01} = k - 1 \ge 1$ orthogonal directions in $V_1 \cap V_2^\perp$ ($\lambda_2 = \dots = \lambda_k = 0$), so $k = d - 1 \ge 2$ when $k_1 = d - 1, k_2 = 1$. Theorem 3.5 of Mahdaviyeh et al. proved harmful random replay only under the restrictive Johnson–Lindenstrauss conditions $d > 120$, $15 m < d - 1$, and $d - 1 < \frac{\exp(m \log m)}{97}$. We eliminate **all three restrictions** and compute the exact finite-sample law.

**Theorem 4C (Exact Beta–Sherman–Morrison Law & Sharp Three-Regime Blowup).** *In the spike geometry ($r = 1$, $s_1 = \epsilon \in (0, 1)$, $d_{01} = k - 1 \ge 1$), let $U = \mathrm{span}(\tilde{z}_1, \dots, \tilde{z}_m) \subseteq H$ be spanned by $m \in \{1, \dots, k - 1\}$ i.i.d. Gaussian Task-1 replay samples. Define $Y := \|\Pi_U q_1\|_2^2 \in (0, 1)$.*
1. *(Exact Finite-Sample Law.) Let $B \sim \mathrm{Beta}(\frac{m}{2}, \frac{k - m}{2})$. Then*
   $$Y \stackrel{d}{=} \frac{\epsilon^2 B}{1 - B + \epsilon^2 B}, \qquad \Delta \bar{F}(Y) = (1 - \epsilon^2) Y \Big[(1 - 2\epsilon^2) - (1 - \epsilon^2) Y\Big].$$
2. *(Harmful Replay for EVERY $k \ge 2$ and EVERY $m \in \{1, \dots, k - 1\}$.) As $\epsilon \to 0^+$, the forgetting amplification ratio obeys the exact three-regime asymptotic:*
   $$\frac{\mathbb{E}[\bar{F}(\tilde{w}_2)]}{\bar{F}(w_2)} = \begin{cases} \dfrac{k - 2}{k - m - 2} + o(1) & \text{if } 1 \le m \le k - 3, \\[10pt] (k - 2)\ln(1/\epsilon) + 1 - \dfrac{k - 2}{2}\big(\psi(k/2) + \gamma + 1\big) + o(1) & \text{if } m = k - 2, \\[10pt] \dfrac{\sqrt{\pi}\,\Gamma(k/2)}{2\,\Gamma((k-1)/2)}\, \dfrac{1}{\epsilon} + O(1) & \text{if } m = k - 1, \end{cases}$$
   *where $\psi$ is the digamma function and $\gamma$ is the Euler–Mascheroni constant. In particular, for **every** $d \ge 3$ and **every** $m \in \{1, \dots, d - 2\}$ (all the way up to one sample short of full recovery), there exists $\epsilon_0(d, m) > 0$ such that $m$-sample random replay strictly increases expected forgetting for all $\epsilon \in (0, \epsilon_0)$—and the relative forgetting blowup diverges to $+\infty$ at $m = k - 2$ and $m = k - 1$.*
3. *(Asymptotic Tightness of the $\frac{\pi}{4}$ Threshold for Random Replay.) For any fixed $\theta_1 \in (0, \frac{\pi}{4})$ (i.e., $0 < \epsilon < \frac{\sqrt{2}}{2}$) and $m = 1$, whenever $k > 5 + \frac{3\epsilon^2(2 - 3\epsilon^2)}{1 - 2\epsilon^2}$, random rank-1 Gaussian replay is strictly harmful: $\mathbb{E}[\Delta \bar{F}(Y)] > 0$. Thus the $\frac{\pi}{4}$ threshold of Theorem 1 / Proposition 3.6 is asymptotically tight even under random Gaussian replay as $k \to \infty$.*

*Proof.*
(1) Write the $m \times k$ data matrix of projected samples as $\tilde{Z} = G \Sigma^{1/2} = [\epsilon g,\; G_0]$, where $g \sim \mathcal{N}(0, I_m)$ and $G_0 \in \mathbb{R}^{m \times (k-1)}$ has i.i.d. $\mathcal{N}(0, 1)$ entries independent of $g$. Since $m \le k - 1$, $G_0 G_0^\top$ is almost surely invertible (Wishart $W_m(I_m, k - 1)$), and $\Pi_U = \tilde{Z}^\top (\tilde{Z}\tilde{Z}^\top)^{-1} \tilde{Z}$. Thus
$$Y = q_1^\top \Pi_U q_1 = \epsilon^2 g^\top (G_0 G_0^\top + \epsilon^2 g g^\top)^{-1} g = \frac{\epsilon^2 Q}{1 + \epsilon^2 Q}, \qquad Q := g^\top (G_0 G_0^\top)^{-1} g,$$
by the Sherman–Morrison formula. By Hotelling's $T^2$ theorem, $\frac{k - m}{m} Q \sim F(m, k - m)$, equivalently $B := \frac{Q}{1 + Q} \sim \mathrm{Beta}(\frac{m}{2}, \frac{k - m}{2})$. Substituting $Q = \frac{B}{1 - B}$ gives $Y \stackrel{d}{=} \frac{\epsilon^2 B}{1 - B + \epsilon^2 B}$. Since $A_0 = (1 - \epsilon^2) q_1 q_1^\top$, $M_S = Q_S A_0 Q_S$ has rank 1 with sole nonzero eigenvalue $(1 - \epsilon^2)(1 - Y)$, so $\bar{F}(\tilde{w}_2) = (1-\epsilon^2)(1-Y)(1 - (1-\epsilon^2)(1-Y))$ and subtracting $\bar{F}(w_2) = \epsilon^2(1-\epsilon^2)$ gives $\Delta \bar{F}(Y)$.

(2) Divide $\Delta \bar{F}(Y)$ by $\bar{F}(w_2) = \epsilon^2(1 - \epsilon^2)$: $\frac{\mathbb{E}[\bar{F}(\tilde{w}_2)]}{\bar{F}(w_2)} = 1 + \frac{(1 - 2\epsilon^2)\mathbb{E}[Y] - (1-\epsilon^2)\mathbb{E}[Y^2]}{\epsilon^2}$.
- *If $m \le k - 3$:* Then $k - m \ge 3$, so $\mathbb{E}[Q] = \frac{m}{k - m - 2} < \infty$. Since $0 \le \frac{Y}{\epsilon^2} = \frac{Q}{1 + \epsilon^2 Q} \le Q$ and $\frac{Y^2}{\epsilon^2} = \frac{\epsilon^2 Q^2}{(1 + \epsilon^2 Q)^2} \le Q \cdot \frac{\epsilon^2 Q}{1 + \epsilon^2 Q} \to 0$ dominated by $Q$, dominated convergence yields $\lim_{\epsilon \to 0^+} \frac{\mathbb{E}[Y]}{\epsilon^2} = \frac{m}{k - m - 2}$ and $\lim_{\epsilon \to 0^+} \frac{\mathbb{E}[Y^2]}{\epsilon^2} = 0$, giving ratio $1 + \frac{m}{k - m - 2} = \frac{k - 2}{k - m - 2}$.
- *If $m = k - 2$:* $B \sim \mathrm{Beta}(\frac{k-2}{2}, 1)$ has density $\frac{k-2}{2} x^{\frac{k-4}{2}}$. Then
  $$\frac{\mathbb{E}[Y]}{\epsilon^2} = \frac{k-2}{2}\int_0^1 \frac{x^{\frac{k-2}{2}}}{1 - x + \epsilon^2 x}\, dx = \frac{k-2}{2}\left[\int_0^1 \frac{dx}{1 - x + \epsilon^2 x} - \int_0^1 \frac{1 - x^{\frac{k-2}{2}}}{1 - x + \epsilon^2 x}\, dx\right] = (k-2)\ln(1/\epsilon) - \frac{k-2}{2}\big(\psi(k/2) + \gamma\big) + o(1),$$
  using $\int_0^1 \frac{1 - x^r}{1 - x}\, dx = \psi(r + 1) + \gamma$. Meanwhile, substituting $1 - x = \epsilon^2 u$ gives $\frac{\mathbb{E}[Y^2]}{\epsilon^2} = \frac{k-2}{2}\int_0^{1/\epsilon^2} \frac{(1 - \epsilon^2 u)^{k/2}}{(u + 1 - \epsilon^2 u)^2}\, du \to \frac{k-2}{2}\int_0^\infty \frac{du}{(1+u)^2} = \frac{k-2}{2}$. Combining yields the exact digamma expansion.
- *If $m = k - 1$:* $B \sim \mathrm{Beta}(\frac{k-1}{2}, \frac{1}{2})$. Setting $B = \cos^2\phi$ ($\phi \in [0, \frac{\pi}{2}]$) and $\phi = \epsilon u$:
  $$\frac{\mathbb{E}[Y]}{\epsilon} = \frac{2\,\Gamma(k/2)}{\sqrt{\pi}\,\Gamma((k-1)/2)} \int_0^{\pi/(2\epsilon)} \frac{\cos^k(\epsilon u)}{\frac{\sin^2(\epsilon u)}{\epsilon^2} + \cos^2(\epsilon u)}\, du \longrightarrow \frac{2\,\Gamma(k/2)}{\sqrt{\pi}\,\Gamma((k-1)/2)} \cdot \frac{\pi}{2} = \frac{\sqrt{\pi}\,\Gamma(k/2)}{\Gamma((k-1)/2)},$$
  and identically $\frac{\mathbb{E}[Y^2]}{\epsilon} \to \frac{2\,\Gamma(k/2)}{\sqrt{\pi}\,\Gamma((k-1)/2)} \int_0^\infty \frac{du}{(1+u^2)^2} = \frac{1}{2}\frac{\sqrt{\pi}\,\Gamma(k/2)}{\Gamma((k-1)/2)}$. Subtracting gives the exact coefficient $\frac{\sqrt{\pi}\,\Gamma(k/2)}{2\,\Gamma((k-1)/2)}$.

(3) For $m = 1$ and $k \ge 6$, $Q = \frac{\chi_1^2}{\chi_{k-1}^2}$ has exact moments $\mathbb{E}[Q] = \frac{1}{k - 3}$ and $\mathbb{E}[Q^2] = \frac{3}{(k-3)(k-5)}$. Since $\epsilon^2 Q - \epsilon^4 Q^2 \le Y \le \epsilon^2 Q$ and $Y^2 \le \epsilon^4 Q^2$,
$$\mathbb{E}[\Delta \bar{F}(Y)] \ge (1 - \epsilon^2)\Big[(1 - 2\epsilon^2)(\epsilon^2 \mathbb{E}[Q] - \epsilon^4 \mathbb{E}[Q^2]) - (1 - \epsilon^2)\epsilon^4 \mathbb{E}[Q^2]\Big] = \frac{\epsilon^2(1-\epsilon^2)}{k - 3}\left[(1 - 2\epsilon^2) - \frac{3\epsilon^2(2 - 3\epsilon^2)}{k - 5}\right] > 0$$
whenever $\epsilon < \frac{1}{\sqrt{2}}$ and $k > 5 + \frac{3\epsilon^2(2 - 3\epsilon^2)}{1 - 2\epsilon^2}$. $\blacksquare$

---

## 6. Extension to $T \ge 3$ Tasks and Empirical Forgetting $F_S(w_T)$

We now lift the theory to arbitrary horizons $T \ge 2$, arbitrary replay steps $t \in \{2, \dots, T\}$, and arbitrary positive semidefinite historical evaluation metrics $\bar{M}_{<T} \succeq 0$—covering **both** average-case forgetting ($\bar{M}_{<T} = \bar{\Pi}_{<T} := \frac{1}{T-1}\sum_{s=1}^{T-1} \Pi_s$) **and** empirical Gram-matrix forgetting $F_S(w_T)$ ($\bar{M}_{<T} = \bar{G}_{<T} := \frac{1}{T-1}\sum_{s=1}^{T-1} X_s^\top X_s$).

### 6.1 Unified Master Formula and Universal Rank-1 Reduction ($T \ge 2$)

Fix a task sequence $(V_1, \dots, V_T)$ and any step $t \in \{2, \dots, T\}$ at which we replay a subspace $R \subseteq \sum_{s=1}^{t-1} V_s$, replacing $P_t$ by $\tilde{P}_t = P_t - \Pi_U$ with $U = P_t(R) \subseteq H_t^{\mathrm{avail}} := P_t\!\left(\sum_{s=1}^{t-1} V_s\right) \subseteq V_t^\perp$. Define:
- **Prior isotropic error covariance** entering step $t$: $\Sigma_{t-1} := (P_{t-1}\cdots P_1)(P_{t-1}\cdots P_1)^\top \succeq 0$.
- **Future backward-propagated evaluation operator** from step $T$ back to step $t$: $G_{>t} := (P_T \cdots P_{t+1})^\top \bar{M}_{<T} (P_T \cdots P_{t+1}) \succeq 0$ (with $G_{>T} := \bar{M}_{<T}$ at the last step $t = T$).
- **Restricted active operators** on $H_t := H_t^{\mathrm{avail}}$:
  $$C_t := (P_t G_{>t} P_t)|_{H_t} \succeq 0, \qquad D_t := (P_t \Sigma_{t-1} P_t)|_{H_t} \succeq 0.$$
  (At $t = T$ with $\bar{M}_{<T} = \bar{\Pi}_{<T}$, note that $C_T \succ 0$ on $H_T$ since $\mathrm{ran}(\bar{\Pi}_{<T}) = \sum_{s=1}^{T-1} V_s$; at $T = 2$, $C_2 = I_H - A_0$ and $D_2 = A_0$.)

**Theorem 5 (Unified Master Formula & Universal Rank-1 Reduction Principle for All $T \ge 2$).** *For every horizon $T \ge 2$, every step $t \in \{2, \dots, T\}$, every evaluation metric $\bar{M}_{<T} \succeq 0$, and every replay subspace $R \subseteq \sum_{s=1}^{t-1} V_s$ with $U = P_t(R) \subseteq H_t$ and $S = H_t \ominus U$:*
1. *(Exact Decoupling & Master Identity.) Writing $C_t = \begin{pmatrix} C_{UU} & C_{US} \\ C_{SU} & C_{SS} \end{pmatrix}$ and $D_t = \begin{pmatrix} D_{UU} & D_{US} \\ D_{SU} & D_{SS} \end{pmatrix}$ on $H_t = U \oplus S$,*
   $$\Delta_t \bar{F}_T(U) := \bar{F}_T(\tilde{w}_T) - \bar{F}_T(w_T) = \mathrm{tr}(\Pi_U C_t \Pi_U D_t) - \mathrm{tr}\big(\Pi_U (C_t D_t + D_t C_t)\big) = -2\,\mathrm{tr}(C_{US} D_{SU}) - \mathrm{tr}(C_{UU} D_{UU}).$$
2. *(Exact Rank-1 Spectral Decomposition.) If $\{u_1, \dots, u_m\}$ is an orthonormal eigenbasis of $\Pi_U C_t \Pi_U$ on $U$ (or of $\Pi_U D_t \Pi_U$ on $U$), then*
   $$\Delta_t \bar{F}_T(U) = \sum_{a=1}^m \Big[(u_a^\top C_t u_a)(u_a^\top D_t u_a) - u_a^\top (C_t D_t + D_t C_t) u_a\Big] = \sum_{a=1}^m \Delta_t \bar{F}_T(\mathrm{span}(u_a)).$$
3. *(Universal Rank-1 Reduction.) Every replay subspace $R \subseteq \sum_{s=1}^{t-1} V_s$ of **any** dimension $m$ is benign at step $t$ **if and only if** every **rank-1** replay vector $v \in \sum_{s=1}^{t-1} V_s$ is benign at step $t$:*
   $$\Delta_t \bar{F}_T(U) \le 0 \quad \forall U \subseteq H_t \quad \Longleftrightarrow \quad (u^\top C_t u)(u^\top D_t u) \le u^\top (C_t D_t + D_t C_t) u \quad \forall u \in H_t,\, \|u\|_2 = 1.$$

*Proof.*
(1) Decompose $V_t^\perp = H_t \oplus M_{\le t}$, where $M_{\le t} := \bigcap_{s=1}^t V_s^\perp$. For every $z \in M_{\le t}$, $P_s z = z$ for all $s \le t$, so $(P_t \Sigma_{t-1} P_t) z = z$. Because $P_t \Sigma_{t-1} P_t$ is symmetric, it leaves both $M_{\le t}$ and $H_t = V_t^\perp \ominus M_{\le t}$ invariant: $(P_t \Sigma_{t-1} P_t)|_{V_t^\perp} = D_t \oplus I_{M_{\le t}}$. Now $\bar{F}_T(w_T) = \mathrm{tr}(G_{>t} P_t \Sigma_{t-1} P_t) = \mathrm{tr}((P_t G_{>t} P_t)(P_t \Sigma_{t-1} P_t))$, and after replacing $P_t$ by $\tilde{P}_t = P_t - \Pi_U$ with $\Pi_U$ supported in $H_t$:
$$\Delta_t \bar{F}_T(U) = \mathrm{tr}\big((P_t - \Pi_U)(P_t G_{>t} P_t)(P_t - \Pi_U)(P_t \Sigma_{t-1} P_t)\big) - \mathrm{tr}\big((P_t G_{>t} P_t)(P_t \Sigma_{t-1} P_t)\big)$$
$$= \mathrm{tr}\big(\Pi_U (P_t G_{>t} P_t) \Pi_U (P_t \Sigma_{t-1} P_t)\big) - \mathrm{tr}\big(\Pi_U (P_t G_{>t} P_t)(P_t \Sigma_{t-1} P_t) + (P_t \Sigma_{t-1} P_t)(P_t G_{>t} P_t)\Pi_U\big).$$
Because $P_t \Sigma_{t-1} P_t$ leaves $H_t$ invariant, $(P_t \Sigma_{t-1} P_t)\Pi_U = \Pi_{H_t}(P_t \Sigma_{t-1} P_t)\Pi_U = D_t \Pi_U$ and $\Pi_U(P_t \Sigma_{t-1} P_t) = \Pi_U D_t$, so the $M_{\le t}$ block cancels identically in every trace term, leaving $\mathrm{tr}(\Pi_U C_t \Pi_U D_t) - \mathrm{tr}(\Pi_U(C_t D_t + D_t C_t))$. Substituting the $U \oplus S$ block form gives $-2\,\mathrm{tr}(C_{US} D_{SU}) - \mathrm{tr}(C_{UU} D_{UU})$.

(2) Let $\{u_1, \dots, u_m\}$ be an orthonormal eigenbasis of $\Pi_U C_t \Pi_U$ on $U$. Then $\Pi_U C_t \Pi_U = \sum_{a=1}^m (u_a^\top C_t u_a)\, u_a u_a^\top$ and $\Pi_U = \sum_{a=1}^m u_a u_a^\top$, hence
$$\Delta_t \bar{F}_T(U) = \sum_{a=1}^m (u_a^\top C_t u_a)\,\mathrm{tr}(u_a u_a^\top D_t) - \sum_{a=1}^m u_a^\top (C_t D_t + D_t C_t) u_a = \sum_{a=1}^m \Delta_t \bar{F}_T(\mathrm{span}(u_a)).$$

(3) Immediate from (2). $\blacksquare$

---

### 6.2 Impossibility of Any Pairwise Principal-Angle Threshold for $T \ge 3$

At $T = 2$, $C_2 = I - A_0$ and $D_2 = A_0$ always commute and satisfy $C_2 + D_2 = I$. For $T \ge 3$, $C_T$ and $D_T$ **need not commute**—which causes the anticommutator $C_T D_T + D_T C_T$ to acquire a negative eigenvalue even when *every* pair of tasks is arbitrarily close to orthogonal.

**Theorem 6 (No Pairwise Principal-Angle Threshold Exists for $T \ge 3$, with Sharp Dimension Threshold $d \ge T + 1$).** *Fix any horizon $T \ge 3$.*
1. *(Sharpness of $d \ge T + 1$.) Whenever $d \le T$, no sequence of $T$ overparameterized tasks ($k_t < d$) with $\dim(H_T^{\mathrm{avail}}) \ge 2$ (necessary for strictly harmful replay at step $T$) can satisfy $\max_{1 \le s < t \le T} \|P_s P_t\|_{\mathrm{op}} < \frac{1}{T - 1}$.*
2. *(Arbitrarily Small Pairwise Overlaps Yield Harmful Replay for All $d \ge T + 1$.) For every $d \ge T + 1$ and every $\varepsilon \in (0, \frac{1}{2})$, there exists a sequence of $T$ tasks $(V_1, \dots, V_T)$ in $\mathbb{R}^d$ with zero pairwise shared null space ($V_s^\perp \cap V_t^\perp = \{0\}$ for all $s \neq t$) such that:*
   - *(a) All pairwise null-space overlaps are arbitrarily small:*
     $$\max_{1 \le s < t \le T} \|P_s P_t\|_{\mathrm{op}} \le \varepsilon(1 + \varepsilon)$$
     *(i.e., every pairwise principal angle between every pair of tasks is within $O(\varepsilon)$ of $\frac{\pi}{2}$);*
   - *(b) Yet there exists a single rank-1 replay vector $v \in V_1 + \dots + V_{T-1}$ at task $T$ that strictly increases isotropic expected forgetting:*
     $$\Delta_T \bar{F}_T(v) = \frac{\varepsilon^{2T + 2}}{4(T - 1)^2}\big(1 + \sqrt{2}\,\varepsilon + O(\varepsilon^2)\big) = \frac{\varepsilon^{2T + 2}}{4(T - 1)^2}\big(1 + O(\varepsilon)\big) > 0.$$

*Proof.*
(1) Let $r_t := \mathrm{rank}(P_t) \ge 1$ ($t \in [T]$). For replay at step $T$ to be strictly harmful, we must have $r_T \ge \dim(H_T^{\mathrm{avail}}) \ge 2$ (if $\dim(H_T^{\mathrm{avail}}) \le 1$, then any nonzero $U = H_T^{\mathrm{avail}}$ yields $\Delta_T \bar{F}_T(U) = -\mathrm{tr}(C_T D_T) \le 0$). Thus $R := \sum_{t=1}^T r_t \ge (T - 1) + 2 = T + 1$. If $d \le T < R$, let $U_t \in \mathbb{R}^{d \times r_t}$ have orthonormal columns spanning $\mathrm{ran}(P_t)$ and set $U := [U_1, \dots, U_T] \in \mathbb{R}^{d \times R}$. Since $R > d$, the Gram matrix $G := U^\top U \in \mathbb{R}^{R \times R}$ has a nonzero kernel vector $x = (x_1, \dots, x_T) \in \ker(G)$. Selecting $t^\star \in \arg\max_t \|x_t\|_2 > 0$, the $t^\star$-th block row of $Gx = 0$ gives
$$x_{t^\star} = -\sum_{s \neq t^\star} U_{t^\star}^\top U_s x_s \implies \|x_{t^\star}\|_2 \le \sum_{s \neq t^\star} \|P_{t^\star} P_s\|_{\mathrm{op}}\, \|x_s\|_2 \le (T - 1) \max_{s < t} \|P_s P_t\|_{\mathrm{op}}\, \|x_{t^\star}\|_2,$$
forcing $\max_{s < t} \|P_s P_t\|_{\mathrm{op}} \ge \frac{1}{T - 1}$.

(2) Fix $d \ge T + 1$ with orthonormal basis $\{e_1, \dots, e_d\}$, and place $\mathrm{span}(e_{T+2}, \dots, e_d)$ inside every $V_t$ so every null-space projection $P_t$ is supported on $\mathbb{R}^{T+1} = \mathrm{span}(e_1, \dots, e_{T+1})$. Define the chained rank-1 null spaces for $t = 1, \dots, T - 1$ and the rank-2 null space at $t = T$:
- $P_T := e_1 e_1^\top + e_2 e_2^\top$ ($H_T = \mathrm{span}(e_1, e_2)$);
- $P_{T-1} := b_{T-1} b_{T-1}^\top$ with $b_{T-1} := \varepsilon e_1 + \sqrt{1 - \varepsilon^2}\, e_3$;
- $P_{T-2} := b_{T-2} b_{T-2}^\top$ with $b_{T-2} := \frac{\varepsilon}{\sqrt{2}}(e_1 + e_2) + \varepsilon e_3 + \sqrt{1 - 2\varepsilon^2}\, e_4$;
- For $s = T - 3, T - 4, \dots, 1$ (when $T \ge 4$): $P_s := b_s b_s^\top$ with $b_s := \varepsilon e_{T + 1 - s} + \sqrt{1 - \varepsilon^2}\, e_{T + 2 - s}$.

*Pairwise overlaps:* All $b_s$ are unit vectors (valid for all $\varepsilon \in (0, \frac{1}{2})$ since $1 - 2\varepsilon^2 > \frac{1}{2}$). For $t = T$: $\|P_T b_{T-1}\|_2 = \varepsilon$, $\|P_T b_{T-2}\|_2 = \varepsilon$, and $\|P_T b_s\|_2 = 0$ for $s \le T - 3$. For $1 \le s < t \le T - 1$: $|b_{T-2}^\top b_{T-1}| = \varepsilon\sqrt{1 - \varepsilon^2} + \frac{\varepsilon^2}{\sqrt{2}} \le \varepsilon(1 + \varepsilon)$, $|b_{T-3}^\top b_{T-2}| = \varepsilon\sqrt{1 - 2\varepsilon^2} < \varepsilon$, $|b_s^\top b_{s+1}| = \varepsilon\sqrt{1 - \varepsilon^2} < \varepsilon$ for $1 \le s \le T - 4$, and $b_s^\top b_t = 0$ whenever $t - s \ge 2$. Since $\varepsilon(1 + \varepsilon) < \frac{3}{4} < 1$, all pairwise overlaps are $\le \varepsilon(1 + \varepsilon)$ and $V_s^\perp \cap V_t^\perp = \{0\}$ for all $s \neq t$. Moreover, $b_{T-1}, b_{T-2}$ are linearly independent, so $V_{T-1} + V_{T-2} = (\mathrm{span}(b_{T-1}) \cap \mathrm{span}(b_{T-2}))^\perp = \mathbb{R}^d$, giving $H_T^{\mathrm{avail}} = P_T(\sum_{s=1}^{T-1} V_s) = \mathrm{span}(e_1, e_2)$.

*Active operators on $H_T = \mathrm{span}(e_1, e_2)$:* For $s \le T - 3$, $P_T b_s = 0$ implies $P_T \Pi_s P_T|_{H_T} = I_2$. Hence
$$C_T = \frac{1}{T - 1}\sum_{s=1}^{T-1} (P_T \Pi_s P_T)\Big|_{H_T} = I_2 - E_T, \qquad E_T := \frac{1}{T - 1}\big(P_T P_{T-1} P_T + P_T P_{T-2} P_T\big)\Big|_{H_T} = \frac{\varepsilon^2}{2(T - 1)}\begin{pmatrix} 3 & 1 \\ 1 & 1 \end{pmatrix}.$$
Meanwhile, multiplying the rank-1 projections $P_{T-1} \cdots P_1 = \big(\prod_{s=1}^{T-2} (b_{s+1}^\top b_s)\big) b_{T-1} b_1^\top$ yields
$$D_T = (P_T \Sigma_{T-1} P_T)\Big|_{H_T} = \alpha_T\, e_1 e_1^\top, \qquad \alpha_T := \varepsilon^2 \prod_{s=1}^{T-2} (b_{s+1}^\top b_s)^2 = \varepsilon^{2(T - 1)}\big(1 + \sqrt{2}\,\varepsilon + O(\varepsilon^2)\big) > 0,$$
where the leading $1 + \sqrt{2}\,\varepsilon$ correction arises from $(b_{T-1}^\top b_{T-2})^2 = \varepsilon^2(\sqrt{1 - \varepsilon^2} + \frac{\varepsilon}{\sqrt{2}})^2 = \varepsilon^2(1 + \sqrt{2}\,\varepsilon + O(\varepsilon^2))$ while all remaining factors are $\varepsilon^2(1 - O(\varepsilon^2))$.

*Harmful rank-1 replay:* Choose the unit vector $u = \delta e_1 + \sqrt{1 - \delta^2}\, e_2 \in H_T^{\mathrm{avail}}$ with $\delta := \frac{\varepsilon^2}{2(T - 1)} \in (0, \frac{1}{16})$, and orthogonal complement $w = \sqrt{1 - \delta^2}\, e_1 - \delta e_2$. By Theorem 5(1) with $C_T = I_2 - E_T$,
$$\Delta_T \bar{F}_T(u) = -(u^\top D_T u)(1 - u^\top E_T u) + 2(w^\top E_T u)(w^\top D_T u).$$
Here $u^\top D_T u = \alpha_T \delta^2$, $w^\top D_T u = \alpha_T \delta\sqrt{1 - \delta^2}$, $u^\top E_T u = \frac{\varepsilon^2}{2(T - 1)}(1 + 2\delta^2 + 2\delta\sqrt{1 - \delta^2}) \ge \frac{\varepsilon^2}{2(T - 1)} > 0$, and $w^\top E_T u = \frac{\varepsilon^2}{2(T - 1)}(1 - 2\delta^2 + 2\delta\sqrt{1 - \delta^2})$. Substituting $\delta = \frac{\varepsilon^2}{2(T - 1)}$ gives
$$\Delta_T \bar{F}_T(u) = \alpha_T \delta^2 \Big[ -(1 - u^\top E_T u) + 2\sqrt{1 - \delta^2}(1 - 2\delta^2 + 2\delta\sqrt{1 - \delta^2}) \Big].$$
Since $u^\top E_T u > 0$ and $\delta < \frac{1}{16}$, we have $2\sqrt{1 - \delta^2}(1 - 2\delta^2 + 2\delta\sqrt{1 - \delta^2}) > 2\sqrt{1 - 2^{-8}}(1 - 2^{-7}) > 1.98 > 1$, so $\Delta_T \bar{F}_T(u) > 0$ holds **strictly for every $\varepsilon \in (0, \frac{1}{2})$ and every $T \ge 3$**, with exact small-$\varepsilon$ expansion
$$\Delta_T \bar{F}_T(u) = \alpha_T \delta^2\big(1 + O(\varepsilon^2)\big) = \frac{\varepsilon^{2T + 2}}{4(T - 1)^2}\big(1 + \sqrt{2}\,\varepsilon + O(\varepsilon^2)\big) > 0. \quad \blacksquare$$

---

### 6.3 Necessary, Sufficient, and Exact Commuting Conditions ($T \ge 3$)

**Theorem 7 (Necessary, Sufficient, and Exact Commuting Conditions for $T \ge 2$).** *Fix any $T \ge 2$ and step $t \in \{2, \dots, T\}$, with restricted active operators $C_t, D_t \succeq 0$ on $H_t$ ($\dim(H_t) = k$).*
1. *(Necessary Anticommutator Condition.) If replay at step $t$ is universally benign ($\Delta_t \bar{F}_T(U) \le 0$ for all $U \subseteq H_t$), then*
   $$C_t D_t + D_t C_t \succeq 0.$$
   *In particular, whenever $\mathrm{rank}(D_t) = 1$, universal benignness requires $C_t D_t = D_t C_t$ (the unique active error direction must be an eigenvector of $C_t$).*
2. *(Sufficient Loewner Operator Condition.) If there exists $\tau \in [0, 1]$ such that*
   $$C_t D_t + D_t C_t \succeq \tau \|C_t\|_{\mathrm{op}}\, D_t + (1 - \tau) \|D_t\|_{\mathrm{op}}\, C_t,$$
   *then $\Delta_t \bar{F}_T(U) \le 0$ for **every** replay subspace $U \subseteq H_t$ of **every** rank $m$. (At $T = 2$ with $\tau = 1$, this reduces to $2\lambda_{\max}(A_0) - \lambda_{\min}(A_0) \le 1$, recovering Proposition 3.6 when $d_{01} \ge 1$ and strictly improving it when $d_{01} = 0$.)*
3. *(Exact Necessary and Sufficient Condition When $C_t$ and $D_t$ Commute.) Suppose $C_t D_t = D_t C_t$, with simultaneous eigenvalue pairs $(c_1, d_1), \dots, (c_k, d_k) \in \mathbb{R}_{\ge 0}^2$. Then every replay subspace $U \subseteq H_t$ of every rank $m$ is benign **if and only if** for every pair $1 \le i < j \le k$:*
   $$-(c_i - c_j)(d_i - d_j) \le \big(\sqrt{c_i d_i} + \sqrt{c_j d_j}\big)^2 \quad \Longleftrightarrow \quad \frac{c_i d_j + c_j d_i}{2} - c_i d_i - c_j d_j \le \sqrt{c_i d_i c_j d_j}.$$
   *In particular, if $(c_i, d_i)$ are comonotonic ($(c_i - c_j)(d_i - d_j) \ge 0$ for all $i, j$), replay is unconditionally benign.*

*Proof.*
(1) By Theorem 5(3), universal benignness implies $u^\top(C_t D_t + D_t C_t) u \ge (u^\top C_t u)(u^\top D_t u) \ge 0$ for all unit $u \in H_t$, hence $C_t D_t + D_t C_t \succeq 0$. If $D_t = \alpha v v^\top$ ($\alpha > 0, \|v\|_2 = 1$), writing $C_t v = \gamma v + \beta w$ ($w \perp v$) gives $(C_t D_t + D_t C_t)|_{\mathrm{span}(v, w)} = \alpha \begin{pmatrix} 2\gamma & \beta \\ \beta & 0 \end{pmatrix}$, whose determinant is $-\alpha^2 \beta^2 < 0$ unless $\beta = 0$, i.e., $C_t v = \gamma v$ ($C_t D_t = D_t C_t$).

(2) For any unit $u \in H_t$, $(u^\top C_t u)(u^\top D_t u) \le \min(\|C_t\|_{\mathrm{op}}\, u^\top D_t u,\; \|D_t\|_{\mathrm{op}}\, u^\top C_t u) \le u^\top (\tau \|C_t\|_{\mathrm{op}} D_t + (1-\tau)\|D_t\|_{\mathrm{op}} C_t) u \le u^\top(C_t D_t + D_t C_t) u$, so $\Delta_t \bar{F}_T(u) \le 0$ for all unit $u$, and Theorem 5(3) lifts this to all ranks $m$.

(3) By Theorem 5(3), all-rank benignness is equivalent to $\max_{p \in \Delta^{k-1}} \phi(p) \le 0$, where $\phi(p) := (c^\top p)(d^\top p) - 2(c \circ d)^\top p$ ($p_i = u_i^2$). We prove every global maximum of $\phi$ on $\Delta^{k-1}$ is attained at a $2$-sparse vector. Let $p^\star \in \arg\max_{p \in \Delta^{k-1}} \phi(p)$ have minimal support size $s = |\mathrm{supp}(p^\star)|$, and suppose for contradiction $s \ge 3$. The tangent subspace $W := \{v \in \mathbb{R}^k : \mathbf{1}^\top v = 0,\, \mathrm{supp}(v) \subseteq \mathrm{supp}(p^\star)\}$ has $\dim(W) = s - 1 \ge 2$, so $\dim(W \cap c^\perp) \ge s - 2 \ge 1$. Pick any nonzero $v \in W \cap c^\perp$. Because $c^\top v = 0$,
$$\phi(p^\star + \eta v) = (c^\top p^\star)(d^\top p^\star + \eta\, d^\top v) - 2(c \circ d)^\top (p^\star + \eta v)$$
is exact affine in $\eta \in \mathbb{R}$. Moving $\eta$ in the nondecreasing direction until a coordinate of $p^\star + \eta v$ hits $0$ strictly reduces the support size without decreasing $\phi$, contradicting minimality of $s$. Thus $s \le 2$. On a $2$-point mixture $p_i = t, p_j = 1 - t$ ($t \in [0, 1]$),
$$\phi(t) = \Delta_{ij} t(1-t) - t c_i d_i - (1-t) c_j d_j, \qquad \Delta_{ij} := -(c_i - c_j)(d_i - d_j).$$
This quadratic in $t$ is $\le 0$ on $[0, 1]$ iff $\Delta_{ij} \le (\sqrt{c_i d_i} + \sqrt{c_j d_j})^2$ (when $\Delta_{ij} \le 0$ this is automatic; when $\Delta_{ij} > 0$, the discriminant $(\Delta_{ij} - c_i d_i - c_j d_j)^2 - 4 c_i d_i c_j d_j = (\Delta_{ij} - (\sqrt{c_i d_i} + \sqrt{c_j d_j})^2)(\Delta_{ij} - (\sqrt{c_i d_i} - \sqrt{c_j d_j})^2)$ and vertex condition $|c_i d_i - c_j d_j| < \Delta_{ij}$ together reduce identically to $\Delta_{ij} \le (\sqrt{c_i d_i} + \sqrt{c_j d_j})^2$). $\blacksquare$

---

### 6.4 Guaranteed-Benign Spectral Coreset Algorithms for All $T \ge 2$

Theorem 5(1) immediately yields **two** constructive, polynomial-time spectral replay algorithms that eliminate harmful replay unconditionally for *every* $T \ge 2$, *every* task sequence $(V_1, \dots, V_T)$, and *every* memory budget $m$:

- **Algorithm A ($C_T$-Spectral Coreset — Offline / Last-Step, Pointwise Benign for All $w^\star$):**
  1. Compute $C_T = (P_T \bar{M}_{<T} P_T)|_{H_T}$ and its orthonormal eigenbasis $\{u_1, \dots, u_k\} \subseteq H_T = P_T(\sum_{s=1}^{T-1} V_s)$.
  2. Select $m$ eigenvectors $U_A = \mathrm{span}(u_{i_1}, \dots, u_{i_m})$ (maximizing $(u_i^\top C_T u_i)(u_i^\top D_T u_i)$ for isotropic optimality among $C_T$-invariant subspaces, or top eigenvalues of $C_T$ if $D_T$ is unavailable).
  3. Pull back each $u_{i_\ell}$ to a condensed coreset vector $r_\ell \in \sum_{s=1}^{T-1} V_s$ with $P_T r_\ell = u_{i_\ell}$ (combining stored labeled samples $r_\ell = \sum_s r_{\ell, s}$ with label $y_{r_\ell} = \sum_s y_{r_{\ell, s}}$; no oracle access to $w^\star$ needed).

- **Algorithm B (Causal Online $D_t$-Spectral Coreset — Multi-Step, Future-Proof Without Knowing Future Tasks):**
  1. Maintain the causal isotropic error covariance $\tilde{\Sigma}_1 = P_1$.
  2. At each online step $t = 2, \dots, T$ (before observing future tasks $V_{t+1}, \dots, V_T$), compute $D_t := (P_t \tilde{\Sigma}_{t-1} P_t)|_{H_t^{\mathrm{avail}}}$ and its orthonormal eigenbasis $\{v_1, \dots, v_{k_t}\} \subseteq H_t^{\mathrm{avail}}$.
  3. Select the top $m_t$ eigenvectors $U_{B, t} = \mathrm{span}(v_1, \dots, v_{m_t})$ corresponding to the largest eigenvalues of $D_t$, pull back to $R_{B, t} \subseteq \sum_{s=1}^{t-1} V_s$, train on $V_t + R_{B, t}$ (yielding $\tilde{P}_t = P_t - \Pi_{U_{B, t}}$), and update $\tilde{\Sigma}_t = \tilde{P}_t \tilde{\Sigma}_{t-1} \tilde{P}_t$.

**Theorem 8 (Unconditional Benignness of Algorithms A and B).** *For every horizon $T \ge 2$, every task sequence $(V_1, \dots, V_T)$, and every memory budget $m$:*
1. *(Algorithm A — Pointwise $w^\star$-Uniform Guarantee.)* For **every** PSD evaluation metric $\bar{M}_{<T} \succeq 0$ satisfying $\ker(\bar{M}_{<T}) \supseteq M_{\le T} := \bigcap_{s=1}^T V_s^\perp$ (or more generally, such that $P_T \bar{M}_{<T} P_T$ is block-diagonal on $H_T \oplus M_{\le T}$—which holds automatically for every historical forgetting metric supported on $\sum_{s=1}^{T-1} V_s$, including both $F_{S'}$ with $\bar{M}_{<T} = \bar{\Pi}_{<T}$ and $F_S$ with $\bar{M}_{<T} = \bar{G}_{<T}$, as well as $\bar{M}_{<T} = I_d$), and for **every** $w^\star \in \mathbb{R}^d$ simultaneously,
   $$F_T(\tilde{w}_T^{(A)}; w^\star) - F_T(w_T; w^\star) = -\|C_T^{1/2} \Pi_{U_A} P_T E_{T-1} w^\star\|_2^2 \le 0,$$
   and $\Delta_T \bar{F}_T(U_A) = -\sum_{\ell=1}^m (u_{i_\ell}^\top C_T u_{i_\ell})(u_{i_\ell}^\top D_T u_{i_\ell}) \le 0$.
2. *(Algorithm B — Causal Online Loewner Monotonicity.)* Choosing **any** subset of $m_t$ eigenvectors of $D_t$ at each step $t = 2, \dots, T$ (in particular, the top-$m_t$ eigenvectors), the error covariance satisfies $\tilde{\Sigma}_t \preceq \Sigma_t$ in the Loewner order at every step $t = 2, \dots, T$. Consequently, for **every** unknown future task sequence $(V_{t+1}, \dots, V_T)$, **every** future horizon $T \ge t$, and **every** PSD evaluation metric $\bar{M}_{<T} \succeq 0$ (with no kernel restriction required),
   $$\bar{F}_T(\tilde{w}_T^{(B)}) \le \bar{F}_T(w_T).$$
3. *(Coincidence at $T = 2$.)* At $T = 2$ (with $\bar{M}_{<2} = \Pi_1$), $C_2 = I_H - A_0$ and $D_2 = A_0$ share the exact principal-vector eigenbasis $\{q_1, \dots, q_k\}$, so Algorithm A (scoring by $(u^\top C_2 u)(u^\top D_2 u) = f(\lambda_i)$) and Algorithm B (using the same eigenvector score, which remains Loewner-monotone by part (2)) both coincide with the **globally optimal** coreset of Theorem 2.

*Proof.*
(1) Let $\widehat{C}_T := (P_T \bar{M}_{<T} P_T)|_{V_T^\perp} \succeq 0$ on $V_T^\perp = H_T \oplus M_{\le T}$. Because $\ker(\bar{M}_{<T}) \supseteq M_{\le T}$ (or block-diagonality of $\widehat{C}_T$ on $H_T \oplus M_{\le T}$), positive semidefiniteness forces the $H_T$–$M_{\le T}$ cross-block of $\widehat{C}_T$ to vanish: $\widehat{C}_T = C_T \oplus \widehat{C}_{M_{\le T}}$ (with $\widehat{C}_{M_{\le T}} = 0$ whenever $\ker(\bar{M}_{<T}) \supseteq M_{\le T}$). Since $U_A \subseteq H_T$ is an invariant subspace of $C_T$, the projection $\tilde{P}_T|_{V_T^\perp} = (I_{H_T} - \Pi_{U_A}) \oplus I_{M_{\le T}}$ commutes with $\widehat{C}_T$, yielding
$$\widehat{C}_T - \tilde{P}_T \widehat{C}_T \tilde{P}_T = \Pi_{U_A} C_T \Pi_{U_A} \oplus 0_{M_{\le T}} \succeq 0.$$
For any $w^\star \in \mathbb{R}^d$, letting $y = P_T E_{T-1} w^\star \in V_T^\perp$ (and noting $\tilde{P}_T E_{T-1} w^\star = \tilde{P}_T y$), we obtain
$$F_T(\tilde{w}_T^{(A)}; w^\star) - F_T(w_T; w^\star) = y^\top(\tilde{P}_T \widehat{C}_T \tilde{P}_T - \widehat{C}_T) y = -\|C_T^{1/2} \Pi_{U_A} y\|_2^2 \le 0.$$
Taking expectation over $w^\star \sim \mathcal{N}(0, I_d)$ (or plugging $C_{US} = 0$ into Theorem 5(1), which does not even require the kernel condition on $\bar{M}_{<T}$) gives $\Delta_T \bar{F}_T(U_A) = -\mathrm{tr}(C_{UU} D_{UU}) = -\sum_{\ell=1}^m (u_{i_\ell}^\top C_T u_{i_\ell})(u_{i_\ell}^\top D_T u_{i_\ell}) \le 0$.

(2) We prove $\tilde{\Sigma}_t \preceq \Sigma_t$ by induction on $t$. Base case $t = 1$: $\tilde{\Sigma}_1 = P_1 = \Sigma_1$. Inductive step: assume $\tilde{\Sigma}_{t-1} \preceq \Sigma_{t-1}$. Then $P_t \tilde{\Sigma}_{t-1} P_t \preceq P_t \Sigma_{t-1} P_t = \Sigma_t$. Observe that for every prior step $s < t$, $U_{B, s} \subseteq H_s^{\mathrm{avail}} \perp M_{\le s} \supseteq M_{\le t}$, so $\tilde{P}_s|_{M_{\le t}} = I_{M_{\le t}}$ and hence $(P_t \tilde{\Sigma}_{t-1} P_t)|_{M_{\le t}} = I_{M_{\le t}}$; by symmetry, $P_t \tilde{\Sigma}_{t-1} P_t$ remains block-diagonal on $V_t^\perp = H_t^{\mathrm{avail}} \oplus M_{\le t}$ even after multi-step replay. Since $U_{B, t} \subseteq H_t^{\mathrm{avail}}$ is spanned by eigenvectors of $D_t = (P_t \tilde{\Sigma}_{t-1} P_t)|_{H_t^{\mathrm{avail}}}$, the projection $\tilde{P}_t = P_t - \Pi_{U_{B, t}}$ commutes with $P_t \tilde{\Sigma}_{t-1} P_t$ on all of $\mathbb{R}^d$. Therefore,
$$\tilde{\Sigma}_t = \tilde{P}_t \tilde{\Sigma}_{t-1} \tilde{P}_t = \tilde{P}_t (P_t \tilde{\Sigma}_{t-1} P_t) \tilde{P}_t = \tilde{P}_t (P_t \tilde{\Sigma}_{t-1} P_t) \preceq P_t \tilde{\Sigma}_{t-1} P_t \preceq P_t \Sigma_{t-1} P_t = \Sigma_t.$$
At the final horizon $T$, $\tilde{\Sigma}_T \preceq \Sigma_T$ implies $\bar{F}_T(\tilde{w}_T^{(B)}) = \mathrm{tr}(\bar{M}_{<T} \tilde{\Sigma}_T) \le \mathrm{tr}(\bar{M}_{<T} \Sigma_T) = \bar{F}_T(w_T)$ for every PSD $\bar{M}_{<T} \succeq 0$. (3) Immediate since $C_2 = I_H - A_0$ and $D_2 = A_0$ are diagonalized by $\{q_1, \dots, q_k\}$. $\blacksquare$
