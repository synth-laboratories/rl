# Near-Minimax Optimality of RAW-UCB for Shared-Clock Rotting Bandits

**Yes.** The Rotting Adaptive Window UCB algorithm ($\pi_{\mathrm{RAW}}$; Seznec et al., AISTATS 2020) is universally near-minimax across all block-diagonal graph-triggered rotting bandits—without receiving the block partition $\mathcal{C}$ or the variation budget $v$.

Specifically, for all integers $T \ge K \ge 3$, every partition $\mathcal{C} = \{C_1, \dots, C_M\}$ of $\{1, \dots, K\}$ with $M \ge 2$ nonempty blocks and at least one nonsingleton block ($\max_j |C_j| \ge 2$), and every variation budget $v \in [0, 1]$,
$$\sup_{\nu : V_\nu(T) \le v} R(\pi_{\mathrm{RAW}}, \nu, \mathcal{C}, T) \le 1350 \, [\log(2 K T)]^{2/3} \, R^\star(\mathcal{C}, T, v),$$
where $R^\star(\mathcal{C}, T, v)$ denotes the graph-aware minimax policy regret over all causal randomized policies given $(\mathcal{C}, T, v)$ and the unit-sub-Gaussian noise proxy. Since $\log(2KT) \ge \log(18) > 1$, the same bound holds with integer exponent $b = 1$ and $C = 1350$.

Letting $K_{\mathrm{ns}} := \sum_{C \in \mathcal{C} : |C| \ge 2} |C|$ denote the number of arms lying in nonsingleton blocks, we establish that both $\sup_{\nu : V_\nu(T) \le v} R(\pi_{\mathrm{RAW}}, \nu, \mathcal{C}, T)$ and $R^\star(\mathcal{C}, T, v)$ follow the exact graph-sensitive rate
$$\widetilde{\Theta}\!\left(\sqrt{K T} + (K_{\mathrm{ns}} v)^{1/3} T^{2/3}\right)$$
uniformly across all $(\mathcal{C}, T, v)$. In addition to settling [FRL-585](statement.md), this simultaneously confirms the second conjecture of Genalti et al. (JMLR 2026, Section 4.2.1, p. 20): the quadratic clique-size factor $\sum_{C \in \mathcal{C}} |C|^2$ in their Theorem 10 is purely an artifact of their analysis and disappears completely under water-filling decomposition.

All results in Sections 1–4 are formalized end-to-end with zero prose bridge and machine-checked by the Lean 4.24.0 kernel in [`Solution.lean`](Solution.lean); see [the correspondence audit](review/scope.md). Section 5 discusses boundary sensitivity and structural sharpness relative to the broader graph-triggered bandit literature.

---

## 1. Shared-Clock Rotting Model and RAW-UCB

Fix integers $T \ge K \ge 3$, a partition $\mathcal{C} = \{C_1, \dots, C_M\}$ of $[K] := \{1, \dots, K\}$ with $M \ge 2$ nonempty blocks and nonempty nonsingleton index set $S_{\ge 2} := \{j \in [M] : |C_j| \ge 2\}$, and a variation budget $v \in [0, 1]$. For each arm $i \in [K]$, write $C(i) \in \mathcal{C}$ for its block and $j(i) \in [M]$ for its block index. Set $k_j := |C_j|$ and $K_{\mathrm{ns}} := \sum_{j \in S_{\ge 2}} k_j$, so $2 \le K_{\mathrm{ns}} \le K$.

An **admitted instance** $\nu$ specifies, for every arm $i \in [K]$ and trigger count $n \in [T] := \{1, \dots, T\}$, a Borel probability law $P_{i, n}$ on $\mathbb{R}$ with mean $\mu_i(n) := \int x \, dP_{i, n}(x) \in [0, 1]$ satisfying:
1. *(Rotting monotonicity)* $\mu_i(1) \ge \mu_i(2) \ge \dots \ge \mu_i(T)$ for all $i \in [K]$;
2. *(Centered unit-sub-Gaussian noise)* $\int \exp(\lambda (x - \mu_i(n))) \, dP_{i, n}(x) \le \exp(\lambda^2 / 2)$ for all $\lambda \in \mathbb{R}$;
3. *(Variation budget)*
   $$V_\nu(T) := \sum_{n=1}^{T-1} \max_{i \in [K]} \big(\mu_i(n) - \mu_i(n + 1)\big) \le v.$$
Notice that both deterministic rewards ($P_{i, n} = \delta_{\mu_i(n)}$) and unit-variance Gaussian rewards ($\mathcal{N}(\mu_i(n), 1)$) are admitted, and no restriction is placed on single-step drops beyond $\mu_i(n) - \mu_i(n+1) \in [0, v]$.

### Interaction Protocol and Minimax Benchmark

Initialize block counts $N_C(0) := 0$ for all $C \in \mathcal{C}$. A causal randomized policy $\pi$ specifies, for each round $t \in [T]$, a measurable Markov kernel $\pi_t(\cdot \mid H_{t-1})$ on $[K]$ conditioned on the observable history $H_{t-1} = (I_1, X_1, \dots, I_{t-1}, X_{t-1})$. At round $t$:
- $I_t \sim \pi_t(\cdot \mid H_{t-1})$ is chosen;
- block counts advance to $N_{C(I_t)}(t) := N_{C(I_t)}(t - 1) + 1$ and $N_{C'}(t) := N_{C'}(t - 1)$ for $C' \ne C(I_t)$;
- conditional on $(H_{t-1}, I_t)$, reward $X_t \sim P_{I_t, N_{C(I_t)}(t)}$ is observed.

*(Indexing convention: in `Solution.lean`, rounds and trigger counts are $0$-indexed on `Fin T`, so $0$-indexed count $0$ corresponds to $1$-indexed updated trigger count $1$, and $0$-indexed round $t$ corresponds to $1$-indexed round $t + 1$.)*

For any deterministic action sequence $a = (a_1, \dots, a_T) \in [K]^T$, its total mean reward from zero counts is $\sum_{t=1}^T \mu_{a_t}\big(\sum_{s=1}^t \mathbf{1}[a_s \in C(a_t)]\big)$. The offline benchmark is
$$J^\star_\nu(\mathcal{C}, T) := \max_{a \in [K]^T} \sum_{t=1}^T \mu_{a_t}\!\left(\sum_{s=1}^t \mathbf{1}[a_s \in C(a_t)]\right),$$
the expected policy regret of $\pi$ on $\nu$ is
$$R(\pi, \nu, \mathcal{C}, T) := J^\star_\nu(\mathcal{C}, T) - \mathbb{E}_{\pi, \nu}\!\left[\sum_{t=1}^T X_t\right] = J^\star_\nu(\mathcal{C}, T) - \mathbb{E}_{\pi, \nu}\!\left[\sum_{t=1}^T \mu_{I_t}\big(N_{C(I_t)}(t)\big)\right],$$
and the graph-aware minimax regret is
$$R^\star(\mathcal{C}, T, v) := \inf_{\pi} \sup_{\nu : V_\nu(T) \le v} R(\pi, \nu, \mathcal{C}, T),$$
where $\pi$ ranges over all causal randomized policies chosen before $\nu$ is revealed (permitted arbitrary dependence on $\mathcal{C}, T, v$, and the unit-sub-Gaussian noise proxy).

### Exact RAW-UCB Policy ($\pi_{\mathrm{RAW}}$)

RAW-UCB receives neither $\mathcal{C}$ nor $v$. For $t = 1, \dots, K$, it pulls arms once in index order ($I_t := t$). For $t = K + 1, \dots, T$, letting $n_i(t - 1) := \sum_{s=1}^{t-1} \mathbf{1}[I_s = i] \ge 1$ and denoting arm $i$'s observed rewards in chronological order by $X_{i, 1}, \dots, X_{i, n_i(t - 1)}$, it computes
$$\hat{\mu}_i(t - 1, h) := \frac{1}{h} \sum_{r = n_i(t - 1) - h + 1}^{n_i(t - 1)} X_{i, r}, \qquad U_i(t) := \min_{1 \le h \le n_i(t - 1)} \left(\hat{\mu}_i(t - 1, h) + \sqrt{\frac{2 \log(2 t^5)}{h}}\right),$$
and plays $I_t := \min \arg\max_{i \in [K]} U_i(t)$, breaking ties by smallest arm index.

---

## 2. Universal Upper Bound for RAW-UCB

Fix any admitted $(\mathcal{C}, T, v)$ and any admitted instance $\nu$. For each block $j \in [M]$ and $n \in [T]$, define the **block envelope**
$$\bar{\mu}_j(n) := \max_{i \in C_j} \mu_i(n) \in [0, 1],$$
which is nonincreasing in $n$ because every $\mu_i$ is nonincreasing. Set $L_T := \log(2 T^5)$.

### Lemma 1 (Water-filling characterization and exact sample-path decomposition)

1. $J^\star_\nu(\mathcal{C}, T) = \max\Big\{\sum_{j=1}^M \sum_{n=1}^{m_j} \bar{\mu}_j(n) : m_1, \dots, m_M \in \mathbb{Z}_{\ge 0},\; \sum_{j=1}^M m_j = T\Big\}$.
2. Let $(m_1^*, \dots, m_M^*)$ attain this maximum. There exists a water-filling threshold $\theta^* \in [0, 1]$ such that $\bar{\mu}_j(n) \ge \theta^*$ whenever $1 \le n \le m_j^*$ and $\bar{\mu}_j(n) \le \theta^*$ whenever $m_j^* + 1 \le n \le T$.
3. For any realized trajectory $(I_1, \dots, I_T)$ with per-round block counts $n_t := N_{C(I_t)}(t)$ and final block counts $N_j := N_{C_j}(T)$, define the excess-pull rounds and missing optimal block slots:
   $$S_{\mathrm{ex}} := \{t \in [T] : n_t > m_{j(I_t)}^*\}, \qquad M_{\mathrm{miss}} := \{(j, n) \in [M] \times [T] : N_j < n \le m_j^*\}.$$
   Then $|S_{\mathrm{ex}}| = |M_{\mathrm{miss}}|$, and for any bijection $\phi : S_{\mathrm{ex}} \to M_{\mathrm{miss}}$ written $\phi(t) = (j_t, n_t^*)$,
   $$J^\star_\nu(\mathcal{C}, T) - \sum_{t=1}^T \mu_{I_t}(n_t) = \sum_{t \in [T] \setminus S_{\mathrm{ex}}} \big(\bar{\mu}_{j(I_t)}(n_t) - \mu_{I_t}(n_t)\big) + \sum_{t \in S_{\mathrm{ex}}} \big(\bar{\mu}_{j_t}(n_t^*) - \theta^*\big) + \sum_{t \in S_{\mathrm{ex}}} \big(\theta^* - \mu_{I_t}(n_t)\big),$$
   with every summand on the right-hand side belonging to $[0, 1]$.

*Proof.*
(1) Any sequence $(a_1, \dots, a_T)$ with total block pulls $m_j$ visits counts $1, \dots, m_j$ in block $C_j$ and earns at most $\bar{\mu}_j(n)$ on count $n$, yielding $\le$. Conversely, executing $m_j$ pulls in each block $C_j$ while selecting $i \in \arg\max_{a \in C_j} \mu_a(n)$ at count $n$ achieves equality.

(2) Put $A := \{j \in [M] : m_j^* \ge 1\}$ and $B := \{j \in [M] : m_j^* < T\}$. Both sets are nonempty because $T \ge 3$ and $M \ge 2$. Set $\theta^* := \min_{j \in A} \bar{\mu}_j(m_j^*) \in [0, 1]$ and $\beta := \max_{j \in B} \bar{\mu}_j(m_j^* + 1) \in [0, 1]$. If $\theta^* < \beta$, choose $j_1 \in A$ and $j_2 \in B$ with $\bar{\mu}_{j_1}(m_{j_1}^*) < \bar{\mu}_{j_2}(m_{j_2}^* + 1)$. Monotonicity of $\bar{\mu}_{j_1}$ forces $j_1 \ne j_2$, so decrementing $m_{j_1}^*$ by $1$ and incrementing $m_{j_2}^*$ by $1$ strictly increases the objective, contradicting optimality. Hence $\beta \le \theta^*$, and monotonicity of $\bar{\mu}_j$ gives both threshold inequalities.

(3) Since $\sum_{j=1}^M N_j = T = \sum_{j=1}^M m_j^*$, we have $|S_{\mathrm{ex}}| - |M_{\mathrm{miss}}| = \sum_{j=1}^M (N_j - m_j^*) = 0$, so a bijection $\phi : S_{\mathrm{ex}} \to M_{\mathrm{miss}}$ exists. The optimal slot set $\{(j, n) : 1 \le n \le m_j^*\}$ splits disjointly into $\{(j, n) : 1 \le n \le \min(N_j, m_j^*)\}$ (in bijection with $[T] \setminus S_{\mathrm{ex}}$ via $t \mapsto (j(I_t), n_t)$) and $M_{\mathrm{miss}}$ (in bijection with $S_{\mathrm{ex}}$ via $\phi$). Rewriting $J^\star_\nu(\mathcal{C}, T)$ along this partition, subtracting $\sum_{t=1}^T \mu_{I_t}(n_t)$, and adding/subtracting $\theta^*$ in each $t \in S_{\mathrm{ex}}$ term gives the identity. Nonnegativity and boundedness by $1$ follow from $\mu_{I_t}(n_t) \le \bar{\mu}_{j(I_t)}(n_t)$ and part (2). $\square$

---

### Lemma 2 (Anytime window concentration via predictable-selector supermartingales)

For each arm $i \in [K]$ and pull ordinal $k \ge 1$, let $c_{i, k}$ denote the block count $N_{C(i)}(r)$ at the round $r$ of arm $i$'s $k$-th pull. For each $t \in \{K + 1, \dots, T\}$, define the good event
$$\mathcal{E}_t := \bigcap_{i=1}^K \bigcap_{1 \le s_1 \le s_2 \le t - 1} \left\{ n_i(t - 1) < s_2 \;\;\text{or}\;\; \left|\frac{1}{s_2 - s_1 + 1} \sum_{k=s_1}^{s_2} \big(X_{i, k} - \mu_i(c_{i, k})\big)\right| \le \sqrt{\frac{2 \log(2 t^5)}{s_2 - s_1 + 1}} \right\}.$$
Then for every causal policy $\pi$:
1. $\mathbb{P}(\mathcal{E}_t^c) < \frac{K}{2 t^3}$ for every $t \in \{K + 1, \dots, T\}$, and hence $\sum_{t=K+1}^T \mathbb{P}(\mathcal{E}_t^c) \le \frac{1}{4 K}$.
2. On $\mathcal{E}_t$ (with $n_i(t - 1) \ge 1$ for all $i$, which holds for $\pi_{\mathrm{RAW}}$ at all $t > K$), every arm $i \in [K]$ satisfies
   $$\mu_i\big(N_{C(i)}(t - 1) + 1\big) \le U_i(t) \le \frac{1}{h} \sum_{k = n_i(t - 1) - h + 1}^{n_i(t - 1)} \mu_i(c_{i, k}) + 2\sqrt{\frac{2 \log(2 t^5)}{h}} \qquad \forall h \in \{1, \dots, n_i(t - 1)\}.$$

*Proof.*
(1) Fix $t \in \{K+1, \dots, T\}$, $i \in [K]$, and $1 \le s_1 \le s_2 \le t - 1$, and set $h := s_2 - s_1 + 1$ and $a := \sqrt{2\log(2 t^5) / h}$. For $r = 1, \dots, t - 1$, let $A_r := \mathbf{1}[I_r = i \text{ and } s_1 \le n_i(r) \le s_2]$ (measurable given $(H_{r-1}, I_r)$) and $\eta_r := X_r - \mu_{I_r}(N_{C(I_r)}(r))$. Define the strictly positive process $Z_0(\lambda) := 1$ and $Z_r(\lambda) := Z_{r-1}(\lambda) \exp(A_r (\lambda \eta_r - \lambda^2 / 2))$. Since $\eta_r$ is conditionally centered $1$-sub-Gaussian given $(H_{r-1}, I_r)$, integrating over $X_r$ first yields $\mathbb{E}[Z_r(\lambda)] \le \mathbb{E}[Z_{r-1}(\lambda)]$, so $\mathbb{E}[Z_{t-1}(\lambda)] \le 1$ by induction. On $\{n_i(t - 1) \ge s_2\}$, $\sum_{r=1}^{t-1} A_r = h$ and $\sum_{r=1}^{t-1} A_r \eta_r = \sum_{k=s_1}^{s_2}(X_{i, k} - \mu_i(c_{i, k}))$, so Markov's inequality at $\lambda = \pm a$ bounds each tail by $e^{-h a^2 / 2} = \frac{1}{2 t^5}$ and the two-sided failure probability by $t^{-5}$. Summing over the $K \binom{t}{2} = \frac{K t(t - 1)}{2}$ triples $(i, s_1, s_2)$ gives $\mathbb{P}(\mathcal{E}_t^c) \le \frac{K(t - 1)}{2 t^4} < \frac{K}{2 t^3}$. Summing over $t = K + 1, \dots, T$ and using $\sum_{t=K+1}^\infty t^{-3} \le \int_K^\infty x^{-3}\,dx = \frac{1}{2 K^2}$ yields $\sum_{t=K+1}^T \mathbb{P}(\mathcal{E}_t^c) \le \frac{1}{4 K}$.

(2) On $\mathcal{E}_t$, every trailing window $h \in \{1, \dots, n_i(t - 1)\}$ satisfies $|\hat{\mu}_i(t - 1, h) - \frac{1}{h}\sum_{k=n_i(t-1)-h+1}^{n_i(t-1)} \mu_i(c_{i, k})| \le \sqrt{2\log(2 t^5) / h}$. Since every past pull $k \le n_i(t - 1)$ occurred at block count $c_{i, k} \le N_{C(i)}(t - 1) < N_{C(i)}(t - 1) + 1$, monotonicity gives $\mu_i(c_{i, k}) \ge \mu_i(N_{C(i)}(t - 1) + 1)$ for every $h$, proving the left inequality; choosing window $h$ inside the minimum gives the right inequality. $\square$

---

### Lemma 3 (Sample-path bound on excess-pull regret across all $K$ arms)

On every sample path of $\pi_{\mathrm{RAW}}$,
$$\sum_{t \in S_{\mathrm{ex}}} \big(\bar{\mu}_{j_t}(n_t^*) - \theta^*\big) + \sum_{t \in S_{\mathrm{ex}}} \big(\theta^* - \mu_{I_t}(n_t)\big) \le 2 K + 6\sqrt{2 L_T K T} + 2 \sum_{t \in S_{\mathrm{ex}},\, t > K} \mathbf{1}_{\mathcal{E}_t^c}.$$

*Proof.*
Partition $S_{\mathrm{ex}}$ by arm: $E_i := \{t \in S_{\mathrm{ex}} : I_t = i\}$, $e_i := |E_i|$. If $e_i = 0$ arm $i$ contributes $0$; otherwise list $E_i = \{t_1 < \dots < t_{e_i}\}$. Because $\pi_{\mathrm{RAW}}$ pulls each arm once during rounds $1, \dots, K$, every $r \ge 2$ satisfies $t_r > K$. Moreover, because block count $N_{C(i)}(t)$ is nondecreasing in $t$, once $N_{C(i)}(t_1) > m_{j(i)}^*$, every later pull of arm $i$ belongs to $E_i$. Thus $E_i$ is a **contiguous suffix** of arm $i$'s pull history, so for every $r \in \{2, \dots, e_i\}$ the last $h := r - 1$ pulls of arm $i$ before $t_r$ are precisely $t_1, \dots, t_{r-1}$, with $\mu_i(n_{t_u}) \le \bar{\mu}_{j(i)}(n_{t_u}) \le \theta^*$ by Lemma 1(2).

Whenever $r \in \{2, \dots, e_i\}$ and $\mathcal{E}_{t_r}$ holds, $\phi(t_r) = (j_{t_r}, n_{t_r}^*) \in M_{\mathrm{miss}}$ implies $N_{C_{j_{t_r}}}(t_r - 1) + 1 \le N_{j_{t_r}} + 1 \le n_{t_r}^*$. Picking $a^* \in \arg\max_{a \in C_{j_{t_r}}} \mu_a(n_{t_r}^*)$, monotonicity, Lemma 2(2), and $\pi_{\mathrm{RAW}}$'s selection $I_{t_r} = i$ yield
$$\theta^* \le \bar{\mu}_{j_{t_r}}(n_{t_r}^*) = \mu_{a^*}(n_{t_r}^*) \le \mu_{a^*}\big(N_{C_{j_{t_r}}}(t_r - 1) + 1\big) \le U_{a^*}(t_r) \le U_i(t_r) \le \frac{1}{r - 1} \sum_{u=1}^{r-1} \mu_i(n_{t_u}) + 2\sqrt{\frac{2 L_T}{r - 1}}. \tag{$\star$}$$
*(Note that although $\phi$ depends on the full trajectory, $\mathcal{E}_{t_r}$ holds simultaneously for all arms $a \in [K]$, so applying Lemma 2(2) to $a^*$ on a fixed sample path in $\mathcal{E}_{t_r}$ is purely pointwise and introduces no stopping-time error.)*

1. **Missing-slot sum over $E_i$:** For $r = 1$, $\bar{\mu}_{j_{t_1}}(n_{t_1}^*) - \theta^* \le 1$. For $r \ge 2$, ($\star$) and $\mu_i(n_{t_u}) \le \theta^*$ give $\bar{\mu}_{j_{t_r}}(n_{t_r}^*) - \theta^* \le 2\sqrt{2 L_T / (r - 1)} + \mathbf{1}_{\mathcal{E}_{t_r}^c}$. Using $\sum_{u=1}^{e_i - 1} u^{-1/2} \le 2\sqrt{e_i}$ yields
   $$\sum_{r=1}^{e_i} \big(\bar{\mu}_{j_{t_r}}(n_{t_r}^*) - \theta^*\big) \le 1 + 4\sqrt{2 L_T e_i} + \sum_{t \in E_i,\, t > K} \mathbf{1}_{\mathcal{E}_t^c}.$$
2. **Over-pull sum over $E_i$:** Put $r^* := \max\big(\{1\} \cup \{r \in \{2, \dots, e_i\} : \mathcal{E}_{t_r} \text{ holds}\}\big)$. If $r^* \ge 2$, rearranging ($\star$) at $r = r^*$ gives $\sum_{u=1}^{r^* - 1}(\theta^* - \mu_i(n_{t_u})) \le 2\sqrt{2 L_T (r^* - 1)} \le 2\sqrt{2 L_T e_i}$ (and the sum is $0$ when $r^* = 1$). Term $u = r^*$ is at most $1$, and every $u > r^*$ has $t_u > K$ and $\mathcal{E}_{t_u}^c$, yielding
   $$\sum_{u=1}^{e_i} \big(\theta^* - \mu_i(n_{t_u})\big) \le 1 + 2\sqrt{2 L_T e_i} + \sum_{t \in E_i,\, t > K} \mathbf{1}_{\mathcal{E}_t^c}.$$

Adding (1) and (2), summing over $i \in [K]$, and applying Cauchy–Schwarz with $\sum_{i=1}^K e_i = |S_{\mathrm{ex}}| \le T$ proves the lemma. $\square$

---

### Lemma 4 (Sample-path bound on non-excess intra-block regret)

On every sample path of $\pi_{\mathrm{RAW}}$,
$$\sum_{t \in [T] \setminus S_{\mathrm{ex}}} \big(\bar{\mu}_{j(I_t)}(n_t) - \mu_{I_t}(n_t)\big) \le K_{\mathrm{ns}} + 4\sqrt{2 L_T K_{\mathrm{ns}} T} + (2 + 4\sqrt{2})(K_{\mathrm{ns}} v L_T)^{1/3} T^{2/3} + \sum_{t \in [T] \setminus S_{\mathrm{ex}},\, t > K} \mathbf{1}_{\mathcal{E}_t^c}.$$

*Proof.*
For each block $j \in [M]$, define $N_j' := \min(N_j, m_j^*)$, $R_{\mathrm{intra}}(j) := \sum_{t \in [T] \setminus S_{\mathrm{ex}},\, I_t \in C_j} (\bar{\mu}_j(n_t) - \mu_{I_t}(n_t))$, and $F_{\mathrm{intra}}(j) := \sum_{t \in [T] \setminus S_{\mathrm{ex}},\, t > K,\, I_t \in C_j} \mathbf{1}_{\mathcal{E}_t^c}$. Notice $\sum_{j=1}^M N_j' \le T$. If $|C_j| = 1$, then $\bar{\mu}_j = \mu_i$ for the unique arm $i \in C_j$, so $R_{\mathrm{intra}}(j) = 0$.

Fix any nonsingleton block $j \in S_{\ge 2}$ ($k_j \ge 2$). We prove
$$R_{\mathrm{intra}}(j) \le F_{\mathrm{intra}}(j) + k_j + 4\sqrt{2 L_T k_j N_j'} + (2 + 4\sqrt{2})(k_j v L_T)^{1/3} (N_j')^{2/3}. \tag{$\dagger$}$$
If $N_j' = 0$, ($\dagger$) is trivial. If $v > 0$ and $1 \le N_j' \le k_j v$, then since $L_T = \log(2 T^5) \ge \log(486) > 6 > 1$, $R_{\mathrm{intra}}(j) \le N_j' \le (k_j v)^{1/3} (N_j')^{2/3} \le (k_j v L_T)^{1/3} (N_j')^{2/3}$, giving ($\dagger$).

Otherwise ($v = 0, N_j' \ge 1$ or $v > 0, N_j' > k_j v$), set $\epsilon_j := 0$ if $v = 0$ and $\epsilon_j := (k_j v L_T / N_j')^{1/3} > 0$ if $v > 0$. Greedily partition $\{1, \dots, N_j'\}$ into $M_j \ge 1$ contiguous epochs $B_q = [a_q, b_q] \cap \mathbb{Z}$ by setting $a_1 := 1$,
$$b_q := \max\left\{b \in \{a_q, \dots, N_j'\} : \sum_{n=a_q}^{b-1} \max_{a \in [K]} \big(\mu_a(n) - \mu_a(n + 1)\big) \le \epsilon_j\right\},$$
and $a_{q+1} := b_q + 1$ while $b_q < N_j'$. (Even if a single step drops by more than $\epsilon_j$, the empty sum at $b = a_q$ gives $0 \le \epsilon_j$, so $b_q = a_q$ and $a_{q+1} = a_q + 1$ strictly advances.)
- For every $q \in \{1, \dots, M_j - 1\}$, maximality of $b_q < N_j'$ implies $\sum_{n=a_q}^{b_q} \max_{a \in [K]}(\mu_a(n) - \mu_a(n+1)) > \epsilon_j$. Summing over the disjoint intervals $\{a_q, \dots, b_q\} \subseteq \{1, \dots, N_j' - 1\} \subseteq \{1, \dots, T - 1\}$ yields
  $$(M_j - 1)\epsilon_j \le \sum_{q=1}^{M_j - 1} \sum_{n=a_q}^{b_q} \max_{a \in [K]}\big(\mu_a(n) - \mu_a(n + 1)\big) \le V_\nu(T) \le v$$
  unconditionally for all $M_j \ge 1$ (including $M_j = 1$). When $v = 0$, $M_j = 1$; when $v > 0$, $M_j \le 1 + v / \epsilon_j$.

Inside each epoch $B_q = [a_q, b_q]$ and for each arm $i \in C_j$, let $n_{i, q}$ be the number of pulls of arm $i$ with $n_t \in B_q$, listed as $t_1 < \dots < t_{n_{i, q}}$ at counts $c_1 < \dots < c_{n_{i, q}} \in B_q$. For $r = 1$, $\bar{\mu}_j(c_1) - \mu_i(c_1) \le 1$. For $r \ge 2$, $t_r > K$ and the pulls $t_1, \dots, t_{r-1}$ form the contiguous trailing window of length $h = r - 1$ in arm $i$'s history immediately before $t_r$. On $\mathcal{E}_{t_r}$, picking $a^* \in \arg\max_{a \in C_j} \mu_a(c_r)$, Lemma 2(2) and $N_{C_j}(t_r - 1) + 1 = c_r$ give $\bar{\mu}_j(c_r) = \mu_{a^*}(c_r) \le U_{a^*}(t_r) \le U_i(t_r)$, so
$$\bar{\mu}_j(c_r) - \mu_i(c_r) \le \frac{1}{r - 1}\sum_{u=1}^{r-1} \big(\mu_i(c_u) - \mu_i(c_r)\big) + 2\sqrt{\frac{2 L_T}{r - 1}} \le \epsilon_j + 2\sqrt{\frac{2 L_T}{r - 1}},$$
since $\mu_i(c_u) - \mu_i(c_r) \le \mu_i(a_q) - \mu_i(b_q) \le \epsilon_j$. Summing over $r$, over $i \in C_j$ (Cauchy–Schwarz with $\sum_{i \in C_j} n_{i, q} = |B_q|$), and over $q = 1, \dots, M_j$ (Cauchy–Schwarz with $\sum_q |B_q| = N_j'$) yields
$$R_{\mathrm{intra}}(j) \le F_{\mathrm{intra}}(j) + M_j k_j + N_j' \epsilon_j + 4\sqrt{2 L_T k_j M_j N_j'}.$$
If $v = 0$, $M_j = 1$ and $\epsilon_j = 0$ yield ($\dagger$). If $v > 0$ (with $N_j' > k_j v$ and $L_T > 1$), plugging $M_j \le 1 + v / \epsilon_j$, $\sqrt{1 + v/\epsilon_j} \le 1 + \sqrt{v/\epsilon_j}$, and $\epsilon_j = (k_j v L_T / N_j')^{1/3}$ gives $M_j k_j \le k_j + (k_j v)^{2/3}(N_j')^{1/3} L_T^{-1/3} \le k_j + (k_j v L_T)^{1/3}(N_j')^{2/3}$, $N_j' \epsilon_j = (k_j v L_T)^{1/3}(N_j')^{2/3}$, and $4\sqrt{2 L_T k_j M_j N_j'} \le 4\sqrt{2 L_T k_j N_j'} + 4\sqrt{2}(k_j v L_T)^{1/3}(N_j')^{2/3}$, proving ($\dagger$).

Summing ($\dagger$) over $j \in S_{\ge 2}$ and applying Cauchy–Schwarz ($\sum k_j^{1/2} (N_j')^{1/2} \le \sqrt{K_{\mathrm{ns}} T}$) and Hölder's inequality with exponents $(3, 3/2)$ ($\sum k_j^{1/3} (N_j')^{2/3} \le K_{\mathrm{ns}}^{1/3} T^{2/3}$) finishes the proof. $\square$

---

### Proposition 1 (Explicit RAW-UCB regret upper bound)

For every admitted $(\mathcal{C}, T, v)$ and every admitted instance $\nu$,
$$R(\pi_{\mathrm{RAW}}, \nu, \mathcal{C}, T) \le 36 \sqrt{\log(2 K T)} \, \sqrt{K T} + 14 \, [\log(2 K T)]^{1/3} (K_{\mathrm{ns}} v)^{1/3} T^{2/3}.$$

*Proof.*
Combining Lemmas 1(3), 3, and 4, taking expectations, and using $\sum_{t \notin S_{\mathrm{ex}}, t > K} \mathbf{1}_{\mathcal{E}_t^c} + 2\sum_{t \in S_{\mathrm{ex}}, t > K} \mathbf{1}_{\mathcal{E}_t^c} \le 2\sum_{t=K+1}^T \mathbf{1}_{\mathcal{E}_t^c}$ together with Lemma 2(1) gives
$$R(\pi_{\mathrm{RAW}}, \nu, \mathcal{C}, T) \le \frac{1}{2 K} + 2 K + K_{\mathrm{ns}} + 6\sqrt{2 L_T K T} + 4\sqrt{2 L_T K_{\mathrm{ns}} T} + (2 + 4\sqrt{2})(K_{\mathrm{ns}} v L_T)^{1/3} T^{2/3}.$$
Since $T \ge K \ge 3$, we have $K_{\mathrm{ns}} \le K \le \sqrt{K T}$, $\sqrt{K T} \ge 3$, $\log(2 K T) \ge \log(18) > 1$, and $L_T = \log(2 T^5) \le 5 \log(2 K T)$. Thus $\frac{1}{2K} + 2K + K_{\mathrm{ns}} \le \frac{1}{6} + 3\sqrt{KT} \le 4\sqrt{\log(2KT)}\sqrt{KT}$, $(6 + 4)\sqrt{2 L_T} \le 10\sqrt{10}\sqrt{\log(2KT)} < 32\sqrt{\log(2KT)}$ (since $10\sqrt{10} \approx 31.6228$), and $(2 + 4\sqrt{2}) \cdot 5^{1/3} \approx 13.0930 < 14$. $\square$

---

## 3. Matching Graph-Aware Minimax Lower Bound

### Direct Gaussian Trajectory Likelihood Ratio and Pinsker Bound

Let $\nu_0, \nu_1$ be any two admitted instances with unit-variance Gaussian rewards $P^{(r)}_{i, n} = \mathcal{N}(\mu^{(r)}_i(n), 1)$ ($r \in \{0, 1\}$), and let $\pi$ be **any** causal randomized Markov-kernel policy. Writing $\mathbb{P}_0, \mathbb{P}_1$ for the induced trajectory laws of $H_T = (I_1, X_1, \dots, I_T, X_T)$, the policy kernels $\pi_t(I_t \mid H_{t-1})$ cancel identically in the Radon–Nikodym derivative, yielding exact density $\mathbb{P}_1 = \Lambda \, d\mathbb{P}_0$ where
$$\Lambda(H_T) := \prod_{t=1}^T \exp\!\left( -\frac{\big(X_t - \mu^{(1)}_{I_t}(n_t)\big)^2 - \big(X_t - \mu^{(0)}_{I_t}(n_t)\big)^2}{2} \right) > 0.$$
Inductively integrating out $X_t \sim \mathcal{N}(\mu^{(0)}_{I_t}(n_t), 1)$ conditioned on $(H_{t-1}, I_t)$ gives the exact KL chain rule
$$\mathrm{KL}(\mathbb{P}_0 \| \mathbb{P}_1) := \mathbb{E}_0[-\log \Lambda(H_T)] = \frac{1}{2} \mathbb{E}_0\!\left[\sum_{t=1}^T \big(\mu^{(0)}_{I_t}(n_t) - \mu^{(1)}_{I_t}(n_t)\big)^2\right].$$
Applying the elementary Topsoe pointwise inequality $\frac{3(\ell - 1)^2}{4\ell + 2} \le \ell - 1 - \log \ell$ ($\ell > 0$) and optimizing $2|\ell - 1| \le t \cdot \frac{3(\ell-1)^2}{4\ell+2} + t^{-1} \cdot \frac{4\ell+2}{3}$ over $t > 0$ gives $\mathbb{E}_0[|\Lambda - 1|] \le \sqrt{2\,\mathrm{KL}(\mathbb{P}_0 \| \mathbb{P}_1)}$. Consequently, for every measurable $Y : H_T \mapsto [0, 1]$, since $2(\mathbb{E}_1[Y] - \mathbb{E}_0[Y]) = \mathbb{E}_0[(2Y - 1)(\Lambda - 1)] \le \mathbb{E}_0[|\Lambda - 1|]$,
$$\mathbb{E}_1[Y] - \mathbb{E}_0[Y] \le \sqrt{\frac{1}{4}\,\mathbb{E}_0\!\left[\sum_{t=1}^T \big(\mu^{(0)}_{I_t}(n_t) - \mu^{(1)}_{I_t}(n_t)\big)^2\right]}. \tag{P}$$
*(Because this holds directly for every causal Markov-kernel policy $\pi$—including every deterministic causal policy—any finite-prior Bayes regret lower bound proved from (P) holds both for all behavioral Markov-kernel policies and, by averaging over an independent random seed, for all persistent-seed mixtures of deterministic causal policies.)*

---

### Lemma 5 (Stationary lower bound, all $v \in [0, 1]$)

For every admitted $(\mathcal{C}, T, v)$,
$$R^\star(\mathcal{C}, T, v) \ge \frac{5}{24} \sqrt{K T}.$$

*Proof.*
Set $\Delta := \frac{1}{2}\sqrt{K / T} \in (0, 1/2]$. Define Gaussian instances $\nu^{(0)}$ (all means $\frac{1}{2}$) and $\nu^{(a)}$ ($a \in [K]$: arm $a$ has constant mean $\frac{1}{2} + \Delta$, all other arms have constant mean $\frac{1}{2}$). Each instance has means in $[0, 1]$, $V_\nu(T) = 0 \le v$, and centered $1$-sub-Gaussian noise $\mathcal{N}(0, 1)$.

Fix any causal policy $\pi$ and let $N_a := \sum_{t=1}^T \mathbf{1}[I_t = a] \in [0, T]$. Then $R(\pi, \nu^{(a)}, \mathcal{C}, T) = \Delta(T - \mathbb{E}_a[N_a])$, and applying (P) to $Y = N_a / T$ yields $\mathbb{E}_a[N_a] - \mathbb{E}_0[N_a] \le \frac{\Delta T}{2}\sqrt{\mathbb{E}_0[N_a]}$. Averaging over $a \in [K]$, applying Cauchy–Schwarz with $\sum_{a=1}^K \mathbb{E}_0[N_a] = T$, and using $K \ge 3$ and $\Delta = \frac{1}{2}\sqrt{K / T}$ gives
$$\frac{1}{K}\sum_{a=1}^K \mathbb{E}_a[N_a] \le \frac{T}{K} + \frac{\Delta T}{2}\sqrt{\frac{T}{K}} = \left(\frac{1}{K} + \frac{1}{4}\right) T \le \frac{7}{12} T,$$
so $\frac{1}{K}\sum_{a=1}^K R(\pi, \nu^{(a)}, \mathcal{C}, T) \ge \frac{5}{12}\Delta T = \frac{5}{24}\sqrt{K T}$. Taking $\sup_\nu$ and $\inf_\pi$ concludes the proof. $\square$

---

### Lemma 6 (Graph-aware nonstationary lower bound via dyadic bucketing)

Let $D := \lfloor \log_2 K \rfloor \ge 1$. Partition $S_{\ge 2}$ into dyadic buckets $D_d := \{j \in S_{\ge 2} : 2^d \le |C_j| < 2^{d+1}\}$ ($d = 1, \dots, D$), choose $d^* \in [D]$ maximizing $\sum_{j \in D_d} |C_j|$, and set $m^* := |D_{d^*}| \ge 1$ and $k^* := 2^{d^*} \ge 2$. Then:
1. $\dfrac{K_{\mathrm{ns}}}{2 \log_2 K} < m^* k^* \le K_{\mathrm{ns}} \le K \le T$.
2. Whenever $v \ge 4\sqrt{\dfrac{m^* k^*}{T}}$,
   $$R^\star(\mathcal{C}, T, v) \ge \frac{5}{288} (m^* k^* v)^{1/3} T^{2/3} \ge \frac{5}{288} \frac{(K_{\mathrm{ns}} v)^{1/3} T^{2/3}}{(2 \log_2 K)^{1/3}}.$$

*Proof.*
(1) Every $j \in S_{\ge 2}$ satisfies $2 \le |C_j| \le K < 2^{D+1}$, so $D_1, \dots, D_D$ partition $S_{\ge 2}$. By pigeonhole, $\sum_{j \in D_{d^*}} |C_j| \ge K_{\mathrm{ns}} / D \ge K_{\mathrm{ns}} / \log_2 K > 0$, whence $m^* \ge 1$ and $m^* k^* \le \sum_{j \in D_{d^*}} |C_j| < 2 m^* k^*$, giving (1).

(2) Assume $v \ge 4\sqrt{m^* k^* / T}$. Since $v \le 1$, $T \ge 16 m^* k^* \ge 32 m^*$. Define
$$T_{\mathrm{blk}} := \left\lfloor \frac{T}{m^*} \right\rfloor, \qquad L := \left\lfloor \left(\frac{T_{\mathrm{blk}} \sqrt{k^*}}{v}\right)^{2/3} \right\rfloor, \qquad B := \left\lfloor \frac{T_{\mathrm{blk}}}{L} \right\rfloor, \qquad \Delta := \frac{1}{6}\sqrt{\frac{k^*}{L}}.$$
Elementary floor bounds verify:
- $T_{\mathrm{blk}} \ge 16 k^*$ and $\frac{T}{2 m^*} \le T_{\mathrm{blk}} \le \frac{T}{m^*}$;
- setting $x := (T_{\mathrm{blk}}\sqrt{k^*} / v)^{2/3}$, $x \ge k^* \ge 2$ implies $L \ge 2$ and $\frac{1}{2}x \le L \le x$;
- $v \ge 4\sqrt{m^* k^*/T} \ge 2\sqrt{2}\sqrt{k^*/T_{\mathrm{blk}}}$ implies $x \le \frac{1}{2} T_{\mathrm{blk}}$, so $2 L \le T_{\mathrm{blk}}$, $B \ge 2$, and $\frac{T}{4} \le \frac{1}{2} m^* T_{\mathrm{blk}} \le m^* B L \le T$;
- $2 B \Delta \le \frac{T_{\mathrm{blk}}\sqrt{k^*}}{3 L^{3/2}} \le \frac{2\sqrt{2}}{3} v < v \le 1$, and $(B + 1)\Delta < 2 B \Delta < v \le 1$, so $\theta_0 := 1 - (B + 1)\Delta > 0$.

**Synchronized multi-block family.** Index $D_{d^*}$ by $u \in [m^*]$ and pick an active subset $A_u \subseteq C_{j(u)}$ of exact size $|A_u| = k^*$. Let $\mathcal{A} := \prod_{u=1}^{m^*} \prod_{b=1}^B A_u$. For each assignment $\mathbf{a} = (a_{u, b}) \in \mathcal{A}$, define the Gaussian instance $\nu_{\mathbf{a}}$ by:
- for $u \in [m^*]$, $b \in [B]$, $n \in ((b-1)L, b L]$, and $i \in A_u$: $\mu^{(\mathbf{a})}_i(n) := 1 - (b - 1)\Delta$ if $i = a_{u, b}$ and $1 - b\Delta$ otherwise;
- for $u \in [m^*]$, $n \in (B L, T]$, and $i \in A_u$: $\mu^{(\mathbf{a})}_i(n) := \theta_0 = 1 - (B + 1)\Delta$;
- for every inactive arm $i \notin \bigcup_{u=1}^{m^*} A_u$ and every $n \in [T]$: $\mu^{(\mathbf{a})}_i(n) := 0$.

*Admissibility:* All means lie in $[0, 1]$ and are nonincreasing in $n$. Transitions across epoch boundaries occur exclusively at the counts $\{L, 2L, \dots, BL\} \cap \{1, \dots, T - 1\}$ (at most $B$ counts, handling $m^* = 1, B L = T$ cleanly without out-of-range indexing), with every active arm dropping by $0$, $\Delta$, or $2\Delta$ and every inactive arm dropping by $0$. Hence $V_{\nu_{\mathbf{a}}}(T) \le 2 B \Delta < v$.

*Sample-path regret lower bound:* Each active block $u \in [m^*]$ has deterministic envelope $\bar{\mu}_{j(u)}(n) = 1 - (b - 1)\Delta$ on $((b-1)L, bL]$ and $\theta_0$ on $(BL, T]$; inactive blocks have envelope $0 \le \theta_0$. Since $m^* B L \le T$ and $m^*(T - BL) \ge T - m^* B L$, an optimal allocation exhausts all $m^* B L$ epoch slots across blocks $1, \dots, m^*$ and places the $T - m^* B L$ tail pulls at level $\theta_0$, giving
$$J^\star_{\nu_{\mathbf{a}}}(\mathcal{C}, T) - \theta_0 T = \sum_{u=1}^{m^*} \sum_{b=1}^B L (B - b + 2)\Delta.$$
For any trajectory with final block counts $N_{j(u)}$ and per-epoch arm pull counts $T_{u, b}(i) := \sum_{t=1}^T \mathbf{1}[I_t = i,\; (b-1)L < N_{C_{j(u)}}(t) \le b L]$, any pull on an inactive block or at count $n > B L$ has $\mu - \theta_0 \le 0$. Inside epoch $b$ of active block $u$, pulling $a_{u, b}$ yields $\mu - \theta_0 = (B - b + 2)\Delta$, while pulling any other arm in $C_{j(u)}$ (including inactive arms $i \in C_{j(u)} \setminus A_u$) yields $\mu - \theta_0 \le (B - b + 1)\Delta$, and every skipped slot loses $(B - b + 2)\Delta \ge 2\Delta > \Delta$. Summing across $(u, b)$ yields
$$J^\star_{\nu_{\mathbf{a}}}(\mathcal{C}, T) - \sum_{t=1}^T \mu^{(\mathbf{a})}_{I_t}(n_t) \ge \Delta \sum_{u=1}^{m^*} \sum_{b=1}^B \big(L - T_{u, b}(a_{u, b})\big).$$

*Bayesian Pinsker averaging:* Fix any causal policy $\pi$, any $(u, b) \in [m^*] \times [B]$, and any assignment $\mathbf{a}_{-(u, b)}$ to all other coordinates. Define the auxiliary Gaussian instance $\nu_0$ identical to $\nu_{\mathbf{a}}$ except that all arms in $A_u$ have mean $1 - b\Delta$ throughout epoch $b$ of block $u$. For each $r \in A_u$, write $\nu_r := \nu_{\mathbf{a}_{-(u, b)}, r}$. Because $\nu_0$ and $\nu_r$ differ solely when arm $r$ is pulled during epoch $b$ of block $u$ (by exact gap $\Delta$), inequality (P) applied to $Y = T_{u, b}(r) / L \in [0, 1]$ yields
$$\frac{\mathbb{E}_{\nu_r}[T_{u, b}(r)] - \mathbb{E}_{\nu_0}[T_{u, b}(r)]}{L} \le \frac{\Delta}{2}\sqrt{\mathbb{E}_{\nu_0}[T_{u, b}(r)]}.$$
Averaging over $r \in A_u$ (using $k^* \ge 2$, $\sum_{r \in A_u} T_{u, b}(r) \le L$, Cauchy–Schwarz, and $\Delta = \frac{1}{6}\sqrt{k^* / L}$) gives
$$\frac{1}{k^*} \sum_{r \in A_u} \mathbb{E}_{\nu_r}[T_{u, b}(r)] \le \frac{L}{k^*} + \frac{\Delta L}{2}\sqrt{\frac{L}{k^*}} \le \frac{L}{2} + \frac{L}{12} = \frac{7}{12} L.$$
Averaging uniformly over $\mathbf{a} \in \mathcal{A}$ and summing over $(u, b) \in [m^*] \times [B]$ gives
$$\frac{1}{|\mathcal{A}|} \sum_{\mathbf{a} \in \mathcal{A}} R(\pi, \nu_{\mathbf{a}}, \mathcal{C}, T) \ge \frac{5}{12} \Delta \cdot m^* B L.$$
Finally, $m^* B L \ge T / 4$ and $L \le (T_{\mathrm{blk}}\sqrt{k^*}/v)^{2/3}$ with $T_{\mathrm{blk}} \le T / m^*$ yield $\Delta = \frac{1}{6}\sqrt{k^*/L} \ge \frac{1}{6}(m^* k^* v / T)^{1/3}$, whence
$$R^\star(\mathcal{C}, T, v) \ge \frac{5}{288}(m^* k^* v)^{1/3} T^{2/3} \ge \frac{5}{288} \frac{(K_{\mathrm{ns}} v)^{1/3} T^{2/3}}{(2 \log_2 K)^{1/3}}. \quad \square$$

---

## 4. Main Theorem and Corollaries

**Theorem 1 (Near-Minimax Optimality of RAW-UCB on All Block-Diagonal Partitions).** *For all integers $T \ge K \ge 3$, every partition $\mathcal{C}$ of $\{1, \dots, K\}$ with $M \ge 2$ nonempty blocks and $\max_{C \in \mathcal{C}} |C| \ge 2$, and every $v \in [0, 1]$,*
$$\sup_{\nu : V_\nu(T) \le v} R(\pi_{\mathrm{RAW}}, \nu, \mathcal{C}, T) \le 1350 \, [\log(2 K T)]^{2/3} \, R^\star(\mathcal{C}, T, v).$$
*In particular, the same bound holds with $C = 1350$ and integer exponent $b = 1$, proving [FRL-585](statement.md).*

*Proof.*
Let $m^*, k^*$ be the dyadic bucket parameters of Lemma 6, and put $L_{KT} := \log(2 K T) \ge \log(18) > 1$. First, Lemma 5 gives
$$\sqrt{K T} \le \frac{24}{5} R^\star(\mathcal{C}, T, v). \tag{1}$$
Second, we bound $(m^* k^* v)^{1/3} T^{2/3}$ in both variation regimes:
- If $v \ge 4\sqrt{m^* k^* / T}$, Lemma 6(2) directly yields $(m^* k^* v)^{1/3} T^{2/3} \le \frac{288}{5} R^\star(\mathcal{C}, T, v)$.
- If $v < 4\sqrt{m^* k^* / T}$, then using $m^* k^* \le K$ and (1),
  $$(m^* k^* v)^{1/3} T^{2/3} \le \big(4 (m^* k^*)^{3/2} T^{-1/2}\big)^{1/3} T^{2/3} = 4^{1/3} \sqrt{m^* k^* T} \le 2\sqrt{K T} \le \frac{48}{5} R^\star(\mathcal{C}, T, v) \le \frac{288}{5} R^\star(\mathcal{C}, T, v).$$
Since $2 / \log 2 < 3$ (elementary via $e^{2/3} = (e^{2/27})^9 \le (27/25)^9 < 2$) and $\log K \le L_{KT}$, Lemma 6(1) implies $K_{\mathrm{ns}} \le 2 (\log_2 K) m^* k^* \le 3 L_{KT} m^* k^*$, so in both regimes
$$(K_{\mathrm{ns}} v)^{1/3} T^{2/3} \le \frac{288}{5} \cdot 3^{1/3} \, L_{KT}^{1/3} \, R^\star(\mathcal{C}, T, v). \tag{2}$$
Substituting (1) and (2) into Proposition 1 and using $\sqrt{L_{KT}} \le L_{KT}^{2/3}$ (since $L_{KT} > 1$) gives, for every admitted instance $\nu$,
$$R(\pi_{\mathrm{RAW}}, \nu, \mathcal{C}, T) \le \left(36 \cdot \frac{24}{5} + 14 \cdot \frac{288}{5} \cdot 3^{1/3}\right) L_{KT}^{2/3} \, R^\star(\mathcal{C}, T, v).$$
Since $3^{1/3} < 1.45$ ($1.45^3 = 3.048625 > 3$), the constant satisfies $172.8 + 806.4 \cdot 3^{1/3} \approx 1335.83 < 1350$. Taking the supremum over all $\nu$ with $V_\nu(T) \le v$ yields the theorem, and $L_{KT}^{2/3} \le L_{KT}$ yields the $b = 1$ corollary. $\blacksquare$

---

## 5. Structural Sharpness and Boundary Sensitivity

*(This section situates Theorem 1 relative to adjacent regimes; it is explanatory context beyond the Lean certificate.)*

1. **Resolution of the quadratic clique-size artifact.** In Genalti et al. (JMLR 2026, Section 4.2.1, Theorem 10 and p. 20), the authors report a RAW-UCB bound with a factor involving $\sum_{C \in \mathcal{C}} |C|^2$ and explicitly conjecture that this quadratic clique-size dependence is an analysis artifact. Proposition 1 and Lemma 6 confirm this completely: the true graph-dependent complexity of a block-diagonal partition $\mathcal{C}$ is governed solely by $(K, K_{\mathrm{ns}})$—the total arm count $K$ in the $\sqrt{K T}$ stationary/excess term and the nonsingleton arm count $K_{\mathrm{ns}}$ in the $(K_{\mathrm{ns}} v)^{1/3} T^{2/3}$ nonstationary term. Thus a single giant clique $\{K - 1, 1\}$ has the same minimax rate (up to logs) as $(K - 1)/2$ disjoint pairs, despite having $\Theta(K^2)$ vs. $\Theta(K)$ sum of squared block sizes.
2. **Sharp dichotomy at block-diagonal trigger graphs.** Theorem 11 of Genalti et al. (JMLR 2026, Section 4.2.2, p. 20) shows that whenever a rotting trigger graph is *not* a disjoint union of cliques (i.e., not block-diagonal), there exist rotting instances forcing linear regret $\ge T / 12$ on every policy. Together with Theorem 1 above, this yields a complete structural characterization of Rotting Graph-Triggered Bandits: block-diagonal graphs admit universally near-minimax sublinear regret achieved adaptively by graph-blind RAW-UCB, whereas every non-block-diagonal graph suffers $\Omega(T)$ minimax regret.
3. **Why no bounded-one-step-drop assumption is needed.** At the rested endpoint ($M = K$, all singletons), Seznec et al. (AISTATS 2020, Proposition 6) assumed a bounded one-step drop to control RAW-UCB. Lemma 3 removes that assumption completely on all singleton blocks (and on all excess pulls of nonsingleton blocks): because every excess pull of arm $i$ belongs to a contiguous suffix of arm $i$'s own history, even a maximal cliff drop of size $1$ at trigger count $m_{j(i)}^*$ costs at most $1$ extra pull per arm before RAW-UCB's trailing window $h = r - 1$ isolates the post-cliff plateau cleanly.
4. **Tightness of the polylogarithmic exponent.** The certified ratio $1350 \, [\log(2KT)]^{2/3}$ splits cleanly into $[\log(2KT)]^{1/3}$ from RAW-UCB's confidence width $L_T^{1/3}$ in the nonstationary term and $[\log(2KT)]^{1/3}$ from dyadic bucketing across at most $\lfloor \log_2 K \rfloor$ block-size scales. Removing the dyadic bucketing factor on heterogeneous partitions remains an interesting refinement question for sharper logarithmic factors, though it does not affect the frozen polylogarithmic conjecture.
