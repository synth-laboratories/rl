# Sharp Minimax Regret for Online Learning of Proper Scoring Rules with Observed Effort

**$\widetilde{\Theta}(\sqrt{T})$** — and **the $O(T^{2/3})$ upper rate of Chen, Wu, Wu, and Yang (ICML 2023, Theorem 4.1) is not tight**. In the observed-effort online principal-agent information-acquisition model with bounded nonnegative proper scoring rules and per-effort witness scoring rules, holding the finite sizes of the effort, signal, outcome, and decision sets, the score and utility bounds, and the positive witness margin fixed independent of the horizon $T$, the minimax cumulative regret
$$
R^*(T) := \inf_\pi \sup_{I \in \mathcal{I}} \left[ T \max_{S \in \mathcal{S}} h_I(S) - \mathbb{E}_I^\pi \sum_{t=1}^T \bigl(u(a^*(\sigma_t), \omega_t) - S_t(\sigma_t, \omega_t)\bigr) \right]
$$
satisfies the sharp characterization $R^*(T) = \widetilde{\Theta}(\sqrt{T})$. Specifically:
- **Upper bound (Theorem 1):** For *every* fixed choice of finite sizes $(|E|, |O|, |\Omega|, |A|)$, score and utility bounds $B_S > 0, B_u \ge 0$, and positive witness margin $\gamma > 0$, the deterministic adaptive policy `DOUBLING-GAUGE-UCB` achieves zero regret when $|E| = 1$ and satisfies
  $$
  \sup_{I \in \mathcal{I}} \operatorname{Reg}_I^{\mathrm{DGU}}(T) \;\le\; C_1 \sqrt{T \log(2 K T^2)} + C_2 \bigl(\log(2T)\bigr)^{C_O N_\Omega + 4} \;\le\; C \sqrt{T \log(2T)} \qquad \forall T \ge 1,
  $$
  with explicit constants depending solely on $(|E|, |O|, |\Omega|, B_S, B_u, \gamma)$, uniformly over all admissible instances $I \in \mathcal{I}$ (including public inputs $(u, (\tilde{S}^{(e)})_{e \in E})$ that may vary arbitrarily with $T$).
- **Matching lower bound (Theorem 2):** At the fixed parameter choice $(|E|, |O|, |\Omega|, |A|, B_S, B_u, \gamma) = (2, 2, 2, 2, 1, 1, \tfrac{1}{8})$, every adaptive policy $\pi$ (deterministic or randomized) incurs
  $$
  \sup_{I \in \mathcal{I}} \operatorname{Reg}_I^\pi(T) \;\ge\; \frac{1}{60}\sqrt{T} \qquad \forall T \ge 1,
  $$
  even with fixed nonnegative public utility $u \in \{0, 1\}$ and fixed public witness scoring rules independent of $T$.

Every structural, geometric, optimization, probabilistic, and information-theoretic theorem in Sections 1–6 (Lemmas 2.1–2.2, Lemmas 3.1–3.2, Lemmas 4.1–4.4, Proposition 4.5, Lemma 5.1, Theorem 1, Theorem 2, and the explicit asymptotic refutation of $T^{2/3}$ tightness) is formally certified in standalone Lean 4.24.0 (`Solution.lean`, 11 certified targets, standard axioms only); see [the correspondence audit](review/scope.md).

---

## 1. Exact Problem Statement and Formal Model

We follow the frozen specification of FRL-575 (Revision 1, Edition 2026.23), adapting Sections 2.1–2.2 and the open problem after Corollary 4.4 (p. 9; arXiv v1, Section 4, pp. 15–16) of Siyu Chen, Jibang Wu, Yifan Wu, and Zhuoran Yang, *Learning to Incentivize Information Acquisition: Proper Scoring Rules Meet Principal-Agent Model* (ICML 2023, PMLR 202:5194–5218).

### 1.1. Fixed Parameters and Proper Scoring Rules

Fix finite nonempty sets (all four cardinalities held constant, independent of the horizon $T \ge 1$):
- an effort set $E$ of size $K := |E| \ge 1$,
- a signal (observation) set $O$ of size $C_O := |O| \ge 1$,
- an outcome (hidden state) set $\Omega$ of size $N_\Omega := |\Omega| \ge 1$,
- a decision set $A$ of size $N_A := |A| \ge 1$,

together with fixed constants $B_S > 0$ (score upper bound), $B_u \ge 0$ (utility magnitude bound), and $\gamma > 0$ (witness margin), all independent of $T$.

Let $\Delta(\Omega) := \bigl\{\sigma \in [0, 1]^\Omega : \sum_{\omega \in \Omega} \sigma(\omega) = 1\bigr\}$ denote the probability simplex over $\Omega$. For $v \in \mathbb{R}^\Omega$ and $\sigma \in \Delta(\Omega)$, write $\langle v, \sigma \rangle := \sum_{\omega \in \Omega} v(\omega)\sigma(\omega)$. A **bounded nonnegative proper scoring rule** is a function $S : \Delta(\Omega) \times \Omega \to [0, B_S]$ satisfying
$$
\forall \sigma, \hat{\sigma} \in \Delta(\Omega), \qquad \mathbb{E}_{\omega \sim \sigma}[S(\hat{\sigma}, \omega)] = \langle S(\hat{\sigma}, \cdot), \sigma \rangle \;\le\; \langle S(\sigma, \cdot), \sigma \rangle = \mathbb{E}_{\omega \sim \sigma}[S(\sigma, \omega)],
$$
allowing equality (weak properness). Denote the set of all such rules by $\mathcal{S}$, and write $S(\sigma) := \langle S(\sigma, \cdot), \sigma \rangle \in [0, B_S]$.

### 1.2. Admissible Instances

An admissible instance $I \in \mathcal{I} = \mathcal{I}(K, C_O, N_\Omega, N_A, B_S, B_u, \gamma)$ consists of:
1. **Public inputs** (revealed to the principal before round $1$, allowed to vary arbitrarily with $T$ in $\sup_{I \in \mathcal{I}}$):
   - a decision utility function $u : A \times \Omega \to [-B_u, B_u]$ (Theorem 1 holds on $[-B_u, B_u]$, hence also on $[0, B_u]$; Theorem 2 constructs $u \in \{0, 1\} \subseteq [0, 1]$),
   - a per-effort family of witness proper scoring rules $(\tilde{S}^{(e)})_{e \in E} \subset \mathcal{S}$.
2. **Private inputs** (known to the agent, unknown to the principal):
   - for each effort $e \in E$, a fixed cost $c_e \in \mathbb{R}$ (Theorem 1 holds for arbitrary real costs, hence all nonnegative costs; Theorem 2 uses $c_1 = 0, c_2 = \frac{1}{3} \ge 0$),
   - for each effort $e \in E$, a fixed joint distribution $P_e \in \Delta(O \times \Omega)$.

Each $P_e$ induces a finite-support posterior distribution $q_e \in \Delta(\Delta(\Omega))$: for every $o \in O$ with marginal $P_e(o) := \sum_{\omega \in \Omega} P_e(o, \omega) > 0$, define the Bayesian posterior $\sigma_{e, o}(\omega) := P_e(o, \omega) / P_e(o)$; then $q_e$ is the pushforward of $P_e(\cdot)$ under $o \mapsto \sigma_{e, o}$. Its support $\Sigma_e := \operatorname{supp}(q_e) \subseteq \Delta(\Omega)$ satisfies $1 \le |\Sigma_e| \le C_O$, and the joint support $\Sigma := \bigcup_{e \in E} \Sigma_e$ satisfies $1 \le M := |\Sigma| \le K C_O$.

For $S \in \mathcal{S}$ and $e \in E$, define the agent's expected utility under truthful reporting:
$$
g_I(e, S) := \mathbb{E}_{\sigma \sim q_e}[S(\sigma)] - c_e.
$$
An instance $I$ is **admissible** ($I \in \mathcal{I}$) if the public witness rules satisfy the strict margin condition
$$
\forall e \in E, \ \forall e' \in E \setminus \{e\}, \qquad g_I(e, \tilde{S}^{(e)}) - g_I(e', \tilde{S}^{(e)}) \;>\; \gamma. \tag{1.1}
$$

### 1.3. Online Protocol, Tie Conventions, and Minimax Regret

For $\sigma \in \Delta(\Omega)$, let $a^*(\sigma) \in \arg\max_{a \in A} \langle u(a, \cdot), \sigma \rangle$ and $u(\sigma) := \max_{a \in A} \langle u(a, \cdot), \sigma \rangle \in [-B_u, B_u]$. For each $S \in \mathcal{S}$, let
$$
E_I^*(S) := \arg\max_{e \in E} g_I(e, S)
$$
be the agent's best-response effort set. Under the conventions that **truthful reporting breaks ties among reports** and **effort ties favor the principal**, the agent's chosen effort $k_I^*(S) \in E_I^*(S)$ satisfies
$$
k_I^*(S) \in \arg\max_{e \in E_I^*(S)} \mathbb{E}_{\sigma \sim q_e}[u(\sigma) - S(\sigma)],
$$
and the principal's expected per-round profit under fixed rule $S \in \mathcal{S}$ is
$$
h_I(S) := \mathbb{E}_{\sigma \sim q_{k_I^*(S)}}[u(\sigma) - S(\sigma)] = \max_{e \in E_I^*(S)} \mathbb{E}_{\sigma \sim q_e}[u(\sigma) - S(\sigma)].
$$
(If two efforts tie in both agent utility and principal profit, any deterministic selection among them yields the exact same $h_I(S)$ and does not affect any step of our upper or lower bounds.)

In each round $t = 1, \dots, T$:
1. Using the public inputs $(u, (\tilde{S}^{(e)})_{e \in E})$ and past history $\mathcal{H}_{t-1} = \{(S_\tau, e_\tau, \sigma_\tau, \omega_\tau)\}_{\tau=1}^{t-1}$ (plus possibly independent internal randomness), the principal posts a rule $S_t \in \mathcal{S}$. Each query to the agent costs one of the $T$ rounds, and computation is unrestricted.
2. The agent selects effort $e_t = k_I^*(S_t)$.
3. A fresh pair $(o_t, \omega_t) \sim P_{e_t}$ is drawn independently of the past; the agent observes $o_t$ and truthfully reports $\sigma_t = \sigma_{e_t, o_t} \in \Delta(\Omega)$ (so conditioned on $(\mathcal{H}_{t-1}, S_t, e_t)$, $\sigma_t \sim q_{e_t}$ and $\omega_t \mid \sigma_t \sim \sigma_t$).
4. The principal observes $(e_t, \sigma_t)$, takes decision $a^*(\sigma_t)$, observes $\omega_t$, and earns $u(a^*(\sigma_t), \omega_t) - S_t(\sigma_t, \omega_t)$.

The cumulative expected regret of an adaptive policy $\pi$ on instance $I \in \mathcal{I}$ over $T$ rounds is
$$
\operatorname{Reg}_I^\pi(T) := T \max_{S \in \mathcal{S}} h_I(S) - \mathbb{E}_I^\pi \!\left[\sum_{t=1}^T \bigl(u(a^*(\sigma_t), \omega_t) - S_t(\sigma_t, \omega_t)\bigr)\right],
$$
and the minimax regret is $R^*(T) := \inf_\pi \sup_{I \in \mathcal{I}} \operatorname{Reg}_I^\pi(T)$.

---

## 2. Structural Preliminaries

### Lemma 2.1 (Benchmark Attainment and Effort Decomposition)
For every $I \in \mathcal{I}$ and every $e \in E$, define the effort-$e$ incentive-compatible region
$$
V_e := \bigl\{ S \in \mathcal{S} : g_I(e, S) \ge g_I(e', S) \ \forall e' \in E \bigr\}.
$$
Then $V_e$ is nonempty (containing $\tilde{S}^{(e)}$), the effort-$e$ optimal profit
$$
h_I^{e,*} := \max_{S \in V_e} \mathbb{E}_{\sigma \sim q_e}[u(\sigma) - S(\sigma)]
$$
is attained by some $S^{e,*} \in V_e$, and the global benchmark is attained and satisfies
$$
h_I^* := \max_{S \in \mathcal{S}} h_I(S) = \max_{e \in E} h_I^{e,*}.
$$

**Proof.** Enumerate the finite joint posterior support $\Sigma = \bigcup_{e \in E} \Sigma_e = \{\tau_1, \dots, \tau_M\}$ ($1 \le M \le K C_O$). Define the compact convex polytope
$$
\mathcal{P}(\Sigma) := \Bigl\{ V = (v_1, \dots, v_M) \in ([0, B_S]^\Omega)^M : \forall i, j \in [M], \ \langle v_i, \tau_i \rangle \ge \langle v_j, \tau_i \rangle \Bigr\}.
$$
Every $S \in \mathcal{S}$ induces a tuple $V(S) := (S(\tau_1, \cdot), \dots, S(\tau_M, \cdot)) \in \mathcal{P}(\Sigma)$ by properness. Conversely, every $V = (v_1, \dots, v_M) \in \mathcal{P}(\Sigma)$ extends to a rule $S_V \in \mathcal{S}$ via
$$
S_V(\tau, \omega) := v_{j^*(\tau)}(\omega), \qquad j^*(\tau) := \min \arg\max_{j \in [M]} \langle v_j, \tau \rangle \qquad (\tau \in \Delta(\Omega), \, \omega \in \Omega).
$$
For all $\tau, \hat{\tau} \in \Delta(\Omega)$, $\langle S_V(\hat{\tau}, \cdot), \tau \rangle = \langle v_{j^*(\hat{\tau})}, \tau \rangle \le \max_{j \in [M]} \langle v_j, \tau \rangle = \langle S_V(\tau, \cdot), \tau \rangle$, so $S_V \in \mathcal{S}$; and on $\Sigma$, $\langle v_i, \tau_i \rangle \ge \langle v_j, \tau_i \rangle$ ($\forall j$) yields $S_V(\tau_i) = \langle v_i, \tau_i \rangle$.

Because $g_I(e', S)$ and $\mathbb{E}_{q_e}[u - S]$ depend on $S$ solely through $(S(\tau_i))_{i=1}^M$, the image of $V_e$ in $\mathcal{P}(\Sigma)$ is the closed (hence compact) polytope
$$
\mathcal{P}_e(\Sigma) := \Bigl\{ V \in \mathcal{P}(\Sigma) : \forall e' \in E, \ \sum_{i=1}^M \bigl(q_e(\tau_i) - q_{e'}(\tau_i)\bigr) \langle v_i, \tau_i \rangle \ge c_e - c_{e'} \Bigr\},
$$
which is nonempty since $V(\tilde{S}^{(e)}) \in \mathcal{P}_e(\Sigma)$ by (1.1). The continuous affine functional $V \mapsto \sum_{i=1}^M q_e(\tau_i)(u(\tau_i) - \langle v_i, \tau_i \rangle)$ attains its maximum on $\mathcal{P}_e(\Sigma)$ at some $V^{e,*}$, and $S^{e,*} := S_{V^{e,*}} \in V_e$ attains $h_I^{e,*}$.

Finally, for any $S \in \mathcal{S}$, setting $e = k_I^*(S)$ gives $S \in V_e$ and $h_I(S) = \mathbb{E}_{q_e}[u - S] \le h_I^{e,*} \le \max_{e' \in E} h_I^{e',*}$. Conversely, for any $e \in E$ and $S \in V_e$, $e \in E_I^*(S)$, so principal-favoring effort tie-breaking yields $h_I(S) = \max_{e' \in E_I^*(S)} \mathbb{E}_{q_{e'}}[u - S] \ge \mathbb{E}_{q_e}[u - S]$. Evaluating at $S^{e^*,\,*}$ for $e^* \in \arg\max_e h_I^{e,*}$ gives $h_I(S^{e^*,\,*}) = h_I^{e^*,\,*} = \max_{S \in \mathcal{S}} h_I(S)$. $\square$

### Lemma 2.2 (Cost-Difference and Margin Bounds; Trivial $K = 1$ Regime)
1. Suppose $K = |E| \ge 2$ and $I \in \mathcal{I}$. Then for every distinct pair $e, e' \in E$,
   $$
   |c_e - c_{e'}| < B_S - \gamma, \qquad \text{and consequently} \qquad 0 < \gamma < B_S.
   $$
2. If $K = 1$, the constant zero policy $S_t \equiv 0$ achieves $\operatorname{Reg}_I^\pi(T) = 0$ for every $I \in \mathcal{I}$ and every $T \ge 1$.

**Proof.**
1. Since $0 \le \tilde{S}^{(e)}(\sigma) \le B_S$ for all $\sigma \in \Delta(\Omega)$, the witness inequality (1.1) implies
   $$
   \gamma < g_I(e, \tilde{S}^{(e)}) - g_I(e', \tilde{S}^{(e)}) = \mathbb{E}_{q_e}[\tilde{S}^{(e)}] - \mathbb{E}_{q_{e'}}[\tilde{S}^{(e)}] - (c_e - c_{e'}) \le B_S - (c_e - c_{e'}),
   $$
   so $c_e - c_{e'} < B_S - \gamma$. Swapping $e$ and $e'$ yields $|c_e - c_{e'}| < B_S - \gamma$, and $|c_e - c_{e'}| \ge 0$ implies $0 < \gamma < B_S$.
2. When $K = 1$, there is only one effort $e_1$, so every $S \in \mathcal{S}$ satisfies $h_I(S) = \mathbb{E}_{q_{e_1}}[u - S] \le \mathbb{E}_{q_{e_1}}[u] = h_I(0)$ because $S \ge 0$. Hence $h_I(0) = h_I^*$ and playing $S_t \equiv 0$ incurs identically zero regret. $\square$

*(When $K \ge 2$ and $\gamma \ge B_S$, Lemma 2.2(1) shows $\mathcal{I} = \emptyset$, so the upper bound over $\mathcal{I}$ holds vacuously. Throughout Sections 3–5 we therefore work in the nontrivial regime $K \ge 2$ and $0 < \gamma < B_S$.)*

---

## 3. Core Geometric Reduction: Finite-Dimensional Concave Sandwich and Radial Gauge

To bypass estimating $q_{e'}$ or $\Sigma_{e'}$ for competing efforts $e' \ne e$, we project $\mathcal{S}$ onto the observed support $\widehat{\Sigma}_e$ of effort $e$ alone and extend by the pointwise maximum of supporting hyperplanes. On this known finite-dimensional polytope $P \subset \mathbb{R}^D$ ($D \le 1 + C_O N_\Omega$), the unknown incentive-compatibility constraint $S \in V_e$ is sandwiched between two translates of an exact concave function $F$, whose gap is controlled purely by effort $e$'s unobserved posterior mass $q_e(\Sigma_e \setminus \widehat{\Sigma}_e) = \widetilde{O}(1/n_e)$.

### 3.1. Parameterization on the Observed Support $\widehat{\Sigma}_e$

Fix an effort $e \in E$ and a nonempty subset $\widehat{\Sigma}_e = \{\sigma_1, \dots, \sigma_m\} \subseteq \Sigma_e$ ($1 \le m \le C_O$) of distinct observed posteriors. Set $D := 1 + m N_\Omega \le D_{\max} := 1 + C_O N_\Omega$. Define the **known compact convex polytope** $P = P(\widehat{\Sigma}_e) \subset \mathbb{R}^D$ of pairs $x = (\alpha, W)$ with $\alpha \in \mathbb{R}$ and $W = (w_1, \dots, w_m) \in (\mathbb{R}^\Omega)^m$:
$$
P := \Bigl\{ (\alpha, W) \in \mathbb{R} \times (\mathbb{R}^\Omega)^m :
0 \le \alpha \le 1, \quad
0 \le w_j(\omega) \le (1-\alpha) B_S \ \ \forall j \in [m], \omega \in \Omega, \quad
\langle w_i, \sigma_i \rangle \ge \langle w_j, \sigma_i \rangle \ \ \forall i, j \in [m]
\Bigr\}.
$$
Observe that the anchor point $x_0 := (1, 0)$ lies in $P$. For each $x = (\alpha, W) \in P$, define the proper scoring rule $T(x) \in \mathcal{S}$ by
$$
S_W(\tau, \omega) := w_{j^*(\tau)}(\omega), \qquad j^*(\tau) := \min \arg\max_{j \in [m]} \langle w_j, \tau \rangle,
$$
$$
T(\alpha, W)(\tau, \omega) := \alpha \tilde{S}^{(e)}(\tau, \omega) + S_W(\tau, \omega) \qquad (\tau \in \Delta(\Omega), \ \omega \in \Omega).
$$

### Lemma 3.1 (Validity, Concave Sandwich, and $K_+$ Approximation)
Fix $K \ge 2$, $I \in \mathcal{I}$, $e \in E$, and a nonempty subset $\widehat{\Sigma}_e = \{\sigma_1, \dots, \sigma_m\} \subseteq \Sigma_e$. Set $\eta_{\mathrm{true}} := B_S \, q_e(\Sigma_e \setminus \widehat{\Sigma}_e)$. For each $e' \in E \setminus \{e\}$ and $x = (\alpha, W) \in P$, define
$$
f_{e'}(\alpha, W) := \alpha \bigl(\mathbb{E}_{q_e}[\tilde{S}^{(e)}] - \mathbb{E}_{q_{e'}}[\tilde{S}^{(e)}]\bigr) + \sum_{i=1}^m q_e(\sigma_i) \langle w_i, \sigma_i \rangle - \mathbb{E}_{\tau \sim q_{e'}}\!\Bigl[\max_{j \in [m]} \langle w_j, \tau \rangle\Bigr] - (c_e - c_{e'}),
$$
$$
F(x) := \min_{e' \in E \setminus \{e\}} f_{e'}(x), \qquad G_{\mathrm{true}}(x) := \min_{e' \in E \setminus \{e\}} \bigl(g_I(e, T(x)) - g_I(e', T(x))\bigr).
$$
Then:
1. **(Properness and range)** For every $x = (\alpha, W) \in P$, $T(x) \in \mathcal{S}$, $T(x)(\tau) = \alpha \tilde{S}^{(e)}(\tau) + \max_{j \in [m]} \langle w_j, \tau \rangle$ for all $\tau \in \Delta(\Omega)$, and $T(x)(\sigma_i) = \alpha \tilde{S}^{(e)}(\sigma_i) + \langle w_i, \sigma_i \rangle$ for all $i \in [m]$.
2. **(Exact concavity and Lipschitz continuity)** $F : P \to \mathbb{R}$ is concave and $(B_S + 2)$-Lipschitz with respect to $\|\cdot\|_\infty$ on $P$.
3. **(Exact sandwich)** For every $x \in P$,
   $$
   F(x) \;\le\; G_{\mathrm{true}}(x) \;\le\; F(x) + \eta_{\mathrm{true}}.
   $$
4. **(Uniform linear lower bound)** $F(x_0) = G_{\mathrm{true}}(x_0) > \gamma$, and for every $x = (\alpha, W) \in P$,
   $$
   F(x) \;>\; \gamma - 2(1 - \alpha) B_S.
   $$
5. **(Approximation inside $K_+$)** Let $K_+ := \{ x \in P : F(x) \ge 0 \}$. For every $\eta \ge \eta_{\mathrm{true}}$, every $S \in V_e$, and every probability distribution $\hat{q}$ supported on $\widehat{\Sigma}_e$, there exists $x^* \in K_+$ satisfying
   $$
   \mathbb{E}_{\sigma \sim \hat{q}}[T(x^*)(\sigma)] \;\le\; \mathbb{E}_{\sigma \sim \hat{q}}[S(\sigma)] + \frac{B_S \eta}{\gamma}.
   $$

**Proof.**
1. For any $\tau, \hat{\tau} \in \Delta(\Omega)$, $\langle S_W(\hat{\tau}, \cdot), \tau \rangle = \langle w_{j^*(\hat{\tau})}, \tau \rangle \le \max_j \langle w_j, \tau \rangle = \langle S_W(\tau, \cdot), \tau \rangle$, so $S_W$ is proper with $S_W(\tau) = \max_j \langle w_j, \tau \rangle$. Since $\alpha \ge 0$ and $\tilde{S}^{(e)}$ is proper, $T(x) = \alpha \tilde{S}^{(e)} + S_W$ is proper, and $0 \le \alpha \tilde{S}^{(e)}(\tau, \omega) + w_{j^*(\tau)}(\omega) \le \alpha B_S + (1-\alpha)B_S = B_S$, giving $T(x) \in \mathcal{S}$. On $\widehat{\Sigma}_e$, the constraint $\langle w_i, \sigma_i \rangle \ge \langle w_j, \sigma_i \rangle$ ($\forall j$) yields $S_W(\sigma_i) = \langle w_i, \sigma_i \rangle$.
2. For each $\tau \in \Delta(\Omega)$, $W \mapsto \max_{j \in [m]} \langle w_j, \tau \rangle$ is convex, so $-\mathbb{E}_{\tau \sim q_{e'}}[\max_j \langle w_j, \tau \rangle]$ is concave in $W$ while every other term in $f_{e'}$ is affine in $(\alpha, W)$. Thus $f_{e'}$ and $F = \min_{e' \ne e} f_{e'}$ are concave on $P$. For $x = (\alpha, W)$ and $x' = (\alpha', W')$ in $P$, $|\mathbb{E}_{q_e}[\tilde{S}^{(e)}] - \mathbb{E}_{q_{e'}}[\tilde{S}^{(e)}]| \le B_S$ and $|\langle w_j - w'_j, \tau \rangle| \le \|W - W'\|_\infty$ imply $|f_{e'}(x) - f_{e'}(x')| \le (B_S + 2)\|x - x'\|_\infty$, which passes to the pointwise minimum $F$.
3. For every $x = (\alpha, W) \in P$ and $e' \ne e$, Part 1 gives
   $$
   \bigl(g_I(e, T(x)) - g_I(e', T(x))\bigr) - f_{e'}(x) = \sum_{\sigma \in \Sigma_e \setminus \widehat{\Sigma}_e} q_e(\sigma)\, S_W(\sigma) \;\in\; [0, \eta_{\mathrm{true}}],
   $$
   since $0 \le S_W(\sigma) \le (1-\alpha) B_S \le B_S$. Taking $\min_{e' \ne e}$ gives $F(x) \le G_{\mathrm{true}}(x) \le F(x) + \eta_{\mathrm{true}}$.
4. At $x_0 = (1, 0)$, $T(x_0) = \tilde{S}^{(e)}$, so $F(x_0) = G_{\mathrm{true}}(x_0) > \gamma$ by (1.1). For general $x = (\alpha, W) \in P$ and $e' \ne e$,
   $$
   f_{e'}(\alpha, W) = \alpha\bigl(g_I(e, \tilde{S}^{(e)}) - g_I(e', \tilde{S}^{(e)})\bigr) - (1-\alpha)(c_e - c_{e'}) + \sum_{i=1}^m q_e(\sigma_i)\langle w_i, \sigma_i \rangle - \mathbb{E}_{\tau \sim q_{e'}}[S_W(\tau)].
   $$
   Combining (1.1), Lemma 2.2(1) ($c_e - c_{e'} < B_S - \gamma$), $\langle w_i, \sigma_i \rangle \ge 0$, and $S_W(\tau) \le (1-\alpha)B_S$ yields
   $$
   f_{e'}(\alpha, W) > \alpha\gamma - (1-\alpha)(B_S - \gamma) - (1-\alpha)B_S = \gamma - 2(1-\alpha) B_S,
   $$
   and taking $\min_{e' \ne e}$ gives $F(x) > \gamma - 2(1-\alpha)B_S$.
5. Given $S \in V_e$, put $v_i := S(\sigma_i, \cdot) \in [0, B_S]^\Omega$ ($i \in [m]$) and $V := (v_1, \dots, v_m)$. Properness of $S$ implies $(0, V) \in P$, $S_V(\tau) = \max_j \langle S(\sigma_j, \cdot), \tau \rangle \le S(\tau)$ for all $\tau \in \Delta(\Omega)$, and $S_V(\sigma_i) = S(\sigma_i)$ for all $i \in [m]$. Therefore, for every $e' \ne e$,
   $$
   f_{e'}(0, V) = \sum_{i=1}^m q_e(\sigma_i) S(\sigma_i) - \mathbb{E}_{q_{e'}}[S_V] - (c_e - c_{e'})
   \ge \mathbb{E}_{q_e}[S] - \eta_{\mathrm{true}} - \mathbb{E}_{q_{e'}}[S] - (c_e - c_{e'})
   = \bigl(g_I(e, S) - g_I(e', S)\bigr) - \eta_{\mathrm{true}} \ge -\eta,
   $$
   so $F(0, V) \ge -\eta$. Put $\alpha^* := \frac{\eta}{\gamma + \eta} \in [0, 1)$ and $x^* := \alpha^* x_0 + (1-\alpha^*)(0, V) \in P$. By concavity of $F$,
   $$
   F(x^*) \ge \alpha^* F(x_0) + (1-\alpha^*) F(0, V) \ge \alpha^*\gamma + (1-\alpha^*)(-\eta) = 0,
   $$
   so $x^* \in K_+$. Because $\operatorname{supp}(\hat{q}) \subseteq \widehat{\Sigma}_e$, Part 1 yields
   $$
   \mathbb{E}_{\hat{q}}[T(x^*)] = \alpha^* \mathbb{E}_{\hat{q}}[\tilde{S}^{(e)}] + (1-\alpha^*)\mathbb{E}_{\hat{q}}[S] \le \mathbb{E}_{\hat{q}}[S] + \alpha^* B_S \le \mathbb{E}_{\hat{q}}[S] + \frac{B_S \eta}{\gamma}. \qquad \square
   $$

### 3.2. Radial Gauge and Sandwiched Binary Search

For each $x \in P$, define the ray-feasibility length and **radial gauge** centered at $x_0 = (1, 0)$:
$$
\lambda_+(x) := \max \bigl\{ \lambda \in [0, 1] : F\bigl((1-\lambda) x_0 + \lambda x\bigr) \ge 0 \bigr\}, \qquad
\mu(x) := \frac{1}{\lambda_+(x)}.
$$
Continuity of $F$ on $P$ and $F(x_0) > \gamma > 0$ guarantee that $\lambda_+(x)$ is attained and strictly positive.

### Lemma 3.2 (Properties of $\mu$ and Binary-Search Evaluation)
Let $M_\mu := \frac{2 B_S}{\gamma}$ (note $M_\mu > 2$ by Lemma 2.2(1)). Under the setup of Lemma 3.1:
1. **(Uniform bounds)** For every $x \in P$, $\frac{\gamma}{2 B_S} \le \lambda_+(x) \le 1$ and $1 \le \mu(x) \le M_\mu$.
2. **(Strict interior along rays)** For every $x \in P$: $x \in K_+ \iff \mu(x) = 1$; and for every $\lambda \in [0, \lambda_+(x))$, $F((1-\lambda) x_0 + \lambda x) > 0$, hence $G_{\mathrm{true}}((1-\lambda)x_0 + \lambda x) > 0$ and $k_I^*(T((1-\lambda)x_0 + \lambda x)) = e$ strictly.
3. **(Exact convexity)** $\mu : P \to [1, M_\mu]$ is convex on $P$.
4. **(Approximate value oracle from agent responses)** Define the 1-round membership query $\mathcal{O}(x) := \mathbf{1}\{k_I^*(T(x)) = e\} \in \{0, 1\}$. Given any $\eta \ge \eta_{\mathrm{true}}$ and integer $M_{\mathrm{bs}} \ge 0$, define $\hat{\mu}(x)$ as follows:
   - Query $\mathcal{O}(x)$. If $\mathcal{O}(x) = 1$, return $\hat{\mu}(x) := 1$.
   - Otherwise, initialize $L_0 := \frac{\gamma}{2 B_S}$, $R_0 := 1$, and for $s = 0, \dots, M_{\mathrm{bs}} - 1$ set $M_s := \frac{1}{2}(L_s + R_s)$ and query $\mathcal{O}((1-M_s)x_0 + M_s x)$: if the output is $1$, set $(L_{s+1}, R_{s+1}) := (M_s, R_s)$; else set $(L_{s+1}, R_{s+1}) := (L_s, M_s)$. Return $\hat{\mu}(x) := 1 / L_{M_{\mathrm{bs}}}$.

   Then $\hat{\mu}(x)$ uses at most $1 + M_{\mathrm{bs}}$ rounds of interaction and satisfies
   $$
   \bigl|\hat{\mu}(x) - \mu(x)\bigr| \;\le\; \frac{2 B_S \eta}{\gamma^2} + \frac{4 B_S^2}{\gamma^2} 2^{-M_{\mathrm{bs}}} =: \varepsilon_{\mathrm{in}} \qquad \forall x \in P.
   $$

**Proof.**
1. For $x = (\alpha, W) \in P$ and $\lambda \in [0, 1]$, the point $x(\lambda) := (1-\lambda)x_0 + \lambda x$ has first coordinate $1 - \lambda(1-\alpha) \ge 1 - \lambda$. Lemma 3.1(4) gives $F(x(\lambda)) > \gamma - 2\lambda B_S \ge 0$ for all $\lambda \le \frac{\gamma}{2 B_S}$. Hence $\frac{\gamma}{2 B_S} \le \lambda_+(x) \le 1$ and $1 \le \mu(x) \le M_\mu$.
2. Clearly $x \in K_+ \iff F(x) \ge 0 \iff \lambda_+(x) = 1 \iff \mu(x) = 1$. If $0 \le \lambda < \lambda_+(x)$, setting $\theta := \lambda / \lambda_+(x) \in [0, 1)$ gives $x(\lambda) = (1-\theta) x_0 + \theta x(\lambda_+(x))$, so concavity of $F$ implies $F(x(\lambda)) \ge (1-\theta) F(x_0) + \theta F(x(\lambda_+(x))) > (1-\theta)\gamma > 0$. By Lemma 3.1(3), $G_{\mathrm{true}}(x(\lambda)) \ge F(x(\lambda)) > 0$, making $e$ the unique maximizer of $g_I(\cdot, T(x(\lambda)))$, hence $k_I^*(T(x(\lambda))) = e$.
3. Given $x, y \in P$ and $\theta \in [0, 1]$, put $a := \mu(x) \ge 1$, $b := \mu(y) \ge 1$, $x' := x_0 + a^{-1}(x - x_0) \in K_+$, $y' := x_0 + b^{-1}(y - x_0) \in K_+$, and $w := \frac{\theta a}{\theta a + (1-\theta) b} \in [0, 1]$. Convexity of $K_+$ gives
   $$
   w x' + (1-w) y' = x_0 + \frac{1}{\theta a + (1-\theta) b}\bigl(\theta x + (1-\theta) y - x_0\bigr) \in K_+,
   $$
   so $\lambda_+(\theta x + (1-\theta) y) \ge \frac{1}{\theta a + (1-\theta) b}$, i.e., $\mu(\theta x + (1-\theta) y) \le \theta\mu(x) + (1-\theta)\mu(y)$.
4. Let $\lambda_-(x) := \max\{\lambda \in [0, 1] : F(x(\lambda)) \ge -\eta\}$. Setting $z := \frac{\gamma}{\gamma + \eta} x(\lambda_-(x)) + \frac{\eta}{\gamma + \eta} x_0 = x\!\bigl(\frac{\gamma}{\gamma+\eta}\lambda_-(x)\bigr) \in P$, concavity of $F$, $F(x_0) > \gamma$, and $\eta \ge 0$ give
   $$
   F(z) \ge \frac{\gamma}{\gamma + \eta}(-\eta) + \frac{\eta}{\gamma + \eta} F(x_0) \ge 0,
   $$
   whence
   $$
   \lambda_+(x) \;\le\; \lambda_-(x) \;\le\; \left(1 + \frac{\eta}{\gamma}\right)\lambda_+(x). \tag{3.1}
   $$
   For any $y \in P$: if $\mathcal{O}(y) = 1$, then $e \in E_I^*(T(y))$, so $G_{\mathrm{true}}(y) \ge 0$ and Lemma 3.1(3) yields $F(y) \ge -\eta_{\mathrm{true}} \ge -\eta$; if $\mathcal{O}(y) = 0$, then $e$ is not the unique maximizer of $g_I(\cdot, T(y))$, so $F(y) \le G_{\mathrm{true}}(y) \le 0$.
   - *Case A ($\mathcal{O}(x) = 1$):* $F(x) \ge -\eta$, so $\lambda_-(x) = 1$, and (3.1) yields $1 \le \mu(x) \le 1 + \eta/\gamma$. Thus $|\hat{\mu}(x) - \mu(x)| = \mu(x) - 1 \le \frac{\eta}{\gamma} \le \frac{2 B_S \eta}{\gamma^2} \le \varepsilon_{\mathrm{in}}$ (as $2 B_S / \gamma > 2$).
   - *Case B ($\mathcal{O}(x) = 0$):* Induction on $s = 0, \dots, M_{\mathrm{bs}}$ maintains $\frac{\gamma}{2 B_S} \le L_s \le \lambda_-(x)$, $R_s \ge \lambda_+(x)$, and $R_s - L_s = (1 - \frac{\gamma}{2 B_S}) 2^{-s} \le 2^{-s}$: whenever $\mathcal{O}(x(M_s)) = 1$, $F(x(M_s)) \ge -\eta$ gives $M_s \le \lambda_-(x)$; whenever $\mathcal{O}(x(M_s)) = 0$, $F(x(M_s)) \le 0$ and Part 2 force $M_s \ge \lambda_+(x)$. Setting $\hat{\lambda} := L_{M_{\mathrm{bs}}} \ge \frac{\gamma}{2 B_S}$:
     - $\hat{\lambda} \le (1 + \eta/\gamma)\lambda_+(x)$ gives $\mu(x) - \hat{\mu}(x) \le \frac{\eta/\gamma}{1+\eta/\gamma}\mu(x) \le \frac{2 B_S \eta}{\gamma^2}$;
     - $\hat{\lambda} \ge \lambda_+(x) - 2^{-M_{\mathrm{bs}}}$ gives $\hat{\mu}(x) - \mu(x) = \frac{\lambda_+(x) - \hat{\lambda}}{\hat{\lambda}\lambda_+(x)} \le \frac{4 B_S^2}{\gamma^2} 2^{-M_{\mathrm{bs}}}$.
   Combining both cases proves $|\hat{\mu}(x) - \mu(x)| \le \varepsilon_{\mathrm{in}}$. $\square$

---

## 4. Condition-Free Zeroth-Order Convex Optimization on Arbitrary Polytopes

Because the supremum over $\mathcal{I}$ permits observed posteriors $\sigma_1, \dots, \sigma_m$ to be arbitrarily close together (making the polytope $P(\widehat{\Sigma}_e)$ arbitrarily thin), we minimize $\mu$ over polytope slices $Q = P_\tau := \{x \in P : \langle c, x \rangle \le \tau\}$ using three elementary building blocks whose query complexity and error depend **only on the ambient dimension $D_{\max}$** and never on the geometric conditioning of $Q$.

### Lemma 4.1 (Elementary Max-Volume Simplex Rounding)
Let $Q \subset \mathbb{R}^D$ be a nonempty compact convex set of affine dimension $d := \dim(\operatorname{aff}(Q)) \ge 1$. Then there exists an affine bijection $A : \operatorname{aff}(Q) \to \mathbb{R}^d$ (depending only on $Q$, constructed with zero queries) such that $\widetilde{Q} := A(Q) \subset \mathbb{R}^d$ satisfies
$$
B_2^{(d)}(0, 1) \;\subseteq\; \widetilde{Q} \;\subseteq\; B_2^{(d)}\bigl(0, R_d\bigr), \qquad R_d := d(d + 2),
$$
where $B_2^{(d)}(0, r) := \{z \in \mathbb{R}^d : \|z\|_2 \le r\}$.

**Proof.** Fix any affine isomorphism $\Phi : \operatorname{aff}(Q) \to \mathbb{R}^d$ and set $Q' := \Phi(Q)$. Since $Q'$ is compact with nonempty interior in $\mathbb{R}^d$, the continuous map $(p_0, \dots, p_d) \mapsto |\det(p_1 - p_0, \dots, p_d - p_0)|$ attains a strictly positive maximum on $(Q')^{d+1}$ at some $(p_0, \dots, p_d) \in (Q')^{d+1}$. Let $e_1, \dots, e_d$ be the standard basis of $\mathbb{R}^d$, $e_0 := 0$, $\Delta_d := \operatorname{conv}\{e_0, \dots, e_d\}$, $b := \frac{1}{d+1}(1, \dots, 1)$, and $r_d := \frac{1}{(d+1)\sqrt{d}}$. Define the unique affine bijection $A' : \mathbb{R}^d \to \mathbb{R}^d$ sending $p_i \mapsto r_d^{-1}(e_i - b)$ for $i = 0, \dots, d$, and set $A := A' \circ \Phi$.

*Inscribed ball:* If $\|y - b\|_2 \le r_d$, then $y_j \ge \frac{1}{d+1} - \frac{1}{(d+1)\sqrt{d}} \ge 0$ for all $j \in [d]$, and Cauchy–Schwarz gives $\sum_{j=1}^d y_j = \frac{d}{d+1} + \sum_{j=1}^d (y_j - b_j) \le \frac{d}{d+1} + \sqrt{d}\|y - b\|_2 \le 1$. Thus $B_2^{(d)}(b, r_d) \subseteq \Delta_d$, so $B_2^{(d)}(0, 1) \subseteq r_d^{-1}(\Delta_d - b) = A'(\operatorname{conv}\{p_0, \dots, p_d\}) \subseteq \widetilde{Q}$.

*Circumscribed ball:* Any $q \in Q'$ has unique barycentric coordinates $\lambda_0, \dots, \lambda_d \in \mathbb{R}$ with $\sum_{i=0}^d \lambda_i = 1$ and $q = \sum_{i=0}^d \lambda_i p_i$. Replacing $p_i$ by $q$ multiplies $\det(p_1 - p_0, \dots, p_d - p_0)$ by $\lambda_i$ (for $i \ge 1$ directly by multilinearity and alternatingness; for $i = 0$ via $p_j - q = (p_j - p_0) - \sum_{k=1}^d \lambda_k(p_k - p_0)$ and the matrix determinant lemma $\det(I - \mathbf{1}\lambda_{1:d}^\top) = 1 - \sum_{k=1}^d \lambda_k = \lambda_0$). Maximality of $|\det(p_1 - p_0, \dots, p_d - p_0)|$ forces $|\lambda_i| \le 1$ for every $i = 0, \dots, d$. Hence each coordinate of $A'(q) = r_d^{-1}(\sum_{j=1}^d \lambda_j e_j - b)$ has absolute value $\le r_d^{-1}(1 + \frac{1}{d+1}) = r_d^{-1}\frac{d+2}{d+1}$, so
$$
\|A'(q)\|_2 \;\le\; r_d^{-1} \sqrt{d} \cdot \frac{d+2}{d+1} = (d+1)\sqrt{d} \cdot \sqrt{d} \cdot \frac{d+2}{d+1} = d(d+2) = R_d. \qquad \square
$$

### Lemma 4.2 (1D Noisy Convex Trisection)
Let $a \le b$, let $h : [a, b] \to \mathbb{R}$ be convex and $L$-Lipschitz, and let $\tilde{h} : [a, b] \to \mathbb{R}$ satisfy $|\tilde{h}(t) - h(t)| \le \varepsilon$ on $[a, b]$. For integer $N \ge 1$, initialize $[l_0, r_0] := [a, b]$ and for $s = 0, \dots, N - 1$ set $m_{s,1} := l_s + \frac{1}{3}(r_s - l_s)$, $m_{s,2} := l_s + \frac{2}{3}(r_s - l_s)$; if $\tilde{h}(m_{s,1}) \le \tilde{h}(m_{s,2})$, set $[l_{s+1}, r_{s+1}] := [l_s, m_{s,2}]$, else set $[l_{s+1}, r_{s+1}] := [m_{s,1}, r_s]$. Output $\hat{t} := \frac{1}{2}(l_N + r_N)$ and $\hat{v} := \tilde{h}(\hat{t})$ (using $2N + 1$ queries to $\tilde{h}$). Then, with $h^* := \min_{t \in [a, b]} h(t)$:
$$
h(\hat{t}) \;\le\; h^* + 2 N \varepsilon + \frac{L(b - a)}{2}\left(\frac{2}{3}\right)^N,
\qquad
\bigl|\hat{v} - h^*\bigr| \;\le\; (2N + 1)\varepsilon + \frac{L(b - a)}{2}\left(\frac{2}{3}\right)^N.
$$

**Proof.** Fix $s \in \{0, \dots, N-1\}$ and $t_s^* \in \arg\min_{t \in [l_s, r_s]} h(t)$. We claim
$$
\min_{t \in [l_{s+1}, r_{s+1}]} h(t) \;\le\; h(t_s^*) + 2\varepsilon. \tag{4.1}
$$
If $t_s^* \in [l_{s+1}, r_{s+1}]$, (4.1) is immediate. Otherwise assume without loss of generality that $\tilde{h}(m_{s,1}) \le \tilde{h}(m_{s,2})$, so $[l_{s+1}, r_{s+1}] = [l_s, m_{s,2}]$ and $t_s^* \in (m_{s,2}, r_s]$ (the symmetric case is identical). Then $h(m_{s,1}) \le \tilde{h}(m_{s,1}) + \varepsilon \le \tilde{h}(m_{s,2}) + \varepsilon \le h(m_{s,2}) + 2\varepsilon$. Writing $m_{s,2} = (1-\theta) m_{s,1} + \theta t_s^*$ with $\theta = \frac{m_{s,2} - m_{s,1}}{t_s^* - m_{s,1}} \ge \frac{1/3}{2/3} = \frac{1}{2}$, convexity of $h$ gives
$$
h(m_{s,2}) \le (1-\theta)(h(m_{s,2}) + 2\varepsilon) + \theta h(t_s^*) \implies h(m_{s,2}) \le h(t_s^*) + \frac{2(1-\theta)}{\theta}\varepsilon \le h(t_s^*) + 2\varepsilon,
$$
proving (4.1). Summing (4.1) over $s = 0, \dots, N-1$ gives $\min_{[l_N, r_N]} h \le h^* + 2N\varepsilon$. Since $r_N - l_N = (b-a)(2/3)^N$, the midpoint $\hat{t}$ lies within $\frac{b-a}{2}(2/3)^N$ of a minimizer on $[l_N, r_N]$; $L$-Lipschitzness gives the first bound, and $|\hat{v} - h(\hat{t})| \le \varepsilon$ gives the second. $\square$

### Lemma 4.3 (Interior-Ball Lipschitzness of Bounded Convex Functions)
Let $U \subseteq \mathbb{R}^k$ be convex, let $f : U \to [1, M_\mu]$ be convex, and let $V \subseteq U$ satisfy $B_2^{(k)}(v, \kappa) \subseteq U$ for all $v \in V$ ($\kappa > 0$). Then $|f(u) - f(v)| \le \frac{M_\mu}{\kappa}\|u - v\|_2$ for all $u, v \in V$.

**Proof.** For $u \ne v \in V$ with $r := \|u - v\|_2 > 0$, put $w := v + \frac{\kappa}{r}(v - u) \in B_2^{(k)}(v, \kappa) \subseteq U$. Since $v = \frac{\kappa}{\kappa + r} u + \frac{r}{\kappa + r} w$, convexity of $f$ and $f(w) - f(u) \le M_\mu - 1 \le M_\mu$ give $f(v) - f(u) \le \frac{r}{\kappa + r} M_\mu \le \frac{M_\mu}{\kappa} r$. Swapping $u$ and $v$ finishes the proof. $\square$

### Lemma 4.4 (Nested-Shrinking Recursive Minimization `RecMin`)
Let $D_{\max} \ge 1$, $T \ge 1$, $M_\mu > 2$, and let $Q \subset \mathbb{R}^D$ ($D \le D_{\max}$) be nonempty, compact, and convex of affine dimension $d \in \{0, \dots, D_{\max}\}$. Let $\mu : Q \to [1, M_\mu]$ be convex, and let $\hat{\mu} : Q \to \mathbb{R}$ satisfy $|\hat{\mu}(x) - \mu(x)| \le \varepsilon_{\mathrm{in}}$ on $Q$. Set
$$
\kappa := \frac{1}{2 D_{\max} M_\mu T}, \qquad L := \frac{M_\mu}{\kappa} = 2 D_{\max} M_\mu^2 T, \qquad \delta_N := L D_{\max}(D_{\max} + 2)\left(\frac{2}{3}\right)^N
$$
for integer $N \ge 1$. There is a deterministic procedure $\operatorname{RecMin}(Q, \hat{\mu}, N)$ making at most $2(2N+1)^{D_{\max}}$ queries to $\hat{\mu}$ and returning $(\tilde{v}, \hat{x})$ with $\hat{x} \in Q$ such that, writing $v(Q) := \inf_{x \in Q} \mu(x)$ and $\varepsilon_0 := (2N+1)^{D_{\max}}(\varepsilon_{\mathrm{in}} + \delta_N)$:
$$
v(Q) - \varepsilon_0 \le \tilde{v} \le v(Q) + \frac{1}{2T} + \varepsilon_0, \qquad
\mu(\hat{x}) \le v(Q) + \frac{1}{2T} + \varepsilon_0, \qquad
\mu(\hat{x}) \le \tilde{v} + 2\varepsilon_0. \tag{4.2}
$$

**Proof.** If $d = 0$, $Q = \{x_{\mathrm{only}}\}$ and returning $(\hat{\mu}(x_{\mathrm{only}}), x_{\mathrm{only}})$ uses $1$ query and trivially satisfies (4.2). Assume $1 \le d \le D_{\max}$. Apply Lemma 4.1 (zero queries) to obtain an affine bijection $A : \operatorname{aff}(Q) \to \mathbb{R}^d$ with $\widetilde{Q} := A(Q)$ satisfying $B_2^{(d)}(0, 1) \subseteq \widetilde{Q} \subseteq B_2^{(d)}(0, R_d)$, $R_d = d(d+2) \le D_{\max}(D_{\max}+2)$. Set $\tilde{\mu}(z) := \mu(A^{-1} z)$, $\hat{\tilde{\mu}}(z) := \hat{\mu}(A^{-1} z)$, and let $\widetilde{Q}_k := \pi_k(\widetilde{Q}) \subset \mathbb{R}^k$ be the projection onto the first $k$ coordinates ($k = 1, \dots, d$).

Define the nested shrinking factors $\alpha_j := 1 - j\kappa$ ($j = 0, \dots, d$). Note $d\kappa \le \frac{1}{2 M_\mu T} \le \frac{1}{4}$, so $\alpha_j \in [\frac{3}{4}, 1]$. Moreover, for every $v = \alpha_{j+1} p \in \alpha_{j+1}\widetilde{Q}_k$ and $w = \kappa q \in B_2^{(k)}(0, \kappa)$ (with $q \in B_2^{(k)}(0, 1) \subseteq \widetilde{Q}_k$), convexity of $\widetilde{Q}_k$ implies $v + w = \alpha_j(\frac{\alpha_{j+1}}{\alpha_j} p + \frac{\kappa}{\alpha_j} q) \in \alpha_j \widetilde{Q}_k$, so $B_2^{(k)}(v, \kappa) \subseteq \alpha_j \widetilde{Q}_k$.

Define exact partial minima $h_k : \alpha_{d-k}\widetilde{Q}_k \to [1, M_\mu]$ recursively from $k = d$ down to $k = 0$: $h_d := \tilde{\mu}$ on $\widetilde{Q}$, and for $k = d, \dots, 1$ and $u \in \alpha_{d-k+1}\widetilde{Q}_{k-1}$, let $I_k(u) := \{y \in \mathbb{R} : (u, y) \in \alpha_{d-k+1}\widetilde{Q}_k\} = [a_k(u), b_k(u)] \subseteq [-R_d, R_d]$ and $h_{k-1}(u) := \min_{y \in I_k(u)} h_k(u, y)$. By backward induction using Lemma 4.3, each $h_k$ is convex, takes values in $[1, M_\mu]$, and is $L$-Lipschitz on $\alpha_{d-k+1}\widetilde{Q}_k$, so every 1D minimum over $I_k(u)$ is attained and $h_0 = \min_{z \in \widehat{Q}} \tilde{\mu}(z)$ where $\alpha_d \widetilde{Q} \subseteq \widehat{Q} := \{z \in \widetilde{Q} : \pi_k(z) \in \alpha_{d-k+1}\widetilde{Q}_k\ \forall k\} \subseteq \widetilde{Q}$. Consequently $v(Q) \le h_0$; and for every $z \in \widetilde{Q}$, $\alpha_d z \in \widehat{Q}$ gives
$$
h_0 \le \tilde{\mu}(\alpha_d z) \le (1 - d\kappa)\tilde{\mu}(z) + d\kappa\tilde{\mu}(0) \le \tilde{\mu}(z) + d\kappa M_\mu \le \tilde{\mu}(z) + \frac{1}{2T}.
$$
Taking the infimum over $z \in \widetilde{Q}$ (without requiring continuity of $\mu$ on $\partial Q$) yields
$$
v(Q) \;\le\; h_0 \;\le\; v(Q) + \frac{1}{2T}. \tag{4.3}
$$

Define approximate oracles recursively: $\tilde{h}_d := \hat{\tilde{\mu}}$ ($\varepsilon_d := \varepsilon_{\mathrm{in}}$), and for $k = d, \dots, 1$ let $\operatorname{Trisect}_k(u)$ run Lemma 4.2 on $y \mapsto \tilde{h}_k(u, y)$ over $I_k(u)$ (length $\le 2 D_{\max}(D_{\max}+2)$), outputting $(\hat{y}_k(u), \tilde{h}_{k-1}(u))$. Putting $\varepsilon_{k-1} := (2N+1)\varepsilon_k + \delta_N$, backward induction via Lemma 4.2 yields
$$
h_k(u, \hat{y}_k(u)) \le h_{k-1}(u) + (\varepsilon_{k-1} - \varepsilon_k), \qquad |\tilde{h}_{k-1}(u) - h_{k-1}(u)| \le \varepsilon_{k-1}, \tag{4.4}
$$
and unrolling gives $\varepsilon_{\mathrm{rec}} := \varepsilon_0(d) = (2N+1)^d \varepsilon_{\mathrm{in}} + \frac{(2N+1)^d - 1}{2N}\delta_N \le \varepsilon_0$.

Executing $\operatorname{RecMin}$ calls $\operatorname{Trisect}_1(\emptyset)$ to obtain $(\hat{z}_1, \tilde{v})$, then sequentially calls $\operatorname{Trisect}_k(\hat{z}_1, \dots, \hat{z}_{k-1})$ for $k = 2, \dots, d$ (feasible since $\alpha_{d-k+2}\widetilde{Q}_{k-1} \subseteq \alpha_{d-k+1}\widetilde{Q}_{k-1}$), and outputs $(\tilde{v}, \hat{x})$ with $\hat{x} := A^{-1}(\hat{z}_1, \dots, \hat{z}_d) \in Q$. Total queries are $\sum_{k=1}^d (2N+1)^{d-k+1} = (2N+1)\frac{(2N+1)^d - 1}{2N} \le \frac{3}{2}(2N+1)^d \le 2(2N+1)^{D_{\max}}$. Finally, (4.3)–(4.4) give $|\tilde{v} - h_0| \le \varepsilon_0$, and telescoping (4.4) over $k = 1, \dots, d$ gives $\mu(\hat{x}) = h_d(\hat{z}) \le h_0 + \varepsilon_{\mathrm{rec}} - \varepsilon_{\mathrm{in}} \le h_0 + \varepsilon_0$, establishing all three inequalities in (4.2). $\square$

### Proposition 4.5 (Certified Linear Minimization Subroutine `Opt`)
Fix $T \ge 1$, $K \ge 2$, $0 < \gamma < B_S$, and $D_{\max} = 1 + C_O N_\Omega$. Set the explicit global integers
$$
N := \left\lceil 10 D_{\max}\log(20 D_{\max}) + 1 + 5\log\!\left(\frac{32 D_{\max}^2 (D_{\max}+2) B_S^2 T^2}{\gamma^2}\right) \right\rceil, \tag{4.5}
$$
$$
M_{\mathrm{bs}} := \left\lceil \log_2\!\left(\frac{16 B_S^2 T}{\gamma^2}\right) + D_{\max}\log_2(2N+1) \right\rceil, \qquad
M_{\mathrm{out}} := \max\bigl(1, \lceil \log_2(B_S T) \rceil\bigr). \tag{4.6}
$$
Given an effort $e \in E$, nonempty empirical support $\widehat{\Sigma}_e = \{\sigma_1, \dots, \sigma_m\} \subseteq \Sigma_e$, empirical distribution $\hat{q}_e$ on $\widehat{\Sigma}_e$, and upper bound $\eta \ge 0$, define the known linear objective $\langle c, (\alpha, W) \rangle := \mathbb{E}_{\sigma \sim \hat{q}_e}[T(\alpha, W)(\sigma)]$ and tolerances
$$
\varepsilon_{\mathrm{tot}}(\eta) := (2N+1)^{D_{\max}} \frac{2 B_S \eta}{\gamma^2} + \frac{1}{2T}, \qquad
\Delta_\mu(\eta) := \frac{1}{2T} + 3\,\varepsilon_{\mathrm{tot}}(\eta) = (2N+1)^{D_{\max}} \frac{6 B_S \eta}{\gamma^2} + \frac{2}{T}.
$$
Run $\operatorname{Opt}(e, \widehat{\Sigma}_e, \hat{q}_e, \eta)$ as follows:
1. Initialize $\tau_{\min} := 0$, $\tau_{\max} := B_S$, $\hat{x}_{\mathrm{best}} := x_0 = (1, 0)$.
2. For $r = 1, \dots, M_{\mathrm{out}}$: set $\tau := \frac{1}{2}(\tau_{\min} + \tau_{\max})$ and $P_\tau := \{x \in P : \langle c, x \rangle \le \tau\}$. If $P_\tau = \emptyset$, set $\tau_{\min} := \tau$. Otherwise run $(\tilde{v}_\tau, \hat{x}_\tau) := \operatorname{RecMin}(P_\tau, \hat{\mu}, N)$ using Lemma 3.2(4) with $M_{\mathrm{bs}}$ steps: if $\tilde{v}_\tau \le 1 + \frac{1}{2T} + \varepsilon_{\mathrm{tot}}(\eta)$, set $\tau_{\max} := \tau$ and $\hat{x}_{\mathrm{best}} := \hat{x}_\tau$; else set $\tau_{\min} := \tau$.
3. Return the pulled-back rule $\hat{S} := T(\tilde{x}) \in \mathcal{S}$, where
   $$
   \tilde{x} := x_0 + \frac{1}{1 + \Delta_\mu(\eta) + 1/T}\bigl(\hat{x}_{\mathrm{best}} - x_0\bigr).
   $$

Then:
1. **(Query complexity)** $\operatorname{Opt}$ consumes at most $Q_{\mathrm{epoch}} := 2 M_{\mathrm{out}}(1 + M_{\mathrm{bs}})(2N+1)^{D_{\max}}$ rounds of interaction.
2. **(Strict feasibility and near-optimality)** Whenever $\eta \ge \eta_{\mathrm{true}} = B_S q_e(\Sigma_e \setminus \widehat{\Sigma}_e)$, $F(\tilde{x}) > 0$ (hence $k_I^*(\hat{S}) = e$ strictly) and for every $S \in V_e$,
   $$
   \mathbb{E}_{\hat{q}_e}[\hat{S}] \;\le\; \mathbb{E}_{\hat{q}_e}[S] + \operatorname{err}_{\mathrm{opt}}(\eta), \qquad \operatorname{err}_{\mathrm{opt}}(\eta) := (2N+1)^{D_{\max}}\frac{7 B_S^2 \eta}{\gamma^2} + \frac{3 B_S + 1}{T}. \tag{4.7}
   $$

**Proof.**
1. Immediate by multiplying $M_{\mathrm{out}}$ outer steps, $2(2N+1)^{D_{\max}}$ calls per $\operatorname{RecMin}$ (Lemma 4.4), and $1 + M_{\mathrm{bs}}$ rounds per $\hat{\mu}$ call (Lemma 3.2(4)).
2. First verify $(2N+1)^{D_{\max}} \delta_N \le \frac{1}{4T}$ and $(2N+1)^{D_{\max}}\frac{4 B_S^2}{\gamma^2} 2^{-M_{\mathrm{bs}}} \le \frac{1}{4T}$. The second follows directly from (4.6). For the first, $\log(3/2) > \frac{2}{5}$ (verified from $e^{2/5} < 1.492 < 1.5$) and $\log u \le \frac{u}{a} + \log a - 1$ at $(u, a) = (2N+1, 20 D_{\max})$ yield
   $$
   D_{\max}\log(2N+1) \le \frac{N}{10} + \frac{1}{20} + D_{\max}\log(20 D_{\max}) \le \frac{N}{5},
   $$
   while (4.5) also gives $\log\bigl(32 D_{\max}^2(D_{\max}+2)(B_S/\gamma)^2 T^2\bigr) \le \frac{N}{5}$; adding yields $(2N+1)^{D_{\max}} \cdot 32 D_{\max}^2(D_{\max}+2)(B_S/\gamma)^2 T^2 \le (3/2)^N$, i.e., $(2N+1)^{D_{\max}}\delta_N \le \frac{1}{4T}$. Consequently $\varepsilon_0 \le \varepsilon_{\mathrm{tot}}(\eta)$ whenever $\eta \ge \eta_{\mathrm{true}}$.

   Put $\tau^* := \min_{x \in K_+} \langle c, x \rangle \in [0, B_S]$ (attained since $K_+$ is nonempty and compact by continuity of $F$). Induction on $r = 0, \dots, M_{\mathrm{out}}$ preserves the invariant
   $$
   \tau_{\min} \le \tau^*, \qquad \hat{x}_{\mathrm{best}} \in P_{\tau_{\max}}, \qquad \mu(\hat{x}_{\mathrm{best}}) \le 1 + \Delta_\mu(\eta). \tag{4.8}
   $$
   At $r = 0$, $\tau_{\min} = 0 \le \tau^*$, $x_0 \in P_{B_S}$, and $\mu(x_0) = 1$. At step $r$: if $P_\tau = \emptyset$, then $K_+ \cap P_\tau = \emptyset$ so $\tau < \tau^*$; if $\tilde{v}_\tau \le 1 + \frac{1}{2T} + \varepsilon_{\mathrm{tot}}(\eta)$, then (4.2) gives $\mu(\hat{x}_\tau) \le \tilde{v}_\tau + 2\varepsilon_0 \le 1 + \Delta_\mu(\eta)$; otherwise (4.2) gives $v(P_\tau) \ge \tilde{v}_\tau - \frac{1}{2T} - \varepsilon_0 > 1$, so $\mu(x) > 1$ on $P_\tau$, hence $K_+ \cap P_\tau = \emptyset$ by Lemma 3.2(2) and $\tau < \tau^*$.

   After $M_{\mathrm{out}}$ steps, $\tau_{\max} - \tau_{\min} = B_S 2^{-M_{\mathrm{out}}} \le \frac{1}{T}$, so $\langle c, \hat{x}_{\mathrm{best}} \rangle \le \tau^* + \frac{1}{T}$ and $\mu(\hat{x}_{\mathrm{best}}) \le 1 + \Delta_\mu(\eta)$. For $\lambda := \frac{1}{1 + \Delta_\mu(\eta) + 1/T} < \frac{1}{1 + \Delta_\mu(\eta)} \le \lambda_+(\hat{x}_{\mathrm{best}})$, Lemma 3.2(2) guarantees $F(\tilde{x}) > 0$ and $k_I^*(\hat{S}) = e$ strictly. Moreover, since $0 \le \langle c, x \rangle \le B_S$ on $P$ and $\frac{a}{1+a} \le a$ ($a \ge 0$),
   $$
   \mathbb{E}_{\hat{q}_e}[\hat{S}] = \langle c, \tilde{x} \rangle \le \langle c, \hat{x}_{\mathrm{best}} \rangle + \left(\Delta_\mu(\eta) + \frac{1}{T}\right) B_S \le \tau^* + \frac{1}{T} + B_S\left(\Delta_\mu(\eta) + \frac{1}{T}\right).
   $$
   For any $S \in V_e$, Lemma 3.1(5) gives $\tau^* \le \mathbb{E}_{\hat{q}_e}[S] + \frac{B_S \eta}{\gamma}$. Substituting $\Delta_\mu(\eta)$ and using $\frac{B_S \eta}{\gamma} \le (2N+1)^{D_{\max}} \frac{B_S^2 \eta}{\gamma^2}$ (since $\gamma < B_S$, $\eta \ge 0$, $2N+1 \ge 3$) yields (4.7). $\square$

---

## 5. Doubling-Epoch UCB and the Uniform $\widetilde{O}(\sqrt{T})$ Upper Bound

### 5.1. Algorithm `DOUBLING-GAUGE-UCB`

Fix $T \ge 1$. If $K = 1$ or $\gamma \ge B_S$, post $S_t \equiv 0$ for all $t = 1, \dots, T$. Otherwise ($K \ge 2$ and $0 < \gamma < B_S$), set $D_{\max} := 1 + C_O N_\Omega$, let $N, M_{\mathrm{bs}}, M_{\mathrm{out}}$ be given by (4.5)–(4.6), and define for each sample count $n \in \{1, \dots, T\}$:
$$
\eta(n) := \frac{B_S C_O \log(2 K C_O T^2)}{n}, \qquad
\delta_q(n) := \sqrt{\frac{2\bigl(C_O \log 2 + \log(2 K T^2)\bigr)}{n}}. \tag{5.1}
$$

The algorithm maintains a global round counter $t \in \{0, \dots, T\}$ (halting immediately whenever $t = T$, even mid-`Opt`). For each effort $e \in E$, it maintains a data-collection multiset $\mathcal{D}_e$ of observed posteriors (with count $n_e := |\mathcal{D}_e|$, support $\widehat{\Sigma}_e$, and empirical distribution $\hat{q}_e$), an epoch index $j_e \in \mathbb{N}$, a certified rule $\hat{S}_e \in \mathcal{S}$, and an upper confidence index $U_e \in \mathbb{R}$. Observations obtained during exploratory query rounds inside $\operatorname{Opt}$ are **never** appended to any $\mathcal{D}_{e'}$.

- **Phase 0 (Warm-up and Epoch $0$):** For each $e \in E$ (stopping if $t = T$):
  1. Post witness $\tilde{S}^{(e)}$ for $1$ round ($t \leftarrow t + 1$). Since $k_I^*(\tilde{S}^{(e)}) = e$ deterministically, record $\sigma_t$ in $\mathcal{D}_e$ ($n_e = 1 = 2^0$).
  2. Set $j_e \leftarrow 0$, execute $\hat{S}_e \leftarrow \operatorname{Opt}(e, \widehat{\Sigma}_e, \hat{q}_e, \eta(1))$, and set
     $$
     U_e \leftarrow \mathbb{E}_{\hat{q}_e}[u - \hat{S}_e] + \left(B_u + \frac{B_S}{2}\right)\delta_q(1) + \operatorname{err}_{\mathrm{opt}}(\eta(1)).
     $$
- **Phase 1 (Doubling-Epoch UCB Loop):** While $t < T$:
  1. Select $e_t^{\mathrm{sel}} \in \arg\max_{e \in E} U_e$ (deterministic tie-breaking).
  2. Post $\hat{S}_{e_t^{\mathrm{sel}}}$ for $1$ round ($t \leftarrow t + 1$) and observe $(e_t, \sigma_t, \omega_t)$.
  3. **Safety fallback:** If $e_t \ne e_t^{\mathrm{sel}}$, post $\tilde{S}^{(e_1)}$ for all remaining rounds until $t = T$.
  4. Otherwise ($e_t = e_t^{\mathrm{sel}}$), append $\sigma_t$ to $\mathcal{D}_{e_t^{\mathrm{sel}}}$ ($n_{e_t^{\mathrm{sel}}} \leftarrow n_{e_t^{\mathrm{sel}}} + 1$).
  5. **Doubling trigger:** If $n_{e_t^{\mathrm{sel}}} = 2^{j_{e_t^{\mathrm{sel}}} + 1}$ and $t < T$: increment $j \leftarrow j_{e_t^{\mathrm{sel}}} + 1$, set $j_{e_t^{\mathrm{sel}}} \leftarrow j$, run $\hat{S}_{e_t^{\mathrm{sel}}} \leftarrow \operatorname{Opt}(e_t^{\mathrm{sel}}, \widehat{\Sigma}_{e_t^{\mathrm{sel}}}, \hat{q}_{e_t^{\mathrm{sel}}}, \eta(2^j))$, and set
     $$
     U_{e_t^{\mathrm{sel}}} \leftarrow \mathbb{E}_{\hat{q}_{e_t^{\mathrm{sel}}}}[u - \hat{S}_{e_t^{\mathrm{sel}}}] + \left(B_u + \frac{B_S}{2}\right)\delta_q(2^j) + \operatorname{err}_{\mathrm{opt}}(\eta(2^j)).
     $$

### 5.2. Random-Tape Coupling and Uniform Concentration

### Lemma 5.1 (Random-Tape Coupling and Concentration)
Consider the finite probability space of $2K$ mutually independent i.i.d. length-$T$ tapes on $O \times \Omega$: for each $e \in E$,
- a **data tape** $((o^{(e, r)}, \omega^{(e, r)}))_{r=1}^T \stackrel{\mathrm{i.i.d.}}{\sim} P_e$ with posteriors $\sigma^{(e, r)} := \sigma_{e, o^{(e, r)}} \stackrel{\mathrm{i.i.d.}}{\sim} q_e$, and
- an **auxiliary tape** $((\tilde{o}^{(e, r)}, \tilde{\omega}^{(e, r)}))_{r=1}^T \stackrel{\mathrm{i.i.d.}}{\sim} P_e$ with posteriors $\tilde{\sigma}^{(e, r)} := \sigma_{e, \tilde{o}^{(e, r)}} \stackrel{\mathrm{i.i.d.}}{\sim} q_e$.

Execute any deterministic policy $\pi$ together with a history-adapted auxiliary-round indicator $\mathrm{isAux}_t(\mathcal{H}_{t-1}) \in \{0, 1\}$ by reading $(o_t, \omega_t)$ from the next unread entry of effort $e_t$'s data tape when $\mathrm{isAux}_t = 0$ and from effort $e_t$'s auxiliary tape when $\mathrm{isAux}_t = 1$. Let $\hat{q}_e^{(n)} := \frac{1}{n}\sum_{r=1}^n \delta_{\sigma^{(e, r)}}$, $\widehat{\Sigma}_e^{(n)} := \{\sigma^{(e, 1)}, \dots, \sigma^{(e, n)}\}$, and
$$
\mathcal{E} := \Bigl\{ \forall e \in E, \ \forall n \in [T]: \quad B_S \, q_e\bigl(\Sigma_e \setminus \widehat{\Sigma}_e^{(n)}\bigr) \le \eta(n) \quad \text{and} \quad \|\hat{q}_e^{(n)} - q_e\|_1 \le \delta_q(n) \Bigr\}.
$$
Then:
1. The joint law of the full $T$-round trajectory under the tape-driven execution is identical to that under the online protocol of Section 1.3.
2. $\mathbb{P}(\mathcal{E}) \ge 1 - \frac{1}{T}$.

**Proof.**
1. Induction on $t = 0, \dots, T$: given any realized prefix $h_{t-1}$, determinism fixes $S_t$, $e_t = k_I^*(S_t)$, the indicator $\mathrm{isAux}_t(h_{t-1})$, and the counts of already-read cells on every tape. The event $\{\mathcal{H}_{t-1} = h_{t-1}\}$ depends solely on those already-read cells, which are disjoint from the fresh cell read at round $t$. By product-measure independence across the $2KT$ cells, conditioned on $\mathcal{H}_{t-1} = h_{t-1}$, the newly read pair $(o_t, \omega_t)$ has law $P_{e_t}$, matching Section 1.3 identically.
2. For each $e \in E$, $n \in [T]$, and $\sigma \in \Sigma_e$ with $q_e(\sigma) > \frac{\log(2 K C_O T^2)}{n}$,
   $$
   \mathbb{P}\bigl(\sigma \notin \widehat{\Sigma}_e^{(n)}\bigr) = (1 - q_e(\sigma))^n \le e^{-n q_e(\sigma)} < \frac{1}{2 K C_O T^2}.
   $$
   Since $|\Sigma_e| \le C_O$, a union bound over all $(e, n, \sigma)$ shows that $B_S q_e(\Sigma_e \setminus \widehat{\Sigma}_e^{(n)}) \le B_S C_O \frac{\log(2 K C_O T^2)}{n} = \eta(n)$ simultaneously for all $e, n$ with probability at least $1 - \frac{1}{2T}$. For the $\ell_1$ bound, Scheffé's identity gives $\|\hat{q}_e^{(n)} - q_e\|_1 = 2 \max_{A \subseteq \Sigma_e} (\hat{q}_e^{(n)}(A) - q_e(A))$. For each fixed $A \subseteq \Sigma_e$, Bernoulli Hoeffding gives
   $$
   \mathbb{P}\!\left(\hat{q}_e^{(n)}(A) - q_e(A) > \frac{\delta_q(n)}{2}\right) \le \exp\!\left(-2 n \cdot \frac{\delta_q(n)^2}{4}\right) = \frac{1}{2^{C_O} \cdot 2 K T^2}.
   $$
   Union bounding over all $2^{|\Sigma_e|} \le 2^{C_O}$ subsets $A \subseteq \Sigma_e$, all $K$ efforts, and all $n \in [T]$ bounds the $\ell_1$ failure probability by $\frac{1}{2T}$. Combining both union bounds yields $\mathbb{P}(\mathcal{E}) \ge 1 - \frac{1}{T}$. $\square$

### 5.3. Main Upper Bound Theorem

### Theorem 1 (Uniform $\widetilde{O}(\sqrt{T})$ Minimax Upper Bound)
Fix any finite sizes $K = |E| \ge 1$, $C_O = |O| \ge 1$, $N_\Omega = |\Omega| \ge 1$, $N_A = |A| \ge 1$, bounds $B_S > 0, B_u \ge 0$, and margin $\gamma > 0$. For every $T \ge 1$ and every $I \in \mathcal{I}(K, C_O, N_\Omega, N_A, B_S, B_u, \gamma)$, the deterministic adaptive policy $\pi = \text{\texttt{DOUBLING-GAUGE-UCB}}$ satisfies:
- If $K = 1$, $\operatorname{Reg}_I^\pi(T) = 0$.
- If $K \ge 2$ (which implies $\gamma < B_S$ whenever $\mathcal{I} \ne \emptyset$), with $D_{\max} = 1 + C_O N_\Omega$ and $N, M_{\mathrm{bs}}, M_{\mathrm{out}}, Q_{\mathrm{epoch}}$ from Proposition 4.5:
  $$
  \begin{aligned}
  \operatorname{Reg}_I^\pi(T)
  &\le 4(2 B_u + B_S)\sqrt{2 K T \bigl(C_O \log 2 + \log(2 K T^2)\bigr)} \\
  &\quad + K \bigl(\lfloor \log_2 T \rfloor + 1\bigr) \left[ (2 B_u + B_S)\, Q_{\mathrm{epoch}} + (2N+1)^{D_{\max}} \frac{7 B_S^3 C_O \log(2 K C_O T^2)}{\gamma^2} \right] \\
  &\quad + (K + 1)(2 B_u + B_S) + 3 B_S + 1.
  \end{aligned} \tag{5.2}
  $$
Consequently, there exists a constant $C = C(K, C_O, N_\Omega, B_S, B_u, \gamma) \ge 0$ independent of $T$ and $I$ such that
$$
\sup_{I \in \mathcal{I}} \operatorname{Reg}_I^\pi(T) \;\le\; C \sqrt{T \log(2T)} \qquad \forall T \ge 1. \tag{5.3}
$$

**Proof.** The case $K = 1$ is Lemma 2.2(2); assume $K \ge 2$ and $I \in \mathcal{I}$ (hence $\gamma < B_S$).

**Step 1 (Tower property).** Conditioned on $\mathcal{H}_{t-1}$, $\sigma_t \sim q_{e_t}$ and $\omega_t \mid \sigma_t \sim \sigma_t$, so $\mathbb{E}_I^\pi[u(a^*(\sigma_t), \omega_t) - S_t(\sigma_t, \omega_t) \mid \mathcal{H}_{t-1}] = \mathbb{E}_{q_{e_t}}[u - S_t] = h_I(S_t)$. Linearity of expectation and Lemma 2.1 give
$$
\operatorname{Reg}_I^\pi(T) = \mathbb{E}_I^\pi\!\left[\sum_{t=1}^T \bigl(h_I^* - h_I(S_t)\bigr)\right], \tag{5.4}
$$
with $0 \le h_I^* - h_I(S) \le 2 B_u + B_S$ for all $S \in \mathcal{S}$.

**Step 2 (Failure event $\mathcal{E}^c$).** Apply Lemma 5.1 with $\mathrm{isAux}_t = 0$ on Phase 0 warm-up rounds (when $e_t$ matches the warm-up effort) and on Phase 1 rounds with $e_t = e_t^{\mathrm{sel}}$, and $\mathrm{isAux}_t = 1$ on all `Opt` query rounds, any fallback-trigger round, and all fallback rounds. Since $\mathbb{P}(\mathcal{E}^c) \le 1/T$,
$$
\mathbb{E}\!\left[\mathbf{1}_{\mathcal{E}^c}\sum_{t=1}^T \bigl(h_I^* - h_I(S_t)\bigr)\right] \le \frac{1}{T}\cdot T(2 B_u + B_S) = 2 B_u + B_S. \tag{5.5}
$$

**Step 3 (Pathwise analysis on $\mathcal{E}$).** Fix any tape realization in $\mathcal{E}$. By induction on round $t = 0, \dots, T$:
- Every call to $\operatorname{Opt}(e, \widehat{\Sigma}_e, \hat{q}_e, \eta(2^j))$ uses precisely the first $2^j$ entries $(\sigma^{(e, 1)}, \dots, \sigma^{(e, 2^j)})$ of effort $e$'s data tape, so $\mathcal{E}$ guarantees $B_S q_e(\Sigma_e \setminus \widehat{\Sigma}_e) \le \eta(2^j)$ and $\|\hat{q}_e - q_e\|_1 \le \delta_q(2^j)$.
- Proposition 4.5 applies to every `Opt` call, so the returned rule $\hat{S}_e^{(j)}$ strictly induces $e$ ($k_I^*(\hat{S}_e^{(j)}) = e$) and satisfies $\mathbb{E}_{\hat{q}_e^{(2^j)}}[\hat{S}_e^{(j)}] \le \mathbb{E}_{\hat{q}_e^{(2^j)}}[S^{e,*}] + \operatorname{err}_{\mathrm{opt}}(\eta(2^j))$.
- Therefore $e_t = e_t^{\mathrm{sel}}$ in every Phase 1 round, and the safety fallback never triggers on $\mathcal{E}$.

For every $S \in \mathcal{S}$, shifting $S(\sigma)$ by $\frac{B_S}{2}$ puts $(u(\sigma) - S(\sigma)) + \frac{B_S}{2} \in [-B_u - \frac{B_S}{2}, B_u + \frac{B_S}{2}]$, so $\|\hat{q}_e^{(2^j)} - q_e\|_1 \le \delta_q(2^j)$ implies
$$
\bigl|\mathbb{E}_{\hat{q}_e^{(2^j)}}[u - S] - \mathbb{E}_{q_e}[u - S]\bigr| \le \left(B_u + \frac{B_S}{2}\right)\delta_q(2^j) \qquad \forall S \in \mathcal{S}. \tag{5.6}
$$
Applying (5.6) to $S^{e,*}$ together with Proposition 4.5(2) gives **optimism**:
$$
h_I^{e,*} = \mathbb{E}_{q_e}[u - S^{e,*}]
\le \mathbb{E}_{\hat{q}_e^{(2^j)}}[u - \hat{S}_e^{(j)}] + \operatorname{err}_{\mathrm{opt}}(\eta(2^j)) + \left(B_u + \frac{B_S}{2}\right)\delta_q(2^j) = U_e^{(j)}.
$$
Applying (5.6) to $\hat{S}_e^{(j)}$ (which satisfies $h_I(\hat{S}_e^{(j)}) = \mathbb{E}_{q_e}[u - \hat{S}_e^{(j)}]$) gives
$$
h_I(\hat{S}_e^{(j)}) \ge U_e^{(j)} - (2 B_u + B_S)\delta_q(2^j) - \operatorname{err}_{\mathrm{opt}}(\eta(2^j)).
$$

Partition the $T$ rounds on $\mathcal{E}$ into three disjoint categories:
1. **Phase 0 warm-up rounds:** at most $K$ rounds, contributing $\le K(2 B_u + B_S)$ regret.
2. **`Opt` exploratory query rounds:** each effort $e$ starts at most $\lfloor \log_2 T \rfloor + 1$ epochs ($j = 0, \dots, \lfloor \log_2 T \rfloor$), each consuming at most $Q_{\mathrm{epoch}}$ rounds, contributing $\le K(\lfloor \log_2 T \rfloor + 1)\, Q_{\mathrm{epoch}} (2 B_u + B_S)$ regret.
3. **Phase 1 exploitation rounds:** for $e^* \in \arg\max_e h_I^{e,*}$, whenever effort $e = e_t^{\mathrm{sel}}$ is selected in epoch $j$, optimism and arm selection give
   $$
   h_I^* - h_I(\hat{S}_e^{(j)}) \le U_{e^*}^{(j_{e^*}(t))} - h_I(\hat{S}_e^{(j)}) \le U_e^{(j)} - h_I(\hat{S}_e^{(j)})
   \le (2 B_u + B_S)\delta_q(2^j) + \operatorname{err}_{\mathrm{opt}}(\eta(2^j)).
   $$
   Let $N_e$ be the total number of warm-up plus Phase 1 rounds for effort $e$ ($\sum_e N_e \le T$), $J_e \le \lfloor \log_2 N_e \rfloor \le \lfloor \log_2 T \rfloor$ its largest entered epoch, and $m_{e, j} \le 2^j$ the number of Phase 1 rounds played by $e$ in epoch $j$ ($\sum_{e, j} m_{e,j} \le T$).
   - *Statistical sum:* Since $\sum_{j=0}^{J_e} m_{e,j} 2^{-j/2} \le \sum_{j=0}^{J_e} 2^{j/2} = \frac{2^{(J_e+1)/2} - 1}{\sqrt{2} - 1} \le 4\sqrt{2^{J_e}} \le 4\sqrt{N_e}$ (as $\frac{\sqrt{2}}{\sqrt{2}-1} = 2 + \sqrt{2} < 4$) and $\sum_{e \in E} \sqrt{N_e} \le \sqrt{K T}$ by Cauchy–Schwarz,
     $$
     \sum_{e \in E} \sum_{j=0}^{J_e} m_{e,j} (2 B_u + B_S)\delta_q(2^j) \le 4(2 B_u + B_S)\sqrt{2 K T \bigl(C_O \log 2 + \log(2 K T^2)\bigr)}.
     $$
   - *Optimization-slack sum:* Since $m_{e,j} / 2^j \le 1$, $J_e + 1 \le \lfloor \log_2 T \rfloor + 1$, and $\sum_{e, j} m_{e,j} \le T$,
     $$
     \sum_{e \in E} \sum_{j=0}^{J_e} m_{e,j} \operatorname{err}_{\mathrm{opt}}(\eta(2^j))
     \le K(\lfloor \log_2 T \rfloor + 1)(2N+1)^{D_{\max}} \frac{7 B_S^3 C_O \log(2 K C_O T^2)}{\gamma^2} + 3 B_S + 1.
     $$
Summing (5.5) and the three bounds establishes (5.2).

**Step 4 (Uniform asymptotic bound (5.3)).** Holding $(K, C_O, N_\Omega, B_S, B_u, \gamma)$ fixed, $N, M_{\mathrm{bs}}, M_{\mathrm{out}} = O(\log(2T))$, so the second line of (5.2) is $O((\log(2T))^{D_{\max}+3})$. By $(\log x)^p \le (2p/e)^p \sqrt{x}$ for $x \ge 1, p \ge 1$, every polylogarithmic term is $O(\sqrt{T})$ uniformly for all $T \ge 1$, yielding (5.3). $\square$

---

## 6. Matching $\Omega(\sqrt{T})$ Minimax Lower Bound

We now prove that $\Omega(\sqrt{T})$ regret is unavoidable even at minimal fixed alphabet sizes, nonnegative public utilities, and fixed public witnesses independent of $T$. Shifting the outcome probabilities of both efforts by the **same** $\pm \Delta$ keeps $p_2 - p_1$ and $c_2 - c_1$ invariant, making the agent's noiseless best-response map $k_I^*(S)$ (including principal-favoring tie-breaking) **identical** across both adversarial instances on all of $\mathcal{S}$, while flipping the sign of $h^{1,*} - h^{2,*}$.

### Theorem 2 (Matching $\Omega(\sqrt{T})$ Minimax Lower Bound)
Fix $K = 2, C_O = 2, N_\Omega = 2, N_A = 2, B_S = 1, B_u = 1, \gamma = \frac{1}{8}$. For every horizon $T \ge 1$ and every adaptive policy $\pi$ (deterministic or randomized),
$$
\sup_{I \in \mathcal{I}(2, 2, 2, 2, 1, 1, 1/8)} \operatorname{Reg}_I^\pi(T) \;\ge\; \frac{1}{60}\sqrt{T}. \tag{6.1}
$$

**Proof.** Fix $T \ge 1$ and set $\Delta := \frac{1}{10\sqrt{T}} \in (0, \frac{1}{10}]$. Let $E = \{1, 2\}$, $O = \{0, 1\}$, $\Omega = \{0, 1\}$, $A = \{0, 1\}$, and denote the point-mass posteriors by $e_0 := (1, 0)$ and $e_1 := (0, 1)$ in $\Delta(\Omega)$.

Define two instances $I_+$ ($\zeta = +1$) and $I_-$ ($\zeta = -1$) sharing identical public inputs and private costs:
- **Public utility:** $u(a, \omega) := \mathbf{1}\{a = 1 \wedge \omega = 1\} \in \{0, 1\} \subseteq [0, 1]$, giving $u(e_0) = 0$ (under any tie-breaking at $e_0$) and $u(e_1) = 1$ (uniquely attained by $a = 1$).
- **Public witnesses:** $\tilde{S}^{(1)}(\tau, \omega) := 0$ and $\tilde{S}^{(2)}(\tau, \omega) := \mathbf{1}\{\omega = 1\}$ (both constant in $\tau$, hence proper, with values in $[0, 1]$).
- **Private costs:** $c_1 := 0$, $c_2 := \frac{1}{3}$.
- **Private signal-outcome laws ($P_{e, \zeta}$):** Perfectly revealing signals ($o = \omega$ almost surely) with outcome probabilities
  $$
  p_{1, \zeta} := \frac{1}{4} + \zeta\Delta \in \left[\frac{3}{20}, \frac{7}{20}\right], \qquad
  p_{2, \zeta} := \frac{3}{4} + \zeta\Delta \in \left[\frac{13}{20}, \frac{17}{20}\right],
  $$
  inducing posteriors $q_{e, \zeta} = (1 - p_{e,\zeta})\delta_{e_0} + p_{e,\zeta}\delta_{e_1}$.

We verify four properties for both $\zeta \in \{+1, -1\}$:
1. **Admissibility ($I_\zeta \in \mathcal{I}$):** Since $p_{2,\zeta} - p_{1,\zeta} = \frac{1}{2}$ identically,
   $$
   g_{I_\zeta}(1, \tilde{S}^{(1)}) - g_{I_\zeta}(2, \tilde{S}^{(1)}) = \frac{1}{3} > \frac{1}{8} = \gamma, \qquad
   g_{I_\zeta}(2, \tilde{S}^{(2)}) - g_{I_\zeta}(1, \tilde{S}^{(2)}) = \frac{1}{2} - \frac{1}{3} = \frac{1}{6} > \frac{1}{8} = \gamma.
   $$
2. **Identical best-response map $k_{I_+}^* \equiv k_{I_-}^*$ on all of $\mathcal{S}$:** For any $S \in \mathcal{S}$, write $s_0 := S(e_0) \in [0, 1]$ and $s_1 := S(e_1) \in [0, 1]$. Then
   $$
   g_{I_\zeta}(2, S) - g_{I_\zeta}(1, S) = (p_{2,\zeta} - p_{1,\zeta})(s_1 - s_0) - (c_2 - c_1) = \frac{1}{2}(s_1 - s_0) - \frac{1}{3},
   $$
   independent of $\zeta$. On the tie hyperplane $s_1 - s_0 = \frac{2}{3}$, the principal's expected profit difference is
   $$
   \mathbb{E}_{q_{2,\zeta}}[u - S] - \mathbb{E}_{q_{1,\zeta}}[u - S] = (p_{2,\zeta} - p_{1,\zeta})(1 - (s_1 - s_0)) = \frac{1}{2}\cdot\frac{1}{3} = \frac{1}{6} > 0
   $$
   for both $\zeta \in \{+1, -1\}$. Under principal-favoring effort tie-breaking,
   $$
   k_{I_+}^*(S) = k_{I_-}^*(S) = \begin{cases} 2 & \text{if } S(e_1) - S(e_0) \ge \frac{2}{3}, \\ 1 & \text{if } S(e_1) - S(e_0) < \frac{2}{3}, \end{cases} \qquad \forall S \in \mathcal{S}. \tag{6.2}
   $$
3. **Optimal effort profits and gap:** For $S \in V_1$, $S \ge 0$ gives $\mathbb{E}_{q_{1,\zeta}}[u - S] \le p_{1,\zeta}$, attained by $S \equiv 0 \in V_1$, so $h_{I_\zeta}^{1,*} = \frac{1}{4} + \zeta\Delta$. For $S \in V_2$, $s_1 \ge s_0 + \frac{2}{3} \ge \frac{2}{3}$ gives $\mathbb{E}_{q_{2,\zeta}}[u - S] \le \frac{1}{3} p_{2,\zeta}$, attained by $S(\tau, \omega) = \frac{2}{3}\mathbf{1}\{\omega = 1\} \in V_2$, so $h_{I_\zeta}^{2,*} = \frac{1}{4} + \frac{1}{3}\zeta\Delta$. Thus
   $$
   h_{I_\zeta}^{1,*} - h_{I_\zeta}^{2,*} = \frac{2}{3}\zeta\Delta.
   $$
4. **Finite-space KL chain rule and extension to randomized policies:** Fix any deterministic adaptive policy $\pi$. Because the public inputs, the best-response map (6.2), and the deterministic posterior map $\omega_\tau \mapsto e_{\omega_\tau}$ are identical under $I_+$ and $I_-$, induction on $t = 1, \dots, T$ shows that $S_t(\omega_{1:t-1}) \in \mathcal{S}$ and $e_t(\omega_{1:t-1}) = k^*(S_t(\omega_{1:t-1})) \in \{1, 2\}$ are identical deterministic functions of $\omega_{1:t-1} \in \{0, 1\}^{t-1}$ under both instances. The full interaction collapses to the finite space $\{0, 1\}^T$ with strictly positive PMF
   $$
   P_\zeta(\omega_{1:T}) := \prod_{t=1}^T p_{e_t(\omega_{1:t-1}), \zeta}^{\omega_t}\bigl(1 - p_{e_t(\omega_{1:t-1}), \zeta}\bigr)^{1 - \omega_t},
   $$
   requiring zero measurable structure on $\mathcal{S}$. Letting $N_e(\omega_{1:T}) := \sum_{t=1}^T \mathbf{1}\{e_t(\omega_{1:t-1}) = e\}$ ($N_1 + N_2 = T$),
   $$
   \operatorname{Reg}_{I_+}^\pi(T) \ge \frac{2}{3}\Delta\,\mathbb{E}_{P_+}[N_2], \qquad
   \operatorname{Reg}_{I_-}^\pi(T) \ge \frac{2}{3}\Delta\,\mathbb{E}_{P_-}[N_1]. \tag{6.3}
   $$
   By finite-sum algebra on $\{0, 1\}^T$ and the elementary $\chi^2$ bound $\operatorname{KL}(\operatorname{Ber}(p) \| \operatorname{Ber}(q)) \le \frac{(p-q)^2}{q(1-q)}$ (from $\log x \le x - 1$),
   $$
   \operatorname{KL}(P_+ \| P_-) = \sum_{t=1}^T \mathbb{E}_{P_+}\!\bigl[\operatorname{KL}(\operatorname{Ber}(p_{e_t, +}) \| \operatorname{Ber}(p_{e_t, -}))\bigr] \le T \cdot \frac{(2\Delta)^2}{3/32} = \frac{128}{3} T \Delta^2,
   $$
   using $p_{1,-}(1-p_{1,-}) \ge \frac{1}{8}\cdot\frac{3}{4} = \frac{3}{32}$ and $p_{2,-}(1-p_{2,-}) \ge \frac{5}{8}\cdot\frac{1}{4} = \frac{5}{32} > \frac{3}{32}$. Applying Pinsker's inequality on $\{0, 1\}^T$ to $N_1 \in [0, T]$ at $\Delta = \frac{1}{10\sqrt{T}}$ gives
   $$
   \bigl|\mathbb{E}_{P_+}[N_1] - \mathbb{E}_{P_-}[N_1]\bigr| \le T\sqrt{\frac{1}{2}\operatorname{KL}(P_+ \| P_-)} \le T\sqrt{\frac{64}{300}} < \frac{T}{2}.
   $$
   Summing (6.3) with $N_2 = T - N_1$ yields
   $$
   \operatorname{Reg}_{I_+}^\pi(T) + \operatorname{Reg}_{I_-}^\pi(T) \ge \frac{2}{3}\Delta\bigl(T - (\mathbb{E}_{P_+}[N_1] - \mathbb{E}_{P_-}[N_1])\bigr) \ge \frac{2}{3}\Delta\cdot\frac{T}{2} = \frac{1}{30}\sqrt{T}.
   $$
   Finally, for any randomized adaptive policy $\pi$ represented by independent internal randomness $\xi \sim \nu$ selecting a deterministic policy $\pi_\xi$, averaging over $\xi \sim \nu$ preserves $\operatorname{Reg}_{I_+}^\pi(T) + \operatorname{Reg}_{I_-}^\pi(T) \ge \frac{1}{30}\sqrt{T}$, whence $\max(\operatorname{Reg}_{I_+}^\pi(T), \operatorname{Reg}_{I_-}^\pi(T)) \ge \frac{1}{60}\sqrt{T}$. $\square$

### Corollary 3 (Sharp Minimax Resolution and Refutation of $T^{2/3}$ Tightness)
1. For every fixed valid parameter tuple $P = (K, C_O, N_\Omega, N_A, B_S, B_u, \gamma)$, there exists $C \ge 0$ such that $\sup_{I \in \mathcal{I}(P)} \operatorname{Reg}_I^{\mathrm{DGU}}(T) \le C \sqrt{T \log(2T)}$ for all $T \ge 1$.
2. For $P_{\mathrm{LB}} = (2, 2, 2, 2, 1, 1, \tfrac{1}{8})$, every adaptive policy $\pi$ satisfies $\sup_{I \in \mathcal{I}(P_{\mathrm{LB}})} \operatorname{Reg}_I^\pi(T) \ge \frac{1}{60}\sqrt{T}$ for all $T \ge 1$.
3. The $O(T^{2/3})$ rate is strictly not tight: for every valid parameter tuple $P$ and every constant $c > 0$, there exists $T_0 \ge 1$ such that $\operatorname{Reg}_I^{\mathrm{DGU}}(T) < c\, T^{2/3}$ for all $T \ge T_0$ and all $I \in \mathcal{I}(P)$.

**Proof.** Parts 1 and 2 restate Theorems 1 and 2. For Part 3, given $C \ge 0$ from Part 1 and $c > 0$, put $M := \lceil 12 C^2 / c^2 \rceil + 2$ and $T_0 := M^6$. For every $T \ge T_0$, $\log(2T) = 6\log((2T)^{1/6}) \le 6 (2T)^{1/6} \le 12 T^{1/6}$ and $M \le T^{1/6}$, so
$$
\bigl(C\sqrt{T\log(2T)}\bigr)^2 \le 12 C^2 T^{7/6} < c^2 M T^{7/6} \le c^2 T^{4/3} = \bigl(c\, T^{2/3}\bigr)^2,
$$
whence $\operatorname{Reg}_I^{\mathrm{DGU}}(T) \le C\sqrt{T\log(2T)} < c\, T^{2/3}$. $\square$

---

## 7. Remarks on Structural Mechanisms and Degenerate Regimes

1. **Why $T^{2/3}$ was not tight.** Chen et al. (ICML 2023) obtained $O(T^{2/3})$ by exploring suboptimal efforts to estimate $q_{e'}$ ($e' \ne e$) and explicitly approximate the incentive-compatibility constraints $V_e$. In fact, properness ensures that projecting any $S \in V_e$ onto the $\le C_O$ supporting hyperplanes over $\Sigma_e$ only *tightens* competing efforts' expected payments, while observing $e_t = k_I^*(S_t)$ furnishes a noiseless membership oracle for $V_e$. Turning that oracle into a finite-dimensional convex gauge $\mu$ over $P(\widehat{\Sigma}_e)$ reduces each epoch's scoring-rule optimization to $O((\log(2T))^{C_O N_\Omega + 3})$ rounds, leaving only the $\widetilde{\Theta}(\sqrt{T})$ bandit-statistical cost of estimating each effort's own posterior distribution $q_e$.
2. **Degenerate parameter regimes.**
   - If $K = 1$ or $B_u = 0$, posting $S_t \equiv 0$ achieves identically zero regret.
   - If $N_\Omega = 1$ and $K \ge 2$, $|\Delta(\Omega)| = 1$ makes every proper rule constant, so no witness can separate two efforts by $> \gamma$ and $\mathcal{I} = \emptyset$.
   - If $C_O = 1$, every effort induces a single deterministic posterior observed on its warm-up pull, so $\eta_{\mathrm{true}} = 0$, $\hat{q}_e = q_e$ exactly, and a single-epoch variant with $\eta = \delta_q = 0$ (supported directly by Proposition 4.5) achieves $O((\log(2T))^{N_\Omega + 3})$ regret.
   - Conversely, Theorem 2's $\Omega(\sqrt{T})$ lower bound applies as soon as $K \ge 2, C_O \ge 2, N_\Omega \ge 2, N_A \ge 1$ and $B_u > 0$ (even $N_A = 1$ with $u(a_0, \omega) = \omega$ gives the identical proof).

---

## References

- Bacchiocchi, F., Castiglioni, M., Marchesi, A., & Gatti, N. (2024). Learning optimal contracts: How to exploit small action spaces. *ICLR 2024*.
- Bacchiocchi, F., Castiglioni, M., Marchesi, A., & Gatti, N. (2026). Regret minimization for piecewise linear rewards: Contracts, auctions, and beyond. *arXiv:2503.01701v2*.
- Cacciamani, F., Castiglioni, M., & Gatti, N. (2023). Online mechanism design for information acquisition. *ICML 2023*.
- Cacciamani, F., Castiglioni, M., & Gatti, N. (2024). Online information acquisition: Hiring multiple agents. *ICLR 2024*.
- Chen, S., Wu, J., Wu, Y., & Yang, Z. (2023). Learning to incentivize information acquisition: Proper scoring rules meet principal-agent model. *ICML 2023*, PMLR 202:5194–5218 (`arXiv:2303.08613`).
- Poiani, R., Bernasconi, M., & Celli, A. (2026). Regret minimization in single-dimensional contract-design with binary actions. *NeurIPS 2026* (`arXiv:2606.06125v1`).
- Wang, Z., Li, C., & Wang, H. (2025). Provably efficient algorithm for best scoring rule identification in online principal-agent information acquisition. *ICML 2025* (`arXiv:2505.17379v1`).
- Wu, J., Chen, S., Wang, M., Wang, H., & Xu, H. (2024). Contractual reinforcement learning: Pulling arms with invisible hands. *arXiv:2407.01458v2*.
- Zhu, B., Bates, S., Yang, Z., Wang, Y., Jiao, J., & Jordan, M. I. (2023). The sample complexity of online contract design. *ICML 2023* (`arXiv:2211.05732v3`).
