# Preference-Free Exploration for Multi-Objective MDPs with Stationary Transitions at Quadratic Horizon Cost

**Yes.** There exists a single deterministic preference-free exploration-and-planning algorithm (`PF-UCB-B`) that collects at most
$$K \le \left(\frac{6 \times 10^8 \min\{d, S\} H^2 S A}{\varepsilon^2} + \frac{2 \times 10^8 H^2 S^2 A}{\varepsilon}\right) \ln^2\!\left(\frac{10^4 S A H d}{\varepsilon \delta}\right) = \widetilde{O}\!\left(\frac{\min\{d, S\} H^2 S A}{\varepsilon^2} + \frac{H^2 S^2 A}{\varepsilon}\right)$$
complete episodes in any unknown finite episodic MDP with $S \ge 1$ states, $A \ge 1$ actions, horizon $H \ge 1$, fixed initial state $x_1$, stationary transition kernel $P$, and known stage-dependent deterministic reward components $r_h(s, a) \in [0, 1]^d$ ($d \ge 1$), and constructs—with no further environment interaction—a rule mapping every preference weight vector $w$ in the unit $\ell_1$ simplex $\Delta_d$ to a deterministic stage-dependent policy $\pi(w)$ satisfying
$$\forall w \in \Delta_d, \qquad V_1^*(x_1; w) - V_1^{\pi(w)}(x_1; w) \le \varepsilon$$
simultaneously for all $w \in \Delta_d$ with probability at least $1 - \delta$, for all $\varepsilon, \delta \in (0, 1)$. This resolves [FRL-555](statement.md) affirmatively, closing Remark 3 of Wu, Braverman, and Yang (2021) by removing one factor of $H$ from the leading term of `PF-UCB` while preserving both the $\min\{d, S\}$ scaling in the leading term and the $d$-free lower-order term $\widetilde{O}(H^2 S^2 A / \varepsilon)$.

Sections 1–7 are completely formalized and machine-checked in [`Solution.lean`](Solution.lean) using only standard Lean axioms; see [the correspondence audit](review/scope.md). Section 8 situates the theorem relative to the open lower-bound question on objective dependence.

---

## 1. Formal Setup and MDP Preliminaries

Let $\mathcal{S}$ and $\mathcal{A}$ be finite state and action spaces with $|\mathcal{S}| = S \ge 1$ and $|\mathcal{A}| = A \ge 1$, let $H \ge 1$ and $d \ge 1$ be integers, let $x_1 \in \mathcal{S}$ be the fixed initial reset state, and let $\Delta_d := \{w \in \mathbb{R}_{\ge 0}^d : \sum_{i=1}^d w_i = 1\}$ be the $(d - 1)$-dimensional probability simplex. Throughout, write $[n] := \{1, \dots, n\}$. Fix an enumeration of $\mathcal{A}$ so that $\min \arg\max_{a \in \mathcal{A}} f(a)$ is deterministic for every $f : \mathcal{A} \to \mathbb{R}$.

For any probability distribution $p \in \Delta(\mathcal{S})$ and vector $v : \mathcal{S} \to \mathbb{R}$, define
$$p \cdot v := \sum_{s' \in \mathcal{S}} p(s') v(s'), \qquad \operatorname{Var}_p(v) := \sum_{s' \in \mathcal{S}} p(s')\left(v(s') - p \cdot v\right)^2 = \min_{c \in \mathbb{R}} \sum_{s' \in \mathcal{S}} p(s')(v(s') - c)^2.$$
The standard deviation $\sigma_p(v) := \sqrt{\operatorname{Var}_p(v)}$ is an $L^2(p)$ seminorm, so $\sigma_p(v + u) \le \sigma_p(v) + \sigma_p(u)$ and $\operatorname{Var}_p(v + u) \le 2\operatorname{Var}_p(v) + 2\operatorname{Var}_p(u)$. If $v(s') \in [0, B]$ for all $s' \in \mathcal{S}$, Popoviciu's inequality gives $\operatorname{Var}_p(v) \le \sum_{s'} p(s')(v(s') - B/2)^2 \le B^2/4$.

Given a stationary transition kernel $P : \mathcal{S} \times \mathcal{A} \to \Delta(\mathcal{S})$, a stage-dependent deterministic reward table $r = \{r_h(s, a) \in [0, 1]^d\}_{h \in [H],\, s \in \mathcal{S},\, a \in \mathcal{A}}$, a preference weight $w \in \Delta_d$, and a (possibly randomized, stage-dependent) policy $\pi = (\pi_1, \dots, \pi_H)$ with $\pi_h : \mathcal{S} \to \Delta(\mathcal{A})$, the per-step scalar reward is $r_h(s, a; w) := w^\top r_h(s, a) \in [0, 1]$. The trajectory distribution over $\tau = ((s_1, a_1), \dots, (s_H, a_H)) \in (\mathcal{S} \times \mathcal{A})^H$ starting at $x_1$ is
$$\mathbb{P}_{\pi, P}^{x_1}(\tau) := \mathbf{1}\{s_1 = x_1\} \left(\prod_{h=1}^H \pi_h(a_h \mid s_h)\right) \left(\prod_{h=1}^{H-1} P(s_{h+1} \mid s_h, a_h)\right),$$
and the expected cumulative scalar return is
$$V_1^\pi(x_1; w) := \mathbb{E}_{\pi, P}\!\left[\sum_{h=1}^H w^\top r_h(s_h, a_h) \,\Big|\, s_1 = x_1\right] = \sum_{\tau} \mathbb{P}_{\pi, P}^{x_1}(\tau) \sum_{h=1}^H w^\top r_h(s_h, a_h).$$
Equivalently (proved by induction on $H$ in `trajValue_eq_bellmanV`), $V_1^\pi(x_1; w)$ coincides with the stage-$1$ evaluation of the backward Bellman recursion ($V_{H+1}^\pi(\cdot; w) \equiv 0$):
$$Q_h^\pi(s, a; w) := w^\top r_h(s, a) + P(s, a) \cdot V_{h+1}^\pi(\cdot; w), \qquad V_h^\pi(s; w) := \sum_{a \in \mathcal{A}} \pi_h(a \mid s) Q_h^\pi(s, a; w).$$
Similarly, define the Bellman optimal functions ($V_{H+1}^*(\cdot; w) \equiv 0$) by
$$Q_h^*(s, a; w) := w^\top r_h(s, a) + P(s, a) \cdot V_{h+1}^*(\cdot; w), \qquad V_h^*(s; w) := \max_{a \in \mathcal{A}} Q_h^*(s, a; w).$$

*(Indexing note: in `Solution.lean`, stages $h$ and episodes $k$ are $0$-indexed, so $0$-indexed stage $h \in \{0, \dots, H-1\}$ corresponds to $1$-indexed stage $h + 1$, and stage $0$ corresponds to the initial stage $h = 1$.)*

**Lemma 1 (Bellman Optimality and Weight-Lipschitz Continuity).**
*For every $w, \tilde{w} \in \Delta_d$, every $h \in [H]$, every $s \in \mathcal{S}$, and every randomized stage-dependent policy $\pi$:*
1. $0 \le V_h^\pi(s; w) \le V_h^*(s; w) \le H - h + 1$, *and there exists a deterministic stage-dependent Markov policy $\pi^*$ attaining $V_h^{\pi^*}(s; w) = V_h^*(s; w)$ for all $h, s$.*
2. $|V_h^\pi(s; w) - V_h^\pi(s; \tilde{w})| \le (H - h + 1) \|w - \tilde{w}\|_1 \le H \|w - \tilde{w}\|_1$.
3. $|V_h^*(s; w) - V_h^*(s; \tilde{w})| \le (H - h + 1) \|w - \tilde{w}\|_1 \le H \|w - \tilde{w}\|_1$.

*Proof.*
(1) By backward induction on $h$ from $H$ to $1$: at $h = H$, $0 \le V_H^\pi(s; w) = \sum_a \pi_H(a \mid s) w^\top r_H(s, a) \le \max_a w^\top r_H(s, a) = V_H^*(s; w) \le 1$, attained by $\pi_H^*(s) = \min\arg\max_a w^\top r_H(s, a)$. If $0 \le V_{h+1}^\pi \le V_{h+1}^* \le H - h$, then $0 \le Q_h^\pi(s, a; w) \le Q_h^*(s, a; w) \le 1 + (H - h) = H - h + 1$, and averaging over $\pi_h(\cdot \mid s)$ preserves the bounds with equality for $\pi_h^*(s) = \min\arg\max_a Q_h^*(s, a; w)$.
(2) For every $h, s, a$, $|(w - \tilde{w})^\top r_h(s, a)| \le \|w - \tilde{w}\|_1 \|r_h(s, a)\|_\infty \le \|w - \tilde{w}\|_1$; backward induction over stages $H, \dots, h$ yields $|V_h^\pi(s; w) - V_h^\pi(s; \tilde{w})| \le (H - h + 1)\|w - \tilde{w}\|_1$.
(3) By (1), $V_h^*(s; w) = \sup_\pi V_h^\pi(s; w)$, so $|V_h^*(s; w) - V_h^*(s; \tilde{w})| \le \sup_\pi |V_h^\pi(s; w) - V_h^\pi(s; \tilde{w})| \le (H - h + 1)\|w - \tilde{w}\|_1$. $\square$

**Lemma 2 (Law of Total Variance for Deterministic Markov Policies).**
*Assume $H \ge 2$. For every $w \in \Delta_d$ and every deterministic stage-dependent Markov policy $\pi = (\pi_1, \dots, \pi_H)$ (writing $a_h := \pi_h(s_h)$),*
$$\mathbb{E}_{\pi, P}\!\left[\sum_{h=1}^{H-1} \operatorname{Var}_{P(s_h, a_h)}\!\left(V_{h+1}^\pi(\cdot; w)\right) \,\Big|\, s_1 = x_1\right] = \operatorname{Var}_{\pi, P}\!\left(\sum_{h=1}^H w^\top r_h(s_h, a_h) \,\Big|\, s_1 = x_1\right) \le \frac{H^2}{4}.$$

*Proof.*
Let $R := \sum_{h=1}^H w^\top r_h(s_h, a_h)$ with $s_1 = x_1$ and $a_h = \pi_h(s_h)$. For $h \in [H - 1]$, define $D_h := V_{h+1}^\pi(s_{h+1}; w) - P(s_h, a_h) \cdot V_{h+1}^\pi(\cdot; w)$. Because $\pi$ is deterministic, $V_h^\pi(s_h; w) = w^\top r_h(s_h, a_h) + P(s_h, a_h) \cdot V_{h+1}^\pi(\cdot; w)$ for $h \in [H - 1]$ and $V_H^\pi(s_H; w) = w^\top r_H(s_H, a_H)$, whence
$$\sum_{h=1}^{H-1} D_h = \sum_{h=1}^{H-1} \left(V_{h+1}^\pi(s_{h+1}; w) - V_h^\pi(s_h; w) + w^\top r_h(s_h, a_h)\right) = R - V_1^\pi(x_1; w).$$
For $1 \le h < h' \le H - 1$, conditioned on $(s_1, \dots, s_{h'})$, $D_h$ is fixed and $\mathbb{E}[D_{h'} \mid s_1, \dots, s_{h'}] = 0$, so $\mathbb{E}[D_h D_{h'}] = 0$. Therefore
$$\operatorname{Var}(R) = \mathbb{E}\!\left[\left(\sum_{h=1}^{H-1} D_h\right)^2\right] = \sum_{h=1}^{H-1} \mathbb{E}[D_h^2] = \sum_{h=1}^{H-1} \mathbb{E}\!\left[\operatorname{Var}_{P(s_h, a_h)}\!\left(V_{h+1}^\pi(\cdot; w)\right)\right].$$
Because $R \in [0, H]$ everywhere, Popoviciu's inequality gives $\operatorname{Var}(R) \le H^2 / 4$. $\square$

---

## 2. The Algorithm (`PF-UCB-B`) and Finite Probability Space

**Theorem 1 (Quadratic-Horizon Preference-Free Exploration).**
*There exists a single deterministic preference-free exploration-and-planning algorithm (`PF-UCB-B`) taking $(S, A, H, d, x_1, r, \varepsilon, \delta)$ as input (strictly independent of $P$ and $w$) such that for every integer tuple $(S, A, H, d) \in \mathbb{Z}_{\ge 1}^4$, every initial state $x_1 \in \mathcal{S}$, every stationary transition kernel $P : \mathcal{S} \times \mathcal{A} \to \Delta(\mathcal{S})$, every deterministic reward table $r_h : \mathcal{S} \times \mathcal{A} \to [0, 1]^d$ ($h \in [H]$), and all $\varepsilon, \delta \in (0, 1)$:*

1. *(Episode Complexity)* The algorithm collects $K$ complete episodes (using only the $H - 1$ intra-episode transitions $(s_h^k, a_h^k, s_{h+1}^k)$ for $h \in [H - 1]$ per episode), where $K = 1$ if $H = 1$ and $K = \lceil 36 W \ln^2(W B_0) \rceil$ if $H \ge 2$, satisfying in both cases
   $$1 \le K \le \left(\frac{6 \times 10^8 \min\{d, S\} H^2 S A}{\varepsilon^2} + \frac{2 \times 10^8 H^2 S^2 A}{\varepsilon}\right) \ln^2\!\left(\frac{10^4 S A H d}{\varepsilon \delta}\right).$$
2. *(Simultaneous PAC Guarantee)* After collecting the $K$ episodes, with no further interaction, the algorithm constructs a deterministic rule $w \mapsto \pi(w)$ returning a deterministic stage-dependent Markov policy $\pi(w)$ for every $w \in \Delta_d$ such that, with probability at least $1 - \delta$ over data collection,
   $$\forall w \in \Delta_d, \qquad V_1^*(x_1; w) - V_1^{\pi(w)}(x_1; w) \le \varepsilon,$$
   and equivalently $V_1^{\pi'}(x_1; w) - V_1^{\pi(w)}(x_1; w) \le \varepsilon$ simultaneously for all $w \in \Delta_d$ and all randomized stage-dependent policies $\pi'$.

### 2.1 Boundary Case $H = 1$

When $H = 1$, no state transition affects returns: for every $w \in \Delta_d$, $V_1^*(x_1; w) = \max_{a \in \mathcal{A}} w^\top r_1(x_1, a)$. The algorithm collects $K = 1$ episode (executing any fixed action, using $K(H - 1) = 0$ transitions) and outputs the deterministic rule
$$\pi(w)_1(s) := \min\arg\max_{a \in \mathcal{A}} w^\top r_1(s, a) \qquad \forall w \in \Delta_d,\; s \in \mathcal{S}.$$
Then $V_1^*(x_1; w) - V_1^{\pi(w)}(x_1; w) = 0 \le \varepsilon$ deterministically (probability $1 \ge 1 - \delta$) simultaneously for every $w \in \Delta_d$, and $1 \le \left(\frac{6 \times 10^8 \min\{d, S\} S A}{\varepsilon^2} + \frac{2 \times 10^8 S^2 A}{\varepsilon}\right) \ln^2\!\left(\frac{10^4 S A d}{\varepsilon \delta}\right)$ holds immediately since $\ln(10^4) > 9 > 1$.

### 2.2 Explicit Parameters for $H \ge 2$

Assume $H \ge 2$, $S, A, d \ge 1$, and $\varepsilon, \delta \in (0, 1)$. Set $d_{\min} := \min\{d, S\} \ge 1$ and define:
$$Q := \frac{10^4 S A H d}{\varepsilon \delta}, \qquad \zeta := \frac{\varepsilon}{H Q} = \frac{\varepsilon^2 \delta}{10^4 H^2 S A d},$$
$$W := \frac{3 \times 10^5 \, d_{\min} H^2 S A}{\varepsilon^2} + \frac{6 \times 10^4 \, H^2 S^2 A}{\varepsilon}, \qquad B_0 := \frac{2 \times 10^5 \, S^3 A^2 H^5 d^2}{\varepsilon^2 \delta^2},$$
$$K := \left\lceil 36 W \ln^2(W B_0) \right\rceil.$$
Define the logarithmic confidence widths:
$$\iota_0 := \ln\!\left(\frac{8 S^2 A K H}{\delta}\right), \qquad \iota_2 := \ln\!\left(\frac{6}{\delta}\right),$$
$$\iota_1 := \begin{cases} \ln\!\left(\dfrac{8 S A K H^2}{\delta}\right) + d \ln(m_w + 1), & \text{if } d \le S, \text{ where } m_w := \left\lceil \dfrac{d H}{\zeta} \right\rceil, \\[8pt] \ln\!\left(\dfrac{8 S A K H}{\delta}\right) + S \ln(m_V + 1), & \text{if } d > S, \text{ where } m_V := \left\lceil \dfrac{H}{\zeta} \right\rceil. \end{cases}$$
Finally, set $M_{\mathrm{alg}} := \lceil 4 d H / \varepsilon \rceil$ and let $\mathcal{W}_{\mathrm{fin}}$ be the finite integer simplex grid
$$\mathcal{W}_{\mathrm{fin}} := \mathcal{G}(d, M_{\mathrm{alg}}) := \left\{\frac{z}{M_{\mathrm{alg}}} : z \in \mathbb{Z}_{\ge 0}^d,\; \sum_{i=1}^d z_i = M_{\mathrm{alg}}\right\} \subset \Delta_d.$$

### 2.3 Empirical Counts and Backward Planning Subroutine

Before episode $k \in [K]$, define the pooled stationary counts across stages $h \in [H - 1]$:
$$N^k(s, a) := \sum_{j=1}^{k-1} \sum_{h=1}^{H-1} \mathbf{1}\{(s_h^j, a_h^j) = (s, a)\}, \qquad N^k(s, a, s') := \sum_{j=1}^{k-1} \sum_{h=1}^{H-1} \mathbf{1}\{(s_h^j, a_h^j, s_{h+1}^j) = (s, a, s')\},$$
and whenever $N^k(s, a) \ge 1$, set $\widehat{P}^k(s' \mid s, a) := N^k(s, a, s') / N^k(s, a)$ (and $0$ when $N^k(s, a) = 0$).

For any $k \in [K]$ and any $w \in \Delta_d$, $\mathrm{Plan}(N^k, \widehat{P}^k, w)$ computes $(\overline{V}^k(\cdot; w), U^k(\cdot; w), \pi^k(w))$ by backward dynamic programming:

- **Stage $h = H$:** For all $s \in \mathcal{S}$ and $a \in \mathcal{A}$,
  $$\overline{Q}_H^k(s, a; w) := w^\top r_H(s, a), \qquad \pi_H^k(s; w) := \min\arg\max_{a \in \mathcal{A}} \overline{Q}_H^k(s, a; w),$$
  $$\overline{V}_H^k(s; w) := \overline{Q}_H^k(s, \pi_H^k(s; w); w), \qquad U_H^k(s; w) := 0.$$
- **Stages $h = H - 1, H - 2, \dots, 1$:** For each $(s, a) \in \mathcal{S} \times \mathcal{A}$, if $N^k(s, a) = 0$, set $\overline{Q}_h^k(s, a; w) := H - h + 1$. Otherwise ($N^k(s, a) \ge 1$), set
  $$\tilde{b}_h^k(s, a; w) := \sqrt{\frac{4 \operatorname{Var}_{\widehat{P}^k(s,a)}\!\left(\overline{V}_{h+1}^k(\cdot; w)\right) \iota_1}{N^k(s, a)}} + \frac{9 H^2 \iota_1 + 6 H \sqrt{S \iota_0 \iota_1}}{N^k(s, a)} + \left(2 + \sqrt{2 \iota_1}\right) \zeta,$$
  $$b_h^k(s, a; w) := \tilde{b}_h^k(s, a; w) + \frac{1}{8 H} \widehat{P}^k(s, a) \cdot U_{h+1}^k(\cdot; w),$$
  $$\overline{Q}_h^k(s, a; w) := \min\!\left\{H - h + 1, \;\; w^\top r_h(s, a) + \widehat{P}^k(s, a) \cdot \overline{V}_{h+1}^k(\cdot; w) + b_h^k(s, a; w)\right\}.$$
  Then, for each $s \in \mathcal{S}$, set
  $$\pi_h^k(s; w) := \min\arg\max_{a \in \mathcal{A}} \overline{Q}_h^k(s, a; w), \qquad \overline{V}_h^k(s; w) := \overline{Q}_h^k(s, \pi_h^k(s; w); w).$$
  Writing $a_* := \pi_h^k(s; w)$, set $U_h^k(s; w) := H - h + 1$ if $N^k(s, a_*) = 0$, and otherwise ($N^k(s, a_*) \ge 1$) set
  $$U_h^k(s; w) := \min\!\left\{H - h + 1, \;\; 2 \tilde{b}_h^k(s, a_*; w) + \frac{8 H^2 S \iota_0}{N^k(s, a_*)} + \left(1 + \frac{1}{2 H}\right) \widehat{P}^k(s, a_*) \cdot U_{h+1}^k(\cdot; w)\right\}.$$

Note that $\overline{V}_h^k(s; w), U_h^k(s; w) \in [0, H - h + 1]$ always, and the backward recursion is strictly acyclic with no division by zero.

### 2.4 Exploration Loop and Policy Rule Construction

- **Exploration Phase:** For $k = 1, \dots, K$:
  1. For each $w \in \mathcal{W}_{\mathrm{fin}}$, evaluate $\mathrm{Plan}(N^k, \widehat{P}^k, w)$ to obtain $U_1^k(x_1; w)$ and $\pi^k(w)$.
  2. Deterministically select a maximizer $w^k \in \arg\max_{w \in \mathcal{W}_{\mathrm{fin}}} U_1^k(x_1; w)$ (depending only on $(N^k, N^k(\cdot, \cdot, \cdot))$ and problem inputs, independent of $P$) and set $\pi^k := \pi^k(w^k)$.
  3. Execute $\pi^k$ for one episode from $s_1^k = x_1$: for $h = 1, \dots, H - 1$, take $a_h^k = \pi_h^k(s_h^k)$ and observe $s_{h+1}^k \sim P(\cdot \mid s_h^k, a_h^k)$; at $h = H$, take $a_H^k = \pi_H^k(s_H^k)$.
  4. Update $(N^{k+1}, \widehat{P}^{k+1})$ with the $H - 1$ transitions $\{(s_h^k, a_h^k, s_{h+1}^k)\}_{h=1}^{H-1}$.
- **Rule Construction Phase (no interaction):**
  1. Deterministically select $k^* \in \arg\min_{k \in [K]} U_1^k(x_1; w^k)$ (noting $U_1^k(x_1; w^k) = \max_{w \in \mathcal{W}_{\mathrm{fin}}} U_1^k(x_1; w)$).
  2. Output the rule $w \mapsto \pi(w)$ defined for any query $w \in \Delta_d$ by applying the deterministic simplex rounding map $\hat{w}(w) \in \mathcal{W}_{\mathrm{fin}}$ of Lemma 3 (with $\|w - \hat{w}(w)\|_1 \le d / M_{\mathrm{alg}} \le \varepsilon / (4 H)$) and returning $\pi(w) := \pi^{k^*}(\hat{w}(w))$.

### 2.5 Finite Probability Space and Filtrations

Because `PF-UCB-B` is deterministic, every episode $k \in [K]$ involves $H - 1$ random state transitions. Set $T := K(H - 1)$. Index transitions chronologically by $t = (k - 1)(H - 1) + h \in [T]$ and write $(s_t, a_t, s_t') := (s_h^k, a_h^k, s_{h+1}^k)$. The execution lives on the finite probability space $(\Omega, 2^\Omega, \mathbb{P})$ with $\Omega := \mathcal{S}^T$ and probability mass function
$$\mathbb{P}\!\left((s_1', \dots, s_T')\right) = \prod_{t=1}^T P(s_t' \mid s_t, a_t),$$
where $(s_t, a_t)$ is a deterministic function of $(s_1', \dots, s_{t-1}')$. Define the **step filtration** $\mathcal{G}_t := \sigma(s_1', \dots, s_t')$ ($t = 0, \dots, T$) and the **episode filtration** $\mathcal{F}_k := \mathcal{G}_{k(H-1)}$ ($k = 0, \dots, K$). All conditional expectations $\mathbb{E}[\cdot \mid \mathcal{F}_{k-1}]$ below are the canonical finite-sum Markov-kernel expectations under $\pi^k$ starting from $x_1$, which are everywhere well-defined even when $P$ has zero-probability transitions.

---

## 3. Covering and Concentration Lemmas

**Lemma 3 (Deterministic Simplex Grid Approximation).**
*For any integers $d \ge 1$ and $M \ge 1$, let $\mathcal{G}(d, M) := \{z / M : z \in \mathbb{Z}_{\ge 0}^d,\, \sum_{i=1}^d z_i = M\} \subset \Delta_d$. Then:*
1. $|\mathcal{G}(d, M)| \le (M + 1)^d$.
2. *There exists a deterministic map $w \mapsto \hat{w}(w) \in \mathcal{G}(d, M)$ such that $\|w - \hat{w}(w)\|_1 \le d / M$ for all $w \in \Delta_d$.*

*Proof.*
(1) Every $z \in \mathbb{Z}_{\ge 0}^d$ with $\sum_i z_i = M$ satisfies $z_i \in \{0, \dots, M\}$, so $|\mathcal{G}(d, M)| \le (M + 1)^d$ (in fact $\binom{M+d-1}{d-1} \le (M+1)^{d-1} \le (M+1)^d$).
(2) Fix $w \in \Delta_d$, set $z_i^0 := \lfloor M w_i \rfloor$, $r_i := M w_i - z_i^0 \in [0, 1)$, and $R := M - \sum_{i=1}^d z_i^0 = \sum_{i=1}^d r_i \in \mathbb{Z}_{\ge 0}$. Let $S_+ := \{i \in [d] : r_i > 0\}$. If $R = 0$, set $I := \emptyset$; if $R > 0$, then $R = \sum_{i \in S_+} r_i < |S_+|$ since every $r_i < 1$, so $|S_+| > R$, and we take $I \subseteq S_+$ to be the $R$ smallest indices in $S_+$. Define $z_i := z_i^0 + \mathbf{1}\{i \in I\}$ and $\hat{w}(w) := z / M$. Then $z \in \mathbb{Z}_{\ge 0}^d$ sums to $M$, so $\hat{w}(w) \in \mathcal{G}(d, M)$, and $|M w_i - z_i| \le 1$ for every $i \in [d]$ ($r_i < 1$ if $i \notin I$, and $1 - r_i \in (0, 1)$ if $i \in I \subseteq S_+$). Summing gives $\|w - \hat{w}(w)\|_1 \le d / M$. $\square$

**Lemma 4 (Hypercube Grid Approximation).**
*For any $H > 0$, $\zeta > 0$, $S \ge 1$, and integer $m_V \ge H / \zeta$, let $\mathcal{V}_{\mathrm{box}} := \{\frac{H}{m_V} z : z \in \{0, 1, \dots, m_V\}^S\} \subset [0, H]^S$. Then $|\mathcal{V}_{\mathrm{box}}| = (m_V + 1)^S$, and for every $u \in [0, H]^S$ there exists $v \in \mathcal{V}_{\mathrm{box}}$ with $\|u - v\|_\infty \le \zeta$.*

*Proof.*
Clearly $|\mathcal{V}_{\mathrm{box}}| = (m_V + 1)^S$. For $u \in [0, H]^S$, setting $z(s) := \lfloor m_V u(s) / H \rfloor \in \{0, \dots, m_V\}$ and $v(s) := \frac{H}{m_V} z(s)$ yields $0 \le u(s) - v(s) < H / m_V \le \zeta$. $\square$

**Lemma 5 (Discrete-Time Ville's Inequality).**
*Let $(M_t)_{t=0}^T$ be adapted to $(\mathcal{G}_t)_{t=0}^T$ with $M_0 = 1$, $M_t \ge 0$, and $\mathbb{E}[M_t \mid \mathcal{G}_{t-1}] \le M_{t-1}$ for all $t \in [T]$. Then for every $\alpha > 0$,*
$$\mathbb{P}\!\left(\exists t \in \{0, \dots, T\} : M_t \ge \alpha\right) \le \frac{1}{\alpha}.$$

*Proof.*
Define the stopped process $M_t^\tau$ at the first hitting time $\tau := \min(\{t \le T : M_t \ge \alpha\} \cup \{T\})$. Because $\{\tau \ge t\} = \bigcap_{j=0}^{t-1}\{M_j < \alpha\} \in \mathcal{G}_{t-1}$, $\mathbb{E}[M_t^\tau - M_{t-1}^\tau] = \mathbb{E}[\mathbf{1}\{\tau \ge t\}\mathbb{E}[M_t - M_{t-1} \mid \mathcal{G}_{t-1}]] \le 0$. Summing over $t \in [T]$ yields $\mathbb{E}[M_\tau] \le \mathbb{E}[M_0] = 1$. Since $M_\tau \ge \alpha$ on $\{\exists t \le T : M_t \ge \alpha\}$ and $M_\tau \ge 0$ everywhere, Markov's inequality gives $\alpha \mathbb{P}(\exists t \le T : M_t \ge \alpha) \le \mathbb{E}[M_\tau] \le 1$. $\square$

**Lemma 6 (Anytime Martingale Bernstein Inequality).**
*Fix $(s, a) \in \mathcal{S} \times \mathcal{A}$, a deterministic vector $v : \mathcal{S} \to [0, B]$ ($B > 0$), and $\iota > 0$. On the probability space of Section 2.5, let $I_t := \mathbf{1}\{(s_t, a_t) = (s, a)\}$, $N_t := \sum_{\tau=1}^t I_\tau$, and $D_t := \sum_{\tau=1}^t I_\tau(v(s_\tau') - P(s, a) \cdot v)$. Write $\sigma^2 := \operatorname{Var}_{P(s, a)}(v)$. Then*
$$\mathbb{P}\!\left(\exists t \in [T] : N_t \ge 1 \;\text{and}\; \left|\frac{D_t}{N_t}\right| \ge \sqrt{\frac{2 \sigma^2 \iota}{N_t}} + \frac{B \iota}{N_t}\right) \le 2 T e^{-\iota}.$$

*Proof.*
If $\sigma^2 = 0$, then $v(s') = P(s, a) \cdot v$ for every $s'$ with $P(s' \mid s, a) > 0$, so $D_t = 0$ on every positive-probability trajectory while $B\iota / N_t > 0$; thus the failure probability is $0 \le 2 T e^{-\iota}$.

Assume $\sigma^2 > 0$. We prove the upper tail for $D_t$ (the lower tail follows identically by replacing $\Delta_\tau := v(s_\tau') - P(s, a) \cdot v$ with $-\Delta_\tau$). For every $t \in (0, 3)$ and $|x| \le t$, elementary calculus (`bernstein_exp_pointwise` via the Mean Value Theorem) establishes
$$e^x \le 1 + x + \frac{x^2}{2(1 - t/3)}.$$
Applying this with $t = \lambda B \in (0, 3)$ and $x = \lambda \Delta_\tau$ (since $|\Delta_\tau| \le B$) and taking conditional expectations given $\mathcal{G}_{\tau-1}$ (using $\mathbb{E}[\Delta_\tau \mid \mathcal{G}_{\tau-1}] = 0$ and $\mathbb{E}[\Delta_\tau^2 \mid \mathcal{G}_{\tau-1}] = \sigma^2$ on $\{I_\tau = 1\}$) yields
$$\mathbb{E}\!\left[e^{\lambda \Delta_\tau} \mid \mathcal{G}_{\tau-1}\right] \le 1 + \frac{\lambda^2 \sigma^2}{2(1 - \lambda B / 3)} \le \exp\!\left(\frac{\lambda^2 \sigma^2}{2(1 - \lambda B / 3)}\right).$$
For each fixed $m \in [T]$, the positive root of $m u^2 - \frac{2}{3} B \iota u - 2 \sigma^2 \iota = 0$ is
$$u_m := \frac{\frac{2}{3} B \iota + \sqrt{\frac{4}{9} B^2 \iota^2 + 8 m \sigma^2 \iota}}{2 m} \le \sqrt{\frac{2 \sigma^2 \iota}{m}} + \frac{B \iota}{m}.$$
Setting $\lambda_m := \frac{u_m}{\sigma^2 + \frac{1}{3} B u_m} \in (0, 3/B)$ gives $\frac{\lambda_m^2 \sigma^2}{2(1 - \lambda_m B / 3)} = \frac{\iota}{m}$ and $\lambda_m u_m = \frac{2\iota}{m}$. Hence $M_t^{(m)} := \exp(\lambda_m D_t - N_t \iota / m)$ is a nonnegative $(\mathcal{G}_t)$-supermartingale with $M_0^{(m)} = 1$. By Lemma 5 with $\alpha = e^\iota$, $\mathbb{P}(\exists t \le T : M_t^{(m)} \ge e^\iota) \le e^{-\iota}$. Whenever $N_t = m$ and $D_t / m \ge u_m$, we have $\lambda_m D_t - \iota \ge 2\iota - \iota = \iota$, so $M_t^{(m)} \ge e^\iota$. A union bound over $m \in [T]$ and $\pm D_t$ completes the proof. $\square$

**Lemma 7 (Forward and Reverse Supermartingale Inequalities for Bounded Nonnegative Sequences).**
*Let $(W_k)_{k=1}^K$ be adapted to $(\mathcal{F}_k)_{k=0}^K$ with $0 \le W_k \le B$ ($B > 0$), and let $\mu_k := \mathbb{E}[W_k \mid \mathcal{F}_{k-1}]$. For any $\delta' \in (0, 1)$:*
1. *(Forward)* $\mathbb{P}\!\left(\sum_{k=1}^K \mu_k \le 2 \sum_{k=1}^K W_k + 2 B \ln(1/\delta')\right) \ge 1 - \delta'$.
2. *(Reverse)* $\mathbb{P}\!\left(\sum_{k=1}^K W_k \le 2 \sum_{k=1}^K \mu_k + 2 B \ln(1/\delta')\right) \ge 1 - \delta'$.

*Proof.*
Set $y_k := W_k / B \in [0, 1]$ and $\bar{y}_k := \mu_k / B \in [0, 1]$.
(1) Convexity of $y \mapsto e^{-(\ln 2) y}$ on $[0, 1]$ gives $e^{-(\ln 2) y} \le 1 - \frac{1}{2} y$, so $\mathbb{E}[e^{-(\ln 2) y_k} \mid \mathcal{F}_{k-1}] \le 1 - \frac{1}{2}\bar{y}_k \le e^{-\frac{1}{2}\bar{y}_k}$. Thus $L_k := \prod_{j=1}^k \exp(\frac{1}{2}\bar{y}_j - (\ln 2) y_j)$ satisfies $\mathbb{E}[L_K] \le 1$. By Markov's inequality, $\mathbb{P}(L_K \le 1/\delta') \ge 1 - \delta'$; taking logs and multiplying by $2 B$ (using $2 \ln 2 < 2$) yields (1).
(2) Convexity of $y \mapsto e^{(\ln 2) y}$ on $[0, 1]$ gives $e^{(\ln 2) y} \le 1 + y$, so $\mathbb{E}[e^{(\ln 2) y_k} \mid \mathcal{F}_{k-1}] \le 1 + \bar{y}_k \le e^{\bar{y}_k}$. Thus $L_k' := \prod_{j=1}^k \exp((\ln 2) y_j - \bar{y}_j)$ satisfies $\mathbb{E}[L_K'] \le 1$. On $\{L_K' \le 1/\delta'\}$, $(\ln 2)\sum_k y_k \le \sum_k \bar{y}_k + \ln(1/\delta')$; dividing by $\ln 2 > 1/2$ and multiplying by $B$ yields (2). $\square$

---

## 4. The High-Probability Good Event $\mathcal{E}$

Assume $H \ge 2$ for Sections 4–6.

### 4.1 Event $\mathcal{E}_1$: Unified $\min\{d, S\}$ Optimal-Value Bernstein Concentration

Define the deterministic analysis-only finite family $\mathcal{V} \subset [0, H]^S$ (never accessed by `PF-UCB-B`):
- If $d \le S$: let $\mathcal{N}_w := \mathcal{G}(d, m_w) \subset \Delta_d$ with $m_w = \lceil d H / \zeta \rceil$, and set
  $$\mathcal{V} := \left\{V_{h+1}^*(\cdot; \tilde{w}) : h \in [H - 1],\; \tilde{w} \in \mathcal{N}_w\right\} \subset [0, H]^S, \qquad |\mathcal{V}| \le H (m_w + 1)^d.$$
- If $d > S$: let $\mathcal{V} := \mathcal{V}_{\mathrm{box}} \subset [0, H]^S$ from Lemma 4 with $m_V = \lceil H / \zeta \rceil$, so $|\mathcal{V}| = (m_V + 1)^S$.

Define $\mathcal{E}_1$ as the event that for every $(s, a) \in \mathcal{S} \times \mathcal{A}$, every $k \in [K]$ with $N^k(s, a) \ge 1$, and every $v \in \mathcal{V}$,
$$\left|(\widehat{P}^k - P)(s, a) \cdot v\right| \le \sqrt{\frac{2 \operatorname{Var}_{P(s, a)}(v) \iota_1}{N^k(s, a)}} + \frac{H \iota_1}{N^k(s, a)}. \tag{E1}$$

**Lemma 8 (Probability and Continuous Extension of $\mathcal{E}_1$).**
*We have $\mathbb{P}(\mathcal{E}_1) \ge 1 - \delta / 4$. Moreover, on $\mathcal{E}_1$, for every $(s, a) \in \mathcal{S} \times \mathcal{A}$, every $k \in [K]$ with $N^k(s, a) \ge 1$, every $h \in [H - 1]$, and every $w \in \Delta_d$,*
$$\left|(\widehat{P}^k - P)(s, a) \cdot V_{h+1}^*(\cdot; w)\right| \le \sqrt{\frac{2 \operatorname{Var}_{P(s, a)}\!\left(V_{h+1}^*(\cdot; w)\right) \iota_1}{N^k(s, a)}} + \frac{H \iota_1}{N^k(s, a)} + \left(2 + \sqrt{2 \iota_1}\right) \zeta. \tag{E1*}$$

*Proof.*
Applying Lemma 6 (with $B = H$, $\iota = \iota_1$) at episode boundaries $t = (k - 1)(H - 1)$ over all $(s, a) \in \mathcal{S} \times \mathcal{A}$ and $v \in \mathcal{V}$ gives $\mathbb{P}(\mathcal{E}_1^c) \le 2 S A T |\mathcal{V}| e^{-\iota_1} \le 2 S A K H |\mathcal{V}| e^{-\iota_1} \le \delta / 4$ in both branches ($d \le S$ and $d > S$) by definition of $\iota_1$.

Given any $w \in \Delta_d$ and $h \in [H - 1]$, Lemma 3(2) + Lemma 1(3) (when $d \le S$) or Lemma 4 + Lemma 1(1) (when $d > S$) yields $v \in \mathcal{V}$ such that $\Delta v := V_{h+1}^*(\cdot; w) - v$ satisfies $\|\Delta v\|_\infty \le \zeta$. Then $|(\widehat{P}^k - P)(s, a) \cdot \Delta v| \le 2\zeta$ and $\sqrt{\operatorname{Var}_{P(s,a)}(v)} \le \sqrt{\operatorname{Var}_{P(s,a)}(V_{h+1}^*(\cdot; w))} + \zeta$ by Minkowski's inequality. Substituting into (E1) and using $N^k(s, a) \ge 1$ gives (E1*). $\square$

### 4.2 Event $\mathcal{E}_2$: Entrywise Transition Concentration (Independent of $d$)

Define $\mathcal{E}_2$ as the event that for every $(s, a, s') \in \mathcal{S} \times \mathcal{A} \times \mathcal{S}$ and every $k \in [K]$ with $N^k(s, a) \ge 1$,
$$\left|\widehat{P}^k(s' \mid s, a) - P(s' \mid s, a)\right| \le \sqrt{\frac{2 P(s' \mid s, a) \iota_0}{N^k(s, a)}} + \frac{\iota_0}{N^k(s, a)}. \tag{E2}$$

**Lemma 9 (Probability and Algebraic Consequences of $\mathcal{E}_2$).**
*We have $\mathbb{P}(\mathcal{E}_2) \ge 1 - \delta / 4$. Moreover, on $\mathcal{E}_2$, writing $p := P(s' \mid s, a)$, $\hat{p} := \widehat{P}^k(s' \mid s, a)$, and $N := N^k(s, a) \ge 1$:*
$$\begin{aligned}
p &\le 2 \hat{p} + \frac{4 \iota_0}{N}, && \text{(E2a)} \\
\hat{p} &\le 2 p + \frac{2 \iota_0}{N}, && \text{(E2b)} \\
|\hat{p} - p| &\le \sqrt{\frac{4 \hat{p} \iota_0}{N}} + \frac{4 \iota_0}{N}, && \text{(E2c)} \\
|\hat{p} - p| &\le \frac{1}{4 H} \hat{p} + \frac{8 H \iota_0}{N}, && \text{(E2d)} \\
|\hat{p} - p| &\le \frac{1}{4 H} p + \frac{3 H \iota_0}{N}. && \text{(E2e)}
\end{aligned}$$

*Proof.*
Applying Lemma 6 to each indicator $v_{s'}(s'') = \mathbf{1}\{s'' = s'\}$ ($B = 1$, $\operatorname{Var}_{P(s,a)}(v_{s'}) = p(1 - p) \le p$, $\iota = \iota_0$) over all $S^2 A$ triples gives $\mathbb{P}(\mathcal{E}_2^c) \le 2 S^2 A K H e^{-\iota_0} = \delta / 4$. Inequalities (E2a)–(E2e) follow immediately from (E2) by AM–GM ($2\sqrt{ab} \le a + b$), $\sqrt{a + b} \le \sqrt{a} + \sqrt{b}$, $\sqrt{8} + 1 < 4$, and $H \ge 1$. $\square$

### 4.3 Event $\mathcal{E}_3$: Trajectory Martingale Concentration

Define the truncated step bonus
$$\bar{\beta}_h^k(s, a; w) := \begin{cases} H & \text{if } N^k(s, a) < H, \\[4pt] \min\!\left\{H, \;\; 2 \tilde{b}_h^k(s, a; w) + \dfrac{13 H^2 S \iota_0}{N^k(s, a)}\right\} & \text{if } N^k(s, a) \ge H, \end{cases}$$
and the three $(\mathcal{F}_k)$-adapted nonnegative bounded sequences ($0 \le X_k \le H^2$, $0 \le Y_k \le H^3 / 4$, $0 \le Z_k \le H^2$):
$$X_k := \sum_{h=1}^{H-1} \bar{\beta}_h^k(s_h^k, a_h^k; w^k), \qquad Y_k := \sum_{h=1}^{H-1} \operatorname{Var}_{P(s_h^k, a_h^k)}\!\left(V_{h+1}^{\pi^k}(\cdot; w^k)\right), \qquad Z_k := \sum_{h=1}^{H-1} P(s_h^k, a_h^k) \cdot U_{h+1}^k(\cdot; w^k).$$
Define $\mathcal{E}_3$ as the intersection of
$$\sum_{k=1}^K \mathbb{E}[X_k \mid \mathcal{F}_{k-1}] \le 2 \sum_{k=1}^K X_k + 2 H^2 \iota_2, \tag{E3a}$$
$$\sum_{k=1}^K Y_k \le 2 \sum_{k=1}^K \mathbb{E}[Y_k \mid \mathcal{F}_{k-1}] + \frac{1}{2} H^3 \iota_2, \tag{E3b}$$
$$\sum_{k=1}^K Z_k \le 2 \sum_{k=1}^K \mathbb{E}[Z_k \mid \mathcal{F}_{k-1}] + 2 H^2 \iota_2. \tag{E3c}$$

**Lemma 10 (Probability of $\mathcal{E}_3$ and $\mathcal{E}$).**
*We have $\mathbb{P}(\mathcal{E}_3) \ge 1 - \delta / 2$, and therefore $\mathcal{E} := \mathcal{E}_1 \cap \mathcal{E}_2 \cap \mathcal{E}_3$ satisfies $\mathbb{P}(\mathcal{E}) \ge 1 - \delta$.*

*Proof.*
Apply Lemma 7(1) to $(X_k)$ ($B = H^2$), Lemma 7(2) to $(Y_k)$ ($B = H^3/4$), and Lemma 7(2) to $(Z_k)$ ($B = H^2$), each with $\delta' = \delta / 6$ ($\ln(1/\delta') = \iota_2$), and combine with Lemmas 8 and 9 by union bound. $\square$

---

## 5. Optimism, Uncertainty Domination, and Unrolling

Every result in Sections 5 and 6 holds deterministically on every sample path $\omega \in \mathcal{E}$.

**Lemma 11 (Empirical-Variance Upper Bound on Transition Error).**
*Assume $\mathcal{E}_1 \cap \mathcal{E}_2$ holds. Fix $k \in [K]$, $h \in [H - 1]$, $(s, a)$ with $N^k(s, a) \ge 1$, and $w \in \Delta_d$. If $0 \le \overline{V}_{h+1}^k(s'; w) - V_{h+1}^*(s'; w) \le U_{h+1}^k(s'; w)$ for all $s' \in \mathcal{S}$, then*
$$\left|(\widehat{P}^k - P)(s, a) \cdot V_{h+1}^*(\cdot; w)\right| \le b_h^k(s, a; w).$$

*Proof.*
Abbreviate $N := N^k(s, a)$, $P := P(s, a)$, $\widehat{P} := \widehat{P}^k(s, a)$, $V^* := V_{h+1}^*(\cdot; w)$, $\overline{V} := \overline{V}_{h+1}^k(\cdot; w)$, $U := U_{h+1}^k(\cdot; w)$, and $\hat{\mu} := \widehat{P} \cdot \overline{V}$. By Minkowski's inequality and $0 \le \overline{V} - V^* \le U$,
$$\sqrt{\operatorname{Var}_P(V^*)} \le \sqrt{\operatorname{Var}_P(\overline{V})} + \sqrt{P \cdot U^2}.$$
Applying (E2a) coordinatewise to $(\overline{V}(s') - \hat{\mu})^2 \in [0, H^2]$ and to $U(s')^2 \le H U(s') \in [0, H^2]$ yields
$$\operatorname{Var}_P(\overline{V}) \le 2\operatorname{Var}_{\widehat{P}}(\overline{V}) + \frac{4 H^2 S \iota_0}{N}, \qquad P \cdot U^2 \le 2 H (\widehat{P} \cdot U) + \frac{4 H^2 S \iota_0}{N}.$$
Taking square roots, multiplying by $\sqrt{2\iota_1 / N}$, applying AM–GM to $\sqrt{\frac{4 H \iota_1}{N}(\widehat{P}\cdot U)} \le \frac{1}{8 H}(\widehat{P}\cdot U) + \frac{8 H^2 \iota_1}{N}$, and substituting into (E1*) (using $8 H^2 \iota_1 + H\iota_1 \le 9 H^2 \iota_1$ and $4\sqrt{2} < 6$) gives $|(\widehat{P} - P)\cdot V^*| \le b_h^k(s, a; w)$. $\square$

**Lemma 12 (Simultaneous Optimism and Uncertainty Domination).**
*On $\mathcal{E}_1 \cap \mathcal{E}_2$, for every $k \in [K]$, every $w \in \Delta_d$, every $h \in [H]$, and every $s \in \mathcal{S}$:*
$$\text{(i)}\quad \overline{V}_h^k(s; w) \ge V_h^*(s; w), \qquad\qquad \text{(ii)}\quad \overline{V}_h^k(s; w) - V_h^{\pi^k(w)}(s; w) \le U_h^k(s; w).$$
*In particular, $0 \le V_h^*(s; w) - V_h^{\pi^k(w)}(s; w) \le U_h^k(s; w)$ for all $k, w, h, s$.*

*Proof.*
Fix $k \in [K]$ and $w \in \Delta_d$, and induct backward from $h = H$ to $1$. At $h = H$, $\overline{V}_H^k = V_H^* = V_H^{\pi^k(w)}$ and $U_H^k = 0$. Assume (i) and (ii) at stage $h + 1$, so
$$0 \le \overline{V}_{h+1}^k - V_{h+1}^* \le \overline{V}_{h+1}^k - V_{h+1}^{\pi^k(w)} \le U_{h+1}^k \le H - h \le H. \tag{IH}$$
For (i), if $N^k(s, a) = 0$ or the cap $H - h + 1$ binds, $\overline{Q}_h^k(s, a; w) = H - h + 1 \ge Q_h^*(s, a; w)$. Otherwise,
$$\overline{Q}_h^k(s, a; w) - Q_h^*(s, a; w) = \widehat{P}^k(s, a) \cdot (\overline{V}_{h+1}^k - V_{h+1}^*) + (\widehat{P}^k - P)(s, a) \cdot V_{h+1}^* + b_h^k(s, a; w) \ge 0$$
by (IH) and Lemma 11; taking $\max_a$ yields (i).

For (ii), let $a_* := \pi_h^k(s; w)$. The truncated and $N^k(s, a_*) = 0$ cases are immediate since $\overline{V}_h^k - V_h^{\pi^k(w)} \le H - h + 1$. Otherwise, using the exact $V^*$-centered identity:
$$\begin{aligned}
\overline{V}_h^k(s; w) - V_h^{\pi^k(w)}(s; w)
&\le b_h^k(s, a_*; w) + \widehat{P}^k(s, a_*) \cdot \left(\overline{V}_{h+1}^k - V_{h+1}^{\pi^k(w)}\right) \\
&\quad + (\widehat{P}^k - P)(s, a_*) \cdot V_{h+1}^* - (\widehat{P}^k - P)(s, a_*) \cdot \left(V_{h+1}^* - V_{h+1}^{\pi^k(w)}\right).
\end{aligned}$$
By (IH), the second term is at most $\widehat{P}^k(s, a_*) \cdot U_{h+1}^k$; by Lemma 11, the third term is at most $b_h^k(s, a_*; w)$; and setting $g := V_{h+1}^* - V_{h+1}^{\pi^k(w)} \in [0, U_{h+1}^k] \subseteq [0, H]$ and applying (E2d) coordinatewise bounds the fourth term by
$$\left|(\widehat{P}^k - P)(s, a_*) \cdot g\right| \le \frac{1}{4 H} \widehat{P}^k(s, a_*) \cdot U_{h+1}^k + \frac{8 H^2 S \iota_0}{N^k(s, a_*)}.$$
Expanding $b_h^k = \tilde{b}_h^k + \frac{1}{8 H} \widehat{P}^k \cdot U_{h+1}^k$ gives total coefficient $1 + \frac{2}{8H} + \frac{1}{4H} = 1 + \frac{1}{2H}$ on $\widehat{P}^k \cdot U_{h+1}^k$, matching the definition of $U_h^k(s; w)$ verbatim. $\square$

**Lemma 13 (True-Kernel Unrolling of $U^k$).**
*On $\mathcal{E}_2$, for every $k \in [K]$:*
1. $U_1^k(x_1; w^k) \le e \cdot \mathbb{E}[X_k \mid \mathcal{F}_{k-1}]$.
2. $\mathbb{E}[Z_k \mid \mathcal{F}_{k-1}] \le e H \cdot \mathbb{E}[X_k \mid \mathcal{F}_{k-1}]$.

*Proof.*
Let $\alpha := 1 + 1/H$. On $\mathcal{E}_2$, for every $h \in [H - 1]$ and $s \in \mathcal{S}$ with $a := \pi_h^k(s; w^k)$, we claim
$$U_h^k(s; w^k) \le \bar{\beta}_h^k(s, a; w^k) + \alpha P(s, a) \cdot U_{h+1}^k(\cdot; w^k). \tag{1}$$
If $N^k(s, a) < H$, $\bar{\beta}_h^k = H \ge U_h^k$. If $N^k(s, a) \ge H$, applying (E2e) coordinatewise to $U_{h+1}^k \in [0, H]^S$ gives $\widehat{P}^k(s, a) \cdot U_{h+1}^k \le (1 + \frac{1}{4H}) P(s, a) \cdot U_{h+1}^k + \frac{3 H^2 S \iota_0}{N^k(s, a)}$. Multiplying by $1 + \frac{1}{2H} \le \frac{3}{2}$ (using $(1 + \frac{1}{2H})(1 + \frac{1}{4H}) \le 1 + \frac{1}{H} = \alpha$ and $\frac{3}{2} \cdot 3 < 5$) and using $\min\{H, c_1 + c_2\} \le \min\{H, c_1\} + c_2$ yields (1).

Taking the inner product of (1) with the stage-$j$ occupancy distribution $d_j^k$ of $\pi^k$ under $P$ from $x_1$ and unrolling backward from $j = H - 1$ (where $U_H^k \equiv 0$) to any $j_0 \in [H - 1]$ yields
$$\langle d_{j_0}^k, U_{j_0}^k(\cdot; w^k) \rangle \le \sum_{t=j_0}^{H-1} \alpha^{t - j_0} \mathbb{E}\!\left[\bar{\beta}_t^k(s_t^k, a_t^k; w^k) \,\Big|\, \mathcal{F}_{k-1}\right] \le e \cdot \mathbb{E}[X_k \mid \mathcal{F}_{k-1}], \tag{2}$$
since $\alpha^{t - j_0} \le (1 + 1/H)^{H-1} \le e$. Setting $j_0 = 1$ gives Claim (1); summing (2) over $j_0 = h + 1 \in \{2, \dots, H - 1\}$ (since $\mathbb{E}[Z_k \mid \mathcal{F}_{k-1}] = \sum_{h=1}^{H-2} \langle d_{h+1}^k, U_{h+1}^k(\cdot; w^k)\rangle$) gives Claim (2). $\square$

---

## 6. Stationary Harmonic Sum and Self-Bounding Variance Resolution

Set $S_K := \sum_{k=1}^K X_k$ and $L_{\mathrm{har}} := 2 S A (1 + \ln(K H))$.

**Lemma 14 (Stationary Count-Splitting and Harmonic Sum).**
*Deterministically on all of $\Omega$:*
1. $\sum_{k=1}^K \sum_{h=1}^{H-1} \mathbf{1}\{N^k(s_h^k, a_h^k) < H\} \le 2 H S A$.
2. $\sum_{k=1}^K \sum_{h=1}^{H-1} \dfrac{\mathbf{1}\{N^k(s_h^k, a_h^k) \ge H\}}{N^k(s_h^k, a_h^k)} \le L_{\mathrm{har}} = 2 S A (1 + \ln(K H))$.

*Proof.*
For each fixed $(s, a)$, let $n_k := \sum_{h=1}^{H-1} \mathbf{1}\{(s_h^k, a_h^k) = (s, a)\} \le H - 1 < H$, so $N^{k+1}(s, a) = N^k(s, a) + n_k$ and $N^{K+1}(s, a) \le K(H - 1) \le K H$.
(1) Letting $k_0$ be the last episode with $N^k(s, a) < H$ and $n_k > 0$ (if any), $\sum_{k : N^k < H} n_k = N^{k_0}(s, a) + n_{k_0} \le 2(H - 1) < 2 H$; summing over $(s, a)$ gives (1).
(2) Whenever $N^k(s, a) \ge H$, $N^{k+1}(s, a) \le 2 N^k(s, a)$, so $n_k / N^k(s, a) \le \sum_{m = N^k(s, a) + 1}^{N^{k+1}(s, a)} 2 / m$. Summing over disjoint intervals inside $[K H]$ gives $\sum_{k : N^k \ge H} n_k / N^k(s, a) \le 2 \sum_{m=1}^{KH} 1/m \le 2(1 + \ln(K H))$; summing over $(s, a)$ gives (2). $\square$

Define the large-count empirical variance sum
$$\mathcal{V}_K := \sum_{k=1}^K \sum_{h=1}^{H-1} \mathbf{1}\{N^k(s_h^k, a_h^k) \ge H\} \operatorname{Var}_{\widehat{P}^k(s_h^k, a_h^k)}\!\left(\overline{V}_{h+1}^k(\cdot; w^k)\right).$$

**Lemma 15 (Empirical-to-True Variance Sum Bound).**
*On the good event $\mathcal{E}$,*
$$\mathcal{V}_K \le 2 K H^2 + 16 e H^2 S_K + 58 H^4 \iota_2 + 2 H^2 S \iota_0 L_{\mathrm{har}}.$$

*Proof.*
On each visit with $N^k(s, a) \ge H$, applying (E2b) around $\mu := P \cdot \overline{V}$ gives $\operatorname{Var}_{\widehat{P}}(\overline{V}) \le 2\operatorname{Var}_P(\overline{V}) + \frac{2 H^2 S \iota_0}{N}$, and Lemma 12 + Minkowski's inequality give $\operatorname{Var}_P(\overline{V}) \le 2\operatorname{Var}_P(V^{\pi^k}) + 2 H (P \cdot U)$. Summing over $(k, h)$ and applying Lemma 14(2) yields
$$\mathcal{V}_K \le 4 \sum_{k=1}^K Y_k + 4 H \sum_{k=1}^K Z_k + 2 H^2 S \iota_0 L_{\mathrm{har}}.$$
By Lemma 2 and (E3b), $4\sum_k Y_k \le 2 K H^2 + 2 H^3 \iota_2$. By (E3c), Lemma 13(2), and (E3a),
$$\sum_{k=1}^K Z_k \le 2 e H \left(2 S_K + 2 H^2 \iota_2\right) + 2 H^2 \iota_2 \le 4 e H S_K + 14 H^3 \iota_2,$$
since $4 e + 2 < 14$ and $H^2 \le H^3$. Multiplying by $4 H$ and combining $2 H^3 + 56 H^4 \le 58 H^4$ finishes the proof. $\square$

**Lemma 16 (Self-Bounding Resolution for $\sum_{k=1}^K U_1^k(x_1; w^k)$).**
*On the good event $\mathcal{E}$,*
$$\frac{1}{K} \sum_{k=1}^K U_1^k(x_1; w^k) \le P_\zeta + P_{\mathrm{lead}} + P_{\mathrm{low}},$$
*where*
$$\begin{aligned}
P_\zeta &:= 8 e H \left(2 + \sqrt{2 \iota_1}\right) \zeta, \\
P_{\mathrm{lead}} &:= 16 e \sqrt{\frac{2 \iota_1 L_{\mathrm{har}} H^2}{K}}, \\
P_{\mathrm{low}} &:= \frac{2 e}{K} \Bigg[ 4 H^2 S A + L_{\mathrm{har}}\!\left(36 H^2 \iota_1 + 24 H \sqrt{S \iota_0 \iota_1} + 26 H^2 S \iota_0\right) \\
&\qquad\qquad + 256 e \iota_1 L_{\mathrm{har}} H^2 + 8 \sqrt{58 \iota_1 L_{\mathrm{har}} H^4 \iota_2} + 8 \sqrt{2 \iota_1 L_{\mathrm{har}}^2 H^2 S \iota_0} + H^2 \iota_2 \Bigg].
\end{aligned}$$

*Proof.*
Splitting $S_K$ at $N^k < H$ versus $N^k \ge H$ via Lemma 14 and applying Cauchy–Schwarz to the square-root variance terms gives $S_K \le T_{\mathrm{low}} + 4\sqrt{\iota_1 L_{\mathrm{har}} \mathcal{V}_K}$, where
$$T_{\mathrm{low}} := 2 H^2 S A + L_{\mathrm{har}}\!\left(18 H^2 \iota_1 + 12 H \sqrt{S \iota_0 \iota_1} + 13 H^2 S \iota_0\right) + 2 K H \left(2 + \sqrt{2\iota_1}\right)\zeta.$$
Substituting Lemma 15, splitting the four-term square root, absorbing $4\sqrt{16 e \iota_1 L_{\mathrm{har}} H^2 S_K} \le \frac{1}{2} S_K + 128 e \iota_1 L_{\mathrm{har}} H^2$ by AM–GM, doubling, and combining with $\sum_k U_1^k(x_1; w^k) \le e\sum_k \mathbb{E}[X_k \mid \mathcal{F}_{k-1}] \le 2 e S_K + 2 e H^2 \iota_2$ (Lemma 13(1) + (E3a)) yields the stated inequality. $\square$

---

## 7. Parameter Verification and Proof of Theorem 1

**Lemma 17 (Logarithmic Inversion).**
*For every real $M \ge e$, $\ln(37 M \ln^2 M) < 6 \ln M$. Consequently, if $W \ge 1$, $B_0 \ge 1$, $W B_0 \ge e$, and $36 W \ln^2(W B_0) \le K \le 37 W \ln^2(W B_0)$, then $\ln(B_0 K) < 6 \ln(W B_0)$ and $K > W \ln^2(B_0 K)$.*

*Proof.*
With $t := \ln M \ge 1$ and $\ln t \le t / e$, $\frac{\ln(37 M \ln^2 M)}{\ln M} = \frac{\ln 37}{t} + 1 + \frac{2\ln t}{t} \le \ln 37 + 1 + \frac{2}{e} < 4 + 1 + \frac{2}{2.71} < 6$. Squaring $\ln(B_0 K) < 6 \ln(W B_0)$ yields $W \ln^2(B_0 K) < 36 W \ln^2(W B_0) \le K$. $\square$

### Proof of Theorem 1

The case $H = 1$ was proved in Section 2.1. Assume $H \ge 2$ and set $\Gamma := \ln\!\left(\frac{8 S^2 A K H^2}{\delta}\right) + \ln\!\left(\frac{d H}{\zeta} + 2\right)$.

**Step 1 (Logarithmic domination and sample bound).** Direct comparison gives $\Gamma > 1$, $\iota_0, \iota_2 \le \Gamma$, $L_{\mathrm{har}} \le 2 S A \Gamma$, $\iota_1 \le d_{\min} \Gamma$, and $\Gamma < \ln(B_0 K)$. Since $W \ge 10^6$, $B_0 \ge 6 \times 10^6$, and $K = \lceil 36 W \ln^2(W B_0) \rceil \le 37 W \ln^2(W B_0)$, Lemma 17 gives $\Gamma < 6 \ln(W B_0)$ and $K > W \Gamma^2$. Moreover $W B_0 \le Q^7$, so $\ln(W B_0) \le 7 \ln Q$ and
$$K \le 37 W (7 \ln Q)^2 = 1813 W \ln^2 Q \le \left(\frac{6 \times 10^8 \min\{d, S\} H^2 S A}{\varepsilon^2} + \frac{2 \times 10^8 H^2 S^2 A}{\varepsilon}\right) \ln^2 Q.$$

**Step 2 (Bounding $P_\zeta, P_{\mathrm{lead}}, P_{\mathrm{low}}$ on $\mathcal{E}$).** On the event $\mathcal{E}$ (probability $\ge 1 - \delta$ by Lemma 10):
1. Using $\iota_1 \le 42 S \ln Q$, $Q \ge 2 \times 10^4 S$, and the monotonicity of $x \mapsto (\ln x) / x$ on $[e, \infty)$ ($\frac{\ln Q}{Q} \le \frac{\ln(2 \times 10^4)}{2 \times 10^4} < 5 \times 10^{-4}$), we obtain $P_\zeta / \varepsilon \le 8 e (\frac{2}{2\times 10^4} + \sqrt{\frac{84}{2\times 10^4} \cdot 5\times 10^{-4}}) < 0.035 < 1/6$.
2. Using $\iota_1 \le d_{\min}\Gamma$, $L_{\mathrm{har}} \le 2 S A \Gamma$, and $K > \frac{3\times 10^5 d_{\min} H^2 S A}{\varepsilon^2} \Gamma^2$, we obtain $P_{\mathrm{lead}} < \frac{32 e}{\sqrt{3\times 10^5}}\varepsilon < 0.159\varepsilon < \varepsilon / 6$.
3. Bounding each of the eight bracket terms in $K P_{\mathrm{low}}$ by a multiple of $H^2 S^2 A \Gamma^2$ (using $\iota_1 \le S \Gamma$ and $H \ge 2$) yields $K P_{\mathrm{low}} < 2 e \cdot 1700 H^2 S^2 A \Gamma^2 < 9300 H^2 S^2 A \Gamma^2$; since $K > \frac{6\times 10^4 H^2 S^2 A}{\varepsilon} \Gamma^2$, $P_{\mathrm{low}} < 0.155 \varepsilon < \varepsilon / 6$.

Hence Lemma 16 gives $\frac{1}{K}\sum_{k=1}^K U_1^k(x_1; w^k) \le P_\zeta + P_{\mathrm{lead}} + P_{\mathrm{low}} \le \varepsilon / 2$.

**Step 3 (Simultaneous transfer to all $w \in \Delta_d$).** On $\mathcal{E}$, for any $w \in \Delta_d$, let $\hat{w} := \hat{w}(w) \in \mathcal{W}_{\mathrm{fin}}$ from Lemma 3(2), so $\|w - \hat{w}\|_1 \le d / M_{\mathrm{alg}} \le \varepsilon / (4 H)$. By Lemma 1(2)–(3), Lemma 12, and the definitions of $w^k$ and $k^*$:
$$\begin{aligned}
V_1^*(x_1; w) - V_1^{\pi(w)}(x_1; w)
&\le 2 H \|w - \hat{w}\|_1 + \left(V_1^*(x_1; \hat{w}) - V_1^{\pi^{k^*}(\hat{w})}(x_1; \hat{w})\right) \\
&\le \frac{\varepsilon}{2} + U_1^{k^*}(x_1; \hat{w})
\le \frac{\varepsilon}{2} + \max_{w' \in \mathcal{W}_{\mathrm{fin}}} U_1^{k^*}(x_1; w') \\
&= \frac{\varepsilon}{2} + \min_{k \in [K]} U_1^k(x_1; w^k)
\le \frac{\varepsilon}{2} + \frac{1}{K} \sum_{k=1}^K U_1^k(x_1; w^k) \le \varepsilon.
\end{aligned}$$
By Lemma 1(1) and trajectory-value equivalence, $V_1^{\pi'}(x_1; w) - V_1^{\pi(w)}(x_1; w) \le \varepsilon$ holds simultaneously for all $w \in \Delta_d$ and all randomized stage-dependent policies $\pi'$. $\blacksquare$

---

## 8. Regime Structure and Open Lower-Bound Direction

Theorem 1 settles the exact upper-bound question posed in Remark 3 of Wu, Braverman, and Yang (2021) and frozen in [FRL-555](statement.md):
- **Small objective count ($d \le S$):** `PF-UCB-B` achieves $\widetilde{O}\!\left(\frac{d H^2 S A}{\varepsilon^2} + \frac{H^2 S^2 A}{\varepsilon}\right)$, strictly improving over stationary reward-free exploration ($\widetilde{O}(S^2 A H^2 / \varepsilon^2)$) by a factor of $S / d$ in the leading $1/\varepsilon^2$ term while keeping the lower-order term completely independent of $d$.
- **Large objective count ($d > S$):** `PF-UCB-B` automatically switches to the $[0, H]^S$ hypercube net and saturates at $\widetilde{O}\!\left(\frac{H^2 S^2 A}{\varepsilon^2}\right)$, matching the minimax reward-free rate up to logarithms.

As noted in the frozen problem boundary and in Wang (2026), a separate open question remains on the **lower-bound** side: Wang identifies a normalization issue in Lemma 12 of Wu et al. (2021) and proves that in discounted MDPs with a **generative model** the minimax dependence on the objective count $d$ is $\min\{\log(ed), S\}$ rather than $\min\{d, S\}$. Whether the online episodic preference-free upper bound proved here can be sharpened even further from $\min\{d, S\}$ to $\min\{\log(ed), S\}$ in the $d < S$ regime remains an intriguing direction for future work, independent of the affirmative resolution of FRL-555.
