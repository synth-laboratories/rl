# Inverse-Linear Greedy-Policy Loss Is Unavoidable in Average-Reward Planning

**Yes.** There exists a universal constant $c > 0$ such that for **every** integer $k \ge 0$ (not merely sufficiently large $k$), there is a single finite communicating—and in fact strictly **ergodic**—Markov decision process (MDP) with rewards in $[0, 1]$ and exact bias distance $D \in (0, 1]$ on which every span-constrained value-iteration sequence $(V^0, V^1, \dots, V^k)$ and every greedy policy $\pi_k \in \mathrm{Greedy}(V^k)$ incurs policy suboptimality at least $\frac{c}{k+1}$. In the supremum over communicating (and even strictly ergodic) MDPs with $0 < D \le 1$,
$$\sup_{M :\, 0 < D \le 1} \inf_{(V^i),\,\pi_k \in \mathrm{Greedy}(V^k)} \|\rho^* \mathbf{1} - \rho^{\pi_k}\|_\infty \;\ge\; \begin{cases} 1 & \text{if } k = 0, \\ \dfrac{2}{k+1} & \text{if } k \ge 1. \end{cases}$$
Equivalently, the answer to the lead question (*"Can the policies they produce earn near-optimal reward substantially sooner, even on difficult instances?"*) is **No**.

Every lemma and theorem in Sections 1–4—including Poisson policy evaluation, global Bellman optimality over arbitrary occupancy sequences, non-circular bias uniqueness and exact bias distance $D$, constant-tail subspace propagation under the strictly enlarged shift-augmented span, all-state average-reward convergence on both constructions, primitivity $(P_\pi^{2(k+1)})(s, s') > 0$ for every policy, closed-form Poisson policy loss, explicit single-MDP bounds for all $k \ge 0$, and the sharp communicating and ergodic suprema—is formally verified in standalone Lean 4.24.0 (`Solution.lean`, 8 certified targets, standard axioms only); see [the correspondence audit](review/scope.md).

---

## 1. Exact Problem Statement and Main Results

We follow the frozen specification of FRL-399 (Revision 1, Edition 2026.15), posed in Section 3.2 (paragraph following Theorem 3.5, p. 7) of Matthew Zurek and Yudong Chen, *Faster Fixed-Point Methods for Multichain MDPs* (NeurIPS 2025; `arXiv:2506.20910`), adopting the span-constrained lower-bound model of Jongmin Lee and Ernest K. Ryu, *Optimal Non-Asymptotic Rates of Value Iteration for Average-Reward Markov Decision Processes* (ICLR 2025; `arXiv:2504.09913`).

### 1.1. Model and Notation

Let $M = (\mathcal{S}, \mathcal{A}, P, r)$ be a finite MDP with finite nonempty state space $\mathcal{S}$, finite nonempty action space $\mathcal{A}$, transition probabilities $P(s' \mid s, a) \ge 0$ satisfying $\sum_{s' \in \mathcal{S}} P(s' \mid s, a) = 1$ for all $(s, a) \in \mathcal{S} \times \mathcal{A}$, and rewards $r(s, a) \in [0, 1]$.

- For any vector $v \in \mathbb{R}^{\mathcal{S}}$, define the action-value function $Q_v : \mathcal{S} \times \mathcal{A} \to \mathbb{R}$ and Bellman optimality operator $T : \mathbb{R}^{\mathcal{S}} \to \mathbb{R}^{\mathcal{S}}$ by
  $$Q_v(s, a) := r(s, a) + \sum_{s' \in \mathcal{S}} P(s' \mid s, a)\, v(s'), \qquad (Tv)(s) := \max_{a \in \mathcal{A}} Q_v(s, a).$$
- A stationary deterministic policy $\pi : \mathcal{S} \to \mathcal{A}$ is **greedy** with respect to $v$, written $\pi \in \mathrm{Greedy}(v)$, if $Q_v(s, \pi(s)) = (Tv)(s)$ for every $s \in \mathcal{S}$.
- For any stationary deterministic policy $\pi : \mathcal{S} \to \mathcal{A}$, define $r_\pi \in \mathbb{R}^{\mathcal{S}}$ by $r_\pi(s) := r(s, \pi(s))$ and the row-stochastic transition matrix $P_\pi \in \mathbb{R}^{\mathcal{S} \times \mathcal{S}}$ by $P_\pi(s, s') := P(s' \mid s, \pi(s))$. The long-run expected average reward of $\pi$ from initial state $s \in \mathcal{S}$ is
  $$\rho^\pi(s) := \lim_{N \to \infty} \frac{1}{N} \sum_{t=0}^{N-1} (P_\pi^t r_\pi)(s).$$
  (In all theorems below, existence of this limit at every state $s \in \mathcal{S}$ is established directly by elementary telescoping or eventual stationarity, without invoking Markov chain ergodic theorems.)
- An MDP is **communicating** if for every pair $s, s' \in \mathcal{S}$ there exist a stationary deterministic policy $\pi$ and an integer $m \ge 0$ such that $(P_\pi^m)(s, s') > 0$. Every communicating MDP is **weakly communicating** (with closed communicating class $\mathcal{S}$ and empty transient set $\emptyset$ in Puterman's classification). An MDP is **ergodic** (every policy primitive) if for *every* stationary deterministic policy $\pi : \mathcal{S} \to \mathcal{A}$ there exists an integer $m \ge 1$ such that $(P_\pi^m)(s, s') > 0$ for all $s, s' \in \mathcal{S}$. Clearly,
  $$\text{ergodic} \implies \text{unichain and communicating} \implies \text{communicating} \implies \text{weakly communicating}.$$
- Write $\rho^* \in [0, 1]$ for the constant optimal average reward of a weakly communicating MDP (optimal over all history-dependent randomized policies), and let the bias-distance parameter be the minimum sup-norm of a Bellman solution:
  $$D := \min \bigl\{ \|h\|_\infty : h \in \mathbb{R}^{\mathcal{S}},\; Th = h + \rho^* \mathbf{1} \bigr\}, \qquad \|h\|_\infty := \max_{s \in \mathcal{S}} |h(s)|,$$
  normalized so that $D \in (0, 1]$.
- Fix an integer $k \ge 0$. A tuple $(V^0, V^1, \dots, V^k) \in (\mathbb{R}^{\mathcal{S}})^{k+1}$ is an **allowable iterate sequence** if $V^0 = 0$ and
  $$V^i \in \mathrm{span}_{\mathbb{R}}\bigl\{ T V^j - V^j : 0 \le j \le i - 1 \bigr\} \qquad \text{for every } i \in \{1, \dots, k\}. \tag{1}$$
  (When $k = 0$, the span condition for $i \in \{1, \dots, k\}$ is vacuous and only $V^0 = 0$ applies.) We also consider the strictly larger class of **enlarged shift-augmented iterate sequences** satisfying $V^0 \in \mathbb{R}\mathbf{1}$ and
  $$V^i \in \mathrm{span}_{\mathbb{R}}\bigl(\{\mathbf{1}\} \cup \{ V^j, T V^j : 0 \le j \le i - 1 \}\bigr) \qquad \text{for every } i \in \{1, \dots, k\}, \tag{2}$$
  which captures Relative Value Iteration (RVI), span-normalized VI, Anchored/Halpern VI, Anderson acceleration, and arbitrary Krylov combinations with constant shifts. Clearly every sequence satisfying (1) satisfies (2).
- The planner outputs any stationary deterministic policy $\pi_k \in \mathrm{Greedy}(V^k)$, and the state and action counts $|\mathcal{S}|, |\mathcal{A}|$ may depend on $k$.

**Problem FRL-399.** Does there exist a universal constant $c > 0$ such that for every sufficiently large $k$ there is one finite weakly communicating MDP $M$ with $0 < D \le 1$ on which every allowable sequence $(V^i)_{i=0}^k$ and every greedy tie choice $\pi_k \in \mathrm{Greedy}(V^k)$ leaves policy loss at least $\frac{c}{k+1}$, i.e.,
$$\sup_{M :\, 0 < D \le 1} \inf_{(V^i),\,\pi_k \in \mathrm{Greedy}(V^k)} \|\rho^* \mathbf{1} - \rho^{\pi_k}\|_\infty \;\ge\; \frac{c}{k+1}\,?$$

### 1.2. Main Theorems

**Theorem 1 (Deterministic Communicating Lower Bound and Sharp Supremum).**
*Let $k \ge 0$ be any integer.*
1. *(Single communicating MDP for every $k \ge 1$ and every $c \in (0, 2)$.)* *For every $k \ge 1$ and every $c \in (0, 2)$, set $\delta_k := \frac{2}{k+1} \in (0, 1]$ and $\eta_k := \frac{2 - c}{k+1} \in (0, \delta_k)$. Then $M_k^{\mathrm{det}}(\delta_k, \eta_k)$ is a finite deterministic communicating (hence weakly communicating) MDP with $|\mathcal{S}| = k + 2$ states, $|\mathcal{A}| = 2$ actions, rewards in $[0, 1]$, constant optimal average reward $\rho^* = \frac{2}{k+1}$, and exact bias distance $D = 1$, such that for every enlarged shift-augmented iterate sequence $(V^0, \dots, V^k)$ satisfying (2)—hence every allowable sequence satisfying (1)—and every $\pi_k \in \mathrm{Greedy}(V^k)$:*
   - *$\pi_k(k + 1) = a_0$ uniquely (zero ties);*
   - *$\rho^{\pi_k}(s)$ exists for every $s \in \mathcal{S}$, with $\rho^{\pi_k}(k + 1) = \eta_k$, and*
     $$\|\rho^* \mathbf{1} - \rho^{\pi_k}\|_\infty \;\ge\; \frac{c}{k+1}, \qquad \|T V^k - V^k - \rho^* \mathbf{1}\|_\infty \;\ge\; \frac{c}{k+1}.$$
   *For $k = 0$, taking $\delta_0 = 1$ and $\eta_0 = \frac{1}{2}$ yields a $2$-state communicating MDP with $D = \frac{1}{2} \in (0, 1]$ and loss at least $\frac{1}{2} = \frac{1/2}{0+1}$; hence a single communicating MDP with $0 < D \le 1$ achieves policy loss at least $\frac{1/2}{k+1}$ for every $k \ge 0$.*
2. *(Sharp supremum lower bound.)* *For every integer $k \ge 0$,*
   $$\sup_{\substack{M \text{ communicating}: \\ 0 < D \le 1}} \inf_{(V^i),\,\pi_k \in \mathrm{Greedy}(V^k)} \|\rho^* \mathbf{1} - \rho^{\pi_k}\|_\infty \;\ge\; \begin{cases} 1 & \text{if } k = 0, \\ \dfrac{2}{k+1} & \text{if } k \ge 1. \end{cases}$$

**Theorem 2 (Ergodic Strengthening with Uniform State-Wise Loss).**
*Restrict the MDP class to **ergodic** finite MDPs (where every stationary deterministic policy induces an irreducible, aperiodic Markov chain on all states) with $0 < D \le 1$.*
1. *(Single ergodic MDP for every $k \ge 0$.)*
   - *For every integer $k \ge 2$ (so $L := k + 1 \ge 3$), setting $q := \frac{1}{2L}$, $\delta := \frac{3}{L}$, $\varepsilon := \frac{1}{12L + 1}$, and $\eta := \frac{6}{12L + 1}$ yields a finite ergodic MDP $M_k^{\mathrm{erg}}(\delta, \eta, q, \varepsilon)$ with $|\mathcal{S}| = k + 2$, $|\mathcal{A}| = 2$, rewards in $[0, 1]$, $(P_\pi^{2L})(s, s') > 0$ for every $\pi$ and all $s, s'$, optimal gain $\rho^* = \frac{2}{k+1}$, and exact bias distance $D = 1$, on which every sequence $(V^0, \dots, V^k)$ satisfying (2) and every $\pi_k \in \mathrm{Greedy}(V^k)$ satisfies, at **every** state $s \in \mathcal{S}$,*
     $$\rho^* - \rho^{\pi_k}(s) \;\ge\; \frac{6}{5(k+1)} \;>\; \frac{1}{k+1}.$$
   - *For $k \in \{0, 1\}$ ($L := k + 1 \in \{1, 2\}$), setting $q := \frac{1}{4L}$, $\delta := 1$, $\varepsilon := \frac{1}{20L + 1}$, and $\eta := \frac{4L}{20L + 1}$ yields an ergodic MDP with $\rho^* = \frac{4}{5}$, $D = \frac{2L}{5} \in \{\frac{2}{5}, \frac{4}{5}\} \subset (0, 1]$, and uniform state-wise loss $\rho^* - \rho^{\pi_k}(s) \ge \frac{12}{25} \ge \frac{12}{25(k+1)}$ at every $s \in \mathcal{S}$.*
   *Hence a single ergodic MDP with $0 < D \le 1$ incurs uniform loss at least $\frac{12}{25(k+1)}$ at every state for all $k \ge 0$.*
2. *(Sharp supremum over ergodic MDPs.)* *For every integer $k \ge 0$,*
   $$\sup_{\substack{M \text{ ergodic}: \\ 0 < D \le 1}} \inf_{(V^i),\,\pi_k \in \mathrm{Greedy}(V^k)} \min_{s \in \mathcal{S}} \bigl(\rho^* - \rho^{\pi_k}(s)\bigr) \;\ge\; \begin{cases} 1 & \text{if } k = 0, \\ \dfrac{2}{k+1} & \text{if } k \ge 1. \end{cases}$$

---

## 2. Elementary Preliminaries

We first establish three self-contained lemmas that eliminate all reliance on external Markov chain theorems.

### Lemma 1.1 (Elementary Poisson Policy Evaluation and Global Bellman Optimality)
*Let $M = (\mathcal{S}, \mathcal{A}, P, r)$ be a finite MDP.*
1. *(Policy evaluation.)* *If a stationary deterministic policy $\pi : \mathcal{S} \to \mathcal{A}$, a vector $h_\pi \in \mathbb{R}^{\mathcal{S}}$, and a scalar $\rho_\pi \in \mathbb{R}$ satisfy the Poisson equation*
   $$r_\pi + P_\pi h_\pi = h_\pi + \rho_\pi \mathbf{1},$$
   *then for every $s \in \mathcal{S}$, the Cesàro limit $\rho^\pi(s) = \lim_{N \to \infty} \frac{1}{N} \sum_{t=0}^{N-1} (P_\pi^t r_\pi)(s)$ exists and equals $\rho_\pi$.*
2. *(Global optimality.)* *If $h \in \mathbb{R}^{\mathcal{S}}$ and $\rho \in \mathbb{R}$ satisfy $Th = h + \rho \mathbf{1}$, then:*
   - *For every initial state $s_0 \in \mathcal{S}$ and every occupancy sequence $(\mu_t)_{t \ge 0}$ generated by any history-dependent randomized policy $\sigma$ (i.e., $\mu_t(s, a) \ge 0$, $\sum_a \mu_0(s, a) = \mathbf{1}[s = s_0]$, and $\sum_{a'} \mu_{t+1}(s', a') = \sum_{s, a} \mu_t(s, a) P(s' \mid s, a)$ for all $t, s'$),*
     $$\frac{1}{N} \sum_{t=0}^{N-1} \sum_{s, a} \mu_t(s, a)\, r(s, a) \;\le\; \rho + \frac{2\|h\|_\infty}{N} \qquad \forall N \ge 1,$$
     *so $\limsup_{N \to \infty} \frac{1}{N} \sum_{t=0}^{N-1} \mathbb{E}^\sigma_{s_0}[r(S_t, A_t)] \le \rho$.*
   - *For every stationary deterministic policy $\pi^* \in \mathrm{Greedy}(h)$ and every $s \in \mathcal{S}$, $\rho^{\pi^*}(s) = \rho$.*
   *Consequently, the constant optimal average reward of $M$ is $\rho^* = \rho$.*

**Proof.**
For (1), rewrite the Poisson equation as $r_\pi = \rho_\pi \mathbf{1} + h_\pi - P_\pi h_\pi$. Since $P_\pi$ is row-stochastic, $P_\pi^t \mathbf{1} = \mathbf{1}$ for all $t \ge 0$. Left-multiplying by $P_\pi^t$ and summing over $t = 0, \dots, N - 1$ telescopes to
$$\sum_{t=0}^{N-1} P_\pi^t r_\pi = N \rho_\pi \mathbf{1} + h_\pi - P_\pi^N h_\pi.$$
Because $P_\pi^N$ is row-stochastic with nonnegative entries, $|(P_\pi^N h_\pi)(s)| \le \|h_\pi\|_\infty$ for all $s \in \mathcal{S}$. Dividing by $N \ge 1$ yields
$$\left|\frac{1}{N}\sum_{t=0}^{N-1} (P_\pi^t r_\pi)(s) - \rho_\pi\right| \le \frac{|h_\pi(s)| + |(P_\pi^N h_\pi)(s)|}{N} \le \frac{2\|h_\pi\|_\infty}{N} \xrightarrow{N \to \infty} 0.$$

For (2), let $(\mu_t)_{t \ge 0}$ be any occupancy sequence from $s_0 \in \mathcal{S}$. Induction on $t$ gives $\sum_{s, a} \mu_t(s, a) = 1$. At every step $t \ge 0$, using the flow equation $\sum_{a'} \mu_{t+1}(s', a') = \sum_{s, a} \mu_t(s, a) P(s' \mid s, a)$ and $Q_h(s, a) \le (Th)(s) = h(s) + \rho$,
$$\begin{aligned}
\sum_{s, a} \mu_t(s, a)\, r(s, a) + \sum_{s', a'} \mu_{t+1}(s', a')\, h(s')
&= \sum_{s, a} \mu_t(s, a)\, Q_h(s, a) \\
&\le \sum_{s, a} \mu_t(s, a)\, (h(s) + \rho) = \sum_{s, a} \mu_t(s, a)\, h(s) + \rho.
\end{aligned}$$
Summing over $t = 0, \dots, N - 1$ telescopes to
$$\sum_{t=0}^{N-1} \sum_{s, a} \mu_t(s, a)\, r(s, a) + \sum_{s, a} \mu_N(s, a)\, h(s) \le N\rho + h(s_0).$$
Since $h(s_0) \le \|h\|_\infty$ and $\sum_{s, a} \mu_N(s, a) h(s) \ge -\|h\|_\infty$, dividing by $N \ge 1$ yields $\frac{1}{N}\sum_{t=0}^{N-1} \sum_{s, a} \mu_t(s, a) r(s, a) \le \rho + \frac{2\|h\|_\infty}{N}$, and taking $\limsup_{N \to \infty}$ gives $\le \rho$. For any $\pi^* \in \mathrm{Greedy}(h)$ (which exists since $\mathcal{A}$ is finite nonempty), $r_{\pi^*} + P_{\pi^*} h = Th = h + \rho \mathbf{1}$, so part (1) gives $\rho^{\pi^*}(s) = \rho$ for every $s \in \mathcal{S}$. $\square$

### Lemma 1.2 (Minimal Sup-Norm of an Arithmetic Progression)
*Let $L \ge 1$ be an integer and let $\alpha > 0$. Define $u \in \mathbb{R}^{\{0, 1, \dots, L\}}$ by $u(s) := -s \alpha$. Then*
$$\min_{c \in \mathbb{R}} \|c \mathbf{1} + u\|_\infty = \frac{L \alpha}{2},$$
*with the minimum uniquely attained at $c^* = \frac{L \alpha}{2}$.*

**Proof.**
For any $c \in \mathbb{R}$, evaluating at endpoints $s = 0$ and $s = L$ gives
$$\|c\mathbf{1} + u\|_\infty \ge \max(|c|, |c - L\alpha|) \ge \frac{|c| + |L\alpha - c|}{2} \ge \frac{c + (L\alpha - c)}{2} = \frac{L\alpha}{2}.$$
Conversely, at $c^* = \frac{L\alpha}{2}$, every $s \in \{0, \dots, L\}$ satisfies $-\frac{L}{2} \le \frac{L}{2} - s \le \frac{L}{2}$, so $|c^* - s\alpha| \le \frac{L\alpha}{2}$, achieving $\|c^*\mathbf{1} + u\|_\infty = \frac{L\alpha}{2}$. Uniqueness follows immediately: if $\|c\mathbf{1} + u\|_\infty = \frac{L\alpha}{2}$, then $c \le |c| \le \frac{L\alpha}{2}$ and $L\alpha - c \le |c - L\alpha| \le \frac{L\alpha}{2}$, forcing $c = \frac{L\alpha}{2}$. $\square$

### Lemma 1.3 (Nested Constant-Tail Subspaces)
*Fix an integer $L \ge 1$. For each integer $i \in \{0, 1, \dots, L\}$, define*
$$E_i := \bigl\{ v \in \mathbb{R}^{\{0, 1, \dots, L\}} : \forall s, t \in \{i, i+1, \dots, L\},\; v(s) = v(t) \bigr\}.$$
*Then:*
1. *Each $E_i$ is a linear subspace of $\mathbb{R}^{\{0, 1, \dots, L\}}$.*
2. *$E_0 \subseteq E_1 \subseteq \dots \subseteq E_L = \mathbb{R}^{\{0, 1, \dots, L\}}$.*
3. *Every constant vector $c\mathbf{1}$ (including $0$ and $\mathbf{1}$) belongs to $E_0$.*

**Proof.**
Immediate from the definition: $E_i$ is closed under linear combinations, enlarging $i$ weakens the index constraint $i \le s, t$, and any constant vector satisfies $v(s) = c = v(t)$ for all $s, t$. $\square$

---

## 3. Deterministic Communicating MDPs and Proof of Theorem 1

### Definition 2.1 (The Deterministic Communicating Chain $M_k^{\mathrm{det}}(\delta, \eta)$)
Fix an integer $k \ge 0$, set $L := k + 1 \ge 1$, and let parameters $\delta, \eta \in \mathbb{R}$ satisfy $0 < \eta < \delta \le 1$. Define the finite MDP $M_k^{\mathrm{det}}(\delta, \eta) = (\mathcal{S}, \mathcal{A}, P, r)$ with $|\mathcal{S}| = k + 2$ states and $|\mathcal{A}| = 2$ actions,
$$\mathcal{S} := \{0, 1, \dots, L\}, \qquad \mathcal{A} := \{a_0, a_1\},$$
by deterministic transitions and rewards:
- At state $s = 0$:
  - Action $a_0$ ("stay at $0$"): $P(0 \mid 0, a_0) = 1$, $r(0, a_0) = \delta$.
  - Action $a_1$ ("reset to $L$"): $P(L \mid 0, a_1) = 1$, $r(0, a_1) = 0$.
- At each state $s \in \{1, \dots, L\}$:
  - Action $a_0$ ("stay at $s$"): $P(s \mid s, a_0) = 1$, $r(s, a_0) = \eta$.
  - Action $a_1$ ("step left"): $P(s - 1 \mid s, a_1) = 1$, $r(s, a_1) = 0$.

### Lemma 2.1 (Validity and Communicating Property)
*$M_k^{\mathrm{det}}(\delta, \eta)$ is a valid finite **communicating** (hence weakly communicating) MDP with rewards in $[0, 1]$.*

**Proof.**
All rewards lie in $\{0, \eta, \delta\} \subseteq [0, 1]$ and each transition row is a point mass. Under the stationary deterministic policy $\pi_{\mathrm{cyc}}(s) := a_1$ for all $s \in \mathcal{S}$, the transition map sends $s \mapsto (s - 1) \bmod (L + 1)$, forming a single directed cycle of length $L + 1 = k + 2$:
$$0 \to L \to L - 1 \to \dots \to 1 \to 0.$$
Thus for every pair $s, s' \in \mathcal{S}$, setting $m := (s + (k + 2) - s') \bmod (k + 2) \in \{0, \dots, L\}$ yields $(P_{\pi_{\mathrm{cyc}}}^m)(s, s') = 1 > 0$. Hence $M_k^{\mathrm{det}}(\delta, \eta)$ is communicating, and therefore weakly communicating. $\square$

### Lemma 2.2 (Exact Optimal Gain, Uniqueness of Bias, and Exact $D$)
*For $M_k^{\mathrm{det}}(\delta, \eta)$ with $0 < \eta < \delta \le 1$:*
1. *The constant optimal average reward is $\rho^* = \delta$.*
2. *The set of all Bellman solutions $Th = h + \delta \mathbf{1}$ is precisely*
   $$\bigl\{ h \in \mathbb{R}^{\mathcal{S}} : Th = h + \delta \mathbf{1} \bigr\} = \bigl\{ c\mathbf{1} - \delta \cdot (0, 1, \dots, L) : c \in \mathbb{R} \bigr\}.$$
3. *The minimum sup-norm bias distance is attained and equals*
   $$D = \min_{Th = h + \rho^* \mathbf{1}} \|h\|_\infty = \frac{L \delta}{2} = \frac{(k + 1)\delta}{2}.$$

**Proof.**
First verify that $h^*(s) := \left(\frac{L}{2} - s\right)\delta$ solves $T h^* = h^* + \delta \mathbf{1}$:
- At $s = 0$: since $L \ge 1$ and $\delta > 0$, $h^*(L) = -\frac{L\delta}{2} < \frac{L\delta}{2} + \delta = \delta + h^*(0)$, so $(T h^*)(0) = \max(\delta + h^*(0), h^*(L)) = h^*(0) + \delta$.
- At $s \in \{1, \dots, L\}$: since $\eta < \delta$ and $h^*(s - 1) = h^*(s) + \delta$, $(T h^*)(s) = \max(\eta + h^*(s), h^*(s - 1)) = h^*(s) + \delta$.

By Lemma 1.1(2), the constant optimal average reward is $\rho^* = \delta$.

Now let $h \in \mathbb{R}^{\mathcal{S}}$ be *any* solution to $Th = h + \delta \mathbf{1}$. At every state $s \in \{1, \dots, L\}$,
$$\max\bigl(\eta + h(s),\; h(s - 1)\bigr) = h(s) + \delta.$$
Because $\eta < \delta$, we have strictly $\eta + h(s) < h(s) + \delta$, so the first argument cannot achieve the maximum. This forces $h(s - 1) = h(s) + \delta$, i.e., $h(s) = h(s - 1) - \delta$ for all $1 \le s \le L$. Induction on $s$ gives $h(s) = h(0) - s\delta$ for all $s \in \{0, \dots, L\}$. Conversely, shift-equivariance of $T$ ($T(v + c'\mathbf{1}) = Tv + c'\mathbf{1}$) confirms that every vector $h(s) = c - s\delta$ satisfies $Th = h + \delta \mathbf{1}$, proving (2). Part (3) follows immediately from (2) and Lemma 1.2 with $\alpha = \delta > 0$. $\square$

### Lemma 2.3 (One-Step Shift-Invariant Tail Lemma and Subspace Propagation)
*For $M_k^{\mathrm{det}}(\delta, \eta)$ with $0 < \eta < \delta \le 1$:*
1. *(One-step shift invariance.)* *For every $j \in \{0, \dots, L - 1\}$ and every $v \in E_j$, at every state $s \in \{j + 1, \dots, L\}$,*
   $$Q_v(s, a_0) = \eta + v(j) \;>\; v(j) = Q_v(s, a_1),$$
   *so $(Tv)(s) = \eta + v(j)$ and $(Tv - v)(s) = \eta$. Consequently, both $Tv \in E_{j+1}$ and $Tv - v \in E_{j+1}$.*
2. *(Span propagation.)* *For every sequence $(V^0, V^1, \dots, V^k)$ satisfying the enlarged shift-augmented condition (2)—and in particular for every allowable sequence satisfying (1)—we have $V^i \in E_i$ for every $i \in \{0, 1, \dots, k\}$.*

**Proof.**
For (1), fix $j \in \{0, \dots, L - 1\}$, $v \in E_j$, and $s \in \{j + 1, \dots, L\}$. Since $s \ge j + 1 \ge 1$ and both $s$ and $s - 1$ lie in $\{j, \dots, L\}$, membership $v \in E_j$ gives $v(s) = v(s - 1) = v(j)$. Hence
$$Q_v(s, a_0) = \eta + v(s) = \eta + v(j), \qquad Q_v(s, a_1) = 0 + v(s - 1) = v(j).$$
Since $\eta > 0$, we have strictly $Q_v(s, a_0) > Q_v(s, a_1)$, yielding $(Tv)(s) = \eta + v(j)$ and $(Tv - v)(s) = \eta$ for all $s \in \{j + 1, \dots, L\}$. Thus $Tv, Tv - v \in E_{j+1}$.

For (2), we argue by strong induction on $i \in \{0, \dots, k\}$. For $i = 0$, $V^0 \in \mathbb{R}\mathbf{1} \subseteq E_0$ by Lemma 1.3(3). For $i \in \{1, \dots, k\}$, assume $V^j \in E_j$ for all $0 \le j \le i - 1$. For each such $j$, we have $j \le k - 1 < L$, so Lemma 1.3(2) and part (1) give
$$V^j \in E_j \subseteq E_i, \qquad T V^j \in E_{j+1} \subseteq E_i, \qquad \mathbf{1} \in E_0 \subseteq E_i.$$
Because $E_i$ is a linear subspace (Lemma 1.3(1)) containing all generators in (2), it contains their linear span; hence $V^i \in E_i$. $\square$

### Lemma 2.4 (Forced Unique Greedy Action, Complete Policy Evaluation, and Exact Loss)
*On $M_k^{\mathrm{det}}(\delta, \eta)$ with $0 < \eta < \delta \le 1$, for every sequence $(V^0, \dots, V^k)$ satisfying (2) and every stationary deterministic policy $\pi_k \in \mathrm{Greedy}(V^k)$:*
1. *$\pi_k(L) = a_0$ uniquely (there is no tie at state $L = k + 1$).*
2. *The average reward $\rho^{\pi_k}(s)$ exists at **every** state $s \in \mathcal{S}$, with $\rho^{\pi_k}(L) = \eta$, and consequently*
   $$\|\rho^* \mathbf{1} - \rho^{\pi_k}\|_\infty \;\ge\; \rho^* - \rho^{\pi_k}(L) = \delta - \eta.$$
3. *The Bellman residual also satisfies $\|T V^k - V^k - \rho^* \mathbf{1}\|_\infty \ge \delta - \eta$.*

**Proof.**
By Lemma 2.3(2), $V^k \in E_k$. Applying Lemma 2.3(1) with $j = k = L - 1$, $v = V^k$, and $s = L$ gives
$$Q_{V^k}(L, a_0) = \eta + V^k(k) > V^k(k) = Q_{V^k}(L, a_1),$$
forcing $\pi_k(L) = a_0$ uniquely and $(T V^k - V^k)(L) = \eta$.

Let $f_{\pi_k} : \mathcal{S} \to \mathcal{S}$ denote the deterministic one-step transition map under $\pi_k$. Since $\pi_k(L) = a_0$, $f_{\pi_k}(L) = L$ is a fixed point. By induction on $n \in \{0, \dots, L\}$, $f_{\pi_k}^{n+1}(n)$ is a fixed point of $f_{\pi_k}$:
- For $n = 0$: if $\pi_k(0) = a_0$ then $f_{\pi_k}(0) = 0$ is fixed; if $\pi_k(0) = a_1$ then $f_{\pi_k}(0) = L$, which is fixed.
- For $n = m + 1 \ge 1$: if $\pi_k(m + 1) = a_0$ then $f_{\pi_k}(m + 1) = m + 1$ is fixed; if $\pi_k(m + 1) = a_1$ then $f_{\pi_k}(m + 1) = m$, so $f_{\pi_k}^{m+2}(m + 1) = f_{\pi_k}^{m+1}(m)$, which is fixed by the induction hypothesis.

Hence for every state $s \in \mathcal{S}$ and every $t \ge k + 2 \ge s + 1$, we have $f_{\pi_k}^t(s) = f_{\pi_k}^{k+2}(s)$, so $(P_{\pi_k}^t r_{\pi_k})(s) = r_{\pi_k}(f_{\pi_k}^{k+2}(s))$ is eventually constant. Elementary Cesàro convergence for eventually constant sequences proves $\rho^{\pi_k}(s) = r_{\pi_k}(f_{\pi_k}^{k+2}(s))$ exists at every state $s \in \mathcal{S}$. At $s = L$, $f_{\pi_k}^t(L) = L$ for all $t \ge 0$, so $\rho^{\pi_k}(L) = r(L, a_0) = \eta$. Combining with $\rho^* = \delta$ (Lemma 2.2(1)) yields $\|\rho^*\mathbf{1} - \rho^{\pi_k}\|_\infty \ge |\delta - \eta| = \delta - \eta$. Finally, $(T V^k - V^k)(L) = \eta$ gives $\|T V^k - V^k - \rho^*\mathbf{1}\|_\infty \ge |\eta - \delta| = \delta - \eta$. $\square$

### Proof of Theorem 1
For part (1), if $k \ge 1$ and $c \in (0, 2)$, set $\delta_k := \frac{2}{k+1} \in (0, 1]$ and $\eta_k := \frac{2 - c}{k+1} \in (0, \delta_k)$. By Lemmas 2.1 and 2.2, $M_k^{\mathrm{det}}(\delta_k, \eta_k)$ is communicating with $\rho^* = \delta_k$ and exact bias distance $D = \frac{(k+1)\delta_k}{2} = 1$. By Lemma 2.4, every sequence $(V^i)_{i=0}^k$ satisfying (2) and every $\pi_k \in \mathrm{Greedy}(V^k)$ has $\pi_k(k+1) = a_0$, well-defined $\rho^{\pi_k}$ at all states, policy loss at least $\delta_k - \eta_k = \frac{c}{k+1}$, and Bellman residual at least $\frac{c}{k+1}$. For $k = 0$, choosing $\delta_0 = 1$ and $\eta_0 = \frac{1}{2}$ yields $D = \frac{1}{2} \in (0, 1]$ and loss at least $\frac{1}{2} = \frac{1/2}{0+1}$.

For part (2), let $t_k := 1$ if $k = 0$ and $t_k := \frac{2}{k+1}$ if $k \ge 1$, so $t_k \in (0, 1]$ and $\frac{(k+1) t_k}{2} \in (0, 1]$. For every $\tau > 0$, choosing $\eta := \min(t_k / 2, \tau) \in (0, t_k)$ produces a valid communicating MDP $M_k^{\mathrm{det}}(t_k, \eta)$ with $0 < D \le 1$ whose worst-case policy loss over all allowable sequences and greedy policies is at least $t_k - \eta \ge t_k - \tau$. Taking $\tau \downarrow 0$ yields the supremum lower bound $\ge t_k$. $\square$

---

## 4. Strengthening to Ergodic (Primitive) MDPs and Proof of Theorem 2

In Theorem 1, $M_k^{\mathrm{det}}$ is communicating (hence weakly communicating), but not unichain—for instance, under the all-$a_0$ policy every state is absorbing—and the guaranteed loss occurs at state $L = k + 1$. We now show that neither non-unichainness nor state localization is required: the exact same $\frac{2}{k+1}$ supremum lower bound (and an explicit $\Omega(1/(k+1))$ single-MDP bound) holds over **ergodic** MDPs in which every stationary deterministic policy is primitive and **every state** suffers the exact same loss.

### Definition 3.1 (The Ergodic Chain $M_k^{\mathrm{erg}}(\delta, \eta, q, \varepsilon)$)
Fix an integer $k \ge 0$, set $L := k + 1 \ge 1$, and let parameters $\delta, \eta, q, \varepsilon \in \mathbb{R}$ satisfy
$$0 < q < 1, \qquad 0 < \varepsilon < 1, \qquad 0 < \delta \le 1, \qquad \rho^* := \frac{\delta}{1 + q L}, \qquad 0 < \eta < (1 - \varepsilon)\rho^*, \qquad \frac{L \rho^*}{2} \le 1.$$
Define the finite MDP $M_k^{\mathrm{erg}}(\delta, \eta, q, \varepsilon) = (\mathcal{S}, \mathcal{A}, P, r)$ with $\mathcal{S} := \{0, 1, \dots, L\}$ and $\mathcal{A} := \{a_0, a_1\}$ by:
- At state $s = 0$, both actions $a \in \{a_0, a_1\}$ share identical transitions and rewards:
  $$P(0 \mid 0, a) = 1 - q, \qquad P(L \mid 0, a) = q, \qquad r(0, a) = \delta.$$
- At each state $s \in \{1, \dots, L\}$:
  - Action $a_0$ ("linger"): $P(s \mid s, a_0) = 1 - \varepsilon$, $P(s - 1 \mid s, a_0) = \varepsilon$, $r(s, a_0) = \eta$.
  - Action $a_1$ ("step left"): $P(s - 1 \mid s, a_1) = 1$, $r(s, a_1) = 0$.

### Lemma 3.1 (Validity, Primitivity, and Ergodicity)
*$M_k^{\mathrm{erg}}(\delta, \eta, q, \varepsilon)$ is a valid finite MDP with rewards in $[0, 1]$. Moreover, for **every** stationary deterministic policy $\pi : \mathcal{S} \to \mathcal{A}$ and every pair $s, s' \in \mathcal{S}$,*
$$(P_\pi^{2L})(s, s') > 0.$$
*Hence $M_k^{\mathrm{erg}}(\delta, \eta, q, \varepsilon)$ is **ergodic** (and therefore unichain, communicating, and weakly communicating).*

**Proof.**
Since $0 < \eta < (1 - \varepsilon)\rho^* < \rho^* < \delta \le 1$, every reward lies in $[0, 1]$, and each transition row is a valid probability distribution on $\mathcal{S}$ (note $L \ge 1$ ensures $0 \neq L$ and $s \neq s - 1$). Fix any stationary deterministic policy $\pi$. Observe that $P_\pi(0, 0) = 1 - q > 0$, $P_\pi(0, L) = q > 0$, and for every $u \in \{1, \dots, L\}$, $P_\pi(u, u - 1) \in \{\varepsilon, 1\}$, so $P_\pi(u, u - 1) \ge \varepsilon > 0$.

Fix any pair $s, s' \in \{0, \dots, L\}$. Define $d(0, 0) := 0$ and $d(0, s') := L + 1 - s' \in \{1, \dots, L\}$ for $s' \ge 1$.
1. Walking left $s \to s - 1 \to \dots \to 0$ in $s$ steps yields $(P_\pi^s)(s, 0) \ge \varepsilon^s > 0$.
2. Setting $t := 2L - s - d(0, s') \ge 0$ (since $s \le L$ and $d(0, s') \le L$), staying at state $0$ for $t$ steps yields $(P_\pi^t)(0, 0) \ge (1 - q)^t > 0$.
3. Reaching $s'$ from $0$ in $d(0, s')$ steps (immediately if $s' = 0$, or via $0 \to L \to L - 1 \to \dots \to s'$ if $s' \ge 1$) yields $(P_\pi^{d(0, s')})(0, s') > 0$.

By Chapman–Kolmogorov and entrywise nonnegativity of powers of $P_\pi$,
$$(P_\pi^{2L})(s, s') \ge (P_\pi^s)(s, 0) \cdot (P_\pi^t)(0, 0) \cdot (P_\pi^{d(0, s')})(0, s') > 0. \qquad \square$$

### Lemma 3.2 (Exact Optimal Gain, Uniqueness of Bias, and Exact $D$)
*For $M_k^{\mathrm{erg}}(\delta, \eta, q, \varepsilon)$ under the parameter hypotheses of Definition 3.1:*
1. *The constant optimal average reward is $\rho^* = \frac{\delta}{1 + q L}$.*
2. *The set of all Bellman solutions $Th = h + \rho^* \mathbf{1}$ is precisely*
   $$\bigl\{ h \in \mathbb{R}^{\mathcal{S}} : Th = h + \rho^* \mathbf{1} \bigr\} = \bigl\{ c\mathbf{1} - \rho^* \cdot (0, 1, \dots, L) : c \in \mathbb{R} \bigr\}.$$
3. *The minimum sup-norm bias distance is attained and equals*
   $$D = \min_{Th = h + \rho^* \mathbf{1}} \|h\|_\infty = \frac{L \rho^*}{2} \in (0, 1].$$

**Proof.**
First verify that $h^*(s) := \left(\frac{L}{2} - s\right)\rho^*$ satisfies $Th^* = h^* + \rho^* \mathbf{1}$:
- At $s = 0$: since $h^*(L) = h^*(0) - L\rho^*$ and $\delta = (1 + q L)\rho^*$,
  $$(T h^*)(0) = \delta + (1 - q) h^*(0) + q h^*(L) = \delta + h^*(0) - q L \rho^* = h^*(0) + \rho^*.$$
- At $s \in \{1, \dots, L\}$: since $h^*(s - 1) - h^*(s) = \rho^*$ and $\eta < (1 - \varepsilon)\rho^*$,
  $$Q_{h^*}(s, a_0) = \eta + h^*(s) + \varepsilon\bigl(h^*(s - 1) - h^*(s)\bigr) = h^*(s) + \eta + \varepsilon\rho^* < h^*(s) + \rho^* = h^*(s - 1) = Q_{h^*}(s, a_1),$$
  so $(T h^*)(s) = h^*(s) + \rho^*$.

By Lemma 1.1(2), the constant optimal average reward is $\rho^* = \frac{\delta}{1 + q L}$.

Next, let $h \in \mathbb{R}^{\mathcal{S}}$ be *any* solution to $Th = h + \rho^* \mathbf{1}$. At every state $s \in \{1, \dots, L\}$:
- From $\max(Q_h(s, a_0), Q_h(s, a_1)) = h(s) + \rho^*$, we have $h(s - 1) = Q_h(s, a_1) \le h(s) + \rho^*$, so $h(s - 1) - h(s) \le \rho^*$.
- Using $\varepsilon > 0$ and $\eta < (1 - \varepsilon)\rho^*$,
  $$Q_h(s, a_0) = h(s) + \eta + \varepsilon\bigl(h(s - 1) - h(s)\bigr) \le h(s) + \eta + \varepsilon\rho^* < h(s) + (1 - \varepsilon)\rho^* + \varepsilon\rho^* = h(s) + \rho^*.$$
- Thus $Q_h(s, a_0)$ cannot attain the maximum $h(s) + \rho^*$, forcing $Q_h(s, a_1) = h(s - 1) = h(s) + \rho^*$, i.e., $h(s) = h(s - 1) - \rho^*$.

Induction on $s$ yields $h(s) = h(0) - s\rho^*$ for all $s \in \{0, \dots, L\}$. Conversely, shift-equivariance shows every $c\mathbf{1} - \rho^*(0, \dots, L)$ solves $Th = h + \rho^* \mathbf{1}$. Lemma 1.2 with $\alpha = \rho^* > 0$ gives $D = \frac{L \rho^*}{2} \in (0, 1]$. $\square$

### Lemma 3.3 (Closed-Form Poisson Solution and Exact Policy Loss for Every Policy)
*For $M_k^{\mathrm{erg}}(\delta, \eta, q, \varepsilon)$, let $\pi : \mathcal{S} \to \mathcal{A}$ be any stationary deterministic policy, and let*
$$m := \bigl|\{ s \in \{1, \dots, L\} : \pi(s) = a_0 \}\bigr| \in \{0, 1, \dots, L\}.$$
*Set $B := \frac{1}{q} + L > 0$ and $W := \frac{1}{\varepsilon} - 1 > 0$. Then for **every** initial state $s \in \mathcal{S}$, the average reward $\rho^\pi(s)$ exists, is independent of $s$, and satisfies*
$$\rho^\pi(s) = \rho_\pi := \frac{\frac{\delta}{q} + m \frac{\eta}{\varepsilon}}{B + m W}, \qquad \rho^* - \rho^\pi(s) = \frac{m W}{B + m W} \left( \rho^* - \frac{\eta}{1 - \varepsilon} \right).$$
*In particular, whenever $m \ge 1$ (for instance whenever $\pi(L) = a_0$), for **every** $s \in \mathcal{S}$,*
$$\rho^* - \rho^\pi(s) \;\ge\; \frac{W}{B + W} \left( \rho^* - \frac{\eta}{1 - \varepsilon} \right) = \frac{\frac{1}{\varepsilon} - 1}{\frac{1}{q} + L + \frac{1}{\varepsilon} - 1} \left( \rho^* - \frac{\eta}{1 - \varepsilon} \right).$$

**Proof.**
For each $s \in \{1, \dots, L\}$, set
$$\tau_s := \begin{cases} 1 / \varepsilon & \text{if } \pi(s) = a_0, \\ 1 & \text{if } \pi(s) = a_1, \end{cases} \qquad \bar{r}_s := \begin{cases} \eta / \varepsilon & \text{if } \pi(s) = a_0, \\ 0 & \text{if } \pi(s) = a_1. \end{cases}$$
Observe that $\sum_{s=1}^L \tau_s = (L - m) + \frac{m}{\varepsilon} = L + m W$ and $\sum_{s=1}^L \bar{r}_s = m \frac{\eta}{\varepsilon}$, so
$$\rho_\pi = \frac{\frac{\delta}{q} + \sum_{s=1}^L \bar{r}_s}{\frac{1}{q} + \sum_{s=1}^L \tau_s}.$$
Define the prefix-sum potential $h_\pi \in \mathbb{R}^{\mathcal{S}}$ by $h_\pi(0) := 0$ and $h_\pi(s) := \sum_{u=1}^s (\bar{r}_u - \tau_u \rho_\pi)$ for $s \in \{1, \dots, L\}$, so $h_\pi(s) = h_\pi(s - 1) + \bar{r}_s - \tau_s \rho_\pi$. We verify the Poisson equation $r_\pi(s) + (P_\pi h_\pi)(s) = h_\pi(s) + \rho_\pi$ at every state $s$:
- At $s \in \{1, \dots, L\}$ with $\pi(s) = a_1$: $\tau_s = 1$, $\bar{r}_s = 0$, so $h_\pi(s - 1) = h_\pi(s) + \rho_\pi$, matching $0 + h_\pi(s - 1) = h_\pi(s) + \rho_\pi$.
- At $s \in \{1, \dots, L\}$ with $\pi(s) = a_0$: $\tau_s = 1/\varepsilon$, $\bar{r}_s = \eta/\varepsilon$, so $\varepsilon(h_\pi(s - 1) - h_\pi(s)) = \rho_\pi - \eta$, giving
  $$\eta + (1 - \varepsilon) h_\pi(s) + \varepsilon h_\pi(s - 1) = h_\pi(s) + \eta + \varepsilon\bigl(h_\pi(s - 1) - h_\pi(s)\bigr) = h_\pi(s) + \rho_\pi.$$
- At $s = 0$: from the defining equation of $\rho_\pi$,
  $$h_\pi(L) = \sum_{u=1}^L \bar{r}_u - \rho_\pi \sum_{u=1}^L \tau_u = \frac{\rho_\pi - \delta}{q},$$
  so $\delta + (1 - q) h_\pi(0) + q h_\pi(L) = \delta + 0 + (\rho_\pi - \delta) = h_\pi(0) + \rho_\pi$.

By Lemma 1.1(1), $\rho^\pi(s) = \rho_\pi$ for every $s \in \mathcal{S}$.

Using the exact identities $B \rho^* = \left(\frac{1}{q} + L\right)\frac{\delta}{1 + q L} = \frac{\delta}{q}$ and $W \frac{\eta}{1 - \varepsilon} = \left(\frac{1}{\varepsilon} - 1\right)\frac{\eta}{1 - \varepsilon} = \frac{\eta}{\varepsilon}$, we obtain
$$\rho^* - \rho_\pi = \rho^* - \frac{B \rho^* + m W \frac{\eta}{1 - \varepsilon}}{B + m W} = \frac{m W}{B + m W} \left(\rho^* - \frac{\eta}{1 - \varepsilon}\right).$$
Finally, since $B > 0$, $W > 0$, and $\rho^* - \frac{\eta}{1 - \varepsilon} > 0$, for every $m \ge 1$ we have $\frac{m W}{B + m W} - \frac{W}{B + W} = \frac{(m - 1) B W}{(B + m W)(B + W)} \ge 0$, completing the proof. $\square$

### Lemma 3.4 (Span-Subspace Propagation on $M_k^{\mathrm{erg}}$)
*For $M_k^{\mathrm{erg}}(\delta, \eta, q, \varepsilon)$:*
1. *For every $j \in \{0, \dots, L - 1\}$, every $v \in E_j$, and every $s \in \{j + 1, \dots, L\}$,*
   $$Q_v(s, a_0) = \eta + (1 - \varepsilon) v(s) + \varepsilon v(s - 1) = \eta + v(j) \;>\; v(j) = Q_v(s, a_1),$$
   *so $(Tv)(s) = \eta + v(j)$ and $(Tv - v)(s) = \eta$, giving $Tv, Tv - v \in E_{j+1}$.*
2. *For every sequence $(V^0, \dots, V^k)$ satisfying (2), we have $V^i \in E_i$ for all $0 \le i \le k$, and every $\pi_k \in \mathrm{Greedy}(V^k)$ satisfies $\pi_k(L) = a_0$ uniquely.*

**Proof.**
Identical to Lemma 2.3 and Lemma 2.4(1): for $s \in \{j + 1, \dots, L\}$ and $v \in E_j$, both $s$ and $s - 1$ lie in $\{j, \dots, L\}$, so $v(s) = v(s - 1) = v(j)$ and the convex combination $(1 - \varepsilon) v(s) + \varepsilon v(s - 1)$ equals $v(j)$. Strong induction gives $V^i \in E_i$ for $0 \le i \le k$, and part (1) at $j = k = L - 1$, $s = L$ strictly forces $\pi_k(L) = a_0$. $\square$

### Proof of Theorem 2
For part (1) with $k \ge 2$ ($L = k + 1 \ge 3$): take $q := \frac{1}{2L} \in (0, 1)$, $\delta := \frac{3}{L} \in (0, 1]$, $\varepsilon := \frac{1}{12L + 1} \in (0, 1)$, and $\eta := \frac{6}{12L + 1}$. Then $1 + q L = \frac{3}{2}$, $\rho^* = \frac{3/L}{3/2} = \frac{2}{L}$, $D = \frac{L \rho^*}{2} = 1$, $B = 3L$, $W = 12L$, and
$$(1 - \varepsilon)\rho^* = \frac{12L}{12L + 1} \cdot \frac{2}{L} = \frac{24}{12L + 1} = 4\eta > \eta > 0.$$
Hence all hypotheses of Definition 3.1 hold. By Lemmas 3.1–3.4, $\pi_k(L) = a_0$ so $m \ge 1$, and at every state $s \in \mathcal{S}$,
$$\rho^* - \rho^{\pi_k}(s) \ge \frac{12L}{3L + 12L} \left(\rho^* - \frac{1}{4}\rho^*\right) = \frac{4}{5} \cdot \frac{3}{4} \cdot \frac{2}{k + 1} = \frac{6}{5(k + 1)} > \frac{1}{k + 1}.$$
For $k \in \{0, 1\}$ ($L = k + 1 \in \{1, 2\}$): take $q := \frac{1}{4L} \in (0, 1)$, $\delta := 1$, $\varepsilon := \frac{1}{20L + 1} \in (0, 1)$, and $\eta := \frac{4L}{20L + 1}$. Then $1 + q L = \frac{5}{4}$, $\rho^* = \frac{4}{5}$, $D = \frac{2L}{5} \in \{\frac{2}{5}, \frac{4}{5}\} \subset (0, 1]$, $B = 5L$, $W = 20L$, $(1 - \varepsilon)\rho^* = \frac{16L}{20L + 1} = 4\eta > \eta > 0$, and at every state $s \in \mathcal{S}$,
$$\rho^* - \rho^{\pi_k}(s) \ge \frac{20L}{5L + 20L}\left(\frac{4}{5} - \frac{1}{5}\right) = \frac{4}{5} \cdot \frac{3}{5} = \frac{12}{25} \ge \frac{12}{25(k + 1)}.$$

For part (2):
- When $k \ge 2$ ($L \ge 3$), fix $q := \frac{1}{2L}$ and $\delta := \frac{3}{L}$ (so $\rho^* = \frac{2}{L}$, $D = 1$, $B = 3L$). For any $\varepsilon \in (0, 1)$, set $\eta(\varepsilon) := \varepsilon(1 - \varepsilon)\rho^* \in (0, (1 - \varepsilon)\rho^*)$. Then Lemma 3.3 gives
  $$\frac{W}{B + W}\left(\rho^* - \frac{\eta(\varepsilon)}{1 - \varepsilon}\right) = \frac{(1 - \varepsilon)^2}{1 + (3L - 1)\varepsilon}\,\rho^* \ge \bigl(1 - (3L + 1)\varepsilon\bigr)\rho^*,$$
  since $(1 - \varepsilon)^2 - \bigl(1 - (3L + 1)\varepsilon\bigr)\bigl(1 + (3L - 1)\varepsilon\bigr) = (3L\varepsilon)^2 \ge 0$. Letting $\varepsilon \downarrow 0$ sends the uniform ergodic loss lower bound to $\rho^* = \frac{2}{k + 1}$.
- When $k \in \{0, 1\}$ ($L \in \{1, 2\}$), fix $\delta := 1$. For any $q \in (0, \frac{1}{8}]$, set $\varepsilon := q^2 \in (0, 1)$ and $\eta := q(1 - q^2)\rho^*$ where $\rho^* = \frac{1}{1 + q L}$. Then $D = \frac{L}{2(1 + q L)} \in (0, 1]$, and Lemma 3.3 gives
  $$\frac{W}{B + W}\left(\rho^* - \frac{\eta}{1 - \varepsilon}\right) = \frac{(1 - q^2)(1 - q)}{\bigl(1 + q + (L - 1)q^2\bigr)(1 + q L)} \ge 1 - 7q,$$
  since for $L \le 2$ and $0 < q \le \frac{1}{8}$ we have $\bigl(1 + q + (L - 1)q^2\bigr)(1 + q L) \le (1 + q + q^2)(1 + 2q) \le 1 + 5q$ and $(1 - 7q)(1 + 5q) = 1 - 2q - 35q^2 \le 1 - q - q^2 + q^3 = (1 - q^2)(1 - q)$. Letting $q \downarrow 0$ sends the uniform ergodic loss lower bound to $1$, which equals $1$ at $k = 0$ and $\frac{2}{k + 1} = 1$ at $k = 1$. $\square$

---

## 5. Sharpness, Robustness, and Structural Remarks

1. **Tightness relative to Anchored Value Iteration.** Corollary 2 of Lee & Ryu (ICLR 2025) proves $\|\rho^*\mathbf{1} - \rho^{\pi_k}\|_\infty \le \frac{8D}{k+1}$ for Anchored VI initialized at $V^0 = 0$ in weakly communicating MDPs. Theorems 1 and 2 establish a matching lower bound $\frac{2D}{k+1}$ (for $k \ge 1$, $D = 1$) across both communicating and strictly ergodic MDPs, closing the gap to a universal constant factor of $4$ while simultaneously proving a matching Bellman-residual lower bound $\|T V^k - V^k - \rho^*\mathbf{1}\|_\infty \ge \frac{2D}{k+1} - \eta$ (Lemma 2.4(3)).

2. **Exact sharpness of the state count $n = k + 2$.** On both $M_k^{\mathrm{det}}$ and $M_k^{\mathrm{erg}}$ (which have $k + 2$ states), the lower bound cannot persist to step $k + 1$: after $k + 1$ Bellman evaluations (generating $r^j := TV^j - V^j$ for $0 \le j \le k$), the residual vectors span $h^* + c\mathbf{1}$ (for instance, on $M_k^{\mathrm{det}}$, choosing $V^1, \dots, V^k$ so that the residual differences $r^j(s - 1) - r^j(s)$ form a nonsingular lower-triangular $L \times L$ matrix allows $V^{k+1} = h^* + c\mathbf{1} \in \mathrm{span}\{r^0, \dots, r^k\}$, whose unique greedy policy $\pi_{k+1} = \pi^*$ attains zero policy loss). Thus $n = k + 2$ is the exact minimum state-space dimension for a $k$-step lower bound.

3. **Geometric optimality of the constant $2$ for constant-tail zero-chains.** Let $h^*$ be any minimum-sup-norm solution to $Th^* = h^* + \rho^*\mathbf{1}$ (so $\mathrm{sp}(h^*) := \max_s h^*(s) - \min_s h^*(s) = 2D$), and let $\pi^* \in \mathrm{Greedy}(h^*)$. In any MDP where a state $s^*$ lies at graph distance at least $k + 1$ from $S_0 := \{s : \max_a r(s, a) \neq \eta\}$ so that every reward earned during the first $k + 1$ steps from $s^*$ is at most $\eta$, telescoping $h^*(s) + \rho^* = r(s, \pi^*(s)) + (P_{\pi^*} h^*)(s)$ for $k + 1$ steps from $s^*$ yields
   $$h^*(s^*) + (k + 1)\rho^* = \mathbb{E}^{\pi^*}_{s^*}\!\left[\sum_{t=0}^k r(S_t, \pi^*(S_t))\right] + \mathbb{E}^{\pi^*}_{s^*}[h^*(S_{k+1})] \le (k + 1)\eta + \max_{s \in \mathcal{S}} h^*(s),$$
   whence $\rho^* - \eta \le \frac{\max_s h^*(s) - h^*(s^*)}{k + 1} \le \frac{\mathrm{sp}(h^*)}{k + 1} = \frac{2D}{k + 1}$. Therefore our supremum constant $2$ is the exact geometric limit of the constant-tail propagation mechanism.

4. **Robustness to randomized greedy policies and shift-augmented algorithms.** Because $\arg\max_{a \in \mathcal{A}} Q_{V^k}(L, a) = \{a_0\}$ is a singleton on both $M_k^{\mathrm{det}}$ and $M_k^{\mathrm{erg}}$, even *randomized* greedy policies place probability $1$ on $a_0$ at state $L$ and suffer the identical loss. Furthermore, because Theorems 1 and 2 hold under the enlarged span condition (2), the lower bound applies verbatim to Relative Value Iteration, span-normalized VI, Anchored/Halpern VI, Anderson-accelerated VI, and arbitrary Krylov combinations initialized at any constant vector $V^0 \in \mathbb{R}\mathbf{1}$.

5. **Consistency with instance-dependent geometric convergence.** Restarted Halpern iteration under Bellman sharpness (Zurek & Chen, `arXiv:2612.02786`, Theorem 5.2) and geometric Value Iteration analyses under unique unichain optimal policies (Mustafin, Sheng, & Baumann, NeurIPS 2026) obtain geometric convergence governed by instance-dependent parameters (Bellman sharpness $\kappa$, spectral gaps, or mixing/hitting times). Notice that every $M_k^{\mathrm{erg}}$ has a unique ergodic optimal policy $\pi^*$ and exact $D = 1$, yet its hitting/mixing times and $1/\varepsilon$ grow linearly with $k$ while the reward gap $\delta - \eta = \Theta(1/k)$ shrinks with $k$. Consequently, all instance-dependent conditioning constants diverge along the family as $k \to \infty$, reconciling instance-specific geometric convergence with the uniform worst-case $\Omega(1/(k+1))$ barrier over $0 < D \le 1$.
