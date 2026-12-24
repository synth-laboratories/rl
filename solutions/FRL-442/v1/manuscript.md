# Spurious Filippov Sliding Equilibria in Sampled Every-Visit Retrace

**No.** Removing the asymptotic transition-operator commutation hypothesis from Theorem 3 of Munos et al. (2016) does **not** preserve the almost-sure convergence guarantee $Q_k \xrightarrow{\mathrm{a.s.}} Q^*$ of sampled every-visit episodic Retrace specified in [FRL-442](statement.md).

We construct an explicit $2$-state, $2$-action finite episodic MDP with deterministic integer rewards, discount $\gamma = \frac{18}{19} \in (0, 1)$, trace parameter $\lambda = 1 \in [0, 1]$, strictly greedy target policies $\pi_k$ (hence both increasingly greedy and greedy in the limit), strictly positive non-commuting behavior policies $\mu_k \in \{\mu_1, \mu_2\}$ satisfying $\|P^{\pi_k} P^{\pi_k \wedge \mu_k} - P^{\pi_k \wedge \mu_k} P^{\pi_k}\|_\infty \ge \frac{361}{1200} > 0$ for every episode $k$, uniform conditional expected visits $N_k(x) \ge \frac{1880}{1791} > 1$, i.i.d. $\operatorname{Geom}(\frac{1}{20})$ episode lengths (exact conditional second moment $780$), and predictable per-pair Robbins–Monro gains $\alpha_k(x) = \eta_k W_{m_k}(x)$ with $\eta_k = (k + k_0)^{-1}$. Starting from $Q_0 = \bar{Q} = (0, 0, 0, -10)^T$, which sits at distance $\|\bar{Q} - Q^*\|_\infty = \frac{590}{19} > 31$ from the unique optimal table $Q^* = (\frac{457}{19}, \frac{550}{19}, \frac{590}{19}, \frac{305}{19})^T$, the sampled Retrace iterates remain within the $\ell_\infty$-ball of radius $\frac{1}{100}$ around $\bar{Q}$ for all $k \ge 0$ and converge almost surely to $\bar{Q}$ on an event of probability at least $1 - \varepsilon$ (for any prescribed $\varepsilon \in (0, 1)$ via $k_0 \ge \lceil 10^{20}/\varepsilon \rceil$, and strictly exceeding $\frac{4}{5}$ at $k_0 = 10^{20}$). Consequently $\mathbb{P}(Q_k \to Q^*) \le \varepsilon < 1$.

Sections 1–4 (the full episodic probability space, exact trajectory law, every-visit Retrace recursion, all five hypotheses, exact rational $L D L^T$ coercivity, degree-$4$ polynomial Lyapunov drift, stopped-supermartingale trapping, Doob convergence, and main disproofs for $k_0 = 10^{20}$ and arbitrary $\varepsilon \in (0, 1)$) are completely formalized and machine-checked in [`Solution.lean`](Solution.lean); see [the correspondence audit](review/scope.md). Section 5 presents two written structural extensions (strict $\lambda < 1$ and the role of mode-dependent per-pair gains vs. mode-independent relative gains) beyond the formal certificate.

---

## 1. Exact Episodic Model and Hypotheses

Let $(\mathcal{S}, \mathcal{A}, P, r, \gamma)$ be a finite episodic Markov decision process with finite non-terminal state space $\mathcal{S}$, terminal absorbing state $\bot \notin \mathcal{S}$, finite action space $\mathcal{A}$, state-action space $\mathcal{X} := \mathcal{S} \times \mathcal{A}$, bounded rewards, discount factor $\gamma \in (0, 1)$, and trace parameter $\lambda \in [0, 1]$. Let $(\Omega_0, \mathcal{F}, (\mathcal{F}_k)_{k \ge 0}, \mathbb{P})$ be a filtered probability space such that before episode $k$, the table $Q_k \in \mathbb{R}^{\mathcal{X}}$, behavior policy $\mu_k$, target policy $\pi_k$, and nonnegative per-pair gains $\alpha_k(x) \ge 0$ ($x \in \mathcal{X}$) are $\mathcal{F}_k$-measurable.

In episode $k$, sample a trajectory $(S_{k,0}, A_{k,0}, R_{k,0}, S_{k,1}, \dots, S_{k,\tau_k - 1}, A_{k,\tau_k - 1}, R_{k,\tau_k - 1}, S_{k,\tau_k})$ under $\mu_k$ until termination $\tau_k := \inf\{t \ge 0 : S_{k,t} = \bot\}$. Define on sampled actions $c_{k,t} := \lambda \min\!\big(1, \pi_k(A_{k,t} \mid S_{k,t}) / \mu_k(A_{k,t} \mid S_{k,t})\big)$, accumulating traces
$$e_{k,-1}(x) := 0, \qquad e_{k,t}(x) := \gamma c_{k,t} e_{k,t-1}(x) + \mathbf{1}\{(S_{k,t}, A_{k,t}) = x\} \quad (0 \le t < \tau_k),$$
expected-target-policy TD errors with zero terminal bootstrap
$$\delta_{k,t}^{\pi_k}(Q_k) := R_{k,t} + \gamma \mathbf{1}\{S_{k,t+1} \neq \bot\} \sum_{a' \in \mathcal{A}} \pi_k(a' \mid S_{k,t+1}) Q_k(S_{k,t+1}, a') - Q_k(S_{k,t}, A_{k,t}),$$
and the every-visit sampled Retrace update
$$Q_{k+1}(x) := Q_k(x) + \alpha_k(x) \sum_{t=0}^{\tau_k - 1} e_{k,t}(x)\,\delta_{k,t}^{\pi_k}(Q_k) \qquad (x \in \mathcal{X}).$$

The hypotheses of FRL-442 (Munos et al., 2016, Theorem 3 with asymptotic commutation removed) are:
1. **Increasing greediness:** $T^{\pi_{k+1}} Q_{k+1} \ge T^{\pi_k} Q_{k+1}$ componentwise for all $k \ge 0$, where $(T^\pi Q)(s, a) := \mathbb{E}[R_t \mid S_t = s, A_t = a] + \gamma (P^\pi Q)(s, a)$ and $(P^u Q)(s, a) := \sum_{s' \in \mathcal{S}} P(s' \mid s, a) \sum_{a' \in \mathcal{A}} u(a' \mid s') Q(s', a')$.
2. **Greediness in the limit:** $\max_{s \in \mathcal{S}} \|\pi_k(\cdot \mid s) - \pi_k^g(\cdot \mid s)\|_1 \to 0$ as $k \to \infty$ for some sequence of greedy policies $\pi_k^g$ relative to $Q_k$.
3. **Uniform conditional visit lower bound:** There exists $\eta > 0$ such that for all $k \ge 0$ and $x \in \mathcal{X}$,
   $$N_k(x) := \mathbb{E}\!\left[\sum_{t=0}^{\tau_k - 1} \mathbf{1}\{(S_{k,t}, A_{k,t}) = x\} \;\middle|\; \mathcal{F}_k\right] \ge \eta \quad \text{a.s.}$$
4. **Uniformly bounded conditional second moments of episode lengths:** There exists $C < \infty$ such that $\mathbb{E}[\tau_k^2 \mid \mathcal{F}_k] \le C$ a.s. for all $k \ge 0$.
5. **Predictable per-pair Robbins–Monro gains:** Each $\alpha_k(x)$ is $\mathcal{F}_k$-measurable and nonnegative, and for every $x \in \mathcal{X}$,
   $$\sum_{k=0}^\infty \alpha_k(x)\,\mathbf{1}\{x \text{ visited in episode } k\} = \infty, \qquad \sum_{k=0}^\infty \alpha_k(x)^2\,\mathbf{1}\{x \text{ visited in episode } k\} < \infty \quad \text{a.s.}$$

---

## 2. Explicit Counterexample and Main Theorem

### 2.1 The Finite Episodic MDP

Define the $2$-state, $2$-action finite episodic MDP by:
- **States and actions:** $\mathcal{S} := \{0, 1\}$ (plus absorbing terminal state $\bot$), $\mathcal{A} := \{0, 1\}$, and ordered state-action space
  $$\mathcal{X} = \big(x_0, x_1, x_2, x_3\big) := \big((0, 0),\; (0, 1),\; (1, 0),\; (1, 1)\big),$$
  identifying $\mathbb{R}^{\mathcal{X}}$ with $\mathbb{R}^4$.
- **Parameters:** $\gamma := \frac{18}{19} \in (0, 1)$, $\lambda := 1 \in [0, 1]$, survival probability $p := \frac{19}{20}$, termination probability $q := 1 - p = \frac{1}{20}$, so $\gamma p = \frac{9}{10}$.
- **Initial state distribution:** Each episode starts at $S_{k,0} \sim \operatorname{Unif}(\{0, 1\})$, independently of $\mathcal{F}_k$.
- **Transition kernel:** From any non-terminal state-action pair, the episode survives with probability $p = \frac{19}{20}$ and terminates ($S_{t+1} = \bot$) with probability $q = \frac{1}{20}$. Conditional on survival, the next state is deterministic:
  $$P(0 \mid x_0) = \frac{19}{20}, \qquad P(1 \mid x_1) = \frac{19}{20}, \qquad P(0 \mid x_2) = \frac{19}{20}, \qquad P(0 \mid x_3) = \frac{19}{20},$$
  with all other non-terminal transition probabilities $0$.
- **Deterministic bounded rewards:** $r := (-2, 1, 5, -10)^T \in \mathbb{R}^4$.

### 2.2 Policies, Predictable Gains, and Initialization

Let $\mathcal{F}_0 := \{\varnothing, \Omega_0\}$ and $\mathcal{F}_{k+1} := \sigma(\mathcal{F}_k, \text{episode } k)$ for $k \ge 0$. Before episode $k$:
- **Target policy $\pi_k$ (exact greedy with deterministic tie-breaking):**
  $$\pi_k(0 \mid 0) := \mathbf{1}\{Q_k(x_0) \ge Q_k(x_1)\}, \qquad \pi_k(0 \mid 1) := \mathbf{1}\{Q_k(x_2) \ge Q_k(x_3)\},$$
  with $\pi_k(1 \mid s) := 1 - \pi_k(0 \mid s)$.
- **Mode indicator $m_k \in \{1, 2\}$:** $m_k := 1$ if $Q_k(x_0) \ge Q_k(x_1)$ and $m_k := 2$ if $Q_k(x_0) < Q_k(x_1)$.
- **Behavior policies $\mu_k := \mu_{m_k}$:**
  $$\mu_1(\cdot \mid 0) := \left(\frac{8}{9},\; \frac{1}{9}\right), \qquad \mu_2(\cdot \mid 0) := \left(\frac{1}{9},\; \frac{8}{9}\right), \qquad \mu_1(\cdot \mid 1) = \mu_2(\cdot \mid 1) := \left(\frac{5}{9},\; \frac{4}{9}\right).$$
- **Expected visit vectors $N_1, N_2 \in \mathbb{R}_{>0}^4$** (computed in Lemma 2):
  $$N_1 := \left(\frac{3120}{199},\; \frac{390}{199},\; \frac{2350}{1791},\; \frac{1880}{1791}\right)^T, \qquad N_2 := \left(\frac{195}{166},\; \frac{780}{83},\; \frac{7825}{1494},\; \frac{3130}{747}\right)^T.$$
- **Effective rate vectors $D_1, D_2 \in \mathbb{R}_{>0}^4$ and predictable weights $W_i(x) := D_i(x) / N_i(x)$:**
  $$D_1 := \left(\frac{8}{5},\; \frac{35}{3},\; \frac{145}{9},\; \frac{7}{12}\right)^T, \qquad D_2 := \big(6,\; 1,\; 5,\; 1\big)^T,$$
  $$W_1 = \left(\frac{199}{1950},\; \frac{1393}{234},\; \frac{5771}{470},\; \frac{4179}{7520}\right)^T, \qquad W_2 = \left(\frac{332}{65},\; \frac{83}{780},\; \frac{1494}{1565},\; \frac{747}{3130}\right)^T.$$
- **Predictable per-pair Robbins–Monro gains:** Fix an integer $k_0 \ge 10^{20}$ (more generally $k_0 \ge \lceil 10^{20}/\varepsilon \rceil$ for any $\varepsilon \in (0, 1)$) and define
  $$\eta_k := \frac{1}{k + k_0}, \qquad \alpha_k(x) := \eta_k\, W_{m_k}(x) \qquad (k \ge 0,\; x \in \mathcal{X}).$$
- **Initial table:** $Q_0 := \bar{Q} := (0, 0, 0, -10)^T$.

### 2.3 Main Theorem

**Theorem 1 (Disproof of FRL-442).** *For the finite episodic MDP, policies $(\pi_k, \mu_k)$, predictable per-pair gains $\alpha_k$, and initial table $Q_0 = \bar{Q}$ above:*
1. *All hypotheses (1)–(5) of FRL-442 hold globally, while asymptotic commutation fails uniformly:*
   $$\|P^{\pi_k} P^{\pi_k \wedge \mu_k} - P^{\pi_k \wedge \mu_k} P^{\pi_k}\|_\infty \ge \frac{361}{1200} > 0 \qquad (\forall k \ge 0).$$
2. *The unique optimal action-value function is*
   $$Q^* = \left(\frac{457}{19},\; \frac{550}{19},\; \frac{590}{19},\; \frac{305}{19}\right)^T,$$
   *so $\|\bar{Q} - Q^*\|_\infty = \frac{590}{19} > 31$.*
3. *For $k_0 = 10^{20}$ (respectively $k_0 \ge \lceil 10^{20}/\varepsilon \rceil$ for any $\varepsilon \in (0, 1)$), there exists an event $E \in \mathcal{F}$ with $\mathbb{P}(E) > \frac{4}{5}$ (respectively $\mathbb{P}(E) \ge 1 - \varepsilon$) on which*
   $$\|Q_k - \bar{Q}\|_\infty \le \frac{1}{100} \quad (\forall k \ge 0), \qquad \text{and} \qquad \lim_{k \to \infty} Q_k = \bar{Q} \quad \text{a.s. on } E.$$
   *In particular, $\|Q_k - Q^*\|_\infty > 31$ for all $k \ge 0$ on $E$, hence $\mathbb{P}(Q_k \to Q^*) < \frac{1}{5}$ (respectively $\le \varepsilon < 1$), so $Q_k$ does not converge almost surely to $Q^*$.*

---

## 3. Auxiliary Lemmas

### Lemma 1 (Optimal Action-Value Function $Q^*$ and Uniform Non-Commutation)

*The unique fixed point of the Bellman optimality operator $(T^* Q)(s, a) = r(s, a) + \gamma \sum_{s' \in \mathcal{S}} P(s' \mid s, a) \max_{a' \in \mathcal{A}} Q(s', a')$ is $Q^* = (\frac{457}{19}, \frac{550}{19}, \frac{590}{19}, \frac{305}{19})^T$. Moreover, for every deterministic policy $\pi$ and $\mu := \mu_1$ if $\pi(0 \mid 0) = 1$ else $\mu_2$,*
$$\|P^{\pi} P^{\pi \wedge \mu} - P^{\pi \wedge \mu} P^{\pi}\|_\infty \ge \frac{361}{1200}.$$

*Proof.* Since $T^*$ is a $\gamma p$-contraction ($\frac{9}{10}$-contraction) in $\|\cdot\|_\infty$, uniqueness follows from $T^* Q^* = Q^*$. Indeed, $V^*(0) = \frac{550}{19}$ and $V^*(1) = \frac{590}{19}$, so with $\gamma p = \frac{9}{10}$:
$$(T^* Q^*)(x_0) = -2 + \frac{495}{19} = \frac{457}{19}, \qquad (T^* Q^*)(x_1) = 1 + \frac{531}{19} = \frac{550}{19},$$
$$(T^* Q^*)(x_2) = 5 + \frac{495}{19} = \frac{590}{19}, \qquad (T^* Q^*)(x_3) = -10 + \frac{495}{19} = \frac{305}{19}.$$

For non-commutation, let $\pi$ select $a_0 \in \{0, 1\}$ at state $0$ and $a_1 \in \{0, 1\}$ at state $1$, with $q_0 := \mu(a_0 \mid 0) = \frac{8}{9}$ and $q_1 := \mu(a_1 \mid 1) \in \{\frac{5}{9}, \frac{4}{9}\}$. Because $\pi$ is deterministic, $(\pi \wedge \mu)(a \mid s) = q_s \pi(a \mid s)$. Along the unique two-step path $x_1 = (0, 1) \to (1, a_1) \to (0, a_0)$ under $\pi$,
$$(P^\pi P^{\pi \wedge \mu})_{x_1, (0, a_0)} = p \cdot (p q_0) = p^2 q_0, \qquad (P^{\pi \wedge \mu} P^\pi)_{x_1, (0, a_0)} = (p q_1) \cdot p = p^2 q_1,$$
whence $\|P^\pi P^{\pi \wedge \mu} - P^{\pi \wedge \mu} P^\pi\|_\infty \ge p^2 (q_0 - q_1) \ge (\frac{19}{20})^2(\frac{8}{9} - \frac{5}{9}) = \frac{361}{1200}$. $\square$

---

### Lemma 2 (Regularity, Episode-Length Moments, and Predictable Robbins–Monro Gains)

*The construction in Section 2 satisfies hypotheses (1)–(5) globally:*
1. *For all $k \ge 0$, $T^{\pi_{k+1}} Q_{k+1} \ge T^{\pi_k} Q_{k+1}$ componentwise and $\max_{s \in \mathcal{S}} \|\pi_k(\cdot \mid s) - \pi_k^g(\cdot \mid s)\|_1 = 0$ with $\pi_k^g := \pi_k$.*
2. *For all $k \ge 0$, $N_k = N_{m_k}$ a.s., with $N_k(x) \ge \frac{1880}{1791} > 1$ for all $x \in \mathcal{X}$.*
3. *Conditional on $\mathcal{F}_k$, $\tau_k \sim \operatorname{Geom}(\frac{1}{20})$ on $\{1, 2, \dots\}$, with exact conditional moments*
   $$\mathbb{E}[\tau_k \mid \mathcal{F}_k] = 20, \quad \mathbb{E}[\tau_k^2 \mid \mathcal{F}_k] = 780, \quad \mathbb{E}[\tau_k^3 \mid \mathcal{F}_k] = 45620, \quad \mathbb{E}[\tau_k^4 \mid \mathcal{F}_k] = 3557580.$$
4. *For every $k_0 \ge 2$, $\alpha_k(x)$ is $\mathcal{F}_k$-measurable, satisfies $\frac{1}{10}\eta_k \le \alpha_k(x) \le 13\eta_k$, $\sum_{k=0}^\infty \alpha_k(x)^2 \mathbf{1}\{x\text{ visited in }k\} < \infty$ everywhere, and $\sum_{k=0}^\infty \alpha_k(x) \mathbf{1}\{x\text{ visited in }k\} = \infty$ almost surely.*

*Proof.*
**(1)** Because $\pi_{k+1}(\cdot \mid s')$ places probability $1$ on a maximizer of $Q_{k+1}(s', \cdot)$, $(T^{\pi_{k+1}} Q_{k+1})(x) = (T^* Q_{k+1})(x) \ge (T^{\pi_k} Q_{k+1})(x)$ componentwise, and choosing $\pi_k^g := \pi_k$ makes the $\ell_1$-gap $0$ identically.

**(2)** Given $\mathcal{F}_k$, episode $k$ follows $\mu = \mu_{m_k}$ with non-terminal state transition matrix $P_\mu(0,0) = p\mu(0\mid 0)$, $P_\mu(0,1) = p\mu(1\mid 0)$, $P_\mu(1,0) = p$, $P_\mu(1,1) = 0$. The expected state-visit vector $n_\mu$ solves $(I - P_\mu^T) n_\mu = (\frac{1}{2}, \frac{1}{2})^T$, giving
$$n_\mu(0) = \frac{(1 + p)/2}{1 - p\mu(0 \mid 0) - p^2 \mu(1 \mid 0)}, \qquad n_\mu(1) = \frac{1}{2} + p\mu(1 \mid 0) n_\mu(0).$$
Evaluating for $\mu_1$ ($\mu_1(0\mid 0) = \frac{8}{9}$) yields $n_{\mu_1} = (\frac{3510}{199}, \frac{470}{199})^T$ and $N_1 = (\frac{3120}{199}, \frac{390}{199}, \frac{2350}{1791}, \frac{1880}{1791})^T$; evaluating for $\mu_2$ ($\mu_2(0\mid 0) = \frac{1}{9}$) yields $n_{\mu_2} = (\frac{1755}{166}, \frac{1565}{166})^T$ and $N_2 = (\frac{195}{166}, \frac{780}{83}, \frac{7825}{1494}, \frac{3130}{747})^T$. Every coordinate satisfies $N_i(x) \ge \frac{1880}{1791} > 1$.

**(3)** Since termination probability is $q = \frac{1}{20}$ at every non-terminal step regardless of state or action, $\mathbb{P}(\tau_k = n \mid \mathcal{F}_k) = (1 - q)^{n-1} q$ for $n \ge 1$. For every integer $j \ge 0$, $m_j := \sum_{n=1}^\infty n^j (1 - q)^{n-1} q < \infty$ by geometric decay ($1 - q = \frac{19}{20} < 1$). Shifting the index $n \mapsto n + 1$ yields $q\,m_j = q + (1 - q)\sum_{i=0}^{j-1} \binom{j}{i} m_i$ from $m_0 = 1$, which recursively evaluates to $(m_1, m_2, m_3, m_4) = (20, 780, 45620, 3557580)$.

**(4)** Direct rational comparison gives $\frac{1}{10} \le W_i(x) \le 13$ for all $i, x$ ($\min W = \frac{199}{1950} > \frac{1}{10}$, $\max W = \frac{5771}{470} < 13$). Since $m_k$ is $\mathcal{F}_k$-measurable, so is $\alpha_k(x) = \eta_k W_{m_k}(x)$, with $\frac{1}{10}\eta_k \le \alpha_k(x) \le 13\eta_k$. For $k_0 \ge 2$, the telescoping bound
$$\sum_{k=0}^\infty \eta_k^2 \le \sum_{k=0}^\infty \left(\frac{1}{k + k_0 - 1} - \frac{1}{k + k_0}\right) = \frac{1}{k_0 - 1}$$
implies $\sum_{k=0}^\infty \alpha_k(x)^2 \mathbf{1}\{x\text{ visited in }k\} \le \frac{169}{k_0 - 1} < \infty$ everywhere.

For divergence, fix $x = (s, a) \in \mathcal{X}$ and set $I_k := \mathbf{1}\{x\text{ visited in episode }k\}$ and $p_k := \mathbb{P}(I_k = 1 \mid \mathcal{F}_k)$. Already at $t = 0$, $p_k \ge \frac{1}{2}\mu_{m_k}(a \mid s) \ge \frac{1}{18}$. The martingale $M_n := \sum_{k=0}^{n-1} \alpha_k(x)(I_k - p_k)$ satisfies
$$\sup_{n \ge 0} \mathbb{E}[M_n^2] = \sum_{k=0}^\infty \mathbb{E}[\alpha_k(x)^2 (I_k - p_k)^2] \le \frac{169}{k_0 - 1} < \infty,$$
hence $\sup_{n \ge 0} \mathbb{E}[|M_n|] \le 1 + \frac{169}{k_0 - 1} < \infty$. By Doob's martingale convergence theorem, $M_n$ converges almost surely to a finite limit $M_\infty$. Because $\sum_{k=0}^{n-1} \alpha_k(x) p_k \ge \frac{1}{180} \sum_{k=0}^{n-1} (k + k_0)^{-1} \to \infty$, it follows that $\sum_{k=0}^{n-1} \alpha_k(x) I_k = M_n + \sum_{k=0}^{n-1} \alpha_k(x) p_k \to \infty$ almost surely. $\square$

---

### Lemma 3 (Exact Conditional Drift of Every-Visit Sampled Retrace)

*Let $\Delta_k^{\mathrm{ep}}(x) := \sum_{t=0}^{\tau_k - 1} e_{k,t}(x)\,\delta_{k,t}^{\pi_k}(Q_k)$ and $Z_k(x) := W_{m_k}(x)\,\Delta_k^{\mathrm{ep}}(x)$, so $Q_{k+1} = Q_k + \eta_k Z_k$. Then for every $k \ge 0$ and $x \in \mathcal{X}$, $\mathbb{E}[\|Q_k\|_\infty] < \infty$, $\Delta_k^{\mathrm{ep}}(x), Z_k(x) \in L^1(\mathbb{P})$, and*
$$\mathbb{E}\!\left[\Delta_k^{\mathrm{ep}}(x) \;\middle|\; \mathcal{F}_k\right] = N_k(x)\,\Big((I - \gamma \lambda P^{\pi_k \wedge \mu_k})^{-1}(T^{\pi_k} Q_k - Q_k)\Big)(x) \quad \text{a.s.}$$
*Whenever $Q_k(x_2) \ge Q_k(x_3)$ (so $\pi_k = \pi_{m_k}$ where $\pi_1(0) = 0, \pi_2(0) = 1$, and $\pi_1(1) = \pi_2(1) = 0$), writing $y_k := Q_k - \bar{Q}$,*
$$\mathbb{E}[Z_k \mid \mathcal{F}_k] = f_{m_k}(\bar{Q} + y_k) := \begin{cases} v_0 + J_1 y_k & \text{if } m_k = 1, \\ -v_0 + J_2 y_k & \text{if } m_k = 2, \end{cases}$$
*where $v_0 = (-16,\; -\frac{35}{6},\; -\frac{145}{3},\; -\frac{14}{3})^T$ and*
$$
J_1 = \begin{pmatrix}
-\frac{4}{5} & 0 & 0 & 0 \\[3pt]
\frac{35}{12} & -\frac{35}{3} & \frac{14}{3} & 0 \\[3pt]
\frac{145}{18} & 0 & -\frac{145}{9} & 0 \\[3pt]
\frac{7}{24} & 0 & 0 & -\frac{7}{12}
\end{pmatrix}, \qquad
J_2 = \begin{pmatrix}
-6 & 1 & \frac{16}{5} & 0 \\[3pt]
0 & -\frac{11}{12} & \frac{2}{3} & 0 \\[3pt]
0 & \frac{5}{6} & -\frac{7}{3} & 0 \\[3pt]
0 & \frac{1}{6} & \frac{8}{15} & -1
\end{pmatrix}.
$$

*Proof.* Unrolling $e_{k,t}(x)$ gives $e_{k,t}(x) = \sum_{s=0}^t \mathbf{1}\{(S_{k,s}, A_{k,s}) = x\}\prod_{j=s+1}^t (\gamma c_{k,j})$. Since $0 \le c_{k,j} \le 1$, $\|r\|_\infty = 10$, and $\gamma = \frac{18}{19}$, we have $|\delta_{k,t}^{\pi_k}(Q_k)| \le 10 + 2\|Q_k\|_\infty$ and $\sum_{x \in \mathcal{X}} e_{k,t}(x) \le \frac{1}{1-\gamma} = 19$, yielding the pathwise envelope $|\Delta_k^{\mathrm{ep}}(x)| \le 19(10 + 2\|Q_k\|_\infty)\tau_k$ and $\|Z_k\|_\infty \le 247(10 + 2\|Q_k\|_\infty)\tau_k$. Induction on $k$ using independence of $\tau_k$ from $\mathcal{F}_k$ and $\mathbb{E}[\tau_k] = 20$ proves $\mathbb{E}[\|Q_k\|_\infty] < \infty$ and $\Delta_k^{\mathrm{ep}}(x), Z_k(x) \in L^1(\mathbb{P})$ for every $k \ge 0$.

By the freezing lemma on the exogenous product space, $\mathbb{E}[Z_k(x) \mid \mathcal{F}_k]$ equals the single-episode integral at frozen $Q = Q_k$. Reindexing $t = s + d$ ($s, d \ge 0$) and applying dominated Fubini (justified by the summable $L^1$ bound $(10 + 2\|Q\|_\infty) p^s (\frac{9}{10})^d$), integrating out the geometric termination clock replaces $\delta_{k,s+d}^{\pi_k}(Q)$ by $p^{s+d} g(S_{s+d}, A_{s+d})$ where $g := T^{\pi_k} Q - Q$. Backward induction on $d \ge 0$ peeling off the action at step $s + d$ using $\mu(a'\mid s') \min(1, \pi(a'\mid s')/\mu(a'\mid s')) = \min(\pi(a'\mid s'), \mu(a'\mid s'))$ yields
$$\mathbb{E}[\Delta^{\mathrm{ep}}(Q)(x)] = \sum_{s=0}^\infty \sum_{d=0}^\infty \mathbb{P}(\tau > s,\, (S_s, A_s) = x)\,\Big((\gamma \lambda P^{\pi \wedge \mu})^d g\Big)(x) = N_\mu(x)\,\Big((I - \gamma\lambda P^{\pi \wedge \mu})^{-1} g\Big)(x).$$

When $Q_k(x_2) \ge Q_k(x_3)$, $\pi_k = \pi_{m_k}$. Let $B_i := I_4 - \gamma P^{\pi_i \wedge \mu_i}$ ($\lambda = 1$). Explicitly,
$$
B_1 = \begin{pmatrix}
\frac{1}{5} & 0 & 0 & 0 \\[2pt]
0 & 1 & -\frac{1}{2} & 0 \\[2pt]
-\frac{4}{5} & 0 & 1 & 0 \\[2pt]
-\frac{4}{5} & 0 & 0 & 1
\end{pmatrix}, \qquad
B_2 = \begin{pmatrix}
1 & -\frac{4}{5} & 0 & 0 \\[2pt]
0 & 1 & -\frac{1}{2} & 0 \\[2pt]
0 & -\frac{4}{5} & 1 & 0 \\[2pt]
0 & -\frac{4}{5} & 0 & 1
\end{pmatrix},
$$
with exact inverses
$$
B_1^{-1} = \begin{pmatrix}
5 & 0 & 0 & 0 \\[2pt]
2 & 1 & \frac{1}{2} & 0 \\[2pt]
4 & 0 & 1 & 0 \\[2pt]
4 & 0 & 0 & 1
\end{pmatrix}, \qquad
B_2^{-1} = \begin{pmatrix}
1 & \frac{4}{3} & \frac{2}{3} & 0 \\[2pt]
0 & \frac{5}{3} & \frac{5}{6} & 0 \\[2pt]
0 & \frac{4}{3} & \frac{5}{3} & 0 \\[2pt]
0 & \frac{4}{3} & \frac{2}{3} & 1
\end{pmatrix}.
$$
At $\bar{Q} = (0, 0, 0, -10)^T$, $P^{\pi_i}\bar{Q} = 0$, so $\delta_{\bar{Q}} := T^{\pi_i}\bar{Q} - \bar{Q} = (-2, 1, 5, 0)^T$ in both modes, yielding
$$u^{(1)} = B_1^{-1}\delta_{\bar{Q}} = \left(-10,\; -\frac{1}{2},\; -3,\; -8\right)^T, \qquad u^{(2)} = B_2^{-1}\delta_{\bar{Q}} = \left(\frac{8}{3},\; \frac{35}{6},\; \frac{29}{3},\; \frac{14}{3}\right)^T.$$
Because $W_i(x) N_i(x) = D_i(x)$, multiplying coordinatewise by $D_1$ and $D_2$ gives exact Filippov cancellation $f_1(\bar{Q}) = v_0$ and $f_2(\bar{Q}) = -v_0$, and multiplying $J_i = \operatorname{diag}(D_i) B_i^{-1} (\gamma P^{\pi_i} - I_4)$ produces $J_1$ and $J_2$. $\square$

---

### Lemma 4 (Smooth Degree-4 Polynomial Lyapunov Function with Strict Negative Drift)

*Define $t(y) := t_{\mathrm{row}} y := -\frac{6}{61}(y_0 - y_1)$, the tangential projection*
$$h(y) := \Pi_{3\times 4} y := \begin{pmatrix} -\frac{35}{61} & \frac{96}{61} & 0 & 0 \\[2pt] -\frac{290}{61} & \frac{290}{61} & 1 & 0 \\[2pt] -\frac{28}{61} & \frac{28}{61} & 0 & 1 \end{pmatrix} y \in \mathbb{R}^3,$$
*the embedding $E_3(h_1, h_2, h_3)^T := (h_1, h_1, h_2, h_3)^T$, the $3 \times 3$ matrices $A_i := \Pi_{3\times 4} J_i E_3$, $A_{\mathrm{slide}} := \frac{1}{2}(A_1 + A_2)$, $\Delta_A := \frac{1}{2}(A_1 - A_2)$, the corrected coordinate $\Phi(y) := h(y) - t(y)\,\Delta_A h(y)$, and the degree-$4$ polynomial Lyapunov function ($M := 10^4$):*
$$L(y) := \|\Phi(y)\|_2^2 + M\, t(y)^2 \qquad (y \in \mathbb{R}^4).$$
*Set $r_0 := 10^{-6}$ and $\Omega := \{y \in \mathbb{R}^4 : L(y) \le r_0\}$. Then for every $y \in \Omega$:*
1. $|t(y)| \le T_{\max} := 10^{-5}$, $\frac{1}{2}\|h(y)\|_2 \le \|\Phi(y)\|_2 \le \frac{3}{2}\|h(y)\|_2$, $\|h(y)\|_2 \le H_{\max} := \frac{1}{500}$, and $\|y\|_\infty \le \frac{149}{60000} < \frac{1}{100}$. *In particular, $Q = \bar{Q} + y$ satisfies $Q(x_2) \ge Q(x_3)$ and $\|Q - Q^*\|_\infty > 31$.*
2. *In both modes ($m = 1$ when $y_0 \ge y_1$, i.e. $t(y) \le 0$; $m = 2$ when $y_0 < y_1$, i.e. $t(y) > 0$),*
   $$\nabla L(y) \cdot f_m(\bar{Q} + y) \le -\|h(y)\|_2^2 - 10^4\,|t(y)| \le -\frac{4}{9}\,L(y) \le 0.$$

*Proof.* Observe $y = E_3 h(y) + t(y) v_0$. Direct rational multiplication gives
$$
A_{\mathrm{slide}} = \begin{pmatrix}
-\frac{725}{122} & \frac{200}{61} & 0 \\[3pt]
-\frac{2606}{549} & -\frac{2279}{549} & 0 \\[3pt]
-\frac{9637}{14640} & \frac{692}{915} & -\frac{19}{24}
\end{pmatrix}, \qquad
\Delta_A = \begin{pmatrix}
-\frac{899}{122} & \frac{248}{61} & 0 \\[3pt]
-\frac{13721}{549} & \frac{5614}{549} & 0 \\[3pt]
-\frac{39517}{14640} & \frac{1268}{915} & \frac{5}{24}
\end{pmatrix},
$$
together with $b_i := \Pi_{3\times 4} J_i v_0$, $c_i^T := t_{\mathrm{row}} J_i E_3$, $\kappa_i := t_{\mathrm{row}} J_i v_0$, and $K_i := \kappa_i \Delta_A + \Delta_A A_i$, satisfying the exact rational squared-norm bounds $\|\Delta_A\|_F \le 29$, $\|A_{\mathrm{slide}}\|_F \le 10$, $\|b_i\|_2 \le 514$, $\|c_i\|_2 \le 1$, $|\kappa_i| \le 22$, $\|K_i\|_F \le 684$, and $\|\Delta_A b_i\|_2 \le 4411$.

**Coercivity of $A_{\mathrm{slide}}$:** Setting $S := -(A_{\mathrm{slide}} + A_{\mathrm{slide}}^T) - \frac{7}{5} I_3$, exact rational expansion gives the $L D L^T$ sum-of-squares identity
$$h^T S h = \frac{3198}{305}\!\left(h_1 + \frac{155}{1107} h_2 + \frac{9637}{153504} h_3\right)^{\!2} + \frac{20349679}{3038715}\!\left(h_2 - \frac{41251317}{325594864} h_3\right)^{\!2} + \frac{70119265483}{2031711951360}\, h_3^2 \ge 0,$$
hence $2 h^T A_{\mathrm{slide}} h \le -\frac{7}{5}\|h\|_2^2$ for all $h \in \mathbb{R}^3$.

**Proof of (1):** On $\Omega$, $M t^2 \le r_0 = 10^{-6}$ gives $|t| \le 10^{-5}$, so $|t|\|\Delta_A\|_F \le \frac{29}{10^5} \le \frac{1}{2}$, implying $\frac{1}{2}\|h\|_2 \le \|\Phi\|_2 \le \frac{3}{2}\|h\|_2$. Since $\|\Phi\|_2 \le 10^{-3}$, $\|h\|_2 \le \frac{1}{500}$, and hence $\|y\|_\infty \le \|h\|_2 + |t|\|v_0\|_\infty \le \frac{1}{500} + \frac{145}{300000} = \frac{149}{60000} < \frac{1}{100}$. Thus $Q(x_2) - Q(x_3) > 9 > 0$ and $\|Q - Q^*\|_\infty \ge \frac{590}{19} - \frac{1}{100} > 31$.

**Proof of (2):** Put $s_1 = +1$, $s_2 = -1$. Along $f_i(\bar{Q} + y)$, $\dot{t}_i = s_i + c_i^T h + \kappa_i t$ and $\dot{h}_i = A_i h + t b_i$, so using $A_i - s_i \Delta_A = A_{\mathrm{slide}}$,
$$\dot{\Phi}_i = \dot{h}_i - \dot{t}_i \Delta_A h - t \Delta_A \dot{h}_i = A_{\mathrm{slide}} h + t b_i - (c_i^T h)\Delta_A h - t K_i h - t^2 \Delta_A b_i.$$
In both modes, $t s_i = -|t|$, so $2 M t s_i = -2 M |t|$. Grouping the sole $t$-free remainder term $-2(c_i^T h)(h^T \Delta_A h)$ with $2 h^T A_{\mathrm{slide}} h$ gives coefficient at most $-\frac{7}{5} + 2\cdot 1 \cdot 29 \cdot \frac{1}{500} = -\frac{321}{250} < -1$, while the ten remaining terms each carry at least one factor of $|t|$ and sum to strictly less than $55 |t| < 10^4 |t|$ on $\Omega$. Hence $\nabla L(y)\cdot f_m(\bar{Q}+y) \le -\|h\|_2^2 - 10^4 |t|$. Finally, on $\Omega$, $L(y) = \|\Phi\|_2^2 + M t^2 \le \frac{9}{4}\|h\|_2^2 + \frac{1}{10}|t| \le \frac{9}{4}(\|h\|_2^2 + 10^4 |t|)$, giving $-\|h\|_2^2 - 10^4 |t| \le -\frac{4}{9} L(y)$. $\square$

---

### Lemma 5 (Exact Increment Expansion and Conditional Fourth-Moment Bound)

1. *For every $y \in \Omega$ and $\Delta \in \mathbb{R}^4$, $L(y + \Delta) - L(y) = \nabla L(y)\cdot \Delta + R_2(y, \Delta)$, where*
   $$|R_2(y, \Delta)| \le 375\,\|\Delta\|_2^2 + 884\,\|\Delta\|_2^3 + 1156\,\|\Delta\|_2^4.$$
2. *Define the exit time $T := \inf\{k \ge 0 : L(y_k) \ge r_0\}$. On $\{T > k\}$, $\|Z_k\|_2 \le 8000\,\tau_k$ pathwise, hence*
   $$\mathbb{E}\!\left[\|Z_k\|_2^j \;\middle|\; \mathcal{F}_k\right] \le B_j \quad (j \in \{2, 3, 4\}) \quad \text{a.s. on } \{T > k\},$$
   *where $B_2 := 8000^2 \cdot 780$, $B_3 := 8000^3 \cdot 45620$, and $B_4 := 8000^4 \cdot 3557580$.*

*Proof.*
**(1)** Writing $\Delta_h := \Pi_{3\times 4}\Delta$ and $\Delta_t := t_{\mathrm{row}}\Delta$, we have $\Phi(y + \Delta) = \Phi(y) + U_1(y, \Delta) + U_2(\Delta)$ with $U_1 := \Delta_h - t\Delta_A \Delta_h - \Delta_t \Delta_A h$ and $U_2 := -\Delta_t \Delta_A \Delta_h$, yielding the exact polynomial identity
$$R_2(y, \Delta) = 2\Phi^T U_2 + \|U_1\|_2^2 + M\Delta_t^2 + 2 U_1^T U_2 + \|U_2\|_2^2.$$
Using $\|\Pi_{3\times 4}\|_F \le 8$ and $\|t_{\mathrm{row}}\|_2 \le \frac{1}{7}$, on $\Omega$ we have $\|U_1\|_2 \le (12 + \frac{29}{3500})\|\Delta\|_2 \le 13\|\Delta\|_2$ and $\|U_2\|_2 \le \frac{232}{7}\|\Delta\|_2^2 \le 34\|\Delta\|_2^2$. Applying Cauchy–Schwarz and $\|\Phi(y)\|_2 \le 10^{-3}$ gives $|R_2(y, \Delta)| \le (0.068 + 169 + \frac{10000}{49})\|\Delta\|_2^2 + 2\cdot 13 \cdot 34\|\Delta\|_2^3 + 34^2\|\Delta\|_2^4 \le 375\|\Delta\|_2^2 + 884\|\Delta\|_2^3 + 1156\|\Delta\|_2^4$.

**(2)** On $\{T > k\}$, $y_k \in \Omega$, so $\|Q_k\|_\infty \le 10 + \frac{1}{100} \le 11$, $|\delta_{k,t}^{\pi_k}(Q_k)| \le 10 + 22 = 32$, $\|e_{k,t}\|_2 \le \|e_{k,t}\|_1 \le 19$, and hence $\|\Delta_k^{\mathrm{ep}}\|_2 \le 19 \cdot 32\,\tau_k = 608\,\tau_k$. Multiplying by $\max W_i \le 13$ gives $\|Z_k\|_2 \le 7904\,\tau_k \le 8000\,\tau_k$, and Lemma 2(3) yields the conditional moment bounds $B_2, B_3, B_4$. $\square$

---

## 4. Proof of Theorem 1

Parts (1) and (2) follow from Lemmas 1 and 2. For part (3), set $y_k := Q_k - \bar{Q}$ (so $y_0 = 0$, $L(y_0) = 0 < r_0 = 10^{-6}$), let $T := \inf\{k \ge 0 : L(y_k) \ge r_0\}$, and define deterministic noise envelopes
$$\beta_k := 375 B_2 \eta_k^2 + 884 B_3 \eta_k^3 + 1156 B_4 \eta_k^4 \qquad (k \ge 0).$$

**Step 1 (One-step stopped supermartingale inequality).** By Lemma 5(1)–(2) and the uniform gradient bound $|\nabla L(y) \cdot \Delta| \le \|\Delta\|_2$ on $\Omega$, each increment $L(y_{(k+1)\wedge T}) - L(y_{k \wedge T})$ lies in $L^1(\mathbb{P})$, so $L(y_{n \wedge T}) \in L^1(\mathbb{P})$ for every $n \ge 0$. Taking conditional expectations given $\mathcal{F}_k$ and combining Lemmas 3, 4(2), and 5(1)–(2) gives
$$\mathbb{E}\!\left[L(y_{(k+1)\wedge T}) \;\middle|\; \mathcal{F}_k\right] \le L(y_{k \wedge T}) - \frac{4}{9}\,\eta_k L(y_k)\,\mathbf{1}\{T > k\} + \beta_k \qquad \text{a.s.} \tag{$\star$}$$

**Step 2 (Trapping probability via Markov's inequality).** Taking expectations in ($\star$) and summing from $k = 0$ to $n - 1$ gives
$$\mathbb{E}[L(y_{n \wedge T})] + \frac{4}{9}\sum_{k=0}^{n-1} \eta_k\,\mathbb{E}[L(y_k)\mathbf{1}\{T > k\}] \le \sum_{k=0}^{n-1} \beta_k \le \sum_{k=0}^\infty \beta_k \qquad (\forall n \ge 0).$$
By the telescoping bounds $\sum_{k=0}^\infty \eta_k^{j+1} \le (k_0 - 1)^{-j}$ ($j \in \{1, 2, 3\}$, $k_0 \ge 2$),
$$\frac{1}{r_0}\sum_{k=0}^\infty \beta_k \le \frac{1}{r_0}\left(\frac{375 B_2}{k_0 - 1} + \frac{884 B_3}{(k_0 - 1)^2} + \frac{1156 B_4}{(k_0 - 1)^3}\right).$$
For $k_0 = 10^{20}$, the right-hand side evaluates to $\approx 0.187200 < \frac{1}{5}$. For any $\varepsilon \in (0, 1)$, setting $k_0 := \lceil 10^{20}/\varepsilon \rceil$ gives $k_0 - 1 > (10^{20} - 1)/\varepsilon$, scaling every term by at least $\varepsilon$ and yielding $r_0^{-1} \sum_{k=0}^\infty \beta_k < \frac{1}{5}\varepsilon < \varepsilon$.

Since $\{T \le n\} = \{L(y_{n \wedge T}) \ge r_0\}$ and $L \ge 0$, Markov's inequality yields $\mathbb{P}(T \le n) \le r_0^{-1} \mathbb{E}[L(y_{n \wedge T})] \le r_0^{-1} \sum_{k=0}^\infty \beta_k$ for all $n \ge 0$. By monotone continuity from below on $\{T < \infty\} = \bigcup_{n=0}^\infty \{T \le n\}$, the measurable event $E := \{T = \infty\}$ satisfies $\mathbb{P}(E) \ge 1 - r_0^{-1} \sum_{k=0}^\infty \beta_k$ (hence $\mathbb{P}(E) > \frac{4}{5}$ for $k_0 = 10^{20}$, and $\mathbb{P}(E) \ge 1 - \varepsilon$ for $k_0 = \lceil 10^{20}/\varepsilon \rceil$). On $E$, $y_k \in \Omega$ for all $k \ge 0$, so $\|Q_k - \bar{Q}\|_\infty < \frac{1}{100}$ and $\|Q_k - Q^*\|_\infty > 31$ for all $k \ge 0$.

**Step 3 (Almost-sure convergence to $\bar{Q}$ on $E$).** Define $S_k := L(y_{k \wedge T}) + \sum_{j=k}^\infty \beta_j \ge 0$. By ($\star$), $(S_k, \mathcal{F}_k)_{k \ge 0}$ is a nonnegative supermartingale with uniformly bounded $L^1$ norm $\mathbb{E}[S_k] \le 2\sum_{j=0}^\infty \beta_j < \infty$. By Doob's supermartingale convergence theorem, $S_k$ converges a.s. to a finite limit $S_\infty \ge 0$; since $\sum_{j=k}^\infty \beta_j \to 0$, $L(y_{k \wedge T}) \to S_\infty$ a.s.

From the telescoping inequality above and monotone convergence, $\mathbb{E}\!\left[\sum_{k=0}^\infty \eta_k L(y_k)\mathbf{1}\{T = \infty\}\right] \le \frac{9}{4}\sum_{k=0}^\infty \beta_k < \infty$, so $\sum_{k=0}^\infty \eta_k L(y_k) < \infty$ a.s. on $E$. Since $\sum_{k=0}^\infty \eta_k = \infty$, we must have $S_\infty = 0$ a.s. on $E$, hence $L(y_k) \to 0$ a.s. on $E$. On $\Omega$, Lemma 4(1) gives $L(y_k) \ge \frac{1}{4}\|h(y_k)\|_2^2 + 10^4 t(y_k)^2$, forcing $h(y_k) \to 0$, $t(y_k) \to 0$, and $y_k = E_3 h(y_k) + t(y_k) v_0 \to 0$, i.e., $Q_k \to \bar{Q} \neq Q^*$ a.s. on $E$. $\blacksquare$

---

## 5. Structural Remarks (Written Extensions)

### Remark 1 (Strict $\lambda < 1$)

Although FRL-442 permits $\lambda \in [0, 1]$ (so $\lambda = 1$ settles the frozen question), the counterexample is not a boundary artifact of $\lambda = 1$. Replacing $(\gamma, \lambda) = (\frac{18}{19}, 1)$ with $(\gamma, \lambda) = (\frac{180}{181}, \frac{181}{190})$ preserves $\gamma \lambda p = \frac{9}{10}$, leaving $B_1^{-1}$, $B_2^{-1}$, $\bar{Q}$, and $f_1(\bar{Q}) = -f_2(\bar{Q}) = v_0$ unchanged, while the resulting symmetric sliding matrix $A_{\mathrm{slide}} + A_{\mathrm{slide}}^T$ retains strictly negative eigenvalues ($\approx -11.35, -5.88, -1.45$). Thus the same proof structure applies with updated rational constants for strict $\lambda < 1$.

### Remark 2 (Predictable Per-Pair Gains vs. Commutation)

Our construction exposes a sharp structural boundary governing spurious sliding equilibria in sampled Retrace:

1. **Mode-dependent predictable per-pair gains vs. commutation.** In the synchronous expected-operator ODE $\dot{Q} = (I - \gamma \lambda P^{\pi_k \wedge \mu_k})^{-1}(T^{\pi_k} Q - Q)$ (corresponding to scalar effective rates $\alpha_k(x) N_k(x) = \eta_k$), exact commutation of $P^{\pi_k}$ and $P^{\pi_k \wedge \mu_k}$ implies that the Bellman residual $d = T^* Q - Q$ obeys $\dot{d} = (M_k - I) d$, where $M_k := \gamma (I - \gamma\lambda P^{\pi_k \wedge \mu_k})^{-1}(P^{\pi_k} - \lambda P^{\pi_k \wedge \mu_k})$ is entrywise nonnegative with $\|M_k\|_\infty \le \gamma$, driving $Q \to Q^*$ globally. When predictable per-pair gains—explicitly permitted by FRL-442 and standard in asynchronous RL stochastic approximation—introduce a non-scalar mode-dependent diagonal scaling $D_k = \operatorname{diag}(\alpha_k(x) N_k(x))$ between $(\gamma P^{\pi_k} - I)$ and $(I - \gamma \lambda P^{\pi_k \wedge \mu_k})^{-1}$, that cancellation breaks. In fact, the same $2$-state sliding-mode trap can even be instantiated when $P^{\pi_k}$ and $P^{\pi_k \wedge \mu_k}$ commute identically (for example, choosing $\mu_1(0 \mid 0) = \mu_1(0 \mid 1)$ and $\mu_2(1 \mid 0) = \mu_2(0 \mid 1)$).
2. **Mode-independent relative gains preclude sliding equilibria (even without commutation).** Conversely, suppose $\alpha_k(x) = \eta_k w(x)$ for a fixed mode-independent positive vector $w \in \mathbb{R}_{>0}^{\mathcal{X}}$ (covering scalar gains $\alpha_k(x) = \eta_k$, proportional deterministic per-pair gains, and asymptotic visit-count gains $\alpha_k(x) = 1 / V_k(x)$). For *any* finite episodic MDP, *any* target policy $\pi$, and *any* behavior policy $\mu$ with $N_\mu = (I - (P^\mu)^T)^{-1}\nu_0 > 0$, setting $A := \gamma \lambda P^{\pi \wedge \mu}$ gives $A \mathbf{1} \le \gamma \lambda \mathbf{1}$ and $N_\mu^T A \le \gamma \lambda N_\mu^T$, whence AM–GM yields
   $$u^T \operatorname{diag}(N_\mu)(I - A) u \ge (1 - \gamma\lambda) \sum_{x \in \mathcal{X}} N_\mu(x) u_x^2 \qquad (\forall u \in \mathbb{R}^{\mathcal{X}}).$$
   Substituting $u := (I - A)^{-1} v$ proves $v^T \operatorname{diag}(N_\mu)(I - A)^{-1} v > 0$ for every $v \neq 0$. Hence at any $\bar{Q} \neq Q^*$ (with $v := T^* \bar{Q} - \bar{Q} \neq 0$), every convex combination of drifts across tied greedy policies $\pi_1, \dots, \pi_m$ satisfies
   $$v^T \operatorname{diag}(w)^{-1} \left(\sum_{i=1}^m \theta_i \operatorname{diag}(w)\operatorname{diag}(N_{\mu_i})(I - A_i)^{-1} v\right) = \sum_{i=1}^m \theta_i\, v^T \operatorname{diag}(N_{\mu_i})(I - A_i)^{-1} v > 0,$$
   so $0$ can never lie in the Filippov convex hull of drifts at $\bar{Q} \neq Q^*$. Whether scalar or mode-independent relative gains can nevertheless fail without commutation via a non-stationary limit cycle remains a distinct, narrower open question outside the frozen specification of FRL-442.
