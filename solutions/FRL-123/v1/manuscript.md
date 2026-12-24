# Non-Convergence of First-Visit Monte Carlo Control at High Discounts

**No.** We construct an explicit $3$-state finite Markov decision process $\mathcal{M}$ with finite state-dependent action sets ($21$ actions at $s$, $2$ at $g$, $1$ at $\perp$), uniformly bounded transition-dependent rewards (hence finite second moment), discount factor $\gamma = \frac{99}{100} \in [\frac{1}{2}, 1)$, fixed full-support state reset distribution $\mu_0 = (10^{-4},\, \frac{9998}{10000},\, 10^{-4})$, and exploration exponent $\theta = \frac{3}{5} \in (0, 1]$, for which Delattre and Fournier's first-visit Monte Carlo control algorithm (Algorithm 2), initialized at $Q_0 \equiv 0$, **fails to converge to the optimal value function with strictly positive probability**:
$$\Pr\!\left[\lim_{k\to\infty} \|V^{\pi_k} - V^*\|_\infty = 0\right] \;\le\; 1 - \frac{1}{2}\Pr(\mathcal{E}_{\mathrm{init}}) \;<\; 1.$$
In fact, on an event $\{\tau = \infty\}$ of strictly positive probability, the suboptimal policy $\pi_{\mathrm{wait}}$ (with value $V^{\pi_{\mathrm{wait}}}(g) = 5 \ll \frac{10000}{199} \approx 50.251 = V^*(g)$) is the greedy policy on an asymptotic density-$1$ set of episodes, while non-`wait` episodes occur at most $O(k^{1-\theta})$ times up to episode $k$, forcing $\limsup_{k\to\infty} \|V^{\pi_k} - V^*\|_\infty \ge \frac{9005}{199} > 45.25$.

The entire disproof—including the canonical infinite-product probability space, strong Markov first-visit identities, exact Bellman optimality and simulation bounds, open-loop finite-union no-tie coupling, self-contained Freedman martingale inequality, exact hitting-probability formulas, pathwise Case-4 matching injection, Abel summation of bad explorations, dyadic martingale concentration across $26$ stopped martingales, explicit finite-prefix reachability from $Q_0 \equiv 0$, and the deterministic stopping-time bootstrap closure—is machine-checked in standalone Lean 4.24.0 (`Solution.lean`, $11$ certified targets, standard axioms only); see [the correspondence audit](review/scope.md).

---

## 1. Exact Problem Statement and Algorithm Specification

We follow the frozen specification of FRL-123 (Revision 1, Edition 2026.9), drawn from Section 2.4 (immediately after Theorem 5, p. 7) of Sylvain Delattre and Nicolas Fournier, *Markov Decision Processes: On the Convergence of the Monte-Carlo First-Visit Algorithm* (`arXiv:2501.08800v2`, September 2025; *SIAM Journal on Control and Optimization*, Vol. 64, No. 3, pp. 1672–1697, 2026).

### 1.1. Model and First-Visit Monte Carlo Control (Algorithm 2)

Let $\mathcal{M} = (\mathcal{S}, (\mathcal{A}(x))_{x \in \mathcal{S}}, P, \mathcal{R}, \gamma)$ be a finite Markov decision process with finite nonempty state space $\mathcal{S}$, finite nonempty action set $\mathcal{A}(x)$ at each state $x \in \mathcal{S}$, transition kernel $P(\cdot \mid x, a)$ on $\mathcal{S}$, transition-dependent reward distributions $\mathcal{R}(x, a, y)$ on $\mathbb{R}$ with finite second moment, fixed full-support state reset distribution $\mu_0$ on $\mathcal{S}$ ($\mu_0(x) > 0$ for all $x \in \mathcal{S}$), discount factor $\gamma \in [\frac{1}{2}, 1)$, and exploration exponent $\theta \in (0, 1]$.

Initialize $N_0(x, a) := 0$ and $Q_0(x, a) := 0$ for every $x \in \mathcal{S}$ and $a \in \mathcal{A}(x)$. For each episode $k = 0, 1, 2, \dots$:

1. Define state visit counts $N_k(x) := \sum_{a \in \mathcal{A}(x)} N_k(x, a)$, exploration probabilities $\varepsilon_k(x) := (1 + N_k(x))^{-\theta}$, and greedy sets $M_k(x) := \arg\max_{a \in \mathcal{A}(x)} Q_k(x, a)$.
2. Define the stationary randomized rollout policy $\pi_k$ by
   $$\pi_k(a \mid x) \;:=\; \frac{\varepsilon_k(x)}{|\mathcal{A}(x)|} \;+\; \big(1 - \varepsilon_k(x)\big) \frac{\mathbf{1}\{a \in M_k(x)\}}{|M_k(x)|}.$$
3. Hold $\pi_k$ fixed throughout rollout $k + 1$: draw $S_0^{(k+1)} \sim \mu_0$, and inductively for $m = 0, 1, 2, \dots$, draw $A_m^{(k+1)} \sim \pi_k(\cdot \mid S_m^{(k+1)})$, $S_{m+1}^{(k+1)} \sim P(\cdot \mid S_m^{(k+1)}, A_m^{(k+1)})$, and $R_m^{(k+1)} \sim \mathcal{R}(S_m^{(k+1)}, A_m^{(k+1)}, S_{m+1}^{(k+1)})$ conditionally independently given the past. Equivalently (and identically in law), at each step $m \ge 0$, draw an independent exploration coin $U_m^{(k+1)} \sim \mathrm{Bern}(\varepsilon_k(S_m^{(k+1)}))$; if $U_m^{(k+1)} = 1$, choose $A_m^{(k+1)} \sim \mathrm{Unif}(\mathcal{A}(S_m^{(k+1)}))$, and if $U_m^{(k+1)} = 0$, choose $A_m^{(k+1)} \sim \mathrm{Unif}(M_k(S_m^{(k+1)}))$.
4. For each pair $(x, a)$, let $\sigma_{k+1}(x, a) := \inf\{m \ge 0 : (S_m^{(k+1)}, A_m^{(k+1)}) = (x, a)\}$, $I_{k+1}(x, a) := \mathbf{1}\{\sigma_{k+1}(x, a) < \infty\}$, and on $\{I_{k+1}(x, a) = 1\}$ form the complete infinite-horizon discounted return from the first visit:
   $$G_{k+1}(x, a) \;:=\; \sum_{m = \sigma_{k+1}(x, a)}^{\infty} \gamma^{m - \sigma_{k+1}(x, a)} R_m^{(k+1)}.$$
5. Update visit counts and empirical averages:
   $$N_{k+1}(x, a) \;:=\; N_k(x, a) + I_{k+1}(x, a), \qquad Q_{k+1}(x, a) \;:=\; \begin{cases} \dfrac{N_k(x, a) Q_k(x, a) + I_{k+1}(x, a) G_{k+1}(x, a)}{N_{k+1}(x, a)} & \text{if } N_{k+1}(x, a) \ge 1,\\[6pt] 0 & \text{if } N_{k+1}(x, a) = 0. \end{cases}$$

Let $\mathcal{F}_k := \sigma\!\big((S_m^{(t)}, U_m^{(t)}, A_m^{(t)}, R_m^{(t)})_{1 \le t \le k,\, m \ge 0}\big)$ (with $\mathcal{F}_0$ trivial), so $N_k, Q_k, M_k, \pi_k$ are $\mathcal{F}_k$-measurable while the auxiliary exploration coins $U_m^{(k+1)}$ are $\mathcal{F}_{k+1}$-measurable. Because rollout $k+1$'s full tuple is conditionally independent of $\mathcal{F}_k$ given $(N_k, Q_k)$, all conditional expectations given $\mathcal{F}_k$ agree with those under the trajectory filtration. For any stationary policy $\pi$, let $V^\pi(x) := \mathbb{E}^\pi\big[\sum_{m=0}^\infty \gamma^m R_m \mid S_0 = x\big]$, $Q^\pi(x, a) := \mathbb{E}^\pi\big[\sum_{m=0}^\infty \gamma^m R_m \mid S_0 = x, A_0 = a\big]$, and $V^*(x) := \max_\pi V^\pi(x)$.

### 1.2. Target Conjecture and Main Resolution

The conjecture of FRL-123 asks whether, for every finite MDP, full-support reset law $\mu_0$, discount $\gamma \in [\frac{1}{2}, 1)$, and exploration exponent $\theta \in (0, 1]$,
$$\Pr\!\left[\lim_{k\to\infty} \|V^{\pi_k} - V^*\|_\infty = 0\right] \;=\; 1.$$

**Theorem 1 (Disproof of FRL-123).** *For the explicit $3$-state MDP $\mathcal{M}$, full-support reset law $\mu_0$, discount $\gamma = \frac{99}{100} \in [\frac{1}{2}, 1)$, and exploration exponent $\theta = \frac{3}{5} \in (0, 1]$ defined in Section 2.1, Algorithm 2 initialized at $Q_0 \equiv 0$ satisfies*
$$\Pr\!\left[\lim_{k\to\infty} \|V^{\pi_k} - V^*\|_\infty = 0\right] \;\le\; 1 - \frac{1}{2}\Pr(\mathcal{E}_{\mathrm{init}}) \;<\; 1,$$
*where $\mathcal{E}_{\mathrm{init}}$ is the trapping-basin event at $k_0 = 10^{55}$ (Section 5.3), proved to satisfy $\Pr(\mathcal{E}_{\mathrm{init}}) > 0$ in Lemma 10. Moreover, on the trapping event $\{\tau = \infty\}$ (of probability $\ge \frac{1}{2}\Pr(\mathcal{E}_{\mathrm{init}}) > 0$), the suboptimal policy $\pi_{\mathrm{wait}}$ is greedy on a set of episodes of asymptotic density $1$, and $\limsup_{k\to\infty} \|V^{\pi_k} - V^*\|_\infty \ge \frac{9005}{199} > 45.25$.*

---

## 2. Explicit $3$-State Counterexample MDP and Mechanism

### 2.1. Definition of $\mathcal{M}$

Fix the exact rational parameters:
$$\gamma := \frac{99}{100}, \quad q := \frac{999}{1000}, \quad K := 20, \quad r_g := 1, \quad r_e := 5, \quad r_0 := -35, \quad \eta := \frac{1}{1000},$$
$$\theta := \frac{3}{5}, \qquad \mu_0(s) = \mu_s := \frac{1}{10000}, \quad \mu_0(g) = \mu_g := \frac{9998}{10000}, \quad \mu_0(\perp) = \mu_\perp := \frac{1}{10000}.$$
Define the finite MDP $\mathcal{M}$ as follows:

- **State space:** $\mathcal{S} := \{s, g, \perp\}$ ($3$ states).
- **Action spaces:** $\mathcal{A}(s) := \{0, 1, \dots, K\}$ ($21$ actions), $\mathcal{A}(g) := \{0, 1\}$ ($2$ actions), $\mathcal{A}(\perp) := \{0\}$ ($1$ action).
- **Transitions and reward laws** (uniformly bounded, hence finite second moment):
  - $(s, 0)$ (`opt`): transitions to $g$ with probability $1$; deterministic reward $0$.
  - $(s, j)$ for each $j \in \{1, \dots, K\}$ (`sub`): transitions to $g$ with probability $q$ and to $\perp$ with probability $1 - q$; reward distributed as $r_0 + \xi$ where $\xi \sim \mathrm{Unif}[-\eta, \eta]$.
  - $(g, 0)$ (`cyc`): transitions to $s$ with probability $1$; reward distributed as $r_g + \xi'$ where $\xi' \sim \mathrm{Unif}[-\eta, \eta]$.
  - $(g, 1)$ (`exit`): transitions to $\perp$ with probability $1$; deterministic reward $r_e$.
  - $(\perp, 0)$: transitions to $\perp$ with probability $1$; deterministic reward $0$.

Under every full-support policy $\pi_k$, $\perp$ is absorbing and reachable from both $s$ and $g$, so every rollout hits $\perp$ in finite time almost surely, and every infinite discounted return is an absolutely convergent series uniformly bounded in magnitude by
$$R_{\max} \;:=\; \max\big(|r_0| + \eta,\, r_g + \eta,\, r_e\big) \;=\; \frac{35001}{1000}, \qquad B_{\max} \;:=\; \frac{R_{\max}}{1 - \gamma} \;=\; \frac{35001}{10} \;=\; 3500.1.$$
Moreover, whenever $N_k(g, 1) \ge 1$, every visit to $(g, 1)$ absorbs immediately at $\perp$ with deterministic return $r_e = 5$, so $Q_k(g, 1) = r_e$ identically.

**Remark on non-negative $[0, 1]$ rewards.** The negative reward $r_0 = -35$ is purely a notational convenience so that $V(\perp) = 0$. Adding $+36$ to every transition reward (including $(\perp, 0) \to \perp$) and dividing by $42$ maps all rewards into $[0.02, 0.98] \subset [0, 1]$. Once every state-action pair has been visited at least once (completed in the first $K + 2 = 22$ rollouts of Lemma 10 with strictly positive probability regardless of $Q$), every $Q_k(x, a)$ shifts by the identical affine map $q \mapsto \frac{1}{42}(q + \frac{36}{1-\gamma})$, leaving all greedy sets $M_k(x)$ and policies $\pi_k$ identically unchanged.

### 2.2. Structural Mechanism: Asynchronous Exploration and Burst–Crash Trapping

Because $\varepsilon_k(x) > 0$ at every state, an irreducible MDP would satisfy $N_k(x, a) = k$ identically and reduce to uniform synchronous optimistic policy iteration (convergent by Tsitsiklis 2002). Transient states $\{s, g\}$ above an absorbing state $\perp$ unlock a self-reinforcing **burst–crash feedback loop** driven by **asynchronous per-state exploration rates** $\varepsilon_k(s) \gg \varepsilon_k(g)$:

1. **Waiting phase (`wait`, greedy policy $(0, 1)$):** State $s$ routes to $g$ and $g$ exits immediately to $\perp$. Since $\mu_s = 10^{-4} \ll 0.9998 = \mu_g$, the counts grow linearly as $N_k(s) \approx \mu_s k$ and $N_k(g) \approx h_{sg} k$ (where $h_{sg} := \mu_s + \mu_g = 0.9999$), maintaining a large exploration-rate ratio $\kappa_k := \varepsilon_k(s)/\varepsilon_k(g) \approx (h_{sg}/\mu_s)^\theta \approx 251 \gg 1$. Non-greedy pairs $(g, 0)$ and $(s, j)$ are sampled only via rare explorations at rate $\Theta(k^{-\theta})$, so their counts stay $O(k^{1-\theta})$. Rare visits to $(g, 0)$ slowly pull $Q_k(g, 0)$ upward toward $Q^{\mathrm{wait}}(g, 0) = 5.9005 > r_e$, while rare visits to $(s, j)$ pull $Q_k(s, j)$ downward toward $-30.055$.
2. **Optimal burst (`opt`, greedy policy $(0, 0)$):** Once $Q_k(g, 0)$ crosses $r_e = 5$, the greedy policy switches to $\pi^* = (0, 0)$, whose deterministic transition graph is the closed cycle $s \leftrightarrow g$. Because $\varepsilon_k(s) \gg \varepsilon_k(g)$ ($\kappa_k \gg 1$), before exiting at $g$ (rate $\varepsilon_k(g)/2$), each `opt` rollout cycles roughly $\Theta(\kappa_k)$ times through $s$, **visiting every single one of the $K = 20$ suboptimal actions $(s, 1), \dots, (s, K)$ with probability $p^{\pi_k}(s, j) \ge 0.9375$**! Because $Q^*(s, j) = r_0 + \gamma q V^*(g) \approx 14.70 > 4.95 = \gamma r_e \approx Q_k(s, 0)$, all $20$ suboptimal actions climb together toward $Q_k(s, 0)$ at total aggregate rate $\approx 20 \cdot 0.9375 \cdot 9.75 \approx 183$ per episode while $(g, 0)$ climbs at rate $\approx 45.25$.
3. **Crash phase (`crash`, greedy policy $(j_0, 0)$):** Once one suboptimal action $j_0$ overtakes $Q_k(s, 0)$, the greedy policy switches to $(j_0, 0)$. Now $s \xrightarrow{j_0} q g + (1-q)\perp$ absorbs in expected time $\sim \frac{2}{1-q} = 2000$: **only the single active action $j_0$** receives the $-1628.87$ crash return (the remaining $K - 1 = 19$ suboptimal actions have visit probability $O(k^{-\theta})$), while $(g, 0)$ suffers $-1611.58 \ll r_e$. Thus one crash episode plunges $W_k = N_k(g, 0)(Q_k(g, 0) - r_e)$ deep below $0$ while subtracting only $1/K$ of the collective suboptimal mass $Y_k = \sum_{j=1}^K N_k(s, j)(Q_k(s, j) - \gamma r_e)$.
4. **Master linear supermartingale:** Combining $W_k$ and $Y_k$ into $H_k := 2 W_k - Y_k$ produces a strictly negative $\Theta(1)$ drift in both `opt` ($\le -92.3$) and `crash` ($\le -1599.2$), while any residual excursion into Case 4 (`sub, exit`, policy $(j_0, 1)$) is matched pathwise against preceding `crash` episodes at cost $\le 799.02\, T_k^{\mathrm{cr}}$, leaving net crash drift $\le -800.16 < 0$. Only `wait` yields positive drift $O(k^{-\theta})$, integrating to $O(k^{1-\theta})$ and confining total non-`wait` episodes below $C_T k^{1-\theta} = o(k)$ forever.

---

## 3. Preliminary Deterministic and Probabilistic Lemmas

Throughout, define the exact rational shorthands:
$$h_{sg} := \mu_s + \mu_g = \frac{9999}{10000}, \qquad h_g^{\mathrm{cr}} := \mu_g + q \mu_s = \frac{9998999}{10000000}, \qquad q_s^* := \gamma r_e = \frac{99}{20} = 4.95.$$

### Lemma 1 (Exact Policy Values, Pathwise Superharmonic Upper Bound, and `opt` Prefix Length)

1. For the deterministic policies $\pi^* = (0, 0)$, $\pi_{\mathrm{wait}} = (0, 1)$, and $\pi_{\mathrm{cr}, j_0} = (j_0, 0)$ ($1 \le j_0 \le K$), the exact value and $Q$-functions are:
   $$V^*(g) = \frac{r_g}{1 - \gamma^2} = \frac{10000}{199} \approx 50.251256, \qquad V^*(s) = \gamma V^*(g) = \frac{9900}{199} \approx 49.748744,$$
   $$Q^*(s, j) = r_0 + \gamma q V^*(g) = \frac{29251}{1990} \approx 14.698995 \quad (1 \le j \le K),$$
   $$V^{\pi_{\mathrm{wait}}}(g) = r_e = 5, \qquad V^{\pi_{\mathrm{wait}}}(s) = \gamma r_e = q_s^* = \frac{99}{20} = 4.95,$$
   $$Q^{\pi_{\mathrm{wait}}}(g, 0) = r_g + \gamma^2 r_e = \frac{11801}{2000} = 5.9005, \qquad Q^{\pi_{\mathrm{wait}}}(s, j) = r_0 + \gamma q r_e = -\frac{601099}{20000} = -30.05495,$$
   $$V^{\mathrm{cr}}(s) = \frac{r_0 + \gamma q r_g}{1 - \gamma^2 q} = -\frac{340109900}{208801} \approx -1628.871030, \qquad V^{\mathrm{cr}}(g) = \frac{r_g + \gamma r_0}{1 - \gamma^2 q} = -\frac{336500000}{208801} \approx -1611.582320,$$
   with $V(\perp) = 0$, $Q^{\mathrm{cr}, j_0}(s, j) = V^{\mathrm{cr}}(s)$ for all $1 \le j \le K$, and $Q^{\mathrm{cr}, j_0}(g, 0) = V^{\mathrm{cr}}(g)$. For every stationary stochastic policy $\pi$, $V^\pi(x) \le V^*(x)$ at every $x \in \mathcal{S}$, so $\pi^* = (0, 0)$ is the unique optimal deterministic policy, and $V^*(g) - V^{\pi_{\mathrm{wait}}}(g) = \frac{9005}{199} \approx 45.251256$.
2. **Pathwise superharmonic upper bound:** Define $V_{\max}(g) := \frac{r_g + \eta}{1 - \gamma^2} = \frac{10010}{199} \approx 50.301508$. Along every realization of any rollout $(S_m, A_m, R_m)_{m \ge 0}$ with valid transitions and step noises in $[-\eta, \eta]$,
   $$G(g, a) \le V_{\max}(g), \qquad G(s, 0) \le \gamma V_{\max}(g), \qquad G(s, j) \le r_0 + \eta + \gamma V_{\max}(g) \quad (1 \le j \le K),$$
   and $|G(x, a)| \le B_{\max} = \frac{35001}{10}$ for every $(x, a)$.
3. **Exploration-free `opt` prefix length:** Setting $L := 440 = 2 \cdot 220$, if a rollout starts at $s$ or $g$ and takes no exploration step ($U_m = 0$) during steps $m = 0, 1, \dots, L - 1$ while following $\pi_k$ with $M_k(s) = \{0\}$ and $M_k(g) = \{0\}$, then deterministically
   $$G_{k+1}(g, 0) > r_e + 1 = 6 \qquad \text{and} \qquad G_{k+1}(s, 0) > q_s^* + 1 = 5.95.$$

**Proof.**
(1) Solving the $2$-state linear Bellman equations on $\{s, g\}$ (with $V(\perp) = 0$) yields every displayed rational expression directly. Checking $r(x, a) + \gamma \sum_y P(y \mid x, a) V^*(y) \le V^*(x)$ across all $(x, a)$ gives $T^\pi V^* \le V^*$ for every stochastic policy $\pi$; by $\gamma$-contraction of $T^\pi$, $V^\pi \le V^*$ everywhere.
(2) Define $v(g) := V_{\max}(g)$, $v(s) := \gamma V_{\max}(g)$, $v(\perp) := 0$. Checking all six transition classes with noise $\le \eta$:
- $(s, 0, g)$: $0 + \gamma V_{\max}(g) = v(s)$;
- $(s, j, g)$: $r_0 + \eta + \gamma V_{\max}(g) < \gamma V_{\max}(g) = v(s)$ since $r_0 + \eta = -34.999 < 0$;
- $(s, j, \perp)$: $r_0 + \eta < 0 < v(s)$;
- $(g, 0, s)$: $1 + \eta + \gamma^2 V_{\max}(g) = V_{\max}(g) = v(g)$;
- $(g, 1, \perp)$: $r_e = 5 < V_{\max}(g) = v(g)$;
- $(\perp, 0, \perp)$: $0 = v(\perp)$.

Thus $R_m \le v(S_m) - \gamma v(S_{m+1})$ at every step $m \ge 0$. Multiplying by $\gamma^m$, telescoping from $0$ to $T - 1$, and sending $T \to \infty$ (using $v \ge 0$ and $\gamma^T v(S_T) \to 0$) gives $\sum_{m=0}^\infty \gamma^m R_m \le v(S_0)$. Isolating step $0$ for $(s, j)$ yields $G(s, j) \le r_0 + \eta + \gamma V_{\max}(g)$.
(3) Under $U_m = 0$ for $0 \le m < 440$: starting from $g$ executes $220$ complete $g \to s$ cycles (each earning $\ge 1 - \eta$ at even steps) with tail $\ge -\gamma^{440} B_{\max}$, so $G_{k+1}(g, 0) \ge (1 - \eta)\frac{1 - \gamma^{440}}{1 - \gamma^2} - \gamma^{440} B_{\max} \approx 7.5675 > 6$, while the first visit to $(s, 0)$ at step $1$ precedes $219$ complete cycles, giving $G_{k+1}(s, 0) \ge \gamma\big((1 - \eta)\frac{1 - \gamma^{438}}{1 - \gamma^2} - \gamma^{438} B_{\max}\big) \approx 6.6349 > 5.95$. Starting from $s$ hits $(g, 0)$ at step $1$, followed by $219$ complete cycles, giving $G_{k+1}(g, 0) \ge (1 - \eta)\frac{1 - \gamma^{438}}{1 - \gamma^2} - \gamma^{438} B_{\max} \approx 6.7019 > 6$ and $G_{k+1}(s, 0) = \gamma G_{k+1}(g, 0) \ge 6.6349 > 5.95$. $\blacksquare$

---

### Lemma 2 (Simulation Lemma — Perturbation of $V^\pi$ and $Q^\pi$)

For any stationary policy $\pi$ and deterministic policy $\pi_{\mathrm{gr}}$ on $\mathcal{M}$, letting $\varepsilon_{\max} := \max_{x \in \{s, g\}} \big(1 - \pi(\pi_{\mathrm{gr}}(x) \mid x)\big)$,
$$\|V^\pi - V^{\pi_{\mathrm{gr}}}\|_\infty \;\le\; \frac{2 B_{\max}}{1 - \gamma}\,\varepsilon_{\max}, \qquad \|Q^\pi - Q^{\pi_{\mathrm{gr}}}\|_\infty \;\le\; C_{\mathrm{sim}}\,\varepsilon_{\max}, \qquad C_{\mathrm{sim}} := \frac{2 \gamma B_{\max}}{1 - \gamma} = \frac{3465099}{5} = 693019.8.$$

**Proof.** The Bellman operator $(T^\pi v)(x) = \sum_a \pi(a \mid x)\big(\bar r(x, a) + \gamma \sum_y P(y \mid x, a) v(y)\big)$ is a $\gamma$-contraction in $\|\cdot\|_\infty$ with unique fixed point $V^\pi$. Since $V^\pi = T^\pi V^\pi$ and $V^{\pi_{\mathrm{gr}}} = T^{\pi_{\mathrm{gr}}} V^{\pi_{\mathrm{gr}}}$,
$$\|V^\pi - V^{\pi_{\mathrm{gr}}}\|_\infty \;\le\; \gamma \|V^\pi - V^{\pi_{\mathrm{gr}}}\|_\infty + \|T^\pi V^{\pi_{\mathrm{gr}}} - T^{\pi_{\mathrm{gr}}} V^{\pi_{\mathrm{gr}}}\|_\infty.$$
At each $x \in \mathcal{S}$, setting $a^* = \pi_{\mathrm{gr}}(x)$ and noting $1 - \pi(0 \mid \perp) = 0 \le \varepsilon_{\max}$ and $\|Q^{\pi_{\mathrm{gr}}}\|_\infty \le B_{\max}$,
$$\big|(T^\pi V^{\pi_{\mathrm{gr}}})(x) - (T^{\pi_{\mathrm{gr}}} V^{\pi_{\mathrm{gr}}})(x)\big| \;=\; \left|\sum_{a \neq a^*} \pi(a \mid x)\big(Q^{\pi_{\mathrm{gr}}}(x, a) - Q^{\pi_{\mathrm{gr}}}(x, a^*)\big)\right| \;\le\; 2 B_{\max}\,\varepsilon_{\max}.$$
Rearranging gives $\|V^\pi - V^{\pi_{\mathrm{gr}}}\|_\infty \le \frac{2 B_{\max}}{1 - \gamma}\,\varepsilon_{\max}$, and $|Q^\pi(x, a) - Q^{\pi_{\mathrm{gr}}}(x, a)| \le \gamma \|V^\pi - V^{\pi_{\mathrm{gr}}}\|_\infty$. $\blacksquare$

---

### Lemma 3 (Almost-Sure Absence of Ties)

For every $k \ge 1$, define the event
$$E_k \;:=\; \Big\{N_k(s, 0) > \max_{1 \le j \le K} N_k(s, j) \ge 1,\;\; N_k(g, 0) \ge 1,\;\; N_k(g, 1) \ge 1\Big\}.$$
Let $\mathcal{G}_{\mathrm{notie}}$ be the event that for every $k \ge 1$ on which $E_k$ holds, all action values at $s$ are pairwise distinct and both action values at $g$ are distinct (in particular, $M_k(s)$ and $M_k(g)$ are singletons and $Q_k(g, 0) \neq r_e$). Then $\Pr(\mathcal{G}_{\mathrm{notie}}^c) = 0$.

**Proof.** Fix $k \ge 1$. Realize the process on the canonical infinite-product space supporting, for every episode $t \in \{1, \dots, k\}$ and step $m \ge 0$, independent initial states $S_0^{(t)} \sim \mu_0$, exploration/action/transition uniforms $\mathcal{U}^{(t)}$, and i.i.d. reward noises $\xi_m^{(t)} \sim \mathrm{Unif}[-\eta, \eta]$ independent of $(S_0^{(t)}, \mathcal{U}^{(t)})_{t=1}^k$.

Let $\mathfrak{M}_k := \big((2^{\mathcal{A}(s)} \setminus \{\emptyset\}) \times (2^{\mathcal{A}(g)} \setminus \{\emptyset\})\big)^k$ be the **finite** set of deterministic greedy-set sequences $\mathbf{m} = (M_0^{\mathrm{det}}, \dots, M_{k-1}^{\mathrm{det}})$. For each fixed $\mathbf{m} \in \mathfrak{M}_k$, define the coupled **open-loop process** $\tilde{\mathcal{P}}^{(\mathbf{m})}$ driven by the identical random seeds $(S_0^{(t)}, \mathcal{U}^{(t)}, \xi^{(t)})_{t=1}^k$, except that episode $t$ uses the fixed set $M_{t-1}^{\mathrm{det}}$ (with open-loop counts $\tilde N_{t-1}^{(\mathbf{m})}$) to form $\tilde\pi_{t-1}^{(\mathbf{m})}$.

1. **Exact coupling:** On $\mathcal{E}(\mathbf{m}) := \{(M_0, \dots, M_{k-1}) = \mathbf{m}\}$, induction on $t = 1, \dots, k$ shows that the true process and $\tilde{\mathcal{P}}^{(\mathbf{m})}$ share identical trajectories, counts, and $Q$-tables. Hence for any distinct pair $(a_1, a_2)$ at $x \in \{s, g\}$,
   $$\Pr\big(E_k \cap \{Q_k(x, a_1) = Q_k(x, a_2)\}\big) \;\le\; \sum_{\mathbf{m} \in \mathfrak{M}_k} \Pr\big(\tilde E_k^{(\mathbf{m})} \cap \{\tilde Q_k^{(\mathbf{m})}(x, a_1) = \tilde Q_k^{(\mathbf{m})}(x, a_2)\}\big).$$
2. **Independence and nonzero noise coefficient:** Because $\tilde{\mathcal{P}}^{(\mathbf{m})}$ never reads $\xi$ when choosing states or actions, its full state-action trajectory $\tilde{\mathcal{T}}_k^{(\mathbf{m})}$ is independent of $\xi$. Condition on $\tilde{\mathcal{T}}_k^{(\mathbf{m})}$ on $\tilde E_k^{(\mathbf{m})}$ and the probability-$1$ event that all $k$ rollouts reach $\perp$ in finite time. Every count $\tilde N_k(y, b)$ and first-visit time $\tilde\sigma_t(y, b)$ is now fixed, and $\tilde Q_k^{(\mathbf{m})}(x, a_1) - \tilde Q_k^{(\mathbf{m})}(x, a_2)$ is a finite affine linear combination of the i.i.d. $\mathrm{Unif}[-\eta, \eta]$ variables $\xi_m^{(t)}$. In each of the three pair classes, one coordinate $\xi_{m^*}^{(t^*)}$ enters with strictly nonzero coefficient:
   - **$(g, 0)$ vs. $(g, 1)$:** Pick $t^* \le k$ visiting $(g, 0)$ at $m^* = \tilde\sigma_{t^*}(g, 0)$; $\xi_{m^*}^{(t^*)}$ has coefficient $1/\tilde N_k(g, 0) > 0$ in $\tilde Q_k(g, 0)$ and $0$ in $\tilde Q_k(g, 1) = r_e$.
   - **$(s, j_1)$ vs. $(s, j_2)$ ($1 \le j_1 < j_2 \le K$):** Pick $t^* \le k$ visiting $(s, j_1)$ and let $j_* \in \{j_1, j_2\}$ be the action visited strictly earlier in rollout $t^*$ (or $j_* = j_1$ if $(s, j_2)$ is unvisited), with $m^* := \tilde\sigma_{t^*}(s, j_*)$. Then $\xi_{m^*}^{(t^*)}$ has coefficient $\pm 1/\tilde N_k(s, j_*) \neq 0$ and enters the later-visited action's return with coefficient $0$.
   - **$(s, j)$ vs. $(s, 0)$ ($1 \le j \le K$):** Pick $t^* \le k$ visiting $(s, j)$ at $m^* = \tilde\sigma_{t^*}(s, j)$. Then $\xi_{m^*}^{(t^*)}$ has coefficient $1/\tilde N_k(s, j)$ in $\tilde Q_k(s, j)$ and at most $\gamma^{m^* - \tilde\sigma_{t^*}(s, 0)}/\tilde N_k(s, 0) < 1/\tilde N_k(s, 0)$ in $\tilde Q_k(s, 0)$. Since $\tilde N_k(s, 0) > \tilde N_k(s, j) \ge 1$ on $\tilde E_k^{(\mathbf{m})}$, its net coefficient in $\tilde Q_k(s, j) - \tilde Q_k(s, 0)$ is at least $1/\tilde N_k(s, j) - 1/\tilde N_k(s, 0) > 0$.

Integrating over $\xi_{m^*}^{(t^*)}$ first (since a continuous uniform variable hits any singleton with probability $0$) shows every open-loop tie event has probability $0$. Taking the finite union over $\mathbf{m} \in \mathfrak{M}_k$ and action pairs, then the countable union over $k \ge 1$, yields $\Pr(\mathcal{G}_{\mathrm{notie}}^c) = 0$. $\blacksquare$

---

### Lemma 4 (Freedman's Martingale Inequality)

Let $(M_k)_{k \ge k_0}$ be an $(\mathcal{F}_k)$-martingale with $M_{k_0} = 0$ and increments $D_t := M_t - M_{t-1}$ satisfying $|D_t| \le R$ almost surely for all $t > k_0$, where $R > 0$. Let $\langle M \rangle_k := \sum_{t = k_0 + 1}^k \mathbb{E}[D_t^2 \mid \mathcal{F}_{t-1}]$. Then for every $N \ge k_0$, $u > 0$, $v > 0$, and every event $A \in \mathcal{F}_{k_0}$,
$$\Pr\!\left(A \cap \left\{\max_{k_0 \le k \le N} |M_k| \ge u \;\text{ and }\; \langle M \rangle_N \le v\right\}\right) \;\le\; 2 \exp\!\left(-\frac{u^2}{2(v + R u / 3)}\right) \Pr(A).$$

**Proof.** By symmetry applied to $M_k$ and $-M_k$, it suffices to prove the one-sided bound without the factor $2$. For $\lambda > 0$, let $\phi(z) := e^z - 1 - z$ and $f(x) := \phi(\lambda x)/x^2$ (with $f(0) = \lambda^2/2$). Since $f'(x) = g(\lambda x)/x^3$ where $g(y) := (y - 2)e^y + y + 2$ satisfies $g(0) = g'(0) = 0$ and $g''(y) = y e^y$, $g(y)$ has the sign of $y$ for all $y \neq 0$, so $f$ is strictly increasing on $\mathbb{R}$. Hence for every $x \le R$, $e^{\lambda x} \le 1 + \lambda x + \frac{\phi(\lambda R)}{R^2} x^2$. Taking conditional expectation given $\mathcal{F}_{t-1}$ (using $\mathbb{E}[D_t \mid \mathcal{F}_{t-1}] = 0$ and $1 + a \le e^a$) gives
$$\mathbb{E}\big[e^{\lambda D_t} \mid \mathcal{F}_{t-1}\big] \;\le\; \exp\!\left(\frac{\phi(\lambda R)}{R^2}\,\mathbb{E}[D_t^2 \mid \mathcal{F}_{t-1}]\right).$$
Therefore $Z_k := \exp\!\big(\lambda M_k - \frac{\phi(\lambda R)}{R^2} \langle M \rangle_k\big)$ is a nonnegative $(\mathcal{F}_k)$-supermartingale with $Z_{k_0} = 1$. For the bounded stopping time $\sigma := \inf\{k \ge k_0 : M_k \ge u\} \wedge N$, finite-induction optional stopping yields $\mathbb{E}[\mathbf{1}_A Z_\sigma] \le \mathbb{E}[\mathbf{1}_A Z_{k_0}] = \Pr(A)$. On $A \cap \{\max_{k_0 \le k \le N} M_k \ge u,\, \langle M \rangle_N \le v\}$, we have $M_\sigma \ge u$ and $\langle M \rangle_\sigma \le \langle M \rangle_N \le v$, so $Z_\sigma \ge \exp(\lambda u - \frac{\phi(\lambda R)}{R^2} v)$. Markov's inequality yields
$$\Pr\!\left(A \cap \left\{\max_{k_0 \le k \le N} M_k \ge u,\; \langle M \rangle_N \le v\right\}\right) \;\le\; \exp\!\left(-\lambda u + \frac{\phi(\lambda R)}{R^2} v\right) \Pr(A).$$
For $0 < z < 3$, $n! \ge 2 \cdot 3^{n-2}$ ($n \ge 2$) gives $\phi(z) \le \frac{z^2}{2(1 - z/3)}$. Substituting $\lambda := \frac{u}{v + R u / 3}$ (so $\lambda R < 3$ and $1 - \frac{\lambda R}{3} = \frac{v}{v + R u / 3}$) yields $-\lambda u + \frac{\phi(\lambda R)}{R^2} v \le -\frac{u^2}{2(v + R u / 3)}$. $\blacksquare$

---

## 4. Excess Coordinates, Four Regimes, and Hitting-Probability Bounds

Define the count-weighted excess coordinates:
$$X_k := N_k(s, 0)\big(Q_k(s, 0) - q_s^*\big), \qquad Y_{k, j} := N_k(s, j)\big(Q_k(s, j) - q_s^*\big) \;\;(1 \le j \le K), \qquad Y_k := \sum_{j=1}^K Y_{k, j},$$
$$W_k := N_k(g, 0)\big(Q_k(g, 0) - r_e\big), \qquad E_{k, j} := N_k(s, j)\big(Q_k(s, j) - Q_k(s, 0)\big) = Y_{k, j} - N_k(s, j)\big(Q_k(s, 0) - q_s^*\big),$$
and the **master linear potential** with $\alpha := 2, \beta := 1$:
$$H_k \;:=\; \alpha W_k - \beta Y_k \;=\; 2 W_k - Y_k.$$
For any constant $c \in \mathbb{R}$, the Algorithm 2 update rule obeys the exact telescoping identity
$$\Delta\big(N_k(x, a)(Q_k(x, a) - c)\big) \;=\; I_{k+1}(x, a)\big(G_{k+1}(x, a) - c\big),$$
and by the strong Markov property at the first-visit stopping time $\sigma_{k+1}(x, a)$ under fixed policy $\pi_k$,
$$\mathbb{E}\Big[I_{k+1}(x, a)\big(G_{k+1}(x, a) - c\big) \;\Big|\; \mathcal{F}_k\Big] \;=\; p^{\pi_k}(x, a)\big(Q^{\pi_k}(x, a) - c\big),$$
where $p^{\pi_k}(x, a) := \Pr_{\mu_0}^{\pi_k}(\sigma_{k+1}(x, a) < \infty)$. In addition, the discrete product rule gives
$$\Delta E_{k+1, j} \;=\; I_{k+1}(s, j)\big(G_{k+1}(s, j) - Q_k(s, 0)\big) \;-\; N_{k+1}(s, j)\big(Q_{k+1}(s, 0) - Q_k(s, 0)\big).$$

Whenever $M_k(s)$ and $M_k(g)$ are singletons, episode $k$ lies in exactly one of **four exhaustive disjoint regimes**:

- **Regime 1 (`wait`):** $M_k(s) = \{0\}$, $M_k(g) = \{1\}$.
- **Regime 2 (`opt`):** $M_k(s) = \{0\}$, $M_k(g) = \{0\}$.
- **Regime 3 (`crash`):** $M_k(s) = \{j_0\}$ for some $j_0 \in \{1, \dots, K\}$, $M_k(g) = \{0\}$.
- **Regime 4 (`sub, exit` / Case 4):** $M_k(s) = \{j_0\}$ for some $j_0 \in \{1, \dots, K\}$, $M_k(g) = \{1\}$.

Set $d_s := \frac{\varepsilon_k(s)}{K + 1}$, $d_g := \frac{\varepsilon_k(g)}{2}$, and $\kappa_k := \frac{\varepsilon_k(s)}{\varepsilon_k(g)} = \big(\frac{1 + N_k(g)}{1 + N_k(s)}\big)^\theta$.

### Lemma 5 (Exact Hitting-Probability Bounds in Regimes 1–3)

In each singleton regime at episode $k$, the exact first-visit probabilities $p^{\pi_k}(x, a)$ satisfy:

1. **In Regime 1 (`wait`):**
   $$\mu_s(1 - K d_s) \;\le\; p^{\pi_k}(s, 0) \;\le\; \mu_s + \mu_g d_g, \qquad h_{sg}\big(1 - K(1 - q)d_s\big)(1 - d_g) \;\le\; p^{\pi_k}(g, 1) \;\le\; h_{sg},$$
   $$p^{\pi_k}(g, 0) \;=\; \big(h_{sg} - \mu_s K(1 - q) d_s\big) d_g \;\le\; h_{sg} d_g, \qquad p^{\pi_k}(s, j) \;\le\; \frac{(\mu_s + \mu_g d_g) d_s}{1 - d_g} \quad (1 \le j \le K).$$
2. **In Regime 2 (`opt`):** Setting $\lambda := 1 + (K - 1)(1 - q) = \frac{1019}{1000}$,
   $$h_{sg}(1 - K d_s)(1 - d_g) \;\le\; p^{\pi_k}(g, 0) \;\le\; h_{sg}, \qquad \frac{h_{sg} - \mu_g d_g}{\lambda + \frac{K + 1}{2\kappa_k}} \;\le\; p^{\pi_k}(s, j) \;\le\; h_{sg} \quad (1 \le j \le K).$$
3. **In Regime 3 (`crash` with $M_k(s) = \{j_0\}$):**
   $$h_g^{\mathrm{cr}}(1 - d_g) \;\le\; p^{\pi_k}(g, 0) \;\le\; h_{sg}, \qquad p^{\pi_k}(s, j_0) \;\le\; h_{sg}, \qquad p^{\pi_k}(s, j) \;\le\; \frac{h_{sg} d_s}{1 - q} \quad (j \in \{1, \dots, K\} \setminus \{j_0\}).$$

**Proof.** Each identity solves the $2$-state hitting-probability linear system on $\{s, g\}$ (as $\perp$ is absorbing):
- **Regime 1:** From $s$, $P(g \mid s) = 1 - K(1 - q) d_s$; from $g$, $P(s \mid g) = d_g$ and $P(\perp \mid g) = 1 - d_g$. Starting at $s$ hits $(s, 0)$ immediately w.p. $1 - K d_s$, while hitting $(s, 0)$ requires starting at $s$ or starting at $g$ and stepping to $s$ (prob $d_g$). Reaching $g$ has probability $h_{sg} - \mu_s K(1 - q) d_s$, whereupon action $1$ is chosen w.p. $1 - d_g$ and action $0$ w.p. $d_g$. For $(s, j)$, $u_g = d_g u_s$ and $u_s = d_s + (1 - \lambda d_s) d_g u_s$, giving $u_s \le \frac{d_s}{1 - d_g}$ and $p^{\pi_k}(s, j) = (\mu_s + \mu_g d_g) u_s$.
- **Regime 2:** From $g$, $P(s \mid g) = 1 - d_g$; from $s$, $P(g \mid s) = 1 - K(1 - q) d_s$. Reaching $g$ has probability $\in [h_{sg}(1 - K d_s), h_{sg}]$, then $(g, 0)$ is taken w.p. $1 - d_g$. For $(s, j)$, $u_g = (1 - d_g) u_s$ and $u_s = d_s + (1 - \lambda d_s)(1 - d_g) u_s$, so $(\lambda d_s + d_g - \lambda d_s d_g) u_s = d_s$. Since $\lambda d_s d_g \ge 0$, $u_s \ge \frac{d_s}{\lambda d_s + d_g} = \frac{1}{\lambda + (K + 1)/(2\kappa_k)}$, and multiplying by $\mu_s + \mu_g(1 - d_g) = h_{sg} - \mu_g d_g$ yields the claim.
- **Regime 3:** From $s$, $P(g \mid s) = q + (1 - q) d_s$; from $g$, $P(s \mid g) = 1 - d_g$. Reaching $g$ has probability $\mu_g + \mu_s(q + (1 - q) d_s) \ge h_g^{\mathrm{cr}}$, giving $p^{\pi_k}(g, 0) \ge h_g^{\mathrm{cr}}(1 - d_g)$. For $j \neq j_0$, $v_g = (1 - d_g) v_s \le v_s$ and the probability of transitioning $s \to g$ without choosing $j$ is $d_s + (1 - 2 d_s) q = q - (2q - 1) d_s < q$ (as $q = \frac{999}{1000} > \frac{1}{2}$), so $v_s \le d_s + q v_s$, giving $v_s \le \frac{d_s}{1 - q}$ and $p^{\pi_k}(s, j) \le \frac{h_{sg} d_s}{1 - q}$. $\blacksquare$

---

## 5. Acyclic Constant Hierarchy, Stopping Time $\tau$, and Pathwise Case-4 Matching

Every constant is defined in strictly acyclic dependency order and certified via exact rational inequalities in `Solution.lean`.

### 5.1. Drift Constants on the $[0.9, 1.1]$ Count Tube

Define the minimum exploration ratio and `opt`-regime suboptimal hitting floor:
$$\kappa_{\min} \;:=\; \left(\frac{0.89\, h_{sg}}{1.1\, \mu_s}\right)^\theta \;\approx\; 221.1935, \qquad p_{\mathrm{sub}, \min}^* \;:=\; \frac{h_{sg}}{\lambda + \frac{K + 1}{2 \kappa_{\min}}} \;\approx\; 0.937579.$$
Define the leading drift magnitudes and pathwise jump/drop constants:
$$a_{11} := h_{sg}\big(V^*(g) - r_e\big) \approx 45.2467, \qquad a_{21,\min} := p_{\mathrm{sub},\min}^*\big(Q^*(s, 1) - q_s^*\big) \approx 9.1405,$$
$$a_{12} := h_g^{\mathrm{cr}}\big(r_e - V^{\mathrm{cr}}(g)\big) \approx 1616.4205, \qquad a_{22} := h_{sg}\big(q_s^* - V^{\mathrm{cr}}(s)\big) \approx 1633.6576,$$
$$J_{\max} := \big(r_0 + \eta + \gamma V_{\max}(g)\big) - q_s^* = \frac{1960049}{199000} \approx 9.8495, \qquad B_{\min}^{\mathrm{se}} := -(r_0 + \eta) = 34.999, \qquad B_{\max, Y}^{\mathrm{se}} := q_s^* - (r_0 - \eta) = 39.951.$$
These satisfy the core strict inequalities with wide positive margins:
$$\delta_{\mathrm{opt}} := \beta K a_{21,\min} - \alpha a_{11} \approx +92.3157 > 0, \qquad \delta_{\mathrm{cr}} := \alpha a_{12} - \beta a_{22} \approx +1599.1834 > 0,$$
$$\tilde\delta_{\mathrm{cr}} := \delta_{\mathrm{cr}} - \beta K B_{\max, Y}^{\mathrm{se}} \approx +800.1634 > 0, \qquad J_{\max} + 1 \approx 10.8495 < 34.999 = B_{\min}^{\mathrm{se}}.$$

### 5.2. Waiting-Phase and Stopping-Time Envelope Constants

Set:
$$c_{\varepsilon, s} := (0.9\,\mu_s)^{-\theta} \approx 267.5805, \qquad c_{\varepsilon, g} := (0.9\,h_{sg})^{-\theta} \approx 1.0653, \qquad c_\varepsilon := c_{\varepsilon, s},$$
$$c_{\mathrm{cyc},\max} := \frac{h_{sg}}{2}\,c_{\varepsilon, g}, \qquad c_{\mathrm{sub},\max} := \frac{\mu_s}{K + 1}\,c_{\varepsilon, s}, \qquad c_X^{\mathrm{wait}} := \frac{\mu_s}{2}\,c_{\varepsilon, g},$$
$$b_{1,\max} := c_{\mathrm{cyc},\max}\big(Q^{\pi_{\mathrm{wait}}}(g, 0) - r_e\big), \qquad b_{2,\max} := c_{\mathrm{sub},\max}\big(q_s^* - Q^{\pi_{\mathrm{wait}}}(s, 1)\big),$$
$$C_{\mathrm{wait}} := \frac{\alpha b_{1,\max} + \beta K b_{2,\max}}{1 - \theta} \approx 4.6282,$$
$$C_{\mathrm{opt}} := \frac{4 C_{\mathrm{wait}}}{\delta_{\mathrm{opt}}} \approx 0.2005, \qquad C_{\mathrm{cr}} := \frac{4 C_{\mathrm{wait}}}{\tilde\delta_{\mathrm{cr}}} \approx 0.02314, \qquad C_{\mathrm{se}} := \frac{2 K}{\mu_s} C_{\mathrm{cr}} \approx 9254.55, \qquad C_T := C_{\mathrm{opt}} + C_{\mathrm{cr}} + C_{\mathrm{se}} \approx 9254.77,$$
$$C_X := 2\left(V_{\max}(g)\, C_{\mathrm{opt}} + \frac{c_X^{\mathrm{wait}}}{1 - \theta}\right) \approx 20.175, \qquad c_+^{\mathrm{sub}} := 2\left(\frac{2 c_{\mathrm{sub},\max}}{1 - \theta} + C_{\mathrm{opt}} + (K + 1) C_{\mathrm{cr}}\right) \approx 1.3855,$$
$$c_+^{\mathrm{cyc}} := 2\left(\frac{2 c_{\mathrm{cyc},\max}}{1 - \theta} + C_{\mathrm{opt}} + C_{\mathrm{cr}}\right) \approx 5.7734, \qquad M_H := \alpha(B_{\max} + r_e) + \beta K(B_{\max} + q_s^*) \approx 77111.2,$$
$$H_{\mathrm{low}} := \beta K(J_{\max} + 1) + \alpha(r_e + B_{\max}) \approx 7227.2, \qquad C_B := \max\!\left(L, \frac{2}{1 - q}\right) c_\varepsilon = 2000\, c_\varepsilon \approx 535161.0.$$
Finally, fix the explicit integer threshold $k_0 := 10^{55}$, noting $k_0^{1 - \theta} = (10^{55})^{2/5} = 10^{22}$ and $k_0^{1 - 2\theta} = 10^{-11}$.

### 5.3. Initial Trapping Box $\mathcal{B}(k_0)$, Bad-Exploration Indicators, and Stopping Time $\tau$

Define $\mathcal{E}_{\mathrm{init}} := \{(N_{k_0}, Q_{k_0}) \in \mathcal{B}(k_0)\} \in \mathcal{F}_{k_0}$ as the event at episode $k_0$ where:
- $N_{k_0}(s, 0) \in [0.95\,\mu_s k_0,\, 1.05\,\mu_s k_0]$ and $N_{k_0}(g, 1) \in [0.95\,h_{sg} k_0,\, 1.05\,h_{sg} k_0]$;
- $1 \le N_{k_0}(g, 0) \le \frac{1}{4} c_+^{\mathrm{cyc}} k_0^{1-\theta}$ and $1 \le N_{k_0}(s, j) \le \frac{1}{4} c_+^{\mathrm{sub}} k_0^{1-\theta}$ for all $j = 1, \dots, K$;
- $0 < X_{k_0} \le 1$, $-(r_e + B_{\max}) \le W_{k_0} < 0$, $Y_{k_0, j} < 0$ for all $j = 1, \dots, K$, and $H_{k_0} \le 726$.

For $k \ge k_0$, define the post-$k_0$ regime counts
$$T_k^{\mathrm{opt}} := \sum_{t=k_0}^{k-1} \mathbf{1}\{t \in \text{`opt`}\}, \quad T_k^{\mathrm{cr}} := \sum_{t=k_0}^{k-1} \mathbf{1}\{t \in \text{`crash`}\}, \quad T_k^{\mathrm{se}} := \sum_{t=k_0}^{k-1} \mathbf{1}\{t \in \text{Case 4}\}, \quad T_k^{\mathrm{nw}} := T_k^{\mathrm{opt}} + T_k^{\mathrm{cr}} + T_k^{\mathrm{se}},$$
and the $\mathcal{F}_{t+1}$-measurable bad-exploration indicators for rollout $t + 1$ ($t \ge k_0$):
- $D_t^{\mathrm{dbl}} := \mathbf{1}\big\{t \in \text{`wait` and } \sum_{m=0}^\infty \mathbf{1}\{S_m^{(t+1)} \in \{s, g\},\, U_m^{(t+1)} = 1\} \ge 2\big\}$;
- $B_t := \mathbf{1}\big\{t \in \text{`opt` and } \exists m < L : S_m^{(t+1)} \in \{s, g\},\, U_m^{(t+1)} = 1\big\} + \mathbf{1}\big\{t \in \text{`crash`} \cup \text{Case 4 and } \exists m \ge 0 : S_m^{(t+1)} \in \{s, g\},\, U_m^{(t+1)} = 1\big\}$.

Define the $(\mathcal{F}_k)$-stopping time $\tau := \inf\{k \ge k_0 : \text{at least one of (I1)–(I5) fails at } k\}$, where:
- **(I1)** $0.9\,\mu_s k \le N_k(s, 0) \le N_k(s) \le 1.1\,\mu_s k$ and $0.9\,h_{sg} k \le N_k(g, 1) \le N_k(g) \le 1.1\,h_{sg} k$;
- **(I2)** $N_k(s, j) \le c_+^{\mathrm{sub}} k^{1-\theta}$ for all $j \in \{1, \dots, K\}$, and $N_k(g, 0) \le c_+^{\mathrm{cyc}} k^{1-\theta}$;
- **(I3)** $T_k^{\mathrm{opt}} \le C_{\mathrm{opt}} k^{1-\theta}$, $T_k^{\mathrm{cr}} \le C_{\mathrm{cr}} k^{1-\theta}$, and $T_k^{\mathrm{se}} \le C_{\mathrm{se}} k^{1-\theta}$;
- **(I4)** $0 < X_k \le C_X k^{1-\theta}$;
- **(I5)** No tie occurs at $k$ ($|M_k(s)| = |M_k(g)| = 1$ and $W_k \neq 0$), and whenever $k > k_0$, $B_{k-1} = 0$ and $D_{k-1}^{\mathrm{dbl}} = 0$.

On $\mathcal{E}_{\mathrm{init}}$, $W_{k_0} < 0$ and $Y_{k_0, j} < 0 < X_{k_0}$ deterministically imply $M_{k_0}(s) = \{0\}$ and $M_{k_0}(g) = \{1\}$ with no ties, so all five invariants hold strictly at $k_0$ and $\tau > k_0$ everywhere on $\mathcal{E}_{\mathrm{init}}$. Furthermore, for every $k \in [k_0, \tau]$ (including the boundary $k = \tau$), combining (I1)–(I4) at $k - 1$ (or directly at $k_0$) with one-step increment bounds ($X_k \le X_{k-1} + B_{\max}$, $N_k(s, j) \le N_{k-1}(s, j) + 1$, $N_k(s, 0) \ge 0.8\,\mu_s k$) yields
$$Q_k(s, 0) - q_s^* \;=\; \frac{X_k}{N_k(s, 0)} \;\le\; \frac{C_X + B_{\max}}{0.8\,\mu_s}\, k^{-\theta} \;\le\; 0.05, \qquad N_k(s, j)\big(Q_k(s, 0) - q_s^*\big) \;\le\; \frac{(c_+^{\mathrm{sub}} + 1)(C_X + B_{\max})}{0.8\,\mu_s}\, k^{1 - 2\theta} \;\le\; 1. \tag{$\star$}$$
In addition, (I4) gives $0 < Q_k(s, 0) - q_s^*$ for every $k \in [k_0, \tau - 1]$ (and Lemma 6(2) extends $0 < X_k$ to $k = \tau$).

---

### Lemma 6 (Pathwise Signs, Potential Floor, and Exact Case-4 Matching Injection)

On $\mathcal{E}_{\mathrm{init}} \cap \{n \le \tau\}$ (for any $n \ge k_0$, assuming $B_t = D_t^{\mathrm{dbl}} = 0$ for all $t \in [k_0, n - 1]$, noting that $t < \tau$ already gives no ties on $[k_0, n - 1]$):

1. **Pathwise signs per regime:** For every $t \in [k_0, n - 1]$:
   - Regime 1 (`wait`, $D_t^{\mathrm{dbl}} = 0$): $\Delta X_{t+1} \ge 0$, $\Delta W_{t+1} \ge 0$, $\Delta Y_{t+1, j} \le 0$ for all $j$, and $\Delta X_{t+1} \le J_{t+1}^{(X)} := \mathbf{1}\{S_0^{(t+1)} = s,\, A_0^{(t+1)} = 0,\, A_1^{(t+1)} = 0\}$.
   - Regime 2 (`opt`, $B_t = 0$): $\Delta X_{t+1} \ge 0$, $\Delta W_{t+1} \ge 0$, $\Delta X_{t+1} \le V_{\max}(g)$, and $\Delta E_{t+1, j} \le J_{\max}$ for all $j$.
   - Regime 3 (`crash`, $B_t = 0$): $\Delta X_{t+1} = 0$, $\Delta Y_{t+1, j} \le 0$, and $\Delta E_{t+1, j} \le 0$ for all $j$.
   - Regime 4 (Case 4, $B_t = 0$, $M_t(s) = \{j_0\}$): $\Delta X_{t+1} = 0$, $\Delta W_{t+1} = 0$, $\Delta Y_{t+1, j} = \Delta E_{t+1, j} = 0$ for all $j \neq j_0$; if $S_0^{(t+1)} \neq s$ then $\Delta Y_{t+1, j_0} = \Delta E_{t+1, j_0} = 0$; if $S_0^{(t+1)} = s$ then $-B_{\max, Y}^{\mathrm{se}} \le \Delta Y_{t+1, j_0} \le -B_{\min}^{\mathrm{se}}$ and $\Delta E_{t+1, j_0} < -B_{\min}^{\mathrm{se}}$.
2. **Deterministic bounds on $[k_0, n]$:** For every $k \in [k_0, n]$,
   $$X_k \;\ge\; X_{k_0} \;>\; 0, \qquad W_k \;\ge\; -(r_e + B_{\max}), \qquad E_{k, j} \;<\; J_{\max} \;\;(1 \le j \le K), \qquad -H_k \;\le\; H_{\mathrm{low}}.$$
3. **Exact pathwise Case-4 matching:** For each $j \in \{1, \dots, K\}$, let $m_j(n) := \sum_{t=k_0}^{n-1} \mathbf{1}\{t \in \text{Case 4},\, M_t(s) = \{j\},\, S_0^{(t+1)} = s\}$. Then
   $$m_j(n) \;\le\; T_n^{\mathrm{cr}} \quad (1 \le j \le K), \qquad \sum_{t=k_0}^{n-1} \mathbf{1}\{t \in \text{Case 4}\}\,\Delta H_{t+1} \;\le\; \beta K B_{\max, Y}^{\mathrm{se}}\, T_n^{\mathrm{cr}}.$$

**Proof.**
**(1)** Verify all four regimes under $B_t = D_t^{\mathrm{dbl}} = 0$ and $(\star)$:
- *Regime 1 (`wait`, $\le 1$ exploration):* With $0$ explorations, the only trajectories are $\perp \to \perp$, $g \xrightarrow{1} \perp$, and $s \xrightarrow{0} g \xrightarrow{1} \perp$ ($G(s, 0) = q_s^*$, $\Delta X = 0$). With $1$ exploration at $s$ (action $j \ge 1$), neither $(s, 0)$ nor $(g, 0)$ is visited and $\Delta Y_j = G(s, j) - q_s^* \le r_0 + \eta < 0$. With $1$ exploration at $g$ (action $0$), $g \xrightarrow{0} s \xrightarrow{0} g \xrightarrow{1} \perp$ gives $G(g, 0) = 1 + \xi' + \gamma^2 r_e > r_e$ ($\Delta W > 0$) and $G(s, 0) = q_s^*$ ($\Delta X = 0$), while $s \xrightarrow{0} g \xrightarrow{0} s \xrightarrow{0} g \xrightarrow{1} \perp$ (precisely $J_{t+1}^{(X)} = 1$) gives $\Delta W > 0$ and $0 < \Delta X = \gamma(1 + \xi' - (1 - \gamma^2) r_e) \le \gamma(1 + \eta) < 1$.
- *Regime 2 (`opt`, $0$ explorations in first $L = 440$ steps):* If $S_0 = \perp$, all increments vanish. If $S_0 \in \{s, g\}$, Lemma 1(3) yields $G(g, 0) > r_e + 1$ ($\Delta W > 0$) and $G(s, 0) > q_s^* + 1$ ($\Delta X > 0$). By $(\star)$, $Q_t(s, 0) \le q_s^* + 0.05 < G(s, 0)$, so $Q_{t+1}(s, 0) > Q_t(s, 0)$. By Lemma 1(2), $\Delta X \le \gamma V_{\max}(g) - q_s^* < V_{\max}(g)$ and $\Delta E_{t+1, j} \le (r_0 + \eta + \gamma V_{\max}(g)) - q_s^* = J_{\max}$.
- *Regime 3 (`crash`, $0$ explorations):* Neither $(s, 0)$ nor $(s, j)$ ($j \neq j_0$) is visited, so $\Delta X = 0$ and $\Delta Y_j = \Delta E_j = 0$ ($j \neq j_0$). Upon visiting $(s, j_0)$, the rollout executes $m \in \mathbb{N} \cup \{\infty\}$ complete $(s, j_0) \to (g, 0) \to s$ cycles before absorbing via $(s, j_0) \to \perp$ (if $m < \infty$). Every cycle contributes at most $\gamma^{2i}(r_0 + \eta + \gamma(1 + \eta)) < 0$ and the final step (if finite) at most $\gamma^{2m}(r_0 + \eta) < 0$. Hence in all cases $G(s, j_0) \le r_0 + \eta + \gamma(1 + \eta) < -33 < 0 < q_s^* < Q_t(s, 0)$, giving $\Delta Y_{j_0} < 0$ and $\Delta E_{j_0} < 0$.
- *Regime 4 (Case 4, $0$ explorations):* Starting at $\perp$ or $g$ never visits $(s, \cdot)$ or $(g, 0)$. Starting at $s$ executes $s \xrightarrow{j_0} \perp$ or $s \xrightarrow{j_0} g \xrightarrow{1} \perp$ with $G(s, j_0) \in [r_0 - \eta,\, r_0 + \eta + q_s^*]$, yielding $-B_{\max, Y}^{\mathrm{se}} \le \Delta Y_{j_0} \le -B_{\min}^{\mathrm{se}}$ and $\Delta E_{j_0} = G(s, j_0) - Q_t(s, 0) < -B_{\min}^{\mathrm{se}}$.

**(2)** Since $\Delta X_{t+1} \ge 0$ in all four regimes, $X_k \ge X_{k_0} > 0$ (hence $Q_k(s, 0) > q_s^*$) for all $k \in [k_0, n]$. Inducting on $k \in [k_0, n]$:
- $W_{k_0} \ge -(r_e + B_{\max})$; if $W_t < 0$ then $t \in \text{`wait`} \cup \text{Case 4}$ so $\Delta W_{t+1} \ge 0$, whereas if $W_t > 0$ then $W_{t+1} > 0 - (r_e + B_{\max})$.
- $E_{k_0, j} < Y_{k_0, j} < 0 < J_{\max}$; if $E_{t, j} > 0$ then $t \in \text{`crash`} \cup \text{Case 4}$ so $\Delta E_{t+1, j} \le 0$. If $E_{t, j} < 0$: in `crash` or Case 4, $\Delta E_{t+1, j} \le 0$; in `opt`, $E_{t+1, j} < J_{\max}$; in `wait`, if $(s, j)$ is visited then $(s, 0)$ is unvisited and $\Delta E_{t+1, j} < 0$, while if $(s, j)$ is unvisited then $Y_{t+1, j} = Y_{t, j}$ and $Q_{t+1}(s, 0) > q_s^*$ together with $(\star)$ at $t$ give
  $$E_{t+1, j} \;=\; E_{t, j} + N_t(s, j)\big(Q_t(s, 0) - Q_{t+1}(s, 0)\big) \;<\; N_t(s, j)\big(Q_t(s, 0) - q_s^*\big) \;\le\; 1 \;<\; J_{\max}.$$
- Finally, by $(\star)$, $Y_{k, j} = E_{k, j} + N_k(s, j)(Q_k(s, 0) - q_s^*) < J_{\max} + 1$, so $-H_k = \beta \sum_{j=1}^K Y_{k, j} - \alpha W_k \le \beta K(J_{\max} + 1) + \alpha(r_e + B_{\max}) = H_{\mathrm{low}}$.

**(3)** Fix $j \in \{1, \dots, K\}$ and enumerate all non-empty Case-4 steps for $j$ in $[k_0, n - 1]$ as $w_1 < w_2 < \dots < w_m$ ($m = m_j(n)$). For each $\ell \in \{1, \dots, m\}$:
1. By Part (2) and Part (1), $E_{w_\ell + 1, j} < J_{\max} - B_{\min}^{\mathrm{se}} < -1$. Combining with $(\star)$ at $w_\ell + 1 \le n$ gives $Y_{w_\ell + 1, j} < -1 + 1 = 0$. In particular, $E_{w_\ell + 1, j} < 0$ prevents $w_\ell + 1$ from having $M(s) = \{j\}$, so $w_{\ell - 1} + 1 \le w_\ell - 1$ for every $\ell \ge 2$.
2. At $w_\ell$, $E_{w_\ell, j} > 0$ implies $Y_{w_\ell, j} > 0$. Since $Y_{k_0, j} < 0$ and $Y_{w_{\ell - 1} + 1, j} < 0$ ($\ell \ge 2$), the index $s_\ell := \max\{t \in [k_0, w_\ell - 1] : Y_{t, j} \le 0\}$ exists and satisfies $w_{\ell - 1} + 1 \le s_\ell \le w_\ell - 1$ (for $\ell \ge 2$). Thus the intervals $[s_1, w_1 - 1], \dots, [s_m, w_m - 1]$ are pairwise disjoint subsets of $[k_0, n - 1]$.
3. By maximality of $s_\ell$, $Y_{s_\ell, j} \le 0 < Y_{s_\ell + 1, j}$, so $\Delta Y_{s_\ell + 1, j} > 0$. By Part (1), only Regime 2 (`opt`) has $\Delta Y_{t+1, j} > 0$; hence $s_\ell \in \text{`opt`}$ and $W_{s_\ell} > 0$.
4. Since $w_\ell \in \text{Case 4}$, $W_{w_\ell} < 0$. Because $W_t \neq 0$ for all $t \in [s_\ell, w_\ell - 1]$ (and $W_{w_\ell} < 0$), $t_\ell^* := \max\{t \in [s_\ell, w_\ell - 1] : W_t > 0\}$ satisfies $W_{t_\ell^*} > 0 > W_{t_\ell^* + 1}$ (so $\Delta W_{t_\ell^* + 1} < 0$). Because $W_{t_\ell^*} > 0$ rules out `wait` and Case 4, and $\Delta W \ge 0$ in `opt`, $t_\ell^* \in [s_\ell, w_\ell - 1]$ must be a Regime 3 (`crash`) step.

Pairwise disjointness of $[s_\ell, w_\ell - 1]$ makes $t_1^*, \dots, t_m^*$ distinct `crash` steps in $[k_0, n - 1]$, proving $m_j(n) \le T_n^{\mathrm{cr}}$. Summing $\Delta H_{t+1} = -\beta \Delta Y_{t+1, j} \le \beta B_{\max, Y}^{\mathrm{se}}$ over non-empty Case-4 steps and $j \in \{1, \dots, K\}$ yields $\sum_{t \in [k_0, n - 1] \cap \text{Case 4}} \Delta H_{t+1} \le \beta K B_{\max, Y}^{\mathrm{se}}\, T_n^{\mathrm{cr}}$. $\blacksquare$

---

## 6. Conditional Drift Bounds, Abel Summation, and Martingale Concentration

### Lemma 7 (Conditional Drift of $H_k$ on Regimes 1–3)

For every $t \ge k_0$ on the event $\{t < \tau\}$ (in fact, whenever (I1) holds at $t$):
1. If $t \in \text{`wait`}$: $\mathbb{E}[\Delta H_{t+1} \mid \mathcal{F}_t] \le 1.1(1 - \theta) C_{\mathrm{wait}} t^{-\theta} = 1.1(\alpha b_{1,\max} + \beta K b_{2,\max}) t^{-\theta}$.
2. If $t \in \text{`opt`}$: $\mathbb{E}[\Delta H_{t+1} \mid \mathcal{F}_t] \le -\frac{1}{2}\delta_{\mathrm{opt}}$.
3. If $t \in \text{`crash`}$: $\mathbb{E}[\Delta H_{t+1} \mid \mathcal{F}_t] \le -\delta_{\mathrm{cr}} + \frac{1}{2}\tilde\delta_{\mathrm{cr}}$.

**Proof.** On (I1) at $t \ge k_0 = 10^{55}$, we have $\varepsilon_t(s) \le c_{\varepsilon, s} t^{-\theta}$, $\varepsilon_t(g) \le c_{\varepsilon, g} t^{-\theta}$, $\max(\varepsilon_t(s), \varepsilon_t(g)) \le c_\varepsilon t^{-\theta}$, and
$$\kappa_t \;=\; \left(\frac{1 + N_t(g)}{1 + N_t(s)}\right)^\theta \;\ge\; \left(\frac{0.9\, h_{sg} t}{1.1\,\mu_s t + 1}\right)^\theta \;\ge\; \left(\frac{0.89\, h_{sg}}{1.1\,\mu_s}\right)^\theta \;=\; \kappa_{\min}.$$
Let $\mathrm{err}_{\mathrm{sim}} := C_{\mathrm{sim}} c_\varepsilon k_0^{-\theta} \approx 1.854 \times 10^{-25}$ (from Lemma 2), $d_{s,\max} := \frac{c_\varepsilon}{K + 1} k_0^{-\theta}$, and $d_{g,\max} := \frac{c_{\varepsilon, g}}{2} k_0^{-\theta}$. By the strong Markov first-visit identity combined with Lemmas 2 and 5:
- **In `wait`:** $p^{\pi_t}(g, 0) \le c_{\mathrm{cyc},\max} t^{-\theta}$ and $Q^{\pi_t}(g, 0) - r_e \le 1.1(Q^{\pi_{\mathrm{wait}}}(g, 0) - r_e)$; for each $j \ge 1$, $p^{\pi_t}(s, j) \le \frac{1 + \mu_g d_{g,\max}/\mu_s}{1 - d_{g,\max}} c_{\mathrm{sub},\max} t^{-\theta}$ and $q_s^* - Q^{\pi_t}(s, j) \le q_s^* - Q^{\pi_{\mathrm{wait}}}(s, j) + \mathrm{err}_{\mathrm{sim}}$, whose product is $\le 1.1 b_{2,\max} t^{-\theta}$ at $k_0 = 10^{55}$.
- **In `opt`:** $p^{\pi_t}(g, 0)(Q^{\pi_t}(g, 0) - r_e) \le a_{11} + h_{sg}\mathrm{err}_{\mathrm{sim}}$, while $p^{\pi_t}(s, j) \ge p_{\mathrm{sub},\min}^* - \mu_g d_{g,\max}$ gives $p^{\pi_t}(s, j)(Q^{\pi_t}(s, j) - q_s^*) \ge a_{21,\min} - \mu_g d_{g,\max}(Q^*(s, 1) - q_s^*) - h_{sg}\mathrm{err}_{\mathrm{sim}}$. The total perturbation is $\ll \frac{1}{2}\delta_{\mathrm{opt}}$ at $k_0 = 10^{55}$.
- **In `crash`:** $-p^{\pi_t}(g, 0)(r_e - Q^{\pi_t}(g, 0)) \le -a_{12} + h_g^{\mathrm{cr}} d_{g,\max}(r_e - V^{\mathrm{cr}}(g)) + h_g^{\mathrm{cr}}\mathrm{err}_{\mathrm{sim}}$, $p^{\pi_t}(s, j_0)(q_s^* - Q^{\pi_t}(s, j_0)) \le a_{22} + h_{sg}\mathrm{err}_{\mathrm{sim}}$, and for the $K - 1$ inactive suboptimal actions $j \neq j_0$, $p^{\pi_t}(s, j)(q_s^* - Q^{\pi_t}(s, j)) \le \frac{h_{sg} d_{s,\max}}{1 - q}(B_{\max} + q_s^*)$. The total perturbation is $\ll \frac{1}{2}\tilde\delta_{\mathrm{cr}}$ at $k_0 = 10^{55}$. $\blacksquare$

---

### Lemma 8 (Bad-Exploration Probability via Abel Summation)

Let $\mathcal{G}_{\mathrm{clean}} := \{\forall t \in [k_0, \tau - 1],\; B_t = 0 \text{ and } D_t^{\mathrm{dbl}} = 0\}$. Then
$$\Pr(\mathcal{E}_{\mathrm{init}} \cap \mathcal{G}_{\mathrm{clean}}^c) \;\le\; \frac{4 c_\varepsilon^2 + 2\theta C_B(C_T + 1)}{2\theta - 1}\,(k_0 - 1)^{1 - 2\theta}\,\Pr(\mathcal{E}_{\mathrm{init}}) \;\le\; \frac{1}{3}\,\Pr(\mathcal{E}_{\mathrm{init}}).$$

**Proof.** On $\{t < \tau\} \in \mathcal{F}_t$, $\max(\varepsilon_t(s), \varepsilon_t(g)) \le c_\varepsilon t^{-\theta}$:
- **In `wait`:** Let $\sigma_1 < \sigma_2$ be the first two steps $m \ge 0$ with $S_m^{(t+1)} \in \{s, g\}$ and $U_m^{(t+1)} = 1$. Before $\sigma_1$, greedy `wait` visits at most $2$ non-absorbing states before $\perp$, so $\Pr(\sigma_1 < \infty \mid \mathcal{F}_t) \le 2 c_\varepsilon t^{-\theta}$; by the strong Markov property at $\sigma_1 + 1$, the same bound holds for $\sigma_2$, yielding $\mathbb{E}[D_t^{\mathrm{dbl}} \mid \mathcal{F}_t] \le 4 c_\varepsilon^2 t^{-2\theta}$.
- **In `opt`:** Union bound over the first $L = 440$ steps yields $\mathbb{E}[B_t \mid \mathcal{F}_t] \le L c_\varepsilon t^{-\theta} \le C_B t^{-\theta}$.
- **In `crash`:** Coupling with a pure greedy `crash` trajectory (absorption time $T_{\mathrm{abs}}^{\mathrm{gr}}$) gives $\mathbb{E}[B_t \mid \mathcal{F}_t] = \sum_{m=0}^\infty \Pr(\sigma_1 = m \mid \mathcal{F}_t) \le c_\varepsilon t^{-\theta}\mathbb{E}[T_{\mathrm{abs}}^{\mathrm{gr}} \mid \mathcal{F}_t] \le \frac{2}{1 - q} c_\varepsilon t^{-\theta} = C_B t^{-\theta}$, since the greedy `crash` absorption times satisfy $e_g = 1 + e_s$ and $e_s = 1 + q e_g$, hence $e_g = \frac{2}{1 - q}$.
- **In Case 4:** Pure greedy $(j_0, 1)$ absorbs in at most $2$ steps, so $\mathbb{E}[B_t \mid \mathcal{F}_t] \le 2 c_\varepsilon t^{-\theta} \le C_B t^{-\theta}$.

By Markov's inequality, Tonelli's theorem, and the tower property on $\mathcal{E}_{\mathrm{init}} \in \mathcal{F}_{k_0}$,
$$\Pr(\mathcal{E}_{\mathrm{init}} \cap \mathcal{G}_{\mathrm{clean}}^c) \;\le\; \left(\sum_{t=k_0}^\infty 4 c_\varepsilon^2 t^{-2\theta}\right)\Pr(\mathcal{E}_{\mathrm{init}}) \;+\; C_B\,\mathbb{E}\!\left[\mathbf{1}_{\mathcal{E}_{\mathrm{init}}} \sum_{t=k_0}^{\tau - 1} t^{-\theta}\mathbf{1}\{t \notin \text{`wait`}\}\right].$$
Setting $a_t := \mathbf{1}\{t < \tau,\, t \notin \text{`wait`}\}$ and $A_k := \sum_{t=k_0}^k a_t = T_{(k+1)\wedge\tau}^{\mathrm{nw}}$, invariant (I3) yields $A_k \le C_T k^{1-\theta} + 1 \le (C_T + 1)(k + 1)^{1-\theta}$ for all $k \ge k_0$. Summation by parts on $[k_0, N]$ gives
$$\sum_{t=k_0}^N a_t t^{-\theta} \;=\; A_N N^{-\theta} \;+\; \sum_{t=k_0}^{N-1} A_t\big(t^{-\theta} - (t + 1)^{-\theta}\big).$$
As $N \to \infty$, $A_N N^{-\theta} = O(N^{1 - 2\theta}) \to 0$ (since $1 - 2\theta = -\frac{1}{5} < 0$), and by the Mean Value Theorem $t^{-\theta} - (t + 1)^{-\theta} \le \theta t^{-\theta - 1}$. Using $(t + 1)^{1-\theta} \le 2 t^{1-\theta}$ and $\sum_{t=k_0}^\infty t^{-2\theta} \le \frac{(k_0 - 1)^{1 - 2\theta}}{2\theta - 1}$, evaluating at $k_0 = 10^{55}$ gives factor $\approx 0.2972 < \frac{1}{3}$. $\blacksquare$

---

### Lemma 9 (Dyadic Martingale Concentration)

Define the $K + 6 = 26$ zero-initial ($M_{k_0} = 0$) $(\mathcal{F}_k)$-martingales for $k \ge k_0$:
$$M_k^{(H)} := \sum_{t=k_0}^{k-1} \mathbf{1}\{t \notin \text{Case 4}\}\Big(\Delta H_{t+1} - \mathbb{E}[\Delta H_{t+1} \mid \mathcal{F}_t]\Big),$$
$$M_k^{(\mathrm{se})} := \sum_{t=k_0}^{k-1} \mathbf{1}\{t \in \text{Case 4}\}\Big(\mathbf{1}\{S_0^{(t+1)} = s\} - \mu_s\Big), \qquad M_k^{(X)} := \sum_{t=k_0}^{k-1} \mathbf{1}\{t \in \text{`wait`}\}\Big(J_{t+1}^{(X)} - \mathbb{E}[J_{t+1}^{(X)} \mid \mathcal{F}_t]\Big),$$
$$M_k^{(x, a)} := \sum_{t=k_0}^{k-1} \mathbf{1}\{t \in \text{`wait`}\}\Big(I_{t+1}(x, a) - p^{\pi_t}(x, a)\Big) \qquad \text{for } (x, a) \in \{(s, 0), (g, 1), (g, 0)\} \cup \{(s, j)\}_{j=1}^K.$$
Set $k_n := 2^n k_0$ ($n \ge 0$), and define $\mathcal{G}_{\mathrm{mart}}$ as the event that for every $n \ge 0$ and every $k \in [k_n, 2 k_n]$, all $26$ stopped martingales satisfy:
$$\big|M_{k \wedge \tau}^{(H)}\big| \le 0.3\, C_{\mathrm{wait}} k_n^{1-\theta}, \qquad \big|M_{k \wedge \tau}^{(\mathrm{se})}\big| \le 0.4\, K C_{\mathrm{cr}} k_n^{1-\theta}, \qquad \big|M_{k \wedge \tau}^{(X)}\big| \le 0.1\, C_X k_n^{1-\theta},$$
$$\big|M_{k \wedge \tau}^{(s, 0)}\big| \le 0.02\,\mu_s k_n, \qquad \big|M_{k \wedge \tau}^{(g, 1)}\big| \le 0.02\,h_{sg} k_n,$$
$$\big|M_{k \wedge \tau}^{(g, 0)}\big| \le 0.1\,c_+^{\mathrm{cyc}} k_n^{1-\theta}, \qquad \big|M_{k \wedge \tau}^{(s, j)}\big| \le 0.1\,c_+^{\mathrm{sub}} k_n^{1-\theta} \quad (1 \le j \le K).$$
Then at $k_0 = 10^{55}$, $\Pr(\mathcal{E}_{\mathrm{init}} \cap \mathcal{G}_{\mathrm{mart}}^c) \le 10^{-100}\,\Pr(\mathcal{E}_{\mathrm{init}})$.

**Proof.** Every stopped process $M_{k \wedge \tau}^{(\cdot)}$ is a genuine $(\mathcal{F}_k)$-martingale with $M_{k_0 \wedge \tau} = 0$, and on $[k_0, (2 k_n) \wedge \tau - 1]$ invariants (I1)–(I3) give deterministic upper bounds on predictable quadratic variations at $N = 2 k_n$:
1. $M_{\cdot \wedge \tau}^{(H)}$: $R = 2 M_H$, and $\langle M_{\cdot \wedge \tau}^{(H)} \rangle_{2 k_n} \le M_H^2\big(C_{\mathrm{opt}} + C_{\mathrm{cr}} + 1 + \frac{C_p^{\mathrm{wait}}}{1 - \theta}\big)(2 k_n)^{1-\theta}$, where $C_p^{\mathrm{wait}} := c_{\mathrm{cyc},\max} + 2 K c_{\mathrm{sub},\max}$ bounds the probability that $\Delta H_{t+1} \neq 0$ during `wait`.
2. $M_{\cdot \wedge \tau}^{(\mathrm{se})}$: $R = 1$, $\langle M_{\cdot \wedge \tau}^{(\mathrm{se})} \rangle_{2 k_n} \le \mu_s(C_{\mathrm{se}} + 1)(2 k_n)^{1-\theta}$.
3. $M_{\cdot \wedge \tau}^{(X)}$: $R = 1$, $\langle M_{\cdot \wedge \tau}^{(X)} \rangle_{2 k_n} \le \frac{c_X^{\mathrm{wait}}}{1 - \theta}(2 k_n)^{1-\theta}$.
4. $M_{\cdot \wedge \tau}^{(s, j)}$ and $M_{\cdot \wedge \tau}^{(g, 0)}$: $R = 1$, $\langle M_{\cdot \wedge \tau}^{(s, j)} \rangle_{2 k_n} \le \frac{2 c_{\mathrm{sub},\max}}{1 - \theta}(2 k_n)^{1-\theta}$ and $\langle M_{\cdot \wedge \tau}^{(g, 0)} \rangle_{2 k_n} \le \frac{2 c_{\mathrm{cyc},\max}}{1 - \theta}(2 k_n)^{1-\theta}$.
5. $M_{\cdot \wedge \tau}^{(s, 0)}$ and $M_{\cdot \wedge \tau}^{(g, 1)}$: $R = 1$, $\langle M_{\cdot \wedge \tau}^{(\cdot)} \rangle_{2 k_n} \le 2 k_n$.

Applying Lemma 4 on $[k_0, 2 k_n]$ yields dyadic tail probabilities whose smallest exponent is $c_H k_0^{1-\theta} > 4.5 \times 10^{11}$ (and $> 1000$ in the exact rational lower bound certified in `Solution.lean`). Summing the geometric dyadic series over $n \ge 0$ and taking the union bound across all $26$ martingales gives $\Pr(\mathcal{E}_{\mathrm{init}} \cap \mathcal{G}_{\mathrm{mart}}^c) \le 26 \cdot 10^{-110}\,\Pr(\mathcal{E}_{\mathrm{init}}) \le 10^{-100}\,\Pr(\mathcal{E}_{\mathrm{init}})$. $\blacksquare$

---

## 7. Reachability from $Q_0 \equiv 0$, Bootstrap Closure, and Proof of Theorem 1

### Lemma 10 (Positive-Probability Reachability of $\mathcal{B}(k_0)$ from $Q_0 \equiv 0$)

Starting from $Q_0 \equiv 0, N_0 \equiv 0$, we have $\Pr(\mathcal{E}_{\mathrm{init}}) = \Pr\big((N_{k_0}, Q_{k_0}) \in \mathcal{B}(k_0)\big) > 0$.

**Proof.** Set $m_s := \mu_s k_0 = 10^{51}$ and $m_g := h_{sg} k_0 = 9999 \cdot 10^{51}$, noting $m_g + K < k_0$. Consider the explicit $7$-block finite-prefix trajectory event across episodes $1, \dots, k_0$:
- **Rollout $1$:** $g \xrightarrow{1} \perp$ (visits $(g, 1)$, return $r_e = 5$).
- **Rollout $2$:** $g \xrightarrow{0} s \xrightarrow{1} \perp$ (visits $(g, 0)$ with return $1 + \xi'_2 + \gamma(r_0 + \xi_2)$ and $(s, 1)$ with return $r_0 + \xi_2$).
- **Rollouts $3, \dots, K + 1$ ($19$ rollouts):** For each $j = 2, \dots, K$, execute $s \xrightarrow{j} \perp$ (visits $(s, j)$, return $r_0 + \xi$).
- **Rollout $K + 2$:** $s \xrightarrow{0} g \xrightarrow{0} s \xrightarrow{0} g \xrightarrow{1} \perp$ (first-visit returns: $G(s, 0) = \gamma(1 + \xi'_{K+2} + \gamma^2 r_e)$, $G(g, 0) = 1 + \xi'_{K+2} + \gamma^2 r_e$, $G(g, 1) = r_e$).
- **Next $m_s - 1$ rollouts:** $s \xrightarrow{0} g \xrightarrow{1} \perp$ (visits $(s, 0)$ with return $q_s^*$ and $(g, 1)$ with return $r_e$).
- **Next $m_g - m_s - 1$ rollouts:** $g \xrightarrow{1} \perp$ (visits $(g, 1)$ with return $r_e$).
- **Final $k_0 - m_g - K$ rollouts:** $\perp \xrightarrow{0} \perp$ (updates no action at $s$ or $g$).

For every realization of the noises $\xi, \xi' \in [-\eta, \eta]$, direct arithmetic at episode $k_0$ yields:
- $N_{k_0}(s, 0) = m_s$, $N_{k_0}(g, 1) = m_g$, $N_{k_0}(g, 0) = 2$, $N_{k_0}(s, j) = 1$ ($1 \le j \le K$);
- $X_{k_0} = \gamma(1 + \xi'_{K+2} - (1 - \gamma^2) r_e) \in [0.890505, 0.892485] \subset (0, 1]$;
- $W_{k_0} = \big(1 + \xi'_2 + \gamma(r_0 + \xi_2) - r_e\big) + \big(1 + \xi'_{K+2} + \gamma^2 r_e - r_e\big) \in [-37.75249, -37.74651] \subset [-(r_e + B_{\max}), 0)$;
- $Y_{k_0, j} = r_0 + \xi - q_s^* \in [-39.951, -39.949] \subset (-\infty, 0)$ for every $1 \le j \le K$;
- $H_{k_0} = 2 W_{k_0} - \sum_{j=1}^K Y_{k_0, j} \le 723.52698 < 726$.

Hence this cylinder event is contained in $\mathcal{E}_{\mathrm{init}}$. Because $\mu_0$ has full support, every transition used has probability $\ge 1 - q > 0$, every rollout absorbs within at most $4$ steps, and at every $0 \le t < k_0$ along the prefix every action at $x \in \{s, g\}$ has selection probability at least $\frac{(1 + (K + 1)k_0)^{-\theta}}{K + 1} > 0$ (and at least $\frac{(1 + k_0)^{-\theta}}{K + 1}$ since $N_t(x) < k_0$ along this prefix), the cylinder event has strictly positive product measure, proving $\Pr(\mathcal{E}_{\mathrm{init}}) > 0$. $\blacksquare$

---

### Proof of Theorem 1

Define the good event $\mathcal{G}_{\mathrm{good}} := \mathcal{G}_{\mathrm{notie}} \cap \mathcal{G}_{\mathrm{clean}} \cap \mathcal{G}_{\mathrm{mart}}$.

**Step 1 (Deterministic bootstrap closure: $\mathcal{E}_{\mathrm{init}} \cap \mathcal{G}_{\mathrm{good}} \subseteq \{\tau = \infty\}$).**
Suppose toward a contradiction that $\mathcal{E}_{\mathrm{init}} \cap \mathcal{G}_{\mathrm{good}}$ holds and $\tau < \infty$. Since $\tau > k_0$, there exists $n \ge 0$ with $\tau \in [k_n, 2 k_n]$ (so $k_n \le \tau$). Every $t \in [k_0, \tau - 1]$ satisfies $t < \tau$ and $B_t = D_t^{\mathrm{dbl}} = 0$, so Lemmas 6 and 7 apply on $[k_0, \tau]$. We close all five invariants strictly at $k = \tau$ in strictly acyclic order:

1. **Closing (I3):** Decompose
   $$H_\tau - H_{k_0} \;=\; \sum_{t=k_0}^{\tau - 1} \mathbf{1}\{t \in \text{Case 4}\}\,\Delta H_{t+1} \;+\; \sum_{t=k_0}^{\tau - 1} \mathbf{1}\{t \notin \text{Case 4}\}\,\mathbb{E}[\Delta H_{t+1} \mid \mathcal{F}_t] \;+\; M_\tau^{(H)}.$$
   Applying Lemma 6(3), Lemma 7 (with $\sum_{t=k_0}^{\tau - 1} t^{-\theta} \le \frac{\tau^{1-\theta}}{1-\theta}$), and $|M_\tau^{(H)}| \le 0.3 C_{\mathrm{wait}} \tau^{1-\theta}$ ($\mathcal{G}_{\mathrm{mart}}$):
   $$H_\tau - H_{k_0} \;\le\; \beta K B_{\max, Y}^{\mathrm{se}}\, T_\tau^{\mathrm{cr}} \;+\; 1.4\, C_{\mathrm{wait}} \tau^{1-\theta} \;-\; \frac{\delta_{\mathrm{opt}}}{2} T_\tau^{\mathrm{opt}} \;-\; \left(\delta_{\mathrm{cr}} - \frac{\tilde\delta_{\mathrm{cr}}}{2}\right) T_\tau^{\mathrm{cr}}.$$
   Using $\delta_{\mathrm{cr}} - \beta K B_{\max, Y}^{\mathrm{se}} = \tilde\delta_{\mathrm{cr}}$, $-H_\tau \le H_{\mathrm{low}}$ (Lemma 6(2)), and $H_{k_0} + H_{\mathrm{low}} \le 726 + H_{\mathrm{low}} \le 0.1 C_{\mathrm{wait}} \tau^{1-\theta}$ gives
   $$\frac{\delta_{\mathrm{opt}}}{2} T_\tau^{\mathrm{opt}} \;+\; \frac{\tilde\delta_{\mathrm{cr}}}{2} T_\tau^{\mathrm{cr}} \;\le\; 1.5\, C_{\mathrm{wait}} \tau^{1-\theta},$$
   whence $T_\tau^{\mathrm{opt}} \le 0.75\, C_{\mathrm{opt}} \tau^{1-\theta}$ and $T_\tau^{\mathrm{cr}} \le 0.75\, C_{\mathrm{cr}} \tau^{1-\theta}$. Next, by Lemma 6(3) and $\mathcal{G}_{\mathrm{mart}}$,
   $$T_\tau^{\mathrm{se}} \;=\; \frac{1}{\mu_s}\!\left(\sum_{j=1}^K m_j(\tau) - M_\tau^{(\mathrm{se})}\right) \;\le\; \frac{K}{\mu_s}(0.75\, C_{\mathrm{cr}} + 0.4\, C_{\mathrm{cr}})\tau^{1-\theta} \;=\; 0.575\, C_{\mathrm{se}} \tau^{1-\theta} \;<\; C_{\mathrm{se}} \tau^{1-\theta}.$$
2. **Closing (I4):** By Lemma 6(1)–(2), $X_\tau \ge X_{k_0} > 0$, and with $1 \le 0.05 C_X \tau^{1-\theta}$ and $|M_\tau^{(X)}| \le 0.1 C_X \tau^{1-\theta}$,
   $$X_\tau \;\le\; X_{k_0} + V_{\max}(g) T_\tau^{\mathrm{opt}} + \frac{c_X^{\mathrm{wait}}}{1 - \theta}\tau^{1-\theta} + |M_\tau^{(X)}| \;\le\; 0.65\, C_X \tau^{1-\theta} \;<\; C_X \tau^{1-\theta}.$$
3. **Closing (I2):** For each $j \in \{1, \dots, K\}$, visits to $(s, j)$ occur during `wait`, `opt`, `crash`, or non-empty Case 4 (at most $m_j(\tau) \le T_\tau^{\mathrm{cr}}$), giving
   $$N_\tau(s, j) \;\le\; N_{k_0}(s, j) + \frac{2 c_{\mathrm{sub},\max}}{1 - \theta}\tau^{1-\theta} + |M_\tau^{(s, j)}| + T_\tau^{\mathrm{opt}} + 2 T_\tau^{\mathrm{cr}} \;\le\; 0.85\, c_+^{\mathrm{sub}} \tau^{1-\theta} \;<\; c_+^{\mathrm{sub}} \tau^{1-\theta}.$$
   Since $(g, 0)$ is unvisited during Case 4 on $\{B_t = 0\}$, the identical calculation gives $N_\tau(g, 0) \le 0.85\, c_+^{\mathrm{cyc}} \tau^{1-\theta} < c_+^{\mathrm{cyc}} \tau^{1-\theta}$.
4. **Closing (I1):** Using Lemma 5(1) on `wait` steps, $T_\tau^{\mathrm{nw}} \le 0.01\,\mu_s \tau$, $\sum_{t=k_0}^{\tau - 1} \mathbf{1}\{t \in \text{`wait`}\}\,|p^{\pi_t}(s, 0) - \mu_s| \le 0.005\,\mu_s \tau$, $|N_{k_0}(s, 0) - \mu_s k_0| \le 0.05\,\mu_s \tau$, $|M_\tau^{(s, 0)}| \le 0.02\,\mu_s \tau$, and $\sum_{j=1}^K N_\tau(s, j) \le 0.005\,\mu_s \tau$, we obtain $|N_\tau(s, 0) - \mu_s \tau| \le 0.085\,\mu_s \tau$, hence $0.915\,\mu_s \tau \le N_\tau(s, 0) \le N_\tau(s) \le 1.090\,\mu_s \tau$. Identically, $0.915\,h_{sg}\tau \le N_\tau(g, 1) \le N_\tau(g) \le 1.090\,h_{sg}\tau$.
5. **Closing (I5):** By $\mathcal{G}_{\mathrm{clean}}$, $B_{\tau - 1} = D_{\tau - 1}^{\mathrm{dbl}} = 0$. Since (I1)–(I2) hold at $\tau$, $N_\tau(s, 0) \ge 0.9\,\mu_s \tau > c_+^{\mathrm{sub}} \tau^{1-\theta} \ge \max_j N_\tau(s, j) \ge 1$ and $N_\tau(g, 0), N_\tau(g, 1) \ge 1$, so $E_\tau$ holds; by $\mathcal{G}_{\mathrm{notie}}$, no tie occurs at $\tau$.

All five invariants hold at $\tau$, contradicting the definition of $\tau$. Hence $\mathcal{E}_{\mathrm{init}} \cap \mathcal{G}_{\mathrm{good}} \subseteq \{\tau = \infty\}$.

**Step 2 (Positive trapping probability).** By Lemmas 3, 8, and 9,
$$\Pr(\mathcal{E}_{\mathrm{init}} \cap \mathcal{G}_{\mathrm{good}}^c) \;\le\; 0 + \frac{1}{3}\Pr(\mathcal{E}_{\mathrm{init}}) + 10^{-100}\Pr(\mathcal{E}_{\mathrm{init}}) \;\le\; \frac{1}{2}\Pr(\mathcal{E}_{\mathrm{init}}).$$
Hence by Step 1 and Lemma 10,
$$\Pr(\tau = \infty) \;\ge\; \Pr(\mathcal{E}_{\mathrm{init}} \cap \mathcal{G}_{\mathrm{good}}) \;\ge\; \frac{1}{2}\Pr(\mathcal{E}_{\mathrm{init}}) \;>\; 0.$$

**Step 3 (Failure of value convergence on $\{\tau = \infty\}$).** On $\{\tau = \infty\}$, for every $k \ge k_0$, $T_k^{\mathrm{nw}} \le C_T k^{1-\theta} = o(k)$, so the set $\mathcal{K}_{\mathrm{wait}} := \{k \ge k_0 : k \in \text{`wait`}\}$ has asymptotic density $1$ and is infinite. For every $k \in \mathcal{K}_{\mathrm{wait}}$, Lemma 2 gives
$$\|V^{\pi_k} - V^{\pi_{\mathrm{wait}}}\|_\infty \;\le\; \frac{2 B_{\max}}{1 - \gamma}\, c_\varepsilon k^{-\theta} \;\xrightarrow{k \to \infty}\; 0.$$
Since $V^*(g) - V^{\pi_{\mathrm{wait}}}(g) = \frac{9005}{199} > 45$, on $\{\tau = \infty\}$ we have
$$\limsup_{k\to\infty} \|V^{\pi_k} - V^*\|_\infty \;\ge\; \lim_{\substack{k \to \infty \\ k \in \mathcal{K}_{\mathrm{wait}}}} \big|V^*(g) - V^{\pi_k}(g)\big| \;=\; \frac{9005}{199} \;>\; 0,$$
so $\|V^{\pi_k} - V^*\|_\infty \not\to 0$. Consequently,
$$\Pr\!\left[\lim_{k\to\infty} \|V^{\pi_k} - V^*\|_\infty = 0\right] \;\le\; 1 - \Pr(\tau = \infty) \;\le\; 1 - \frac{1}{2}\Pr(\mathcal{E}_{\mathrm{init}}) \;<\; 1,$$
completing the disproof of FRL-123. $\blacksquare$
