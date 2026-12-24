# Polynomial-Episode REINFORCE from Episode Totals via Surgical Bonus Steering and Side-Channel Readout

**Yes.** There exist a single deterministic, path-only controller rule and explicit polynomials
$$Q(S, A, H, 1/\varepsilon) = 4 \cdot 10^{43}\, S^{23} A^{17} H^{48} \varepsilon^{-18}, \qquad P(S, A, H, 1/\varepsilon) = 10^{74}\, S^{37} A^{29} H^{77} \varepsilon^{-30}$$
such that for **every** finite episodic tabular MDP $M$ with $S \ge 1$ states, $A \ge 1$ actions, horizon $H \ge 1$, fixed known starting state $s_1$, unknown time-independent transitions and $[0, 1]$-valued local reward laws, and **every** $\varepsilon \in (0, 1)$:

1. Every chosen exploration bonus entry lies in $[0, Q(S, A, H, 1/\varepsilon)]$ on **every** path history;
2. Before each batch $k$, the bonus table $b^{(k)}$, step size $\eta_k \in [0, \infty)$, batch size $B_k \in \mathbb{Z}_{\ge 1}$, and stopping decision depend **only** on $(S, A, H, \varepsilon, s_1)$ and prior state-action paths $\mathcal{D}^{\mathrm{path}}_{<k}$ (never directly on prior episode returns $Y$, and requiring no private random seed);
3. The learner executes the exact full-score Euclidean softmax REINFORCE update from $\theta^{(0)} = 0$, stops deterministically within $K_{\max}(S, A, H, 1/\varepsilon)$ batches, and satisfies $\sum_{k=0}^{K-1} B_k \le P(S, A, H, 1/\varepsilon)$ deterministically (hence almost surely);
4. Selecting the final iterate ($w_K = 1$, using zero extra episodes) yields
   $$\Pr_M\!\left(J^\star - J(\widehat{\pi}_{\mathrm{out}}) \le \varepsilon\right) \ge \frac{5}{6} > \frac{2}{3}$$
   uniformly over all admitted MDPs—including instances with arbitrarily small suboptimality gaps, action ties, arbitrary Borel reward laws on $[0, 1]$, and arbitrarily rare transitions.

This settles [FRL-594](statement.md) affirmatively. Every definition, analytic lemma, parameter bound, Giry-kernel multi-batch interaction measure, concentration inequality, and theorem in Sections 1–6 is formally verified in Lean 4.24.0 in [`Solution.lean`](Solution.lean) using only standard foundational axioms; see [the correspondence audit](review/scope.md).

---

## 1. Formal Model and Interaction Protocol

Fix positive integers $S, A, H \ge 1$, finite state and action sets $\mathcal{S}$ ($|\mathcal{S}| = S$) and $\mathcal{A}$ ($|\mathcal{A}| = A$), stages $[H] := \{1, \dots, H\}$, and a fixed known starting state $s_1 \in \mathcal{S}$. *(In `Solution.lean`, stages are $0$-indexed via `Fin H`, with initial state `τ.states 0 = M.start` and terminal successor `τ.states (Fin.last H)`; all identities are shift-invariant.)*

1. **Tabular episodic MDP $M = (\mathcal{S}, \mathcal{A}, H, s_1, P, \mathcal{R})$.**
   - Stationary transition kernel $P : \mathcal{S} \times \mathcal{A} \to \Delta(\mathcal{S})$.
   - Stationary local reward laws $\mathcal{R}(s, a)$: Borel probability measures supported on $[0, 1]$, with mean $r(s, a) := \int_{[0, 1]} x\,\mathcal{R}(s, a)(dx) \in [0, 1]$.
   - Under a Markov policy $\pi = (\pi_1, \dots, \pi_H)$ ($\pi_h(\cdot \mid s) \in \Delta(\mathcal{A})$), an episode starts at $s_1$ and for $h = 1, \dots, H$ samples $a_h \sim \pi_h(\cdot \mid s_h)$, then conditionally independently draws $r_h \sim \mathcal{R}(s_h, a_h)$ and $s_{h+1} \sim P(\cdot \mid s_h, a_h)$ given $(s_h, a_h)$.
   - The observed path is $\tau := (s_1, a_1, s_2, \dots, s_H, a_H, s_{H+1}) \in \mathcal{T} := \mathcal{S} \times (\mathcal{A} \times \mathcal{S})^H$, and the observed episode total is $Y := \sum_{h=1}^H r_h \in [0, H]$.
   - For any reward table $\rho : [H] \times \mathcal{S} \times \mathcal{A} \to \mathbb{R}$, define $V^{\rho, \pi}_{H+1}(s) := 0$,
     $$Q^{\rho, \pi}_h(s, a) := \rho(h, s, a) + \sum_{s' \in \mathcal{S}} P(s' \mid s, a) V^{\rho, \pi}_{h+1}(s'), \qquad V^{\rho, \pi}_h(s) := \sum_{a \in \mathcal{A}} \pi_h(a \mid s) Q^{\rho, \pi}_h(s, a),$$
     and $J_\rho(\pi) := V^{\rho, \pi}_1(s_1)$. For the true unbonused reward $\rho(h, s, a) = r(s, a)$, write $Q^\pi_h, V^\pi_h, J(\pi) := J_r(\pi)$, and $J^\star := \sup_\pi J(\pi) = J(\pi^\star)$ (attained by a deterministic Markov policy $\pi^\star$). Let $d^\pi_h(s) := \Pr_{\pi, M}(s_h = s)$ denote the stage-$h$ state occupancy.

2. **Softmax actor and full-score Euclidean REINFORCE update.**
   - Parameter space $\Theta := \mathbb{R}^{H \times S \times A}$, initialized at $\theta^{(0)} := 0$.
   - Softmax policy $\pi_\theta(a \mid h, s) := \sigma(\theta_{h, s})_a := e^{\theta_{h, s, a}} / \sum_{a' \in \mathcal{A}} e^{\theta_{h, s, a'}}$.
   - For trajectory $\tau$, the episode log-policy gradient sum is $g(\theta, \tau) \in \Theta$ with coordinates
     $$g_{h, s, a}(\theta, \tau) := \frac{\partial}{\partial \theta_{h, s, a}} \sum_{h'=1}^H \log \pi_\theta(a_{h'} \mid h', s_{h'}) = \mathbf{1}[s_h = s]\!\left(\mathbf{1}[a_h = a] - \pi_\theta(a \mid h, s)\right).$$
   - Before batch $k = 0, 1, \dots$, using only $(S, A, H, \varepsilon, s_1)$ and the prior state-action paths $\mathcal{D}^{\mathrm{path}}_{<k} = \{\tau_{j, i} : 0 \le j < k,\; 1 \le i \le B_j\}$, the controller either **stops** ($K := k$) or selects a nonnegative bonus table $b^{(k)} : [H] \times \mathcal{S} \times \mathcal{A} \to [0, Q(S, A, H, 1/\varepsilon)]$, a finite nonnegative step size $\eta_k \in [0, \infty)$, and an integer batch size $B_k \in \mathbb{Z}_{\ge 1}$.
   - During batch $k$, $\theta^{(k)}$ and $b^{(k)}$ remain frozen while $B_k$ independent episodes $(\tau_{k, i}, Y_{k, i})_{i=1}^{B_k}$ are rolled out under $\pi^{(k)} := \pi_{\theta^{(k)}}$. Writing $B^{\mathrm{path}}_{k, i} := \sum_{h=1}^H b^{(k)}_{h, s_h^{k, i}, a_h^{k, i}}$, the actor updates by
     $$\theta^{(k+1)} := \theta^{(k)} + \frac{\eta_k}{B_k} \sum_{i=1}^{B_k} \left(Y_{k, i} + B^{\mathrm{path}}_{k, i}\right) g(\theta^{(k)}, \tau_{k, i}). \tag{1}$$
   - Upon stopping at $K$, the learner selects mixture weights $w \in \Delta(\{0, \dots, K\})$ without extra episodes, yielding evaluated return $J(\widehat{\pi}_{\mathrm{out}}) = \sum_{k=0}^K w_k J(\pi^{(k)})$.

Throughout, for $z \in \mathbb{R}^A$ we write $\|z\|_1 := \sum_a |z_a|$, $\|z\|_2 := (\sum_a z_a^2)^{1/2}$, $\|z\|_\infty := \max_a |z_a|$, $\mathrm{span}(z) := \max_a z_a - \min_a z_a$, $\mathbf{1}^\perp := \{z \in \mathbb{R}^A : \sum_a z_a = 0\}$, and $\mathrm{TV}(\mu, \nu) := \frac{1}{2}\sum_\omega |\mu(\omega) - \nu(\omega)|$.

---

## 2. Core Analytic Lemmas

### Lemma 1 (Softmax Properties and Elementary Contraction)

Let $A \ge 2$ and $\sigma : \mathbb{R}^A \to \Delta(\mathcal{A})$ be the softmax map. Then:
1. **$\ell_2$-to-$\ell_1$ Lipschitzness:** $\|\sigma(z') - \sigma(z)\|_1 \le \|z' - z\|_2$ for all $z, z' \in \mathbb{R}^A$.
2. **Euclidean non-expansiveness:** For every $\alpha \in [0, 2]$, $f_\alpha(z) := z - \alpha\,\sigma(z)$ satisfies $\|f_\alpha(z') - f_\alpha(z)\|_2 \le \|z' - z\|_2$ for all $z, z' \in \mathbb{R}^A$.
3. **Gradient norm bound:** For every $a \in \mathcal{A}$ and $p \in \Delta(\mathcal{A})$, $\|e_a - p\|_2 \le \sqrt{2}$.
4. **Span and probability floor:** For all $z, w \in \mathbb{R}^A$, $c \in \mathbb{R}$, and $\lambda \in [0, 1]$:
   - $\mathrm{span}(z + c\mathbf{1}) = \mathrm{span}(z)$, $\mathrm{span}(z + w) \le \mathrm{span}(z) + 2\|w\|_\infty \le \mathrm{span}(z) + 2\|w\|_2$, and $\mathrm{span}((1 - \lambda)z + \lambda w) \le (1 - \lambda)\mathrm{span}(z) + \lambda\mathrm{span}(w)$;
   - if $z \in \mathbf{1}^\perp$, then $\|z\|_\infty \le \mathrm{span}(z)$ and $\|z\|_2 \le \sqrt{A}\,\mathrm{span}(z)$;
   - $\sigma(z)_a \ge \frac{1}{A} e^{-\mathrm{span}(z)}$ for all $a \in \mathcal{A}$;
   - if $\|z' - z\|_\infty \le \Delta$, then $e^{-2\Delta}\sigma(z)_a \le \sigma(z')_a \le e^{2\Delta}\sigma(z)_a$ for all $a \in \mathcal{A}$.

**Proof.**
Set $\delta := z' - z$ and $q(t) := \sigma(z + t\delta)$ for $t \in [0, 1]$, so $q'(t) = M_{q(t)}\delta$ where $(M_q v)_a = q_a(v_a - \bar{v})$ with $\bar{v} := \sum_{a'} q_{a'} v_{a'}$.
1. By Cauchy–Schwarz, $\|q'(t)\|_1 = \sum_a q(t)_a |\delta_a - \bar{\delta}_t| \le \sqrt{\sum_a q(t)_a(\delta_a - \bar{\delta}_t)^2} \le \sqrt{\sum_a q(t)_a \delta_a^2} \le \|\delta\|_\infty \le \|\delta\|_2$. Integrating over $t \in [0, 1]$ gives (1).
2. Because $q_a \in [0, 1]$ implies $q_a^2 \le q_a$, we have $v^\top M_q v = \sum_a q_a (v_a - \bar{v})^2 \ge 0$ and $\|M_q v\|_2^2 = \sum_a q_a^2 (v_a - \bar{v})^2 \le v^\top M_q v$. Hence for $\alpha \in [0, 2]$,
   $$\|(I - \alpha M_q)v\|_2^2 = \|v\|_2^2 - 2\alpha(v^\top M_q v) + \alpha^2\|M_q v\|_2^2 \le \|v\|_2^2 - \alpha(2 - \alpha)(v^\top M_q v) \le \|v\|_2^2.$$
   Integrating $\frac{d}{dt} f_\alpha(z + t\delta) = (I - \alpha M_{q(t)})\delta$ over $[0, 1]$ yields (2).
3. $\|e_a - p\|_2^2 = (1 - p_a)^2 + \sum_{a' \ne a} p_{a'}^2 \le (1 - p_a)^2 + (\sum_{a' \ne a} p_{a'})^2 = 2(1 - p_a)^2 \le 2$.
4. Shift-invariance, subadditivity, and convexity of $\mathrm{span}$ are immediate. If $z \in \mathbf{1}^\perp$, then $\min_b z_b \le 0 \le \max_b z_b$, so $|z_a| \le \mathrm{span}(z)$ and $\|z\|_2 \le \sqrt{A}\,\mathrm{span}(z)$. Also $\sigma(z)_a = (\sum_{a'} e^{z_{a'} - z_a})^{-1} \ge (A e^{\mathrm{span}(z)})^{-1}$, and $|z'_b - z_b| \le \Delta$ implies $e^{-\Delta} e^{z_b} \le e^{z'_b} \le e^\Delta e^{z_b}$, giving the ratio bound. $\blacksquare$

---

### Lemma 2 (Deterministic Shadow-Logit Tracking and $\mathbf{1}^\perp$ Invariance)

Define the path-only shadow iterates $\widehat{\theta}^{(k)} \in \Theta$ recursively by $\widehat{\theta}^{(0)} := 0$ and
$$\widehat{\theta}^{(k+1)}_{h, s} := \widehat{\theta}^{(k)}_{h, s} + \frac{\eta_k}{B_k} \sum_{i=1}^{B_k} B^{\mathrm{path}}_{k, i}\,\mathbf{1}[s_h^{k, i} = s]\!\left(e_{a_h^{k, i}} - \sigma(\widehat{\theta}^{(k)}_{h, s})\right). \tag{2}$$
Suppose that for every batch $j < k$,
$$\eta_j \cdot \max_{\tau \in \mathcal{T}} \sum_{h=1}^H b^{(j)}_{h, s_h, a_h} \le 1. \tag{3}$$
Then **deterministically** (for every realization of paths and rewards in $[0, H]$) and for every $(h, s) \in [H] \times \mathcal{S}$:
1. $\theta^{(k)}_{h, s} \in \mathbf{1}^\perp$ and $\widehat{\theta}^{(k)}_{h, s} \in \mathbf{1}^\perp$;
2. $\|\theta^{(k)}_{h, s} - \widehat{\theta}^{(k)}_{h, s}\|_2 \le \sqrt{2}\,H \sum_{j=0}^{k-1} \eta_j$.

**Proof.**
Part 1 follows by induction since $\theta^{(0)} = \widehat{\theta}^{(0)} = 0 \in \mathbf{1}^\perp$ and $\sum_{a'} (e_a - p)_{a'} = 0$. For Part 2, subtract (2) from (1) at coordinate $(h, s)$; the $e_{a_h^{k, i}}$ bonus terms cancel identically, leaving
$$\theta^{(k+1)}_{h, s} - \widehat{\theta}^{(k+1)}_{h, s} = \left(f_{\alpha_{k, h, s}}(\theta^{(k)}_{h, s}) - f_{\alpha_{k, h, s}}(\widehat{\theta}^{(k)}_{h, s})\right) + \frac{\eta_k}{B_k} \sum_{i=1}^{B_k} Y_{k, i}\,\mathbf{1}[s_h^{k, i} = s]\!\left(e_{a_h^{k, i}} - \sigma(\theta^{(k)}_{h, s})\right),$$
where $\alpha_{k, h, s} := \frac{\eta_k}{B_k}\sum_{i=1}^{B_k} B^{\mathrm{path}}_{k, i}\,\mathbf{1}[s_h^{k, i} = s] \in [0, 1]$ by $b^{(k)} \ge 0$, $\eta_k \ge 0$, and (3). Applying Lemma 1(2), the triangle inequality, $Y_{k, i} \in [0, H]$, and Lemma 1(3) gives $\|\theta^{(k+1)}_{h, s} - \widehat{\theta}^{(k+1)}_{h, s}\|_2 \le \|\theta^{(k)}_{h, s} - \widehat{\theta}^{(k)}_{h, s}\|_2 + \sqrt{2}\,H\eta_k$. Summing over $j < k$ completes the induction. $\blacksquare$

---

### Lemma 3 (Full-Score REINFORCE Identity and Surgical Laser Expectations)

1. **Exact full-score REINFORCE identity.** For any $\theta \in \Theta$ ($\pi := \pi_\theta$), any bonus table $b : [H] \times \mathcal{S} \times \mathcal{A} \to \mathbb{R}_{\ge 0}$, and any $(h, s, a)$, writing $\tilde{Y} := Y + \sum_{h'=1}^H b_{h', s_{h'}, a_{h'}}$ and $\rho(h', s', a') := r(s', a') + b_{h', s', a'}$,
   $$\mathbb{E}_{\pi, M}\!\left[\tilde{Y}\,g_{h, s, a}(\theta, \tau)\right] = d^\pi_h(s)\,\pi(a \mid h, s)\!\left(Q^{\rho, \pi}_h(s, a) - V^{\rho, \pi}_h(s)\right).$$
2. **Surgical laser construction.** Fix a stage $h^* \in [H]$, an active set $\mathcal{A}_{h^*} \subseteq \mathcal{S}$, target logits $\theta^{\mathrm{target}}_{h^*, s} \in \mathbf{1}^\perp$ ($s \in \mathcal{A}_{h^*}$), true logits $\theta \in \Theta$ ($p_{h, s} := \sigma(\theta_{h, s})$), and shadow logits $\widehat{\theta} \in \Theta$ ($\widehat{p}_{h, s} := \sigma(\widehat{\theta}_{h, s})$) satisfying $\widehat{\theta}_{h^*, s} \in \mathbf{1}^\perp$ for $s \in \mathcal{A}_{h^*}$ and $\|\theta_{h, s} - \widehat{\theta}_{h, s}\|_2 \le \epsilon_\theta$ for all $(h, s)$. For $s \in \mathcal{A}_{h^*}$, set $\widehat{u}_s := \theta^{\mathrm{target}}_{h^*, s} - \widehat{\theta}_{h^*, s} \in \mathbf{1}^\perp$,
   $$\beta_s := \begin{cases} \min\!\left(\dfrac{\min_{a \in \mathcal{A}} \widehat{p}_{h^*, s, a}}{2\|\widehat{u}_s\|_\infty},\; \dfrac{1}{2}\right) & \text{if } \widehat{u}_s \ne 0, \\[6pt] 0 & \text{if } \widehat{u}_s = 0, \end{cases} \qquad v_s := \beta_s \widehat{u}_s \in \mathbf{1}^\perp,$$
   and define the normalized stage-$h^*$ bonus table $\tilde{b} : [H] \times \mathcal{S} \times \mathcal{A} \to \mathbb{R}$ by
   $$\tilde{b}_{h, s, a} := \begin{cases} \dfrac{1}{2} + \dfrac{v_{s, a}}{\widehat{p}_{h^*, s, a}} & \text{if } h = h^* \text{ and } s \in \mathcal{A}_{h^*}, \\[6pt] \dfrac{1}{2} & \text{if } h = h^* \text{ and } s \notin \mathcal{A}_{h^*}, \\[4pt] 0 & \text{if } h \ne h^*. \end{cases} \tag{4}$$
   Then:
   - **(a) Boundedness:** $\tilde{b}_{h, s, a} \in [0, 1]$ everywhere, and $\tilde{B}^{\mathrm{path}}(\tau) := \sum_{h=1}^H \tilde{b}_{h, s_h, a_h} = \tilde{b}_{h^*, s_{h^*}, a_{h^*}} \in [0, 1]$.
   - **(b) Off-target isolation:** Whenever $h \ne h^*$ or ($h = h^*$ and $s \notin \mathcal{A}_{h^*}$), $\|\mathbb{E}_{\pi_\theta, M}[\tilde{B}^{\mathrm{path}}(\tau)\,g_{h, s}(\theta, \tau)]\|_2 \le \epsilon_\theta$.
   - **(c) On-target accuracy:** For every $s \in \mathcal{A}_{h^*}$, $\|\mathbb{E}_{\pi_\theta, M}[\tilde{B}^{\mathrm{path}}(\tau)\,g_{h^*, s}(\theta, \tau)] - d^{\pi_\theta}_{h^*}(s)\,v_s\|_2 \le \epsilon_\theta$.

**Proof.**
1. Split $\tilde{Y} = \tilde{Y}_{<h} + \tilde{Y}_{\ge h}$. Given $\mathcal{F}_h := \sigma(s_1, a_1, r_1, \dots, s_h)$, $\tilde{Y}_{<h}$ and $\mathbf{1}[s_h = s]$ are $\mathcal{F}_h$-measurable while $\mathbb{E}[\mathbf{1}[a_h = a] - \pi(a \mid h, s) \mid \mathcal{F}_h] = 0$, so the prefix term vanishes. For $\tilde{Y}_{\ge h}$, conditional independence of local rewards and the Markov property give $\mathbb{E}[\tilde{Y}_{\ge h} \mid s_h = s, a_h = a] = Q^{\rho, \pi}_h(s, a)$ and $\mathbb{E}[\tilde{Y}_{\ge h} \mid s_h = s] = V^{\rho, \pi}_h(s)$, yielding the identity.
2. **(a)** Since $\widehat{p}_{h^*, s, a} > 0$, $|v_{s, a} / \widehat{p}_{h^*, s, a}| \le \frac{1}{2}$ by definition of $\beta_s$, so $\tilde{b}_{h, s, a} \in [0, 1]$ and $\tilde{B}^{\mathrm{path}}(\tau) = \tilde{b}_{h^*, s_{h^*}, a_{h^*}} \in [0, 1]$.

   For **(b)–(c)**, apply Part 1 to $\tilde{b}$ alone ($r \equiv 0$). At stage $h^*$: $V^{\tilde{b}, \pi_\theta}_{h^*}(s') = \frac{1}{2}$ for $s' \notin \mathcal{A}_{h^*}$, whereas for $s' \in \mathcal{A}_{h^*}$, using $\sum_{a'} v_{s', a'} = 0$ and Lemma 1(1),
   $$V^{\tilde{b}, \pi_\theta}_{h^*}(s') = \frac{1}{2} + \underbrace{\sum_{a' \in \mathcal{A}} (p_{h^*, s', a'} - \widehat{p}_{h^*, s', a'})\frac{v_{s', a'}}{\widehat{p}_{h^*, s', a'}}}_{=: \rho_{s'}}, \qquad |\rho_{s'}| \le \frac{1}{2}\|p_{h^*, s'} - \widehat{p}_{h^*, s'}\|_1 \le \frac{1}{2}\epsilon_\theta.$$
   Checking the four coordinate cases (using $\|\cdot\|_2 \le \|\cdot\|_1$):
   - $h > h^*$: $Q^{\tilde{b}}_h \equiv V^{\tilde{b}}_h \equiv 0$, so the expectation is $0$.
   - $h = h^*, s \notin \mathcal{A}_{h^*}$: $Q^{\tilde{b}}_{h^*}(s, a) = \frac{1}{2} = V^{\tilde{b}}_{h^*}(s)$, so the expectation is $0$.
   - $h < h^*$: both $Q^{\tilde{b}}_h(s, a)$ and $V^{\tilde{b}}_h(s)$ are convex combinations of $\{V^{\tilde{b}}_{h^*}(s') : s' \in \mathcal{S}\} \subseteq [\frac{1}{2} - \frac{1}{2}\epsilon_\theta, \frac{1}{2} + \frac{1}{2}\epsilon_\theta]$, so $|Q^{\tilde{b}}_h(s, a) - V^{\tilde{b}}_h(s)| \le \epsilon_\theta$ and the $\ell_1$ (hence $\ell_2$) norm is at most $\epsilon_\theta$.
   - $h = h^*, s \in \mathcal{A}_{h^*}$: $p_{h^*, s, a}(v_{s, a}/\widehat{p}_{h^*, s, a} - \rho_s) - v_{s, a} = (p_{h^*, s, a} - \widehat{p}_{h^*, s, a})(v_{s, a}/\widehat{p}_{h^*, s, a}) - p_{h^*, s, a}\rho_s$; summing absolute values over $a$ gives at most $d^{\pi_\theta}_{h^*}(s)(\frac{1}{2}\epsilon_\theta + \frac{1}{2}\epsilon_\theta) \le \epsilon_\theta$. $\blacksquare$

---

### Lemma 4 (Trajectory TV Telescoping, Conditional Expectation Bound, and Performance Difference)

For any two Markov policies $\pi, \pi'$ in $M$ with trajectory laws $\mathbb{P}_\pi, \mathbb{P}_{\pi'}$ on $\mathcal{T}$:
1. **Prefix and suffix TV telescoping:** Writing $\mathrm{TV}_h(\pi, \pi')$ for the TV distance between $(s_1, a_1, \dots, s_h, a_h, s_{h+1})$ under $\pi$ and $\pi'$, we have $\mathrm{TV}_0 = 0$ and $\mathrm{TV}_h(\pi, \pi') \le \mathrm{TV}_{h-1}(\pi, \pi') + \sum_{s \in \mathcal{S}} d^\pi_h(s)\,\mathrm{TV}(\pi_h(\cdot \mid s), \pi'_h(\cdot \mid s))$. In particular, $\mathrm{TV}(\mathbb{P}_\pi, \mathbb{P}_{\pi'}) \le \sum_{h=1}^H \sum_{s \in \mathcal{S}} d^\pi_h(s)\,\mathrm{TV}(\pi_h(\cdot \mid s), \pi'_h(\cdot \mid s))$, $|J(\pi) - J(\pi')| \le H\,\mathrm{TV}(\mathbb{P}_\pi, \mathbb{P}_{\pi'})$, and for every $(h, s, a)$,
   $$\left|Q^\pi_h(s, a) - Q^{\pi'}_h(s, a)\right| \le (H - h) \sum_{h'=h+1}^H \max_{s' \in \mathcal{S}} \mathrm{TV}\!\left(\pi_{h'}(\cdot \mid s'), \pi'_{h'}(\cdot \mid s')\right).$$
2. **Conditional expectation TV bound:** For probability measures $\mu, \nu$ on a finite space, an event $E$ with $\mu(E) > 0$ and $\nu(E) \ge q > 0$, and $Z \in [0, H]$, $|\mathbb{E}_\mu[Z \mid E] - \mathbb{E}_\nu[Z \mid E]| \le \frac{2 H\,\mathrm{TV}(\mu, \nu)}{q}$.
3. **Performance Difference Lemma:** $J(\pi) - J(\pi') = \sum_{h=1}^H \sum_{s \in \mathcal{S}} d^\pi_h(s) \sum_{a \in \mathcal{A}} \pi_h(a \mid s)(Q^{\pi'}_h(s, a) - V^{\pi'}_h(s))$.

**Proof.**
Standard one-step hybrid coupling proves (1); rewriting $\mathbb{E}_\mu[Z \mid E] - \mathbb{E}_\nu[Z \mid E] = (\mathbb{E}_\mu[Z\mathbf{1}_E] - \mathbb{E}_\nu[Z\mathbf{1}_E])/\nu(E) + \mathbb{E}_\mu[Z \mid E](\nu(E) - \mu(E))/\nu(E)$ proves (2); backward induction on $h$ proves (3). $\blacksquare$

---

## 3. Explicit Parameter Schedule and Polynomial Bounds

For $A = 1$, every policy is identical ($\pi_\theta \equiv 1$); the rule executes one trivial batch ($b^{(0)} \equiv 0$, $\eta_0 = 0$, $B_0 = 1$), stops at $K = 1$, and outputs $w_1 = 1$, achieving $J^\star - J(\widehat{\pi}_{\mathrm{out}}) = 0 \le \varepsilon$ with probability $1$ and $1 \le P(S, 1, H, 1/\varepsilon)$ episodes.

For $S \ge 1$, $A \ge 2$, $H \ge 1$, $\varepsilon \in (0, 1)$, set $E := 1/\varepsilon > 1$ and define all parameters in strict acyclic topological order (zero $\min$ branches):

| Symbol | Exact Definition | Polynomial Bound |
| :--- | :--- | :--- |
| $\delta_{\mathrm{esc}}$ | $(30 S H^2 E)^{-1}$ | — |
| $\epsilon_P$ | $\delta_{\mathrm{esc}} / (4H) = (120 S H^3 E)^{-1}$ | — |
| $\gamma$ | $(120 S A H^3 E)^{-1}$ | — |
| $L$ | $\log(1/\gamma) = \log(120 S A H^3 E)$ | $2L + 1 \le 23 S A H E$ |
| $\gamma_{\min}$ | $\gamma / (2A) = (240 S A^2 H^3 E)^{-1}$ | — |
| $\varepsilon_{\mathrm{steer}}$ | $\delta_{\mathrm{esc}} / (80 A H^2 E) = (2400 S A H^4 E^2)^{-1}$ | — |
| $\delta_{\mathrm{reach}}$ | $\varepsilon_{\mathrm{steer}} / (4SH) = (9600 S^2 A H^5 E^2)^{-1}$ | — |
| $\delta_{\mathrm{target}}$ | $\varepsilon_{\mathrm{steer}} / (4AH) = (9600 S A^2 H^5 E^2)^{-1}$ | $\delta_{\mathrm{target}} \le \gamma_{\min}$ |
| $m$ | $\left\lceil \frac{S^2}{2\epsilon_P^2}\log(60 S^2 A) \right\rceil$ | $m \le 43201\, S^5 A H^6 E^2$ |
| $R_{\max}$ | $S A m + 1$ | $R_{\max} \le 10^5\, S^6 A^2 H^6 E^2$ |
| $N_{\mathrm{exp}}$ | $\left\lceil \frac{2}{\delta_{\mathrm{esc}}}\log(30 R_{\max}) \right\rceil$ | $N_{\mathrm{exp}} \le 2000\, S^2 A H^3 E^2$ |
| $\kappa$ | $\delta_{\mathrm{reach}}\delta_{\mathrm{target}} / 8 = (737280000\, S^3 A^3 H^{10} E^4)^{-1}$ | — |
| $M$ | $\left\lceil \frac{2\sqrt{A}(2L + 1)}{\kappa} \right\rceil$ | $M \le 4 \cdot 10^{10}\, S^4 A^5 H^{11} E^5$ |
| $K_{\max}$ | $(R_{\max} + HS + 1)(H(M + 1) + 3)$ | $K_{\max} \le 10^{16}\, S^{10} A^7 H^{18} E^7$ |
| $\nu_{\max}$ | $\kappa / (40 H K_{\max})$ | — |
| $\epsilon_\theta,\; \epsilon_{\mathrm{conc}}$ | $\nu_{\max}/4,\; \nu_{\max}/4$ | $\epsilon_\theta^{-1} = \epsilon_{\mathrm{conc}}^{-1} \le 1.2 \cdot 10^{27}\, S^{13} A^{10} H^{29} E^{11}$ |
| $\nu$ | $2\epsilon_\theta + \epsilon_{\mathrm{conc}} = \frac{3}{4}\nu_{\max}$ | — |
| $C_{\mathrm{scale}}$ | $\left\lceil \frac{2\sqrt{2}\,H K_{\max}}{\epsilon_\theta} \right\rceil$ | $C_{\mathrm{scale}} \le Q := 4 \cdot 10^{43}\, S^{23} A^{17} H^{48} E^{18}$ |
| $\eta_{\mathrm{probe}}$ | $\epsilon_\theta / (2\sqrt{2}\,H^2 S)$ | $\eta_{\mathrm{probe}}^{-1} \le 4 \cdot 10^{27}\, S^{14} A^{10} H^{31} E^{11}$ |
| $B_{\mathrm{occ}}$ | $\left\lceil \frac{8}{\delta_{\mathrm{reach}}^2}\log(120 S K_{\max}) \right\rceil$ | $B_{\mathrm{occ}} \le 10^{11}\, S^5 A^3 H^{11} E^5$ |
| $B_{\mathrm{steer}}$ | $\left\lceil \frac{8A}{\epsilon_{\mathrm{conc}}^2}\log(120 H S A K_{\max}) \right\rceil$ | $B_{\mathrm{steer}} \le 3 \cdot 10^{57}\, S^{27} A^{22} H^{59} E^{23}$ |
| $\epsilon_g$ | $\delta_{\mathrm{esc}} / (80 A H E)$ | — |
| $B_{\mathrm{probe}}$ | $\left\lceil \frac{2 H^2}{\epsilon_g^2}\log(60 H S A) \right\rceil$ | $B_{\mathrm{probe}} \le 10^9\, S^3 A^3 H^9 E^5$ |
| $\epsilon_{\mathrm{meas}}$ | $\delta_{\mathrm{esc}}\eta_{\mathrm{probe}} / (2880 A^2 H^2 E)$ | $\epsilon_{\mathrm{meas}} \le 1 / (4A)$ |
| $\tau$ | $\delta_{\mathrm{esc}}\epsilon_{\mathrm{meas}} / 4$ | $\tau^{-1} \le 5 \cdot 10^{34}\, S^{16} A^{12} H^{37} E^{14}$ |
| $B_{\mathrm{meas}}$ | $\left\lceil \frac{1}{2\tau^2}\log(120 H S (A + 1)) \right\rceil$ | $B_{\mathrm{meas}} \le 2 \cdot 10^{71}\, S^{33} A^{25} H^{75} E^{28}$ |

Using $\log x \le x - 1$, $S \ge 1$, $A \ge 2$, $H \ge 1$, $E > 1$, elementary algebra (fully formalized in Section 10 of `Solution.lean`) establishes all required compatibility inequalities:
- $H A \gamma = \frac{1}{4}\delta_{\mathrm{esc}}$, $H^2 A \gamma \le \frac{\varepsilon}{40 H}$, $H(S + 1)\delta_{\mathrm{reach}} + 2H\delta_{\mathrm{target}} \le \varepsilon_{\mathrm{steer}} \le \frac{1}{4}\delta_{\mathrm{esc}}$;
- $\nu < \nu_{\max} \le \min(\frac{1}{40 K_{\max}}, \frac{\kappa}{2}, \frac{\delta_{\mathrm{reach}}}{4 H^2 M}, \frac{\delta_{\mathrm{target}}}{2 H M})$, $\sqrt{2}\,H(K_{\max}/C_{\mathrm{scale}} + HS\eta_{\mathrm{probe}}) \le \epsilon_\theta$, $2 K_{\max}\nu + 2\sqrt{2}\,H^2 S\eta_{\mathrm{probe}} \le \frac{1}{10}$, $e^{-2 H^2 \eta_{\mathrm{probe}}} \ge \frac{1}{2}$, and $\frac{1}{A} e^{-(4\delta_{\mathrm{target}} + 2\eta_{\mathrm{probe}} H)} > \frac{1}{2A}$;
- $C_{\mathrm{scale}} \le Q(S, A, H, E)$ and total episodes across all phases are bounded deterministically by
  $$R_{\max}\big(H(B_{\mathrm{occ}} + M B_{\mathrm{steer}}) + N_{\mathrm{exp}}\big) + HS\big(H(B_{\mathrm{occ}} + M B_{\mathrm{steer}}) + 2 B_{\mathrm{meas}} + B_{\mathrm{probe}}\big) + H(B_{\mathrm{occ}} + M B_{\mathrm{steer}}) \le P(S, A, H, E).$$

---

## 4. Complete Path-Only Algorithm

The controller maintains shadow logits $\widehat{\theta}^{(k)}$ via (2) after every batch using only prior paths. Every batch is one of three types:
- **Type A (Measurement):** $b^{(k)} \equiv 0$, $\eta_k = 0$, $B_k \in \{B_{\mathrm{occ}}, N_{\mathrm{exp}}, B_{\mathrm{meas}}\}$.
- **Type B (Surgical Laser):** $b^{(k)} = C_{\mathrm{scale}}\tilde{b}^{(k)}$ from (4), $\eta_k = 1/C_{\mathrm{scale}}$, $B_k = B_{\mathrm{steer}}$.
- **Type C (Reward Probe):** $b^{(k)} \equiv 0$, $\eta_k = \eta_{\mathrm{probe}}$, $B_k = B_{\mathrm{probe}}$.

Every batch satisfies $b^{(k)}_{h, s, a} \in [0, C_{\mathrm{scale}}] \subseteq [0, Q(S, A, H, 1/\varepsilon)]$ and $\eta_k \max_\tau B^{\mathrm{path}}_k(\tau) \le 1$ deterministically on **every** history.

### Subroutine `Steer`($\pi^{\mathrm{target}}$)
Given any Markov policy $\pi^{\mathrm{target}}$ with entries in $[\gamma, 1]$, form centered target logits $\theta^{\mathrm{target}}_{h, s, a} := \log \pi^{\mathrm{target}}_h(a \mid s) - \frac{1}{A}\sum_{a'} \log \pi^{\mathrm{target}}_h(a' \mid s) \in \mathbf{1}^\perp$ (so $\sigma(\theta^{\mathrm{target}}_{h, s}) = \pi^{\mathrm{target}}_h(\cdot \mid s)$ and $\mathrm{span}(\theta^{\mathrm{target}}_{h, s}) \le L$). For $h = 1, \dots, H$:
1. Run one **Type A** batch of size $B_{\mathrm{occ}}$, compute empirical stage-$h$ occupancies $\widehat{d}_h(s)$, and set $\mathcal{A}_h := \{s \in \mathcal{S} : \widehat{d}_h(s) \ge \frac{3}{4}\delta_{\mathrm{reach}}\}$.
2. Repeat $M$ times: build $\tilde{b}^{(k)}$ from (4) for stage $h$, active set $\mathcal{A}_h$, target $\theta^{\mathrm{target}}_{h, \cdot}$, and shadow logits $\widehat{\theta}^{(k)}$, and execute one **Type B** batch.

*(Deterministic batch count per call: $H(M + 1)$.)*

### Phase 1: `RewardFreeExplore`
Maintain per-pair transition buffers storing up to $m$ observed successors from the exploration rollout batches below. Let $\mathcal{K} := \{(s, a) : N(s, a) = m\}$, $\mathcal{U} := (\mathcal{S} \times \mathcal{A}) \setminus \mathcal{K}$, and $\widehat{P}(\cdot \mid s, a)$ be the empirical successor distribution on $\mathcal{K}$. Define the empirical escape MDP $\widehat{M}_{\mathrm{esc}}$ on $\bar{\mathcal{S}} := \mathcal{S} \cup \{s_{\mathrm{sink}}\}$ using transitions $\widehat{P}(\cdot \mid s, a)$ on $\mathcal{K}$, deterministic transitions to absorbing $s_{\mathrm{sink}}$ on $\mathcal{U}$, and escape reward $r_{\mathrm{esc}}(s, a) := \mathbf{1}[(s, a) \in \mathcal{U}]$ ($0$ at $s_{\mathrm{sink}}$).

For round $r = 1, \dots, R_{\max}$:
1. By exact dynamic programming in $\widehat{M}_{\mathrm{esc}}$ (zero episodes), compute deterministic $\pi^{\mathrm{exp}}_r \in \arg\max_\pi V^{\pi, \widehat{M}_{\mathrm{esc}}}_{1, r_{\mathrm{esc}}}(s_1)$ with value $\widehat{p}_{\mathrm{esc}}(\pi^{\mathrm{exp}}_r)$.
2. If $\widehat{p}_{\mathrm{esc}}(\pi^{\mathrm{exp}}_r) < \delta_{\mathrm{esc}}$, exit Phase 1.
3. Otherwise, set $\tilde{\pi}^{\mathrm{exp}}_r(a \mid h, s) := (1 - A\gamma)\pi^{\mathrm{exp}}_r(a \mid h, s) + \gamma$, call `Steer`($\tilde{\pi}^{\mathrm{exp}}_r$), run one **Type A** exploration batch of size $N_{\mathrm{exp}}$, and append observed transitions $(s_h, a_h, s_{h+1})$ to the buffers (capping each pair at $m$ samples).

Upon exiting Phase 1, freeze $(\mathcal{K}_{\mathrm{end}}, \widehat{P}_{\mathrm{end}}, \widehat{M}_{\mathrm{esc}}^{\mathrm{end}})$. By exact dynamic programming in $\widehat{M}_{\mathrm{esc}}^{\mathrm{end}}$ for reward $\mathbf{1}[h' = h, s' = s]$, compute cover policies $\pi^{\mathrm{cov}}_{h, s} \in \arg\max_\pi d^{\pi, \widehat{M}_{\mathrm{esc}}^{\mathrm{end}}}_h(s)$ with values $\widehat{d}^{\max}_h(s)$, and set $\mathcal{S}^{\mathrm{reach}}_h := \{s \in \mathcal{S} : \widehat{d}^{\max}_h(s) \ge 4\delta_{\mathrm{esc}}\}$.

### Phase 2: `BackwardInduction`
Fix a default action $a_{\mathrm{def}} \in \mathcal{A}$. For $h = H, H - 1, \dots, 1$:
- For $s \notin \mathcal{S}^{\mathrm{reach}}_h$, set $\widehat{\pi}_h(s) := a_{\mathrm{def}}$.
- For $s \in \mathcal{S}^{\mathrm{reach}}_h$:
  1. Define $\pi^{\mathrm{probe}}_{h, s}$ as $\gamma$-smoothed $\pi^{\mathrm{cov}}_{h, s}$ on stages $h' < h$, uniform $1/A$ at stage $h$, and $\gamma$-smoothed $\widehat{\pi}_{h'}$ on stages $h' > h$.
  2. Call `Steer`($\pi^{\mathrm{probe}}_{h, s}$).
  3. Run a **Type A** batch of size $B_{\mathrm{meas}}$, forming empirical counts $\widehat{q}^{(0)}_s$, $\widehat{q}^{(0)}_{s, a}$, and $\widehat{p}^{(0)}_a := \widehat{q}^{(0)}_{s, a}/\widehat{q}^{(0)}_s$ (or $1/A$ if $\widehat{q}^{(0)}_s = 0$).
  4. Run one **Type C** pure-REINFORCE probe batch ($b \equiv 0$, $\eta = \eta_{\mathrm{probe}}$, $B = B_{\mathrm{probe}}$).
  5. Run a second **Type A** batch of size $B_{\mathrm{meas}}$, forming $\widehat{p}^{(1)}_a$ analogously.
  6. With clamped $\widetilde{p}^{(j)}_a := \max(\widehat{p}^{(j)}_a, \frac{1}{4A})$, compute
     $$\widehat{\Delta}_a := \log\frac{\widetilde{p}^{(1)}_a}{\widetilde{p}^{(0)}_a} - \frac{1}{A}\sum_{a' \in \mathcal{A}} \log\frac{\widetilde{p}^{(1)}_{a'}}{\widetilde{p}^{(0)}_{a'}}, \qquad \widehat{\mathrm{adv}}_a := \frac{\widehat{\Delta}_a}{\eta_{\mathrm{probe}}\,\widetilde{p}^{(0)}_a},$$
     and set $\widehat{\pi}_h(s) := \arg\max_{a \in \mathcal{A}} \widehat{\mathrm{adv}}_a$.

### Phase 3: Final Steering and Output
Call `Steer`($\widehat{\pi}^{\mathrm{smooth}}$) where $\widehat{\pi}^{\mathrm{smooth}}_h(a \mid s) := (1 - A\gamma)\mathbf{1}[a = \widehat{\pi}_h(s)] + \gamma$, **stop** at iterate $K$, and output $w_K := 1$ ($w_k := 0$ for $k < K$).

---

## 5. High-Probability Good Event and Deterministic Correctness

### Lemma 5 (Good Event $\mathcal{E}_{\mathrm{good}}$ with $\Pr_M(\mathcal{E}_{\mathrm{good}}) \ge 5/6$)

Let $\mathcal{H}_{k-1}$ denote the transcript history strictly prior to batch $k$. Define six good events:
1. **Transition concentration ($\mathcal{E}_P$, failure $\le 1/30$):** For every $(s, a, s')$, once $(s, a)$ has been sampled $m$ times in Phase 1 exploration batches, its empirical transition probability satisfies $|\widehat{P}(s' \mid s, a) - P(s' \mid s, a)| \le \epsilon_P / S$ (hence $\|\widehat{P}(\cdot \mid s, a) - P(\cdot \mid s, a)\|_1 \le \epsilon_P$).
   - *Direct supermartingale proof (as formalized in `Solution.lean`):* Fix $(s, a, s')$ with $p := P(s' \mid s, a)$. Let $(C_t, H_t)$ track the capped visit count ($\le m$) and hit count of $s'$ accumulated chronologically across Phase 1 exploration batches. For any $\lambda \in \mathbb{R}$, by Hoeffding's lemma $p e^{\lambda(1-p)} + (1-p) e^{-\lambda p} \le e^{\lambda^2/8}$, the process $M_t := \exp(\lambda(H_t - C_t p) - \frac{\lambda^2}{8} C_t)$ is a nonnegative supermartingale with $M_0 = 1$ across single transitions, episodes, and batches, yielding $\mathbb{E}[M_{\mathrm{end}}] \le 1$ directly under the interactive multi-batch law without requiring an auxiliary transition-tape coupling. Taking $\lambda = \pm 4\epsilon_P / S$, applying Markov's inequality, and union-bounding over $S^2 A$ triples gives $\Pr(\neg \mathcal{E}_P) \le 2 S^2 A \exp(-2 m \epsilon_P^2 / S^2) \le 1/30$.
2. **`Steer` occupancy estimation ($\mathcal{E}_{\mathrm{occ}}$, failure $\le 1/60$):** In every Type A occupancy batch $k < K_{\max}$, $|\widehat{d}_h(s) - d^{\pi^{(k)}}_h(s)| \le \frac{1}{4}\delta_{\mathrm{reach}}$ for all $s$. Conditional Hoeffding + union bound over $S K_{\max}$ gives $\le 2 S K_{\max} \exp(-B_{\mathrm{occ}}\delta_{\mathrm{reach}}^2/8) \le 1/60$.
3. **`Steer` gradient concentration ($\mathcal{E}_{\mathrm{upd}}$, failure $\le 1/60$):** In every Type B batch $k < K_{\max}$, every coordinate $(h, s, a)$ of $\theta^{(k+1)} - \theta^{(k)}$ deviates from its $\mathcal{H}_{k-1}$-conditional expectation by at most $\epsilon_{\mathrm{conc}}/\sqrt{A}$ (hence $\ell_2$ deviation $\le \epsilon_{\mathrm{conc}}$ per $(h, s)$). Each episode summand lies in $[-2, 2]$ (range $4$), so conditional Hoeffding + union bound over $H S A K_{\max}$ gives $\le 2 H S A K_{\max}\exp(-B_{\mathrm{steer}}\epsilon_{\mathrm{conc}}^2 / (8A)) \le 1/60$.
4. **Exploration progress ($\mathcal{E}_{\mathrm{exp}}$, failure $\le 1/30$):** Whenever a Phase 1 exploration batch for round $r \in [R_{\max}]$ runs with true escape probability $p_{\mathrm{esc}}(\pi^{(k)}) \ge \frac{1}{2}\delta_{\mathrm{esc}}$, at least one of its $N_{\mathrm{exp}}$ episodes visits $\mathcal{U}$. Decomposing over the disjoint $\mathcal{H}_{k-1}$-measurable events that round $r$'s exploration batch occurs at index $k < K_{\max}$, each episode escapes with conditional probability $\ge \frac{1}{2}\delta_{\mathrm{esc}}$, yielding failure probability $\le R_{\max}(1 - \frac{1}{2}\delta_{\mathrm{esc}})^{N_{\mathrm{exp}}} \le R_{\max} e^{-\delta_{\mathrm{esc}} N_{\mathrm{exp}}/2} \le 1/30$.
5. **Type C probe concentration ($\mathcal{E}_{\mathrm{probe}}$, failure $\le 1/30$):** In each of the at most $HS$ Phase 2 Type C probe batches (indexed by state-stage index $j \in [HS]$, decomposing over disjoint $\mathcal{H}_{k-1}$-measurable placement events $\{k\}$), $|\widehat{g}_{h, s, a} - \mathbb{E}_{\pi^{(k)}, M}[Y g_{h, s, a}(\theta^{(k)}, \tau)]| \le \epsilon_g$ for all $a$. Summands lie in $[-H, H]$ (range $2H$), so conditional Hoeffding gives $\le 2 H S A \exp(-B_{\mathrm{probe}}\epsilon_g^2 / (2 H^2)) \le 1/30$.
6. **Type A measurement concentration ($\mathcal{E}_{\mathrm{meas}}$, failure $\le 1/30$):** In each of the at most $2HS$ Phase 2 measurement batches, $|\widehat{q}_s - d^{\pi^{(k)}}_h(s)| \le \tau$ and $|\widehat{q}_{s, a} - d^{\pi^{(k)}}_h(s)\pi^{(k)}(a \mid h, s)| \le \tau$ for all $a$. Conditional Hoeffding over $2HS(A + 1)$ Bernoulli means gives $\le 4 H S (A + 1)\exp(-2 B_{\mathrm{meas}}\tau^2) \le 1/30$.

Setting $\mathcal{E}_{\mathrm{good}} := \mathcal{E}_P \cap \mathcal{E}_{\mathrm{occ}} \cap \mathcal{E}_{\mathrm{upd}} \cap \mathcal{E}_{\mathrm{exp}} \cap \mathcal{E}_{\mathrm{probe}} \cap \mathcal{E}_{\mathrm{meas}}$ (intersected with the probability-$1$ event of valid stopping and rewards in $[0, H]$) yields
$$\Pr_M(\mathcal{E}_{\mathrm{good}}) \ge 1 - \left(\frac{1}{30} + \frac{1}{60} + \frac{1}{60} + \frac{1}{30} + \frac{1}{30} + \frac{1}{30}\right) = \frac{5}{6} > \frac{2}{3}. \qquad \blacksquare$$

*All remaining lemmas operate deterministically on $\mathcal{E}_{\mathrm{good}}$.*

---

### Lemma 6 (Global Shadow Tracking, Span Invariant, and Probability Floor)

On $\mathcal{E}_{\mathrm{good}}$, for every batch $k \in \{0, \dots, K\}$ and every $(h, s)$:
1. $\|\theta^{(k)}_{h, s} - \widehat{\theta}^{(k)}_{h, s}\|_2 \le \epsilon_\theta$;
2. $\mathrm{span}(\theta^{(k)}_{h, s}) \le L + \frac{1}{10}$ and $\mathrm{span}(\widehat{\theta}^{(k)}_{h, s}) \le L + \frac{1}{5}$;
3. $\min_{a \in \mathcal{A}} \pi_{\widehat{\theta}^{(k)}}(a \mid h, s) \ge \gamma_{\min}$.

**Proof.**
1. By Lemma 2, at most $K_{\max}$ Type B batches ($\eta = 1/C_{\mathrm{scale}}$) and at most $HS$ Type C batches ($\eta = \eta_{\mathrm{probe}}$) give $\|\theta^{(k)}_{h, s} - \widehat{\theta}^{(k)}_{h, s}\|_2 \le \sqrt{2}\,H(K_{\max}/C_{\mathrm{scale}} + HS\eta_{\mathrm{probe}}) \le \epsilon_\theta$.
2. Track $S_k := \max(L, \max_{h, s}\mathrm{span}(\theta^{(k)}_{h, s}))$ from $S_0 = L$. Type A leaves $\theta$ unchanged; Type C shifts $\theta_{h, s}$ by at most $\sqrt{2}\,H\eta_{\mathrm{probe}}$ in $\ell_2$, adding at most $2\sqrt{2}\,H\eta_{\mathrm{probe}}$ to $\mathrm{span}$. In a Type B batch targeting $(h^*, \mathcal{A}_{h^*})$, on $\mathcal{E}_{\mathrm{upd}}$ the $Y$-bias has norm $\le \sqrt{2}\,H/C_{\mathrm{scale}} \le \frac{1}{2}\epsilon_\theta$ and concentration error $\le \epsilon_{\mathrm{conc}}$. By Lemma 3(2), off-target coordinates move by at most $\epsilon_\theta + \frac{1}{2}\epsilon_\theta + \epsilon_{\mathrm{conc}} \le \nu$ (adding at most $2\nu$ to $\mathrm{span}$), while on-target coordinates satisfy
   $$\theta^{(k+1)}_{h^*, s} = (1 - \lambda_k)\theta^{(k)}_{h^*, s} + \lambda_k \theta^{\mathrm{target}}_{h^*, s} + \zeta^{(k)}_{h^*, s}, \qquad \lambda_k := d^{\pi^{(k)}}_{h^*}(s)\beta_s \in [0, \tfrac{1}{2}], \qquad \|\zeta^{(k)}_{h^*, s}\|_2 \le \nu. \tag{5}$$
   Since $\mathrm{span}(\theta^{\mathrm{target}}_{h^*, s}) \le L \le S_k$, convexity of $\mathrm{span}$ (Lemma 1(4)) again yields $\mathrm{span}(\theta^{(k+1)}_{h^*, s}) \le S_k + 2\nu$. Summing over at most $K_{\max}$ Type B and $HS$ Type C batches gives $S_k \le L + 2 K_{\max}\nu + 2\sqrt{2}\,H^2 S\eta_{\mathrm{probe}} \le L + \frac{1}{10}$, and Part 1 adds at most $2\epsilon_\theta \le \frac{1}{10}$ for $\widehat{\theta}^{(k)}$.
3. By Lemma 1(4), $\pi_{\widehat{\theta}^{(k)}}(a \mid h, s) \ge \frac{1}{A} e^{-(L + 1/5)} > \frac{\gamma}{2A} = \gamma_{\min}$. $\blacksquare$

---

### Lemma 7 (Correctness of `Steer`)

On $\mathcal{E}_{\mathrm{good}}$, calling `Steer`($\pi^{\mathrm{target}}$) with any policy having entries in $[\gamma, 1]$ terminates in $H(M + 1)$ batches with final iterate $\theta^{\mathrm{final}}$ ($\pi^{\mathrm{final}} := \pi_{\theta^{\mathrm{final}}}$) and active sets $\mathcal{A}_1, \dots, \mathcal{A}_H$ satisfying:
1. For every $h \in [H]$ and $s \in \mathcal{A}_h$, $\|\theta^{\mathrm{final}}_{h, s} - \theta^{\mathrm{target}}_{h, s}\|_2 \le 2\delta_{\mathrm{target}}$;
2. $\mathrm{TV}(\mathbb{P}_{\pi^{\mathrm{final}}}, \mathbb{P}_{\pi^{\mathrm{target}}}) \le \varepsilon_{\mathrm{steer}}$;
3. Whenever $d^{\pi^{\mathrm{target}}}_h(s) \ge \frac{9}{4}\delta_{\mathrm{esc}}$, we have $s \in \mathcal{A}_h$ (so $\|\theta^{\mathrm{final}}_{h, s} - \theta^{\mathrm{target}}_{h, s}\|_2 \le 2\delta_{\mathrm{target}}$) and $d^{\pi^{\mathrm{final}}}_h(s) \ge 2\delta_{\mathrm{esc}}$.

**Proof.**
Fix stage $h^*$ with initial index $k_0$ immediately after its occupancy batch.
- *Occupancy stability:* During the $M$ Type B batches at stage $h^*$, all stages $h < h^*$ are off-target and drift by at most $M\nu$ in $\ell_2$, so by Lemmas 1(1) and 4(1), $|d^{\pi^{(k_0 + t)}}_{h^*}(s) - d^{\pi^{(k_0)}}_{h^*}(s)| \le H^2 M\nu \le \frac{1}{8}\delta_{\mathrm{reach}}$. On $\mathcal{E}_{\mathrm{occ}}$, every $s \in \mathcal{A}_{h^*}$ therefore maintains $d^{\pi^{(k_0 + t)}}_{h^*}(s) \ge \frac{3}{4}\delta_{\mathrm{reach}} - \frac{1}{4}\delta_{\mathrm{reach}} - \frac{1}{8}\delta_{\mathrm{reach}} = \frac{3}{8}\delta_{\mathrm{reach}}$ throughout all $M$ batches.
- *On-target contraction:* Set $u^{(t)} := \theta^{\mathrm{target}}_{h^*, s} - \theta^{(k_0 + t)}_{h^*, s} \in \mathbf{1}^\perp$. By (5), $\|u^{(t+1)}\|_2 \le (1 - \lambda_t)\|u^{(t)}\|_2 + \nu$. Whenever $\|u^{(t)}\|_2 \ge \delta_{\mathrm{target}}$, since $\epsilon_\theta \le \frac{1}{4}\delta_{\mathrm{target}}$ we have $\|\widehat{u}^{(t)}\|_\infty \le \frac{5}{4}\|u^{(t)}\|_2$; together with Lemma 6(3) ($\min_a \widehat{p}_a \ge \gamma_{\min} > \delta_{\mathrm{target}}$) and $d_{h^*}(s) \ge \frac{3}{8}\delta_{\mathrm{reach}}$, both branches of $\beta_s$ yield $\lambda_t\|u^{(t)}\|_2 \ge \kappa$, so $\|u^{(t+1)}\|_2 \le \|u^{(t)}\|_2 - \frac{1}{2}\kappa$ (since $\nu \le \frac{1}{2}\kappa$). Meanwhile $[0, \delta_{\mathrm{target}} + \nu]$ is forward-invariant. Because $\|u^{(0)}\|_2 \le \sqrt{A}(2L + 1)$ (Lemmas 1(4) and 6(2)) and $M \cdot \frac{\kappa}{2} \ge \sqrt{A}(2L + 1)$, the iterate enters $[0, \delta_{\mathrm{target}})$ at some $t_0 \le M$ and ends with $\|u^{(M)}\|_2 \le \delta_{\mathrm{target}} + \nu \le \frac{3}{2}\delta_{\mathrm{target}}$.
- *Post-stage drift:* The remaining $(H - h^*)M < HM$ batches drift stage $h^*$ by at most $HM\nu \le \frac{1}{2}\delta_{\mathrm{target}}$, giving Part 1.
- *Trajectory TV and Part 3:* Between stage $h$'s occupancy batch and $\pi^{\mathrm{final}}$, earlier stages drift by at most $HM\nu$, changing $d_h$ in TV by at most $H^2 M\nu \le \frac{1}{4}\delta_{\mathrm{reach}}$. On $\mathcal{E}_{\mathrm{occ}}$, states outside $\mathcal{A}_h$ have $d^{\pi^{\mathrm{final}}}_h$-mass at most $(S + 1)\delta_{\mathrm{reach}}$; states inside $\mathcal{A}_h$ have policy TV at most $2\delta_{\mathrm{target}}$ by Part 1 and Lemma 1(1). Lemma 4(1) yields $\mathrm{TV}(\mathbb{P}_{\pi^{\mathrm{final}}}, \mathbb{P}_{\pi^{\mathrm{target}}}) \le H(S + 1)\delta_{\mathrm{reach}} + 2H\delta_{\mathrm{target}} \le \varepsilon_{\mathrm{steer}}$ (Part 2). If $d^{\pi^{\mathrm{target}}}_h(s) \ge \frac{9}{4}\delta_{\mathrm{esc}}$, Part 2 gives $d^{\pi^{\mathrm{final}}}_h(s) \ge 2\delta_{\mathrm{esc}}$, whence $\widehat{d}_h(s) > \frac{3}{4}\delta_{\mathrm{reach}}$ and $s \in \mathcal{A}_h$ (Part 3). $\blacksquare$

---

### Lemma 8 (Escape-MDP Simulation and `RewardFreeExplore` Correctness)

On $\mathcal{E}_{\mathrm{good}}$:
1. For any $(\mathcal{K}, \widehat{P})$ in Phase 1 and any Markov policy $\pi$, letting $M_{\mathrm{esc}}$ replace $\widehat{P}$ by $P$ on $\mathcal{K}$ and $p_{\mathrm{esc}}(\pi) := \Pr_{\pi, M}(\exists h : (s_h, a_h) \in \mathcal{U})$, every $[0, 1]$-valued reward $\tilde{r}$ vanishing at $s_{\mathrm{sink}}$ with $V^{\pi, M_{\mathrm{esc}}}_{h, \tilde{r}}, V^{\pi, \widehat{M}_{\mathrm{esc}}}_{h, \tilde{r}} \in [0, 1]$ satisfies $|V^{\pi, \widehat{M}_{\mathrm{esc}}}_{1, \tilde{r}}(s_1) - V^{\pi, M_{\mathrm{esc}}}_{1, \tilde{r}}(s_1)| \le H\epsilon_P$. In particular, $|\widehat{p}_{\mathrm{esc}}(\pi) - p_{\mathrm{esc}}(\pi)| \le H\epsilon_P$ and $|d^{\pi, \widehat{M}_{\mathrm{esc}}}_{h_0}(s_0) - d^{\pi, M}_{h_0}(s_0)| \le H\epsilon_P + p_{\mathrm{esc}}(\pi)$.
2. Phase 1 exits via $\widehat{p}_{\mathrm{esc}}(\pi^{\mathrm{exp}}_r) < \delta_{\mathrm{esc}}$ on or before round $R_{\max} = SAm + 1$. Consequently, for the frozen terminal model and every valid policy $\pi$: $p_{\mathrm{esc}}(\pi) < \frac{5}{4}\delta_{\mathrm{esc}}$, $|d^{\pi, \widehat{M}_{\mathrm{esc}}^{\mathrm{end}}}_h(s) - d^{\pi, M}_h(s)| \le \frac{3}{2}\delta_{\mathrm{esc}}$, every $s \in \mathcal{S}^{\mathrm{reach}}_h$ satisfies $d^{\pi^{\mathrm{cov}}_{h, s}, M}_h(s) \ge \frac{5}{2}\delta_{\mathrm{esc}}$, and every $s \notin \mathcal{S}^{\mathrm{reach}}_h$ satisfies $d^{\pi, M}_h(s) < 6\delta_{\mathrm{esc}}$.

**Proof.**
Backward induction on $h = H, \dots, 1$ using $\|\widehat{P}(\cdot \mid s, a) - P(\cdot \mid s, a)\|_1 \le \epsilon_P$ on $\mathcal{K}$ (via $\mathcal{E}_P$) proves $|\widehat{V}_h(s) - V_h(s)| \le (H - h)\epsilon_P \le H\epsilon_P$; specializing to $\tilde{r} = r_{\mathrm{esc}}$ and $\tilde{r} = \mathbf{1}[h' = h_0, s' = s_0]$ gives Part 1. For Part 2, if Phase 1 did not break in rounds $1, \dots, SAm$, then in each round the steered smoothed policy $\tilde{\pi}_r$ satisfies $p_{\mathrm{esc}, r}(\tilde{\pi}_r) \ge \delta_{\mathrm{esc}} - H\epsilon_P - H(A - 1)\gamma - \varepsilon_{\mathrm{steer}} > \frac{1}{2}\delta_{\mathrm{esc}}$ (by Part 1, Lemma 4(1), and Lemma 7(2)). On $\mathcal{E}_{\mathrm{exp}}$, each such round strictly increases $\sum_{s, a} N(s, a) \in \{0, \dots, SAm\}$, leaving $\mathcal{U}_{R_{\max}} = \emptyset$ and forcing $\widehat{p}_{\mathrm{esc}} = 0 < \delta_{\mathrm{esc}}$ at round $R_{\max}$. The terminal occupancy bounds follow directly from Part 1 and the threshold $4\delta_{\mathrm{esc}}$. $\blacksquare$

---

### Lemma 9 (Exact Log-Ratio Decoding and `BackwardInduction` Correctness)

On $\mathcal{E}_{\mathrm{good}}$, for every $h \in [H]$ and every $s \in \mathcal{S}^{\mathrm{reach}}_h$, the policy $\widehat{\pi}$ computed in Phase 2 satisfies
$$\max_{a \in \mathcal{A}} Q^{\widehat{\pi}}_h(s, a) - Q^{\widehat{\pi}}_h(s, \widehat{\pi}_h(s)) \le \frac{\varepsilon}{5H}. \tag{6}$$

**Proof.**
Fix $(h, s)$ with $s \in \mathcal{S}^{\mathrm{reach}}_h$, letting $\pi^{(k_1)}$ be the actor after `Steer`($\pi^{\mathrm{probe}}_{h, s}$) and $\pi^{(k_2 + 1)}$ the actor after the Type C probe ($k_2 = k_1 + 1$), with $p^{(0)}_a := \pi^{(k_1)}(a \mid h, s)$, $p^{(1)}_a := \pi^{(k_2 + 1)}(a \mid h, s)$, and $\Delta_a := \theta^{(k_2 + 1)}_{h, s, a} - \theta^{(k_1)}_{h, s, a} = \eta_{\mathrm{probe}}\widehat{g}_{h, s, a}$.

1. *Reachability and probability floors:* By Lemma 8(2) and Lemma 4(1), $d^{\pi^{\mathrm{probe}}_{h, s}}_h(s) \ge \frac{5}{2}\delta_{\mathrm{esc}} - (h - 1)(A - 1)\gamma \ge \frac{9}{4}\delta_{\mathrm{esc}}$. By Lemma 7(3), $\|\theta^{(k_1)}_{h, s}\|_2 \le 2\delta_{\mathrm{target}} \le \frac{1}{10}$ and $d^{\pi^{(k_1)}}_h(s) \ge 2\delta_{\mathrm{esc}}$. Hence $p^{(0)}_a \ge \frac{1}{A} e^{-1/5} > \frac{1}{2A}$. The Type C step shifts each logit coordinate by at most $\eta_{\mathrm{probe}} H$, so $p^{(1)}_a \ge \frac{1}{A} e^{-(1/5 + 2\eta_{\mathrm{probe}} H)} > \frac{1}{2A}$ and $d^{\pi^{(k_2 + 1)}}_h(s) \ge e^{-2 H^2 \eta_{\mathrm{probe}}} d^{\pi^{(k_1)}}_h(s) \ge \delta_{\mathrm{esc}}$.
2. *Exact log-ratio centering identity:* Since $\log(p^{(1)}_a / p^{(0)}_a) = \Delta_a - \log Z$ and $\sum_{a \in \mathcal{A}} \Delta_a = 0$, averaging over $a \in \mathcal{A}$ gives $-\log Z = \frac{1}{A}\sum_{a'} \log(p^{(1)}_{a'}/p^{(0)}_{a'})$, and subtracting yields the exact identity
   $$\eta_{\mathrm{probe}}\,\widehat{g}_{h, s, a} = \Delta_a = \log\frac{p^{(1)}_a}{p^{(0)}_a} - \frac{1}{A}\sum_{a' \in \mathcal{A}} \log\frac{p^{(1)}_{a'}}{p^{(0)}_{a'}}. \tag{7}$$
3. *Measurement & decoding accuracy:* On $\mathcal{E}_{\mathrm{meas}}$, $|\widehat{q}^{(j)}_s - q^{(j)}_s| \le \tau$ and $|\widehat{q}^{(j)}_{s, a} - q^{(j)}_{s, a}| \le \tau$ with $q^{(j)}_s \ge \delta_{\mathrm{esc}}$, so $\widehat{q}^{(j)}_s \ge \frac{1}{2}\delta_{\mathrm{esc}} > 0$ and $|\widehat{p}^{(j)}_a - p^{(j)}_a| \le 4\tau/\delta_{\mathrm{esc}} = \epsilon_{\mathrm{meas}} \le \frac{1}{4A}$. Thus $\widehat{p}^{(j)}_a \ge \frac{1}{4A}$ (clamping inactive). By the mean value theorem for $\log$ on $[\frac{1}{4A}, 1]$, $|\widehat{\Delta}_a - \Delta_a| \le 16 A \epsilon_{\mathrm{meas}}$, and since $|\widehat{g}_{h, s, a}| \le H$,
   $$\left|\widehat{\mathrm{adv}}_a - \frac{\widehat{g}_{h, s, a}}{p^{(0)}_a}\right| \le \left(\frac{64 A^2}{\eta_{\mathrm{probe}}} + 8 A^2 H\right)\epsilon_{\mathrm{meas}} \le \frac{72 A^2 H}{\eta_{\mathrm{probe}}}\epsilon_{\mathrm{meas}} = \frac{\delta_{\mathrm{esc}}\varepsilon}{40 H}.$$
4. *Conversion to $Q^{\widehat{\pi}}_h$:* By Lemma 3(1) and $\mathcal{E}_{\mathrm{probe}}$, $|\widehat{g}_{h, s, a}/p^{(0)}_a - d^{\pi^{(k_1)}}_h(s)(Q^{\pi^{(k_1)}}_h(s, a) - V^{\pi^{(k_1)}}_h(s))| \le 2A\epsilon_g = \frac{\delta_{\mathrm{esc}}\varepsilon}{40 H}$. Dividing by $d^{\pi^{(k_1)}}_h(s) \ge 2\delta_{\mathrm{esc}}$ gives $Q^{\pi^{(k_1)}}_h(s, a) - Q^{\pi^{(k_1)}}_h(s, \widehat{\pi}_h(s)) \le \frac{\varepsilon}{10 H}$. Applying Lemma 4(2) on $\mathcal{T}$ with $Z(\tau) = \sum_{h'=h}^H r(s_{h'}, a_{h'})$ and Lemma 7(2) bounds $|Q^{\pi^{(k_1)}}_h(s, a) - Q^{\pi^{\mathrm{probe}}_{h, s}}_h(s, a)| \le \frac{A H \varepsilon_{\mathrm{steer}}}{\delta_{\mathrm{esc}}} < \frac{\varepsilon}{40 H}$, and the suffix bound of Lemma 4(1) gives $|Q^{\pi^{\mathrm{probe}}_{h, s}}_h(s, a) - Q^{\widehat{\pi}}_h(s, a)| \le H^2 A\gamma \le \frac{\varepsilon}{40 H}$. Summing gives $Q^{\widehat{\pi}}_h(s, a) - Q^{\widehat{\pi}}_h(s, \widehat{\pi}_h(s)) \le \frac{\varepsilon}{10H} + 2(\frac{\varepsilon}{40H} + \frac{\varepsilon}{40H}) = \frac{\varepsilon}{5H}$. $\blacksquare$

---

## 6. Main Theorem

**Theorem 10 (Affirmative Resolution of FRL-594).** *There exist a single path-only admissible rule (`reinforceBonusRule`) and explicit polynomials*
$$Q(S, A, H, 1/\varepsilon) = 4 \cdot 10^{43}\, S^{23} A^{17} H^{48} \varepsilon^{-18}, \qquad P(S, A, H, 1/\varepsilon) = 10^{74}\, S^{37} A^{29} H^{77} \varepsilon^{-30}$$
*such that for every $S, A, H \ge 1$, every admitted tabular MDP $M$, and every $\varepsilon \in (0, 1)$:*
1. *Every bonus entry lies in $[0, Q(S, A, H, 1/\varepsilon)]$ on every path history;*
2. *The learner stops deterministically within $K_{\max}(S, A, H, 1/\varepsilon)$ batches and uses at most $P(S, A, H, 1/\varepsilon)$ total episodes deterministically (hence almost surely);*
3. *The evaluated output policy $\widehat{\pi}_{\mathrm{out}} = \pi^{(K)}$ ($w_K = 1$, zero extra episodes) satisfies $\Pr_M(J^\star - J(\widehat{\pi}_{\mathrm{out}}) \le \varepsilon) \ge 5/6 > 2/3$.*

**Proof.**
The case $A = 1$ is immediate from Section 3. For $A \ge 2$, Claims (1)–(2) hold deterministically by Sections 3–4. For Claim (3), condition on $\mathcal{E}_{\mathrm{good}}$ ($\Pr_M(\mathcal{E}_{\mathrm{good}}) \ge 5/6$ by Lemma 5) and apply the Performance Difference Lemma (Lemma 4(3)) between $\pi^\star$ and $\widehat{\pi}$:
$$J^\star - J(\widehat{\pi}) = \sum_{h=1}^H \sum_{s \in \mathcal{S}^{\mathrm{reach}}_h} d^{\pi^\star}_h(s)\!\left(Q^{\widehat{\pi}}_h(s, \pi^\star_h(s)) - Q^{\widehat{\pi}}_h(s, \widehat{\pi}_h(s))\right) + \sum_{h=1}^H \sum_{s \notin \mathcal{S}^{\mathrm{reach}}_h} d^{\pi^\star}_h(s)\!\left(Q^{\widehat{\pi}}_h(s, \pi^\star_h(s)) - Q^{\widehat{\pi}}_h(s, \widehat{\pi}_h(s))\right).$$
By Lemma 9, the first sum is at most $H \cdot \frac{\varepsilon}{5H} = \frac{\varepsilon}{5}$. By Lemma 8(2) ($d^{\pi^\star}_h(s) < 6\delta_{\mathrm{esc}}$ off $\mathcal{S}^{\mathrm{reach}}_h$) and $Q \in [0, H]$, the second sum is at most $H \cdot S \cdot (6\delta_{\mathrm{esc}}) \cdot H = \frac{\varepsilon}{5}$, giving $J^\star - J(\widehat{\pi}) \le \frac{2\varepsilon}{5}$. Finally, Phase 3 smoothing incurs $|J(\widehat{\pi}) - J(\widehat{\pi}^{\mathrm{smooth}})| \le H^2 A\gamma \le \frac{\varepsilon}{40}$ (Lemma 4(1)), and Phase 3 steering incurs $|J(\widehat{\pi}^{\mathrm{smooth}}) - J(\pi^{(K)})| \le H\varepsilon_{\mathrm{steer}} \le \frac{\varepsilon}{5}$ (Lemma 7(2)). Therefore
$$J^\star - J(\widehat{\pi}_{\mathrm{out}}) \le \frac{2\varepsilon}{5} + \frac{\varepsilon}{40} + \frac{\varepsilon}{5} = \frac{25}{40}\varepsilon < \varepsilon. \qquad \blacksquare$$

---

## 7. Remarks on Uniformity, Tightness, and Scope

1. **Uniformity across hard MDPs.** No parameter depends on any action-value gap $\Delta_{\min}$ or minimum nonzero transition probability $P_{\min}$; arbitrary ties, small gaps, continuous $[0, 1]$-supported reward laws, and rare transitions are handled uniformly.
2. **High-order polynomial exponents.** The focus of FRL-594 is qualitative existence of a single polynomial budget $P(S, A, H, 1/\varepsilon)$ and polynomial bonus bound $Q(S, A, H, 1/\varepsilon)$ for the exact full-score Euclidean softmax REINFORCE update. Our monomial degrees ($S^{37} A^{29} H^{77} \varepsilon^{-30}$) were chosen for elementary, acyclic, zero-`min` algebraic verification in Lean 4 rather than tight exponents; tightening the polynomial degree (e.g., via adaptive step sizes or variance-aware concentration) remains an interesting follow-up question.
3. **Role of the side-channel and stage-indexed bonuses.** The proof relies on two features explicitly permitted by the frozen specification: (a) prior episode returns $Y$ influence later paths through the actor's REINFORCE update, and (b) bonuses share the stage-state-action indexing of the tabular logits (automatically state-action-only on layered MDPs). Whether stationary state-action-only bonuses suffice on non-layered MDPs, or whether a natural optimistic REINFORCE variant without explicit steering/readout phases achieves polynomial episodes, remains open.
