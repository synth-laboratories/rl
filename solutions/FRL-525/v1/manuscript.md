# Report-Blindness and Linear Regret in Exact-Truthful Strategic Bandits under Noisy Rewards

**No.** Even when the true reward parameter $\theta^*$ is known to the learner in advance, **no** family of mechanisms $(M_T)_{T \ge 1}$ for $K = 2$ strategic arms can simultaneously make truthful reporting $\sigma^\star$ an exact Nash equilibrium uniformly over admissible context sequences and positive-variance centered $\nu$-sub-Gaussian noise laws and achieve sublinear regret $\sup_{\sigma \in \operatorname{NE}(M_T)} R_T(M_T, \sigma) = o(T)$—settling [FRL-525](statement.md) in the negative.

In fact, a strictly stronger finite-horizon impossibility holds: for $K = 2$, any dimension $d \ge 1$, any gap $\Delta \in (0, 1)$, any noise parameter $\nu > 0$, and any known $\theta^* \in \mathbb{R}^d$ with $\|\theta^*\|_2 > \Delta$ (setting $M' := \min(1, \|\theta^*\|_2) \in (\Delta, 1]$), **every** horizon $T \ge 1$ and **every** measurable randomized mechanism $M_T$ (behavioral or arbitrarily correlated-seed) satisfying $\sigma^\star \in \operatorname{NE}(M_T; \mathbf{x}^*, P)$ across all admissible deterministic context sequences $\mathbf{x}^*$ and i.i.d. positive-variance centered $\nu$-sub-Gaussian laws $P$ suffers **linear truthful-equilibrium regret** already under pure Gaussian noise $G_\sigma = \mathcal{N}(0, \nu^2 / 4)$:
$$\sup_{\mathbf{x}^* \text{ admissible}} R_T\!\left(M_T, \sigma^\star; \, \mathbf{x}^*, \mathcal{N}(0, \nu^2 / 4)\right) \ge \frac{\Delta(M' - \Delta)}{2(M' + \Delta)}\, T,$$
with an explicit single admissible context sequence attaining $R_T \ge \frac{\Delta(M' - \Delta)}{2(3 M' + \Delta)}\, T$. For the canonical unit-norm case $\|\theta^*\|_2 = 1$ ($M' = 1$), every step of the proof—including Kuhn's behavioral-strategy reduction for correlated-seed mechanisms, Lemma 1, Lemma 2, Theorem 1 (backward report-collapse), and Theorem 2 (jittered zigzag bandit dice)—is completely formalized and machine-checked in [`Solution.lean`](Solution.lean); see [the correspondence audit](review/scope.md). Section 5 discusses general $\|\theta^*\|_2 > \Delta$ and sharpness against nearby relaxed regimes.

---

## 1. Model, Kuhn Behavioral Reduction, and Canonical Continuation Utilities

Fix $K = 2$, $d \ge 1$, $\nu > 0$, $\Delta \in (0, 1)$, and $\theta^* \in \mathbb{R}^d$ with $R_\theta := \|\theta^*\|_2 > \Delta$ (in `Solution.lean`, $R_\theta = 1$, $\theta^* = e_1$). Let $u^* := \theta^* / R_\theta \in \mathbb{S}^{d-1}$ and restrict all true contexts and arm reports to the one-dimensional line segment
$$\mathcal{L} := \left\{\frac{x}{R_\theta}\, u^* : x \in [-R_\theta, R_\theta]\right\} \subseteq B_2^d(0, 1).$$
Identifying $\frac{x}{R_\theta} u^* \leftrightarrow x \in I := [-R_\theta, R_\theta]$, we have $\langle \theta^*, \frac{x}{R_\theta} u^* \rangle = x$. Set $M := \min(1, 2 R_\theta) \in (\Delta, 1]$ and $I^\circ := (-R_\theta, R_\theta)$, and define the **open** non-tie regions
$$\mathcal{R}_+ := \{(x, y) \in (-R_\theta, R_\theta)^2 : \Delta < x - y < M\}, \qquad \mathcal{R}_- := \{(x, y) \in (-R_\theta, R_\theta)^2 : \Delta < y - x < M\}, \qquad \mathcal{R} := \mathcal{R}_+ \cup \mathcal{R}_-.$$
Because $\Delta < M \le 2 R_\theta$, setting $d_* := (\Delta + M)/2$ gives $(d_*/2, -d_*/2) \in \mathcal{R}_+$ and $(-d_*/2, d_*/2) \in \mathcal{R}_-$, so $\mathcal{R}_+$ and $\mathcal{R}_-$ are non-empty, open, convex, connected subsets of $(-R_\theta, R_\theta)^2$ with finite positive 2D Lebesgue measure. Every $(x, y) \in \mathcal{R}$ and every tie $(\mu, \mu) \in I^2$ is an admissible single-round pair (`AdmissiblePair Δ x y`).

Fix the Gaussian smoothing scale $\sigma := \nu / 2 > 0$, and let $G_\sigma := \mathcal{N}(0, \sigma^2)$ have strictly positive Lebesgue density $\phi_\sigma(u) = (2\pi\sigma^2)^{-1/2} e^{-u^2/(2\sigma^2)}$. Let $\mathcal{Q}$ denote the class of centered $(\nu/\sqrt{2})$-sub-Gaussian probability measures on $\mathbb{R}$ (including $\delta_0$). For every $Q \in \mathcal{Q}$, the convolution $P = Q * G_\sigma$ is centered, has variance $\operatorname{Var}(Q) + \nu^2/4 \ge \nu^2/4 > 0$, has strictly positive $C^\infty$ Lebesgue density $f_P = Q * \phi_\sigma$, and satisfies for all $\lambda \in \mathbb{R}$,
$$\mathbb{E}_{\xi \sim Q * G_\sigma}[e^{\lambda \xi}] = \mathbb{E}_Q[e^{\lambda \xi_1}]\,\mathbb{E}_{G_\sigma}[e^{\lambda \xi_2}] \le e^{\frac{1}{2}(\nu/\sqrt{2})^2 \lambda^2} e^{\frac{1}{2}(\nu/2)^2 \lambda^2} = e^{\frac{3}{8}\nu^2 \lambda^2} \le e^{\frac{1}{2}\nu^2 \lambda^2},$$
so $Q * G_\sigma$ is an admissible positive-variance centered $\nu$-sub-Gaussian noise law.

### Kuhn Behavioral-Strategy Reduction

A general measurable randomized mechanism $M_T$ (`RandomizedMechanism Ω μΩ`) draws a private random seed $\omega$ from a probability space $(\Omega, \mathcal{F}, \mathbb{P}_\Omega)$ before round $1$—capturing arbitrary internal randomness correlated across all $T$ rounds—and specifies jointly measurable conditional Arm-1 selection probabilities $q_t^{(\omega)}(H_{t-1}; x_t, y_t) \in [0, 1]$, where
$$H_{t-1} = (x_1, y_1, i_1, r_1, \dots, x_{t-1}, y_{t-1}, i_{t-1}, r_{t-1}) \in (I^2 \times \{1, 2\} \times \mathbb{R})^{t-1}$$
is the learner's history prior to round $t$. Define the seed-conditional realization weight $\pi_0^{(\omega)}(\emptyset) := 1$ and
$$\pi_t^{(\omega)}(H_t) := \prod_{s=1}^t \Big(q_s^{(\omega)}(H_{s-1}; x_s, y_s)\mathbf{1}\{i_s = 1\} + \big(1 - q_s^{(\omega)}(H_{s-1}; x_s, y_s)\big)\mathbf{1}\{i_s = 2\}\Big) \in [0, 1].$$
Averaging over $\omega \sim \mathbb{P}_\Omega$ produces jointly Borel measurable functions depending only on $M_T$:
$$\bar{\pi}_{t-1}(H_{t-1}) := \mathbb{E}_\omega\big[\pi_{t-1}^{(\omega)}(H_{t-1})\big], \qquad \bar{\pi}_t^+(H_{t-1}; x_t, y_t) := \mathbb{E}_\omega\big[\pi_{t-1}^{(\omega)}(H_{t-1})\, q_t^{(\omega)}(H_{t-1}; x_t, y_t)\big].$$
Since $0 \le \bar{\pi}_t^+ \le \bar{\pi}_{t-1}$, we obtain a behavioral mechanism $\bar{M}_T = (p_1, \dots, p_T)$ (`kuhnBehavioral R`) via
$$p_t(H_{t-1}; x_t, y_t) := \begin{cases} \dfrac{\bar{\pi}_t^+(H_{t-1}; x_t, y_t)}{\bar{\pi}_{t-1}(H_{t-1})} & \text{if } \bar{\pi}_{t-1}(H_{t-1}) > 0, \\[6pt] \frac{1}{2} & \text{if } \bar{\pi}_{t-1}(H_{t-1}) = 0. \end{cases}$$
For every $(H_{t-1}, x_t, y_t, r_t)$, we have $\bar{\pi}_{t-1}(H_{t-1}) p_t(H_{t-1}; x_t, y_t) = \bar{\pi}_t(H_{t-1}, x_t, y_t, 1, r_t)$ and $\bar{\pi}_{t-1}(H_{t-1})(1 - p_t(H_{t-1}; x_t, y_t)) = \bar{\pi}_t(H_{t-1}, x_t, y_t, 2, r_t)$ (even when $\bar{\pi}_{t-1} = 0$, both sides vanish). By backward induction on the remaining horizon $m$ using Fubini–Tonelli over $(\xi, \omega) \sim P \otimes \mathbb{P}_\Omega$, for every strategy pair $(\sigma_1, \sigma_2)$, static reports, admissible true means, and probability measure $P$, the weighted continuation utilities and conditional regrets satisfy
$$\bar{\pi}_{t-1}(H_{t-1})\, U_1^{(t)}(\bar{M}_T) = \mathbb{E}_\omega\big[\pi_{t-1}^{(\omega)}(H_{t-1})\, U_1^{(t)}(M_T^{(\omega)})\big], \qquad \bar{\pi}_{t-1}(H_{t-1})\, R^{(t)}(\bar{M}_T) = \mathbb{E}_\omega\big[\pi_{t-1}^{(\omega)}(H_{t-1})\, R^{(t)}(M_T^{(\omega)})\big].$$
Evaluating at $t = 1$ ($\bar{\pi}_0(\emptyset) = 1$) shows that $\bar{M}_T$ has the exact same expected strategy utilities, truthful utilities, exact truthful Nash equilibrium property, and truthful regret as $M_T$ for all $(\sigma_1, \sigma_2, \mathbf{x}^*, P)$. We therefore work directly with a behavioral mechanism $M = (p_1, \dots, p_T)$ (`Mechanism`).

### Continuation Utilities, Lipschitz Continuity, and Canonical Report-Averaging

For $t \in \{1, \dots, T\}$ (setting $m := T - t + 1$), history $H_{t-1}$, static report suffix $\mathbf{w} = (\mathbf{x}_{t:T}, \mathbf{y}_{t:T}) \in I^{2m}$, mean suffix $(\boldsymbol{\mu}_{t:T}, \boldsymbol{\nu}_{t:T}) \in \mathbb{R}^{2m}$, and noise law $P$, let $U_1^{(t)}(H_{t-1}; \mathbf{w}; \boldsymbol{\mu}_{t:T}, \boldsymbol{\nu}_{t:T}; P) \in [0, m]$ (`condUtil`) denote Arm 1's conditional expected selections over rounds $t, \dots, T$. Since $K = 2$ is constant-sum, Arm 2's conditional expected selections equal $m - U_1^{(t)}$.

For any $Q \in \mathcal{Q}$ with $P = Q * G_\sigma$, backward recursion and Fubini–Tonelli show that $U_1^{(t)}$ is jointly Borel measurable. By Gaussian shift total-variation continuity,
$$\mathrm{TV}\big(G_\sigma(\cdot - \delta), G_\sigma\big) = \frac{1}{2}\int_{-\infty}^\infty |\phi_\sigma(r - \delta) - \phi_\sigma(r)|\, dr \le \frac{|\delta|}{\sigma\sqrt{2\pi}},$$
and convexity of TV yields the same bound for $Q * G_\sigma$. Centering $U_1^{(t+1)} \in [0, m-1]$ around $(m-1)/2$ and telescoping over rounds $s = t, \dots, T$ yields global $\ell_1$-Lipschitz continuity in the true means:
$$\Big|U_1^{(t)}(H_{t-1}; \mathbf{w}; \boldsymbol{\mu}, \boldsymbol{\nu}; Q * G_\sigma) - U_1^{(t)}(H_{t-1}; \mathbf{w}; \boldsymbol{\mu}', \boldsymbol{\nu}'; Q * G_\sigma)\Big| \le \frac{m}{\sigma\sqrt{2\pi}} \sum_{s=t}^T \big(|\mu_s - \mu'_s| + |\nu_s - \nu'_s|\big). \tag{Lip}$$

Define the canonical **report-averaged continuation utility** (`barU1`):
$$\bar{U}_1^{(t)}\big(H_{t-1}; \, \boldsymbol{\mu}_{t:T}, \boldsymbol{\nu}_{t:T}; \, P\big) := \frac{1}{\mathrm{Leb}_{2m}(\mathcal{R}^m)} \int_{\mathcal{R}^m} U_1^{(t)}\big(H_{t-1}; \, \mathbf{w}; \, \boldsymbol{\mu}_{t:T}, \boldsymbol{\nu}_{t:T}; \, P\big)\, d\mathbf{w} \in [0, m].$$
For every fixed $Q \in \mathcal{Q}$, $\bar{U}_1^{(t)}$ is jointly Borel measurable and inherits the exact same Lipschitz bound (Lip).

---

## 2. Analytical Pillars: 3-Point Sub-Gaussian Laws and Gaussian Analyticity

### Lemma 1 (Countable 3-Point Sub-Gaussian Test Family)

*Fix $\nu > 0$ and any $u, v > 0$. Set $M_0 := \max(u, v, 1)$, $R_0 := 1 + u/v$, and*
$$q_0(u, v, \nu) := \min\!\left(\frac{1}{2 R_0}, \;\; \frac{\nu^2}{2 R_0 M_0^2 e^{M_0}}, \;\; \frac{1 - e^{-\nu^2 / 4}}{R_0 e^{M_0^2 / \nu^2}}\right) > 0.$$
*Then for every $q \in (0, q_0(u, v, \nu)]$, the 3-point discrete distribution*
$$Q(u, v; q) := \left(1 - q\!\left(1 + \frac{u}{v}\right)\right)\delta_0 + q\,\delta_{-u} + q\frac{u}{v}\,\delta_{v} = \delta_0 + q\,\mu_{u, v}, \qquad \mu_{u, v} := \delta_{-u} + \frac{u}{v}\delta_v - \left(1 + \frac{u}{v}\right)\delta_0,$$
*is a centered $(\nu/\sqrt{2})$-sub-Gaussian probability measure. Hence $Q(u, v; q) * G_\sigma$ (with $\sigma = \nu/2$) is a centered, positive-variance, $\nu$-sub-Gaussian probability measure.*

**Proof.** Since $0 < q \le \frac{1}{2 R_0}$, the weight at $0$ is at least $1/2 > 0$, all three weights are strictly positive and sum to $1$, and the mean is $q(-u) + q\frac{u}{v} v = 0$. For any $\lambda \in \mathbb{R}$, adding $q(\lambda u - \frac{u}{v}\lambda v) = 0$ gives
$$\mathbb{E}_{Q(u, v; q)}[e^{\lambda \xi}] = 1 + q\left[(e^{-\lambda u} - 1 + \lambda u) + \frac{u}{v}(e^{\lambda v} - 1 - \lambda v)\right].$$
- **Case $|\lambda| \le 1$:** Using $0 \le e^x - 1 - x = \sum_{n=2}^\infty \frac{x^n}{n!} \le \frac{1}{2} x^2 e^{|x|}$ for all $x \in \mathbb{R}$ and $|\lambda u|, |\lambda v| \le M_0$, the bracket is at most $\frac{1}{2} R_0 M_0^2 e^{M_0} \lambda^2$. Since $q \le \frac{\nu^2}{2 R_0 M_0^2 e^{M_0}}$, $\mathbb{E}[e^{\lambda \xi}] \le 1 + \frac{\nu^2 \lambda^2}{4} \le e^{\nu^2 \lambda^2 / 4}$.
- **Case $|\lambda| > 1$:** Since $e^x - 1 - x \le e^{|x|}$ for all $x \in \mathbb{R}$, the bracket is at most $R_0 e^{M_0 |\lambda|}$. Completing the square gives $M_0 |\lambda| - \frac{\nu^2 \lambda^2}{4} = \frac{M_0^2}{\nu^2} - (\frac{\nu|\lambda|}{2} - \frac{M_0}{\nu})^2 \le \frac{M_0^2}{\nu^2}$, so $e^{M_0 |\lambda|} \le e^{M_0^2/\nu^2} e^{\nu^2 \lambda^2 / 4}$. Because $|\lambda| > 1$ implies $e^{\nu^2 \lambda^2 / 4} - 1 \ge (1 - e^{-\nu^2 / 4}) e^{\nu^2 \lambda^2 / 4}$, the third bound on $q$ gives $\mathbb{E}[e^{\lambda \xi}] \le 1 + (1 - e^{-\nu^2 / 4}) e^{\nu^2 \lambda^2 / 4} \le e^{\nu^2 \lambda^2 / 4}$.

Convolving with $G_{\nu/2}$ multiplies MGFs and yields $\operatorname{Var}(Q * G_{\nu/2}) \ge \nu^2/4 > 0$ and $\mathbb{E}[e^{\lambda \xi}] \le e^{\frac{3}{8}\nu^2 \lambda^2} \le e^{\frac{1}{2}\nu^2 \lambda^2}$. $\square$

Fix once and for all the **countable** rational subfamily (`QParam ν`):
$$\mathcal{Q}_{\mathbb{Q}} := \{\delta_0\} \cup \Big\{Q(u, v; q) \;:\; u, v, q \in \mathbb{Q}_{>0},\;\; q \le q_0(u, v, \nu)\Big\} \subset \mathcal{Q}.$$

### Lemma 2 (Gaussian Weighted-Convolution Analyticity and 3-Point Binomial Vanishing)

*Let $m \ge 1$, $\sigma > 0$, $B \ge 0$, and let $F_0, F_1 : \mathbb{R}^m \to \mathbb{R}$ be measurable with $|F_0|, |F_1| \le B$. Define the Gaussian weighted convolution (`gaussWeightedConv`)*
$$g(\mathbf{z}) := \int_{\mathbb{R}^m} \left(F_0(\mathbf{y}) - \frac{z_1 - y_1}{\sigma^2}\, F_1(\mathbf{y})\right) \left(\prod_{k=1}^m \phi_\sigma(z_k - y_k)\right) d\mathbf{y}, \qquad \mathbf{z} \in \mathbb{R}^m.$$
*(Note this covers both plain convolutions $F_0 * G_\sigma^{\otimes m}$ and first-coordinate derivatives $\partial_{z_1}(F_1 * G_\sigma^{\otimes m})$.)*
1. *(1D line identity theorem)* *If $g$ vanishes identically on a non-empty open set $U \subseteq \mathbb{R}^m$, then $g(\mathbf{z}) = 0$ for all $\mathbf{z} \in \mathbb{R}^m$.*
2. *(3-point binomial vanishing)* *Let $|g| \le B_g$ and let $\Omega_c \subseteq \mathbb{R}^{m-1}$ be a non-empty open set (vacuous when $m = 1$). If for every $Q \in \mathcal{Q}_{\mathbb{Q}}$ and Lebesgue-a.e. $\mathbf{c} = (c_2, \dots, c_m) \in \Omega_c$,*
   $$\mathbb{E}_{\mathbf{z} \sim Q^{\otimes m}}\big[g(z_1, z_2 + c_2, \dots, z_m + c_m)\big] = 0,$$
   *then $g(\mathbf{z}) = 0$ for all $\mathbf{z} \in \mathbb{R}^m$.*

**Proof.**
**Part 1.** Fix $\mathbf{a} \in U$, any $\mathbf{w} \in \mathbb{R}^m$, and $\mathbf{v} := \mathbf{w} - \mathbf{a}$. Set $\gamma(t) := g(\mathbf{a} + t\mathbf{v})$. Factoring out $e^{-t^2 \|\mathbf{v}\|_2^2 / (2\sigma^2)} > 0$, write
$$\tilde{\gamma}(t) := e^{\frac{t^2 \|\mathbf{v}\|_2^2}{2\sigma^2}} \gamma(t) = (2\pi\sigma^2)^{-m/2} \int_{\mathbb{R}^m} \left(F_0(\mathbf{y}) - \frac{a_1 - y_1 + t v_1}{\sigma^2} F_1(\mathbf{y})\right) e^{-\frac{\|\mathbf{a} - \mathbf{y}\|_2^2}{2\sigma^2}} e^{-\frac{t\langle \mathbf{a} - \mathbf{y}, \mathbf{v}\rangle}{\sigma^2}}\, d\mathbf{y}.$$
Expanding $e^{-t\langle \mathbf{a} - \mathbf{y}, \mathbf{v}\rangle/\sigma^2} = \sum_{n=0}^\infty \frac{1}{n!}(-t\langle \mathbf{a}-\mathbf{y}, \mathbf{v}\rangle/\sigma^2)^n$ and dominating the absolute sum uniformly by an $L^1(\mathbb{R}^m)$ Gaussian envelope allows exchanging $\int$ and $\sum$ via Fubini–Tonelli, yielding a globally convergent power series $\tilde{\gamma}(t) = \sum_{n=0}^\infty c_n t^n$ for all $t \in \mathbb{R}$. Since $\mathbf{a} \in U$ and $U$ is open, $\tilde{\gamma}(t) = 0$ for $|t| < \delta$, forcing $c_n = 0$ for every $n \ge 0$ by induction on $n$ (dividing by $t^n$ and taking $t \to 0$). Hence $\tilde{\gamma}(1) = 0$, so $g(\mathbf{w}) = \gamma(1) = 0$.

**Part 2.** Since $g$ is continuous on $\mathbb{R}^m$, for every finitely supported $Q \in \mathcal{Q}_{\mathbb{Q}}$, the finite translate combination $\mathbf{c} \mapsto \mathbb{E}_{\mathbf{z} \sim Q^{\otimes m}}[g(z_1, z_2 + c_2, \dots, z_m + c_m)]$ is continuous on $\Omega_c$, so vanishing a.e. implies vanishing at **every** $\mathbf{c} \in \Omega_c$.

Fix $\mathbf{c} \in \Omega_c$ and write $h(\mathbf{z}) := g(z_1, z_2 + c_2, \dots, z_m + c_m)$ ($|h| \le B_g$). Fix $v, u \in \mathbb{Q}_{>0}$. For every rational $q \in (0, q_0(u, v, \nu)] \cap \mathbb{Q}$, expanding $Q(u, v; q)^{\otimes m} = (\delta_0 + q\mu_{u, v})^{\otimes m}$ gives a univariate polynomial of degree at most $m$ in $q$:
$$0 = \mathbb{E}_{Q(u, v; q)^{\otimes m}}[h(\mathbf{z})] = \sum_{k=0}^m a_k(u, v)\, q^k, \qquad a_k(u, v) := \sum_{\substack{S \subseteq [m] \\ |S| = k}} \int h(\mathbf{z})\, d\!\left(\bigotimes_{i \in S} \mu_{u, v} \otimes \bigotimes_{i \notin S} \delta_0\right).$$
Because this polynomial vanishes on the infinite set $(0, q_0(u, v, \nu)] \cap \mathbb{Q}$, every coefficient vanishes: $a_k(u, v) = 0$ for $0 \le k \le m$. Writing $\frac{1}{u}\mu_{u, v} = \rho_v + \varepsilon_u$ with $\rho_v := \frac{1}{v}(\delta_v - \delta_0)$ ($\|\rho_v\|_{\mathrm{TV}} = \frac{2}{v}$) and $\varepsilon_u := \frac{1}{u}(\delta_{-u} - \delta_0)$ ($\|\varepsilon_u\|_{\mathrm{TV}} = \frac{2}{u}$), expanding $\bigotimes_{i \in S}(\rho_v + \varepsilon_u) - \bigotimes_{i \in S}\rho_v$ and defining $b_k(v) := \sum_{|S| = k} \int h\, d\big(\bigotimes_{i \in S}(\delta_v - \delta_0) \otimes \bigotimes_{i \notin S}\delta_0\big)$ gives
$$\left|\frac{b_k(v)}{v^k}\right| = \left|\frac{a_k(u, v)}{u^k} - \frac{b_k(v)}{v^k}\right| \le \binom{m}{k} B_g \left[\left(\frac{2}{v} + \frac{2}{u}\right)^k - \left(\frac{2}{v}\right)^k\right].$$
Letting $u \to +\infty$ through $\mathbb{Q}_{>0}$ forces $b_k(v) = 0$ for all $0 \le k \le m$. Summing over $k = 0, \dots, m$ yields the binomial telescoping identity
$$0 = \sum_{k=0}^m b_k(v) = \int h(\mathbf{z})\, d\!\Big(\big((\delta_v - \delta_0) + \delta_0\big)^{\otimes m}\Big) = \int h(\mathbf{z})\, d(\delta_v^{\otimes m}) = h(v, \dots, v).$$
By continuity of $g$ and density of $\mathbb{Q}_{>0}$ in $(0, \infty)$, $g(v, v + c_2, \dots, v + c_m) = 0$ for all $(v, \mathbf{c}) \in (0, \infty) \times \Omega_c$. Because $(v, c_2, \dots, c_m) \mapsto (v, v + c_2, \dots, v + c_m)$ is a linear isomorphism of $\mathbb{R}^m$, its image $U := \{\mathbf{z} : z_1 > 0,\; (z_2 - z_1, \dots, z_m - z_1) \in \Omega_c\}$ is a non-empty open subset of $\mathbb{R}^m$. Part 1 forces $g \equiv 0$ everywhere on $\mathbb{R}^m$. $\square$

---

## 3. Theorem 1: Exact Backward Report-Collapse

For each $t \in \{1, \dots, T\}$ (with $m := T - t + 1$), let $\mathcal{X}_{t-1} := \mathcal{R}^{t-1} \times \{1, 2\}^{t-1} \times \mathbb{R}^{t-1}$ carry the reference measure $\mu_{\mathcal{H}_{t-1}} := \mathrm{Leb}_{2(t-1)}|_{\mathcal{R}^{t-1}} \otimes \mathrm{Count}(\{1, 2\}^{t-1}) \otimes \mathrm{Leb}_{t-1}(\mathbb{R}^{t-1})$ (at $t = 1$, a unit point mass on $\{\emptyset\}$). Define the good history-report set (`GoodSet`)
$$\mathcal{G}_t := \Big\{(H_{t-1}, \mathbf{w}) \in \mathcal{X}_{t-1} \times \mathcal{R}^m \;:\; \pi_{t-1}(H_{t-1}) > 0 \implies \forall (\boldsymbol{\mu}, \boldsymbol{\nu}) \in \mathcal{R}^m, \; \forall Q \in \mathcal{Q}_{\mathbb{Q}}, \; U_1^{(t)}(H_{t-1}; \mathbf{w}; \boldsymbol{\mu}, \boldsymbol{\nu}; Q * G_\sigma) = \bar{U}_1^{(t)}(H_{t-1}; \boldsymbol{\mu}, \boldsymbol{\nu}; Q * G_\sigma)\Big\}.$$
Because both $U_1^{(t)}$ and $\bar{U}_1^{(t)}$ are globally Lipschitz in $(\boldsymbol{\mu}, \boldsymbol{\nu}) \in \mathcal{R}^m$ by (Lip), $\mathcal{R}^m$ is open, and $\mathcal{Q}_{\mathbb{Q}}$ and $\mathcal{R}^m \cap \mathbb{Q}^{2m}$ are countable, $\mathcal{G}_t$ is **jointly Borel measurable**. Let **$\mathrm{IH}(t)$** denote the statement that $\mathcal{G}_t$ has full $(\mu_{\mathcal{H}_{t-1}} \otimes \mathrm{Leb}_{2m}|_{\mathcal{R}^m})$-measure.

**Theorem 1 (Backward Report-Collapse).** *If $\sigma^\star \in \operatorname{NE}(M_T; \mathbf{x}^*, P)$ for all admissible $(\mathbf{x}^*, P)$, then $\mathrm{IH}(t)$ holds for every $t = T, T - 1, \dots, 1$.*

### Proof of Theorem 1

#### Conditional Incentive Compatibility at Reachable Histories
Fix round $t$, an admissible prefix $(\boldsymbol{\mu}_{1:t-1}, \boldsymbol{\nu}_{1:t-1})$, an admissible round-$t$ pair $(\mu_t, \nu_t)$, an admissible suffix $(\boldsymbol{\mu}_{t+1:T}, \boldsymbol{\nu}_{t+1:T})$, a unilateral round-$t$ deviation $x'_t \in I$ for Arm 1, and $Q \in \mathcal{Q}_{\mathbb{Q}}$ ($P := Q * G_\sigma$). For any Borel set $A \subseteq \{1, 2\}^{t-1} \times \mathbb{R}^{t-1}$, consider Arm 1's admissible strategy that reports truthfully in all rounds $s \ne t$ and reports $x'_t$ in round $t$ iff $(\mathbf{i}_{1:t-1}, \mathbf{r}_{1:t-1}) \in A$ (`singleRoundDev1`). Truthfulness $U_1(\sigma_1, \sigma^\star_2) \le U_1(\sigma^\star)$ cancels the prefix selections identically and gives
$$\sum_{\mathbf{i} \in \{1, 2\}^{t-1}} \int_{\{\mathbf{r} : (\mathbf{i}, \mathbf{r}) \in A\}} \pi_{t-1}(H_{t-1}) \left(\prod_{s=1}^{t-1} f_P(r_s - \mu^*_{s, i_s})\right) \Big[U_1^{(t)}(H_{t-1}; x'_t, \nu_t, \dots; P) - U_1^{(t)}(H_{t-1}; \mu_t, \nu_t, \dots; P)\Big]\, d\mathbf{r} \le 0.$$
Because $A$ is arbitrary and $f_P > 0$ strictly everywhere, for every $\mathbf{i} \in \{1, 2\}^{t-1}$ and Lebesgue-a.e. $\mathbf{r} \in \mathbb{R}^{t-1}$ with $\pi_{t-1}(H_{t-1}) > 0$ (`cond_IC1_ae`),
$$U_1^{(t)}(H_{t-1}; x'_t, \nu_t, \boldsymbol{\mu}_{t+1:T}, \boldsymbol{\nu}_{t+1:T}; \mu_t, \nu_t, \boldsymbol{\mu}_{t+1:T}, \boldsymbol{\nu}_{t+1:T}; P) \le U_1^{(t)}(H_{t-1}; \mu_t, \nu_t, \boldsymbol{\mu}_{t+1:T}, \boldsymbol{\nu}_{t+1:T}; \mu_t, \nu_t, \boldsymbol{\mu}_{t+1:T}, \boldsymbol{\nu}_{t+1:T}; P). \tag{IC-1}$$
Symmetrically, since Arm 2 maximizes $m - U_1^{(t)}$ (minimizes $U_1^{(t)}$), for every $y'_t \in I$ (`cond_IC2_ae`),
$$U_1^{(t)}(H_{t-1}; \mu_t, \nu_t, \boldsymbol{\mu}_{t+1:T}, \boldsymbol{\nu}_{t+1:T}; \mu_t, \nu_t, \boldsymbol{\mu}_{t+1:T}, \boldsymbol{\nu}_{t+1:T}; P) \le U_1^{(t)}(H_{t-1}; \mu_t, y'_t, \boldsymbol{\mu}_{t+1:T}, \boldsymbol{\nu}_{t+1:T}; \mu_t, \nu_t, \boldsymbol{\mu}_{t+1:T}, \boldsymbol{\nu}_{t+1:T}; P). \tag{IC-2}$$

#### Base Case ($t = T$, `ih_base_one`)
At $t = T$, $U_1^{(T)}(H_{T-1}; x_T, y_T; \mu_T, \nu_T; P) = p_T(H_{T-1}; x_T, y_T)$ is independent of $(\mu_T, \nu_T, P)$. Applying Tonelli's theorem to the jointly Borel violation sets of (IC-1) and (IC-2) at $P = G_\sigma$ gives a full-measure history set $\mathcal{H}_{T-1}$ on which, whenever $\pi_{T-1}(H_{T-1}) > 0$:
1. On every open rectangle inside $\mathcal{R}_+$, two-sided horizontal deviations (IC-1) and vertical deviations (IC-2) force $p_T(H_{T-1}; x, y) = c_+$ a.e. on $\mathcal{R}_+$ (by connectedness of open $\mathcal{R}_+$), and identically $p_T(H_{T-1}; x, y) = c_-$ a.e. on $\mathcal{R}_-$.
2. Because $\Delta < R_\theta$, the open tie interval $J := (-R_\theta + \Delta, R_\theta - \Delta)$ is non-empty. For a.e. $\mu \in J$, Arm 1 can jump horizontally from $(\mu, \mu)$ into $\mathcal{R}_+$ and Arm 2 can jump vertically into $\mathcal{R}_+$, sandwiching $c_+ \le p_T(\mu, \mu) \le c_+$; jumping into $\mathcal{R}_-$ likewise yields $c_- = p_T(\mu, \mu)$, so $c_+ = c_-$.

Hence $p_T(H_{T-1}; \cdot) = c_+ = \bar{U}_1^{(T)}(H_{T-1}; \dots)$ a.e. on $\mathcal{R}$, closing $\mathrm{IH}(T)$.

#### Inductive Step ($\mathrm{IH}(t + 1) \implies \mathrm{IH}(t)$, `ih_step`)
Assume $\mathrm{IH}(t + 1)$ holds for some $t \in \{1, \dots, T - 1\}$, and set $m := T - t + 1 \ge 2$.

**Step A (Jacobian-1 Gap/Midpoint Reparametrization and Shifted Continuation Kernels).**
Define the open gap set $\mathcal{D} := (-M, -\Delta) \cup (\Delta, M)$. For each $d \in \mathcal{D}$, the open midpoint interval $I(d) := (-R_\theta + |d|/2, R_\theta - |d|/2)$ is non-empty since $|d| < M \le 2 R_\theta$. Set $\Omega_c(\mathbf{d}) := \prod_{k=2}^m I(d_k)$ for $\mathbf{d} = (d_2, \dots, d_m) \in \mathcal{D}^{m-1}$ and $\Omega_\Phi := \{(\mathbf{d}, \mathbf{c}) \in \mathcal{D}^{m-1} \times \mathbb{R}^{m-1} : \mathbf{c} \in \Omega_c(\mathbf{d})\}$. The linear map (`Phi`)
$$\Phi(\mathbf{d}, \mathbf{c}) := \left(\mathbf{c} + \tfrac{1}{2}\mathbf{d}, \;\; \mathbf{c} - \tfrac{1}{2}\mathbf{d}\right)$$
is a measure-preserving $C^\infty$ bijection (Jacobian $1$) from open $\Omega_\Phi$ onto open $\mathcal{R}^{m-1}$.

For any $H_{t-1}$, $\mathbf{d} \in \mathcal{D}^{m-1}$, $(x, y) \in \mathcal{R}$, and $(r_1, r_2, \mathbf{u}) \in \mathbb{R} \times \mathbb{R} \times \mathbb{R}^{m-1}$, define from the canonical report-averaged continuation utility $\bar{U}_1^{(t+1)}$:
$$\psi_{1, \mathbf{d}}(x, y; r_1, \mathbf{u}) := p_t(H_{t-1}; x, y) \int_{-\infty}^\infty \bar{U}_1^{(t+1)}\big((H_{t-1}, x, y, 1, r_t); \, \Phi(\mathbf{d}, \mathbf{u}); \, G_\sigma\big)\, \phi_\sigma(r_t - r_1)\, dr_t,$$
$$w_{1, \mathbf{d}}(x, y; r_2, \mathbf{u}) := \big(1 - p_t(H_{t-1}; x, y)\big) \int_{-\infty}^\infty \bar{U}_1^{(t+1)}\big((H_{t-1}, x, y, 2, r_t); \, \Phi(\mathbf{d}, \mathbf{u}); \, G_\sigma\big)\, \phi_\sigma(r_t - r_2)\, dr_t.$$
Expanding $\bar{U}_1^{(t+1)}$ over the $2^{m-1}$ future arm-selection paths $\mathbf{i} \in \{1, 2\}^{m-1}$ and translating $y_k := r_{t+k-1} - \frac{1}{2}\sigma_{i_{t+k-1}} d_k$ ($\sigma_1 = +1, \sigma_2 = -1$) writes $\psi_{1, \mathbf{d}}$ and $w_{1, \mathbf{d}}$ as explicit $m$-dimensional Gaussian convolutions $F_{1, \mathbf{d}}^{(x, y)} * G_\sigma^{\otimes m}$ and $F_{2, \mathbf{d}}^{(x, y)} * G_\sigma^{\otimes m}$ with uniformly bounded kernels $0 \le F_{1, \mathbf{d}}^{(x, y)}, F_{2, \mathbf{d}}^{(x, y)} \le (m - 1) 2^{m-1}$ (`pathKernel`, `barPathKernel`). Both $\psi_{1, \mathbf{d}}$ and $w_{1, \mathbf{d}}$ are $C^\infty$ in $(r_i, \mathbf{u})$ with uniformly bounded derivatives $\|\partial_{r_i}^k \psi_{1, \mathbf{d}}\|_\infty, \|\partial_{r_i}^k w_{1, \mathbf{d}}\|_\infty \le (m - 1) C_k / \sigma^k$ (for $k = 1$, $\le \frac{m-1}{\sigma\sqrt{2\pi}}$). Moreover, decomposing $\xi_s = z_{s-t+1} + Z_{s-t+1}$ ($z \sim Q$, $Z \sim G_\sigma$) shifts both future means in $\Phi(\mathbf{d}, \mathbf{c})$ identically by $+z_k$, giving an exact noise-shift identity under $Q * G_\sigma$.

Applying Fubini–Tonelli to $\mathcal{G}_{t+1}^c$ (measure zero by $\mathrm{IH}(t + 1)$) and the countable union over $Q \in \mathcal{Q}_{\mathbb{Q}}$ of (IC-1)/(IC-2) violation sets yields a full-measure history set $\mathcal{H}_{t-1}$ such that for every $H_{t-1} \in \mathcal{H}_{t-1}$ with $\pi_{t-1}(H_{t-1}) > 0$:
- On a full-measure set $\mathcal{F}(H_{t-1}) \subseteq \mathcal{R}^m$, every $(x, y, \mathbf{w}) \in \mathcal{F}(H_{t-1})$, $(\mu, \nu) \in I^2$, $(\mathbf{d}, \mathbf{c}) \in \Omega_\Phi$, and $Q \in \mathcal{Q}_{\mathbb{Q}}$ satisfies
  $$U_1^{(t)}\big(H_{t-1}; \, x, y, \mathbf{w}; \; \mu, \nu, \Phi(\mathbf{d}, \mathbf{c}); \; Q * G_\sigma\big) = p_t(H_{t-1}; x, y) + \mathbb{E}_{(z_1, \mathbf{z}_{>1}) \sim Q^{\otimes m}}\Big[\psi_{1, \mathbf{d}}(x, y; \mu + z_1, \mathbf{z}_{>1} + \mathbf{c}) + w_{1, \mathbf{d}}(x, y; \nu + z_1, \mathbf{z}_{>1} + \mathbf{c})\Big]. \tag{Rep}$$
- On a full-measure gap set $\mathcal{D}'(H_{t-1}) \subseteq \mathcal{D}^{m-1}$, for every $\mathbf{d} \in \mathcal{D}'(H_{t-1})$, (Rep) holds for a.e. $(x, y, \mathbf{c})$ at the truthful future suffix $\mathbf{w} = \Phi(\mathbf{d}, \mathbf{c})$, and (IC-1)/(IC-2) hold a.e. for all $Q \in \mathcal{Q}_{\mathbb{Q}}$ on non-ties and at $Q = \delta_0$ on ties $\mu \in J$.

Fix one $H_{t-1} \in \mathcal{H}_{t-1}$ ($\pi_{t-1} > 0$) and one $\mathbf{d} \in \mathcal{D}'(H_{t-1})$ for Steps B–E (writing $\Omega_c := \Omega_c(\mathbf{d})$, $\psi_1 := \psi_{1, \mathbf{d}}$, $w_1 := w_{1, \mathbf{d}}$).

**Step B (Pointwise Envelope Identities `(E1)` and `(E2)`).**
Set $S(x, y; z_1, \mathbf{u}) := p_t(x, y) + \psi_1(x, y; x + z_1, \mathbf{u}) + w_1(x, y; y + z_1, \mathbf{u})$, $F_{Q, \mathbf{c}}(x, y, r) := \mathbb{E}_{Q^{\otimes m}}[\psi_1(x, y; r + z_1, \mathbf{z}_{>1} + \mathbf{c})]$, and $V_{Q, \mathbf{c}}(x, y) := \mathbb{E}_{Q^{\otimes m}}[S(x, y; z_1, \mathbf{z}_{>1} + \mathbf{c})]$. On any horizontal slice $I_+(y) := \{x : (x, y) \in \mathcal{R}_+\}$, (Rep) and two-sided (IC-1) yield the a.e. sandwich
$$F_{Q, \mathbf{c}}(x_1, y, x_2) - F_{Q, \mathbf{c}}(x_1, y, x_1) \;\le\; V_{Q, \mathbf{c}}(x_2, y) - V_{Q, \mathbf{c}}(x_1, y) \;\le\; F_{Q, \mathbf{c}}(x_2, y, x_2) - F_{Q, \mathbf{c}}(x_2, y, x_1). \tag{Sand-1}$$
Because $|\partial_r F_{Q, \mathbf{c}}| \le L := \frac{m-1}{\sigma\sqrt{2\pi}}$, $V_{Q, \mathbf{c}}(\cdot, y)$ agrees a.e. with a unique $L$-Lipschitz (hence a.e. differentiable and absolutely continuous) representative $\tilde{V}_{Q, \mathbf{c}}(\cdot, y)$. Dividing the left inequality of (Sand-1) by $x_2 - x_1$ and taking both $x_2 \downarrow x_1$ and $x_2 \uparrow x_1$ gives $\tilde{V}'_{Q, \mathbf{c}}(x_1, y) = \partial_r F_{Q, \mathbf{c}}(x_1, y, x_1)$ a.e. (`envelope_of_sandwich`). Integrating from $\alpha$ to $\beta$ yields $\mathbb{E}_{Q^{\otimes m}}[g_{\alpha, \beta, y}(z_1, \mathbf{z}_{>1} + \mathbf{c})] = 0$ for all $Q \in \mathcal{Q}_{\mathbb{Q}}$ and a.e. $\mathbf{c} \in \Omega_c$, where
$$g_{\alpha, \beta, y}(z_1, \mathbf{u}) := S(\beta, y; z_1, \mathbf{u}) - S(\alpha, y; z_1, \mathbf{u}) - \int_\alpha^\beta \partial_{r_1} \psi_1(x, y; x + z_1, \mathbf{u})\, dx.$$
Because $g_{\alpha, \beta, y}$ has the exact Gaussian weighted-convolution form of Lemma 2, **Lemma 2(2)** forces $g_{\alpha, \beta, y} \equiv 0$ pointwise on $\mathbb{R}^m$: for a.e. $(y, \alpha, \beta)$ with $(\alpha, y), (\beta, y) \in \mathcal{R}_+$,
$$S(\beta, y; z_1, \mathbf{u}) - S(\alpha, y; z_1, \mathbf{u}) = \int_\alpha^\beta \partial_{r_1} \psi_1(x, y; x + z_1, \mathbf{u})\, dx \qquad \forall (z_1, \mathbf{u}) \in \mathbb{R}^m. \tag{E1}$$
Symmetrically, Arm 2's (IC-2) produces, for a.e. $(x, \gamma, \delta)$ with $(x, \gamma), (x, \delta) \in \mathcal{R}_+$,
$$S(x, \delta; z_1, \mathbf{u}) - S(x, \gamma; z_1, \mathbf{u}) = \int_\gamma^\delta \partial_{r_2} w_1(x, y; y + z_1, \mathbf{u})\, dy \qquad \forall (z_1, \mathbf{u}) \in \mathbb{R}^m. \tag{E2}$$

**Step C (Monotonicity Limits and the Two-Player Box Squeeze).**
Fix any closed rectangle $[\alpha_0, \beta_0] \times [\gamma_0, \delta_0] \subset \mathcal{R}_+$ with margin $h_0 > 0$. Subtracting the left side of (Sand-1) from the right at $(x_1, x_2) = (x, x + h)$, expanding to order $h^3$ in the smooth third argument, dividing by $h^2$, integrating over $x \in [\alpha, \beta]$, shifting $u = x + h$ in the $\partial_r^2 F$ integral, and letting $h \to 0^+$ via the Lebesgue differentiation theorem (`monotonicity_limit`) gives
$$\partial_r F_{Q, \mathbf{c}}(\beta, y, \beta) - \partial_r F_{Q, \mathbf{c}}(\alpha, y, \alpha) - \int_\alpha^\beta \partial_r^2 F_{Q, \mathbf{c}}(x, y, x)\, dx \ge 0. \tag{Mon-1}$$
Differentiating (E1) with respect to $z_1$ alone (`deriv_E1_z0`) gives
$$\partial_{r_2} w_1(\beta, y; y + z_1, \mathbf{u}) - \partial_{r_2} w_1(\alpha, y; y + z_1, \mathbf{u}) = -\Big[\partial_{r_1}\psi_1(\beta, y; \beta + z_1, \mathbf{u}) - \partial_{r_1}\psi_1(\alpha, y; \alpha + z_1, \mathbf{u}) - \int_\alpha^\beta \partial_{r_1}^2 \psi_1(x, y; x + z_1, \mathbf{u})\, dx\Big]. \tag{dE1}$$
Taking $\mathbb{E}_{Q^{\otimes m}}[\cdot]$ at $\mathbf{u} = \mathbf{z}_{>1} + \mathbf{c}$ and combining with (Mon-1) shows $\mathbb{E}_{Q^{\otimes m}}[\partial_{r_2} w_1(\beta, y; y + z_1, \mathbf{z}_{>1} + \mathbf{c}) - \partial_{r_2} w_1(\alpha, y; y + z_1, \mathbf{z}_{>1} + \mathbf{c})] \le 0$.

Symmetrically, because Arm 2 *minimizes* $U_1^{(t)}$, Arm 2's monotonicity inequality has the opposite sign ($\le 0$), and differentiating (E2) in $z_1$ flips the sign to $\mathbb{E}_{Q^{\otimes m}}[\partial_{r_1}\psi_1(x, \delta; x + z_1, \mathbf{z}_{>1} + \mathbf{c}) - \partial_{r_1}\psi_1(x, \gamma; x + z_1, \mathbf{z}_{>1} + \mathbf{c})] \ge 0$.

Evaluating the rectangular box difference $\Box S := S(\beta, \delta) - S(\alpha, \delta) - S(\beta, \gamma) + S(\alpha, \gamma)$ horizontally via (E1) and vertically via (E2) and taking $\mathbb{E}_{Q^{\otimes m}}[\cdot]$ squeezes $\mathbb{E}_{Q^{\otimes m}}[\Box S]$ between $0$ and $0$:
$$0 \le \int_\alpha^\beta \mathbb{E}_{Q^{\otimes m}}\big[\partial_{r_1}\psi_1(x, \delta) - \partial_{r_1}\psi_1(x, \gamma)\big]\, dx = \mathbb{E}_{Q^{\otimes m}}[\Box S] = \int_\gamma^\delta \mathbb{E}_{Q^{\otimes m}}\big[\partial_{r_2} w_1(\beta, y) - \partial_{r_2} w_1(\alpha, y)\big]\, dy \le 0.$$
Because each integrand has constant sign a.e., both vanish a.e. for all $Q \in \mathcal{Q}_{\mathbb{Q}}$ and a.e. $\mathbf{c} \in \Omega_c$. Applying **Lemma 2(2)** yields pointwise vanishing of both cross-differences for all $(r, \mathbf{u}) \in \mathbb{R}^m$ (`box_cross_zero`):
$$\partial_{r_2} w_1(\beta, y; r, \mathbf{u}) = \partial_{r_2} w_1(\alpha, y; r, \mathbf{u}) \qquad \text{and} \qquad \partial_{r_1} \psi_1(x, \delta; r, \mathbf{u}) = \partial_{r_1} \psi_1(x, \gamma; r, \mathbf{u}). \tag{Cross-0}$$

**Step D (Zero-Regularity Diagonal FTC and Constancy on $\mathcal{R}_+$ and $\mathcal{R}_-$).**
Substituting (Cross-0) into (dE1) gives, for a.e. $y$, a.e. $(\alpha, \beta)$, and all $(z_1, \mathbf{u}) \in \mathbb{R}^m$,
$$h_{\mathbf{u}}(\beta, \beta + z_1) - h_{\mathbf{u}}(\alpha, \alpha + z_1) = \int_\alpha^\beta \partial_r h_{\mathbf{u}}(x, x + z_1)\, dx, \qquad h_{\mathbf{u}}(x, r) := \partial_{r_1}\psi_1(x, y; r, \mathbf{u}).$$
Defining $\tilde{h}(x, r) := h_{\mathbf{u}}(\alpha_*, \alpha_* + r - x) + \int_{\alpha_*}^x \partial_r h_{\mathbf{u}}(s, s + r - x)\, ds$ yields a function agreeing with $h_{\mathbf{u}}(x, r)$ for a.e. $x$ (simultaneously for all $r, \mathbf{u}$), uniformly Lipschitz in $x$, and solving the transport identity $\frac{d}{dx}\tilde{h}(x, x + z) = \partial_r \tilde{h}(x, x + z)$ along every diagonal $r = x + z$. Integrating against arbitrary test functions $\chi(x)\eta(r)$ (or directly applying FTC along shifts, `const_of_diag_ftc`) forces $\tilde{h}(x, r) = \tilde{h}(\alpha_*, r)$ identically, eliminating $x$-dependence of $\partial_{r_1}\psi_1$. Combining with (Cross-0) and covering connected open $\mathcal{R}_+$ by countably many overlapping rectangles yields a single point $(x_0^+, y_0^+) \in \mathcal{R}_+$ such that $\partial_{r_1}\psi_1$ and $\partial_{r_2} w_1$ match their values at $(x_0^+, y_0^+)$ for a.e. $(x, y) \in \mathcal{R}_+$ and all $(r_1, r_2, \mathbf{u})$. Integrating in $r_1, r_2$ and substituting back into (E1)–(E2) collapses the remaining constant term, giving (`box_const_Sval`)
$$p_t(x, y) + \psi_1(x, y; r_1, \mathbf{u}) + w_1(x, y; r_2, \mathbf{u}) = p_t(x_0^+, y_0^+) + \bar{\psi}_1^+(r_1, \mathbf{u}) + \bar{w}_1^+(r_2, \mathbf{u}) \tag{Const-+}$$
for a.e. $(x, y) \in \mathcal{R}_+$ and all $(r_1, r_2, \mathbf{u}) \in \mathbb{R}^{m+1}$, and analogously on $\mathcal{R}_-$ with $(x_0^-, y_0^-) \in \mathcal{R}_-$.

**Step E (Gluing $\mathcal{R}_+$ and $\mathcal{R}_-$ via Ties and Opposite-Order Jumps).**
Set $\Delta C := p_t(x_0^+, y_0^+) - p_t(x_0^-, y_0^-)$, $\Delta\bar{\psi}_1 := \bar{\psi}_1^+ - \bar{\psi}_1^-$, and $\Delta\bar{w}_1 := \bar{w}_1^+ - \bar{w}_1^-$, evaluated at $Q = \delta_0$ ($P = G_\sigma$).
1. **Tie bridge (`stepE_tie_bridge`):** For a.e. $(\mu, \mathbf{c}) \in J \times \Omega_c$, unilateral jumps from the truthful tie $(\mu, \mu)$ into $\mathcal{R}_+$ via (IC-1) and (IC-2) sandwich the truthful tie utility $M_0(\mu, \mathbf{c})$ from both sides by $p_t(x_0^+, y_0^+) + \bar{\psi}_1^+(\mu, \mathbf{c}) + \bar{w}_1^+(\mu, \mathbf{c})$; jumping into $\mathcal{R}_-$ sandwiches the exact same $M_0(\mu, \mathbf{c})$ by the $\mathcal{R}_-$ expression (never requiring $\mathrm{IH}(t+1)$ on the tie diagonal). Hence $\Delta C + \Delta\bar{\psi}_1(\mu, \mathbf{c}) + \Delta\bar{w}_1(\mu, \mathbf{c}) = 0$ on the non-empty open set $J \times \Omega_c$. By **Lemma 2(1)**,
   $$\Delta C + \Delta\bar{\psi}_1(r, \mathbf{u}) + \Delta\bar{w}_1(r, \mathbf{u}) = 0 \qquad \forall (r, \mathbf{u}) \in \mathbb{R}^m. \tag{Diag-0}$$
2. **Opposite-order jumps (`stepE_glue_RSet`):** On the non-empty open set $\Omega_{ab} := \{(a, b) : -R_\theta < b < a < R_\theta - \Delta,\; \Delta < a - b < M\}$, we have $(a, b) \in \mathcal{R}_+$, $(b, a) \in \mathcal{R}_-$, and $K(a) := (a + \Delta, \min(R_\theta, a + M)) \ne \emptyset$. At true $(a, b) \in \mathcal{R}_+$, Arm 2 jumping to $y' \in K(a)$ puts $(a, y') \in \mathcal{R}_-$, so (IC-2) plus (Diag-0) yields $\Delta\bar{\psi}_1(a, \mathbf{c}) - \Delta\bar{\psi}_1(b, \mathbf{c}) \le 0$. At true $(b, a) \in \mathcal{R}_-$, Arm 1 jumping to $x' \in K(a)$ puts $(x', a) \in \mathcal{R}_+$, so (IC-1) plus (Diag-0) yields $\Delta\bar{\psi}_1(b, \mathbf{c}) - \Delta\bar{\psi}_1(a, \mathbf{c}) \le 0$. Thus $\Delta\bar{\psi}_1(a, \mathbf{c}) = \Delta\bar{\psi}_1(b, \mathbf{c})$ on $\Omega_{ab} \times \Omega_c$. Fixing $(a_0, b_0) \in \Omega_{ab}$, applying **Lemma 2(1)** on the open slice $A(b_0) \times \Omega_c$ shows $\Delta\bar{\psi}_1(r, \mathbf{u}) = \Delta\bar{\psi}_1(b_0, \mathbf{u})$ is independent of $r$, and (Diag-0) then forces $\Delta C + \Delta\bar{\psi}_1(r_1, \mathbf{u}) + \Delta\bar{w}_1(r_2, \mathbf{u}) = 0$ for **all** $(r_1, r_2, \mathbf{u}) \in \mathbb{R}^{m+1}$.

**Step F (Countable Dense Extension and Closing $\mathrm{IH}(t)$).**
Since $\mathcal{D}'(H_{t-1})$ has full measure in open $\mathcal{D}^{m-1} \subseteq \mathbb{R}^{m-1}$, it contains a countable dense subset $\mathcal{D}_0(H_{t-1})$. Intersecting the full-measure round-$t$ report constancy sets $\mathcal{A}(\mathbf{d}) \subseteq \mathcal{R}$ over $\mathbf{d} \in \mathcal{D}_0(H_{t-1})$ and intersecting with $\mathcal{F}(H_{t-1})$ gives a full-measure set $\mathcal{E}'_t(H_{t-1}) \subseteq \mathcal{R}^m$ on which $U_1^{(t)}$ is independent of reports—hence equal to its average $\bar{U}_1^{(t)}$—for every $Q \in \mathcal{Q}_{\mathbb{Q}}$, every $(\mu_t, \nu_t) \in \mathcal{R}$, and every future suffix in $S_0 := \{\Phi(\mathbf{d}, \mathbf{c}) : \mathbf{d} \in \mathcal{D}_0(H_{t-1}),\, \mathbf{c} \in \Omega_c(\mathbf{d})\}$. Because $\Omega_\Phi$ is open and $\mathcal{D}_0(H_{t-1})$ is dense in $\mathcal{D}^{m-1}$, $S_0$ is dense in $\mathcal{R}^{m-1}$. By global Lipschitz continuity (Lip), the equality extends to all $(\boldsymbol{\mu}_{t:T}, \boldsymbol{\nu}_{t:T}) \in \mathcal{R}^m$. Tonelli's theorem on the jointly Borel set $\mathcal{G}_t^c$ establishes $\mathrm{IH}(t)$, completing the induction. $\blacksquare$

---

## 4. Theorem 2: Jittered Zigzag Non-Transitive Bandit Dice

Specializing Theorem 1 to $t = 1$ ($\mathcal{X}_0 = \{\emptyset\}$, $\pi_0(\emptyset) = 1$) and $Q = \delta_0 \in \mathcal{Q}_{\mathbb{Q}}$ ($P = G_\sigma = \mathcal{N}(0, \nu^2 / 4)$) shows that the root section $\mathcal{E}_1(\emptyset) \subseteq \mathcal{R}^T$ has full $\mathrm{Leb}_{2T}$-measure. Picking any single $(\mathbf{x}^0, \mathbf{y}^0) \in \mathcal{E}_1(\emptyset)$ yields report-blindness (`root_report_blind`): for $\mathrm{Leb}_{2T}$-a.e. $(\boldsymbol{\mu}, \boldsymbol{\nu}) \in \mathcal{R}^T$,
$$U_1(M_T, \sigma^\star; \boldsymbol{\mu}, \boldsymbol{\nu}, G_\sigma) = \bar{U}_1^{(1)}(\emptyset; \boldsymbol{\mu}, \boldsymbol{\nu}; G_\sigma) = U_1(M_T; (\mathbf{x}^0, \mathbf{y}^0); \boldsymbol{\mu}, \boldsymbol{\nu}, G_\sigma). \tag{Blind}$$

**Theorem 2 (Linear Regret Lower Bound).** *For every mechanism $M_T$ satisfying (Blind), with $M' := \min(1, \|\theta^*\|_2) \in (\Delta, 1]$,*
$$\sup_{\mathbf{x}^* \text{ admissible}} R_T\big(M_T, \sigma^\star; \, \mathbf{x}^*, \mathcal{N}(0, \nu^2 / 4)\big) \ge \frac{\Delta(M' - \Delta)}{2(M' + \Delta)}\, T,$$
*and there exists a single admissible deterministic context sequence $\mathbf{x}^*$ attaining*
$$R_T\big(M_T, \sigma^\star; \, \mathbf{x}^*, \mathcal{N}(0, \nu^2 / 4)\big) \ge \frac{\Delta(M' - \Delta)}{2(3 M' + \Delta)}\, T.$$

### Proof of Theorem 2

Fix any rational $\frac{r}{s} \in (\frac{\Delta}{M'}, 1)$ with integers $1 \le r < s$, and let $L := r + s$. Set
$$\rho := \frac{M'}{8}\min\!\left(\frac{r}{s} - \frac{\Delta}{M'}, \;\; 1 - \frac{r}{s}\right) > 0, \qquad M'_{\mathrm{eff}} := M' - 2\rho, \qquad \delta'_{\mathrm{eff}} := \frac{r}{s}\, M'_{\mathrm{eff}}.$$
Then $\delta'_{\mathrm{eff}} - \rho/2 > \Delta$ and $M'_{\mathrm{eff}} + \rho/2 < M' \le M \le 1$.

On the $L$-element integer set $S := \{-s + 1, \dots, 0, 1, \dots, r\}$, define the zigzag bijection (`zigzagTau`)
$$\tau(a) := \begin{cases} a + r & \text{if } a \in \{-s + 1, \dots, 0\}, \\ a - s & \text{if } a \in \{1, \dots, r\}. \end{cases}$$
Embed $S$ symmetrically around $0$ via $z(a) := \frac{M'_{\mathrm{eff}}}{s} a - c_0$, where $c_0 := \frac{M'_{\mathrm{eff}}}{2s}(r - s + 1)$. Its half-width is $\frac{M'_{\mathrm{eff}}}{2s}(r + s - 1) < M'_{\mathrm{eff}} \le R_\theta - 2\rho$, so $z(S) \subset (-R_\theta + 2\rho, R_\theta - 2\rho)$, with $z(\tau(a)) - z(a) = +\delta'_{\mathrm{eff}}$ for the $s$ elements $a \le 0$ and $-M'_{\mathrm{eff}}$ for the $r$ elements $a \ge 1$.

Define two i.i.d. continuous context processes over $T$ rounds (`proc1Round`, `proc2Round`), drawing $A_t \sim \mathrm{Unif}(S)$ and independent jitters $\alpha_t, \beta_t \sim \mathrm{Unif}[-\rho/4, +\rho/4]$:
- **Process 1 ($\mathrm{P1}$):** $\mu_t := z(\tau(A_t)) + \alpha_t$, $\nu_t := z(A_t) + \beta_t$.
- **Process 2 ($\mathrm{P2}$):** $\mu_t := z(A_t) + \alpha_t$, $\nu_t := z(\tau(A_t)) + \beta_t$.

Verify four properties:
1. **Strict admissibility:** Since $|\alpha_t - \beta_t| \le \rho/2$, every realization satisfies $\mu_t, \nu_t \in (-R_\theta, R_\theta)$ and $\Delta < |\mu_t - \nu_t| < M' \le 1$, so $(\boldsymbol{\mu}, \boldsymbol{\nu}) \in \mathcal{R}^T$ surely.
2. **Absolute continuity:** Each process has a bounded $2T$-dimensional Lebesgue density on $\mathcal{R}^T$, so (Blind) holds a.s. under both $\mathrm{P1}$ and $\mathrm{P2}$.
3. **Bandit indistinguishability (`integral_condUtil_eq_of_same_marginals`):** Because $\tau$ is a bijection and $\alpha_t, \beta_t$ are i.i.d., $\mu_t$ and $\nu_t$ share the **identical marginal law** $\Lambda := \frac{1}{L}\sum_{a \in S} \mathrm{Unif}[z(a) - \rho/4, z(a) + \rho/4]$ under both $\mathrm{P1}$ and $\mathrm{P2}$, independently across rounds. Under fixed reports $(\mathbf{x}^0, \mathbf{y}^0)$, whatever arm $i_t \in \{1, 2\}$ is selected at round $t$, the observed reward $r_t = \mu^*_{t, i_t} + \xi_t$ has conditional distribution $\Lambda * G_\sigma$ independent of past rewards and independent of whether $i_t = 1$ or $i_t = 2$. Backward induction on rounds $t = T, \dots, 1$ proves $\mathbb{E}_{\mathrm{P1}}[U_1(M_T; (\mathbf{x}^0, \mathbf{y}^0))] = \mathbb{E}_{\mathrm{P2}}[U_1(M_T; (\mathbf{x}^0, \mathbf{y}^0))]$, hence by (Blind):
   $$\mathbb{E}_{\mathrm{P1}}\big[U_1(M_T, \sigma^\star; \boldsymbol{\mu}, \boldsymbol{\nu}, G_\sigma)\big] = \mathbb{E}_{\mathrm{P2}}\big[U_1(M_T, \sigma^\star; \boldsymbol{\mu}, \boldsymbol{\nu}, G_\sigma)\big].$$
4. **Linear regret extraction (`regret_lower_bound_rational`):** Because every suboptimal pull incurs regret at least $\Delta$, pathwise inequalities (`condUtil_ge_sub_regret`, `condUtil_le_add_regret`) yield
   $$\frac{s}{r + s} T - \frac{\mathbb{E}_{\mathrm{P1}}[R_T]}{\Delta} \le \mathbb{E}_{\mathrm{P1}}[U_1] = \mathbb{E}_{\mathrm{P2}}[U_1] \le \frac{r}{r + s} T + \frac{\mathbb{E}_{\mathrm{P2}}[R_T]}{\Delta}.$$
   Rearranging gives $\mathbb{E}_{\mathrm{P1}}[R_T] + \mathbb{E}_{\mathrm{P2}}[R_T] \ge \frac{\Delta(s - r)}{r + s} T$, so $\max_{k \in \{1, 2\}} \mathbb{E}_{\mathrm{P}k}[R_T] \ge \frac{\Delta(s - r)}{2(r + s)} T$. Hence some deterministic sequence $\mathbf{x}^* \in \mathcal{R}^T$ achieves $R_T(M_T, \sigma^\star; \mathbf{x}^*, G_\sigma) \ge \frac{\Delta(s - r)}{2(r + s)} T$. Choosing any rational $\frac{r}{s} \in (\frac{\Delta}{M'}, \frac{M' + \Delta}{2 M'}]$ gives the explicit single-instance bound $\frac{\Delta(M' - \Delta)}{2(3 M' + \Delta)} T$ (`frl525_disproof`), and letting $\frac{r}{s} \downarrow \frac{\Delta}{M'}$ gives the sharp supremum bound $\frac{\Delta(M' - \Delta)}{2(M' + \Delta)} T$ (`frl525_disproof_sharp_sup`). Lifting through Kuhn's behavioral reduction establishes both bounds for arbitrary correlated-seed `RandomizedMechanism`s (`frl525_disproof_rand`, `frl525_disproof_sharp_sup_rand`). $\blacksquare$

---

## 5. General $\|\theta^*\|_2 > \Delta$ and Boundary Sensitivity

### General Reward Parameter Scaling (Written Extension Beyond $\|\theta^*\|_2 = 1$)
In `Solution.lean`, the certified theorems fix $\|\theta^*\|_2 = 1$ (identifying scalar contexts $x \in [-1, 1]$ with $x e_1 \in B_2^d(0, 1)$, so $M' = 1$). As written in Sections 1–4 above, the identical proof scales without modification to every $\theta^* \in \mathbb{R}^d$ with $\|\theta^*\|_2 > \Delta$, replacing $1$ by $M' = \min(1, \|\theta^*\|_2)$ and $I = [-1, 1]$ by $I = [-R_\theta, R_\theta]$. (When $\|\theta^*\|_2 \le \Delta$ or $\Delta = 1$, either no non-tie admissible pair exists or the open region $\mathcal{R}$ collapses, making the non-degenerate gap model vacuous.)

### Sharpness Against Relaxed Regimes

Every hypothesis of FRL-525 is structurally load-bearing for this disproof:
- **Noiseless rewards ($\nu = 0$, `strategiccontexts`, Lemma A.1):** With $P = \delta_0$, $\sigma = 0$ destroys Gaussian smoothing and removes all positive-variance laws $\mathcal{Q}_{\mathbb{Q}}$, allowing Grim Trigger plus $K$ final rounds to achieve exact weak-dominance truthfulness and regret $\le K + 1$.
- **Approximate truthfulness (`strategiccontexts`, Theorems 4.1 & 5.1; `cobravtwo`, Theorem 4):** Allowing an $\varepsilon_T > 0$ unilateral utility gain breaks the exact two-sided sandwich `(Sand-1)`, preventing the $1/h^2$ differentiation limit in Step C and allowing GGTM, OptGTM, and COBRA to attain sublinear regret under approximate equilibria.
- **Single known noise law (e.g. $P = \mathcal{N}(0, 1)$):** In a 1-round + $B$-bonus-round model, dead-zone greedy selection with a calibrated Gaussian-kernel bonus achieves exact truthfulness and zero round-1 regret for $P = \mathcal{N}(0, 1)$ alone, because Lemma 2(2) requires exact truthfulness across the 3-point perturbed family $\mathcal{Q}_{\mathbb{Q}} * G_\sigma$.
- **Two arms vs. $K \ge 3$ arms:** For $K = 2$, constant-sum duality ($U_1 + U_2 = T$) makes Arm 1 maximize $U_1$ and Arm 2 minimize $U_1$, driving the opposite-sign two-player box squeeze in Step C. In a 1-round + $B$-bonus-round model with $K = 3$, cyclic zero-sum `tanh` transfers using the third arm as a noise-cancelling reference achieve exact truthfulness across all centered $1$-sub-Gaussian laws with arbitrarily small round-1 regret. Thus settling FRL-525 via $K = 2$ isolates the exact regime where constant-sum collapse holds unconditionally; extending impossibility to $K \ge 3$ over $T$ rounds remains a separate question beyond what is needed to refute FRL-525.
