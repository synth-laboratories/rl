# Worked Example: Sliding-Mode Trapping in a Two-State Episodic MDP

Consider the $2$-state, $2$-action finite episodic MDP with non-terminal states $\mathcal{S} = \{0, 1\}$, actions $\mathcal{A} = \{0, 1\}$, ordered state-action pairs
$$\mathcal{X} = (x_0, x_1, x_2, x_3) = \big((0,0),\; (0,1),\; (1,0),\; (1,1)\big),$$
discount $\gamma = \frac{18}{19}$, trace parameter $\lambda = 1$, survival probability $p = \frac{19}{20}$ (termination probability $q = \frac{1}{20}$ at every step, giving $\gamma p = \frac{9}{10}$), uniform initial state $S_{k,0} \sim \operatorname{Unif}(\{0, 1\})$, deterministic post-survival transitions
$$\text{next}(x_0) = 0, \qquad \text{next}(x_1) = 1, \qquad \text{next}(x_2) = 0, \qquad \text{next}(x_3) = 0,$$
and deterministic rewards $r = (-2, 1, 5, -10)^T$.

Before episode $k$, the target policy $\pi_k$ is exact greedy relative to $Q_k$ (breaking ties in favor of action $0$), and the behavior policy $\mu_k = \mu_{m_k}$ switches at the tie hyperplane $Q_k(x_0) = Q_k(x_1)$:
$$\mu_1(\cdot \mid 0) = \left(\frac{8}{9}, \frac{1}{9}\right), \qquad \mu_2(\cdot \mid 0) = \left(\frac{1}{9}, \frac{8}{9}\right), \qquad \mu_1(\cdot \mid 1) = \mu_2(\cdot \mid 1) = \left(\frac{5}{9}, \frac{4}{9}\right).$$
Initialize at $\bar{Q} = (0, 0, 0, -10)^T$.

## Common Mistake

A tempting belief is that because the synchronous Retrace expected-return operator $\mathcal{R}_k Q = Q + (I - \gamma \lambda P^{\pi_k \wedge \mu_k})^{-1}(T^{\pi_k} Q - Q)$ converges to $Q^*$ without any commutation assumption (Munos et al., 2016, Theorem 2; Daley et al., 2023, Theorem 5.3), the sampled every-visit episode update $Q_{k+1}(x) = Q_k(x) + \alpha_k(x) \sum_t e_{k,t}(x) \delta_{k,t}^{\pi_k}(Q_k)$ with standard predictable per-pair Robbins–Monro gains $\alpha_k(x)$ must also converge to $Q^*$.

Why does this fail? In the sampled update, each state-action coordinate $x$ is multiplied by its *effective rate* $\alpha_k(x) N_k(x)$, where $N_k(x)$ is the expected visit count of $x$ per episode. When the predictable per-pair gains $\alpha_k(x) = \eta_k W_{m_k}(x)$ induce a mode-dependent diagonal scaling $D_{m_k} = \operatorname{diag}(W_{m_k} \odot N_{m_k})$, the expected drift $\operatorname{diag}(D_{m_k}) (I - \gamma P^{\pi_k \wedge \mu_k})^{-1}(T^{\pi_k} Q_k - Q_k)$ no longer preserves componentwise monotonicity of the Bellman residual. Two strictly non-zero opposing drifts on opposite sides of the greedy tie surface $\{Q(0,0) = Q(0,1)\}$ can cancel in convex combination, creating a locally attracting **Filippov sliding equilibrium** $\bar{Q}$ separated by more than $31$ from $Q^*$.

## Questions

1. Compute the optimal action-value vector $Q^*$ and verify that $\|P^{\pi} P^{\pi \wedge \mu} - P^{\pi \wedge \mu} P^{\pi}\|_\infty \ge \frac{361}{1200}$ for every deterministic policy $\pi$ paired with $\mu = \mu_1$ if $\pi(0\mid 0) = 1$ and $\mu = \mu_2$ otherwise.
2. Solve the balance equations $(I - P_{\mu_i}^T) n_{\mu_i} = (\frac{1}{2}, \frac{1}{2})^T$ for the expected state visits $n_{\mu_i}$ ($i \in \{1, 2\}$), deduce the expected state-action visit vectors $N_1, N_2$, and check that $\sum_{x \in \mathcal{X}} N_i(x) = 20$ and $\min_{i,x} N_i(x) = \frac{1880}{1791} > 1$.
3. At $\bar{Q} = (0, 0, 0, -10)^T$, compute the Bellman residual $\delta_{\bar{Q}} = T^{\pi_i} \bar{Q} - \bar{Q}$, the trace-inverted vectors $u^{(i)} = (I - \gamma P^{\pi_i \wedge \mu_i})^{-1} \delta_{\bar{Q}}$, and the scaled drifts $f_i(\bar{Q}) = \operatorname{diag}(D_i) u^{(i)}$ for $D_1 = (\frac{8}{5}, \frac{35}{3}, \frac{145}{9}, \frac{7}{12})^T$ and $D_2 = (6, 1, 5, 1)^T$. Verify that $f_1(\bar{Q}) = -f_2(\bar{Q}) = v_0$ and that the transverse gap pushes $Q(x_0) - Q(x_1)$ toward $0$ from both sides.
4. Explain why the naive quadratic candidate $V_0(y) = \|h(y)\|_2^2 + M t(y)^2$ does **not** have uniformly negative directional derivative near $\bar{Q}$ in both modes, and verify how replacing $h$ by $\Phi(y) = h - t \Delta_A h$ removes the discontinuous tangential drift term $\pm 2 h^T \Delta_A h$.
5. Suppose instead that the per-pair gains have **mode-independent** relative weights $\alpha_k(x) = \eta_k w(x)$ for a fixed positive vector $w \in \mathbb{R}_{>0}^{\mathcal{X}}$ (for example, scalar gains $\alpha_k(x) = \eta_k$). Prove using AM–GM that no Filippov sliding equilibrium can exist at any $\bar{Q} \neq Q^*$, even without commutation.

## Worked answers
**1.** Since $\gamma p = \frac{9}{10}$ and $V^*(s) = \max_a Q^*(s, a)$, the Bellman optimality equations are
$$Q^*(x_0) = -2 + \frac{9}{10} V^*(0), \quad Q^*(x_1) = 1 + \frac{9}{10} V^*(1), \quad Q^*(x_2) = 5 + \frac{9}{10} V^*(0), \quad Q^*(x_3) = -10 + \frac{9}{10} V^*(0).$$
Guessing $V^*(0) = Q^*(x_1)$ and $V^*(1) = Q^*(x_2)$ yields $V^*(1) = 5 + \frac{9}{10} V^*(0)$ and $V^*(0) = 1 + \frac{9}{10}(5 + \frac{9}{10} V^*(0)) = \frac{11}{2} + \frac{81}{100} V^*(0)$, so $\frac{19}{100} V^*(0) = \frac{11}{2}$, giving $V^*(0) = \frac{550}{19}$ and $V^*(1) = 5 + \frac{495}{19} = \frac{590}{19}$. Back-substituting gives
$$Q^* = \left(\frac{457}{19},\; \frac{550}{19},\; \frac{590}{19},\; \frac{305}{19}\right)^T,$$
confirming $Q^*(x_1) > Q^*(x_0)$ and $Q^*(x_2) > Q^*(x_3)$ and $\|\bar{Q} - Q^*\|_\infty = \frac{590}{19} > 31$.

For any deterministic $\pi$ choosing $a_0$ at state $0$ and $a_1$ at state $1$, we have $q_0 := \mu(a_0 \mid 0) = \frac{8}{9}$ and $q_1 := \mu(a_1 \mid 1) \in \{\frac{5}{9}, \frac{4}{9}\}$. Starting from $x_1 = (0, 1)$, the unique two-step path under $\pi$ goes $x_1 \to (1, a_1) \to (0, a_0)$:
$$(P^\pi P^{\pi \wedge \mu})_{x_1, (0, a_0)} = p \cdot (p q_0) = p^2 q_0, \qquad (P^{\pi \wedge \mu} P^\pi)_{x_1, (0, a_0)} = (p q_1) \cdot p = p^2 q_1.$$
Thus $\|P^\pi P^{\pi \wedge \mu} - P^{\pi \wedge \mu} P^\pi\|_\infty \ge p^2 (q_0 - q_1) \ge (\frac{19}{20})^2(\frac{8}{9} - \frac{5}{9}) = \frac{361}{1200}$ (and $\frac{361}{900}$ when $a_1 = 1$).

**2.** From $n_\mu(1) = \frac{1}{2} + p\mu(1 \mid 0) n_\mu(0)$ and $n_\mu(0) = \frac{1}{2} + p\mu(0 \mid 0) n_\mu(0) + p n_\mu(1)$, we obtain
$$n_\mu(0) = \frac{(1 + p)/2}{1 - p\mu(0 \mid 0) - p^2 \mu(1 \mid 0)}.$$
- In Mode 1 ($\mu_1(0 \mid 0) = \frac{8}{9}$, $p = \frac{19}{20}$): denominator is $1 - \frac{152}{180} - \frac{361}{3600} = \frac{199}{3600}$, so $n_{\mu_1}(0) = \frac{39/40}{199/3600} = \frac{3510}{199}$ and $n_{\mu_1}(1) = \frac{1}{2} + \frac{19}{180}\cdot\frac{3510}{199} = \frac{470}{199}$. Multiplying by $\mu_1(a \mid s)$ gives
  $$N_1 = \left(\frac{3120}{199},\; \frac{390}{199},\; \frac{2350}{1791},\; \frac{1880}{1791}\right)^T, \qquad \sum_x N_1(x) = \frac{3510 + 470}{199} = \frac{3980}{199} = 20.$$
- In Mode 2 ($\mu_2(0 \mid 0) = \frac{1}{9}$): denominator is $1 - \frac{19}{180} - \frac{2888}{3600} = \frac{83}{900}$, so $n_{\mu_2}(0) = \frac{1755}{166}$ and $n_{\mu_2}(1) = \frac{1565}{166}$, giving
  $$N_2 = \left(\frac{195}{166},\; \frac{780}{83},\; \frac{7825}{1494},\; \frac{3130}{747}\right)^T, \qquad \sum_x N_2(x) = \frac{1755 + 1565}{166} = \frac{3320}{166} = 20.$$
Both sums match $\mathbb{E}[\tau_k] = 1/q = 20$, and the minimum entry across both modes is $N_1(x_3) = \frac{1880}{1791} \approx 1.0497 > 1$.

**3.** Since $\pi_1$ and $\pi_2$ both choose action $0$ at state $1$ while $\bar{Q}(x_0) = \bar{Q}(x_1) = \bar{Q}(x_2) = 0$, we have $P^{\pi_i} \bar{Q} = 0$ and $\delta_{\bar{Q}} = r - \bar{Q} = (-2, 1, 5, 0)^T$ in both modes. Using $\gamma p \mu_1(0 \mid 0) = \gamma p \mu_2(1 \mid 0) = \frac{4}{5}$ and $\gamma p \mu_i(0 \mid 1) = \frac{1}{2}$:
- Solving $B_1 u^{(1)} = \delta_{\bar{Q}}$: $\frac{1}{5} u_0^{(1)} = -2 \implies u_0^{(1)} = -10$; then $u_2^{(1)} = 5 + \frac{4}{5}(-10) = -3$, $u_3^{(1)} = 0 + \frac{4}{5}(-10) = -8$, and $u_1^{(1)} = 1 + \frac{1}{2}(-3) = -\frac{1}{2}$. Notice every coordinate of $u^{(1)}$ is strictly negative!
- Solving $B_2 u^{(2)} = \delta_{\bar{Q}}$: $u_1^{(2)} - \frac{1}{2} u_2^{(2)} = 1$ and $-\frac{4}{5} u_1^{(2)} + u_2^{(2)} = 5 \implies \frac{3}{5} u_1^{(2)} = \frac{7}{2} \implies u_1^{(2)} = \frac{35}{6}$, $u_2^{(2)} = 5 + \frac{14}{3} = \frac{29}{3}$, $u_0^{(2)} = -2 + \frac{4}{5}\cdot\frac{35}{6} = \frac{8}{3}$, $u_3^{(2)} = 0 + \frac{4}{5}\cdot\frac{35}{6} = \frac{14}{3}$. Every coordinate of $u^{(2)}$ is strictly positive!

Multiplying coordinatewise by $D_1$ and $D_2$ yields
$$f_1(\bar{Q}) = \left(-16,\; -\frac{35}{6},\; -\frac{145}{3},\; -\frac{14}{3}\right)^T = v_0, \qquad f_2(\bar{Q}) = \left(16,\; \frac{35}{6},\; \frac{145}{3},\; \frac{14}{3}\right)^T = -v_0.$$
For the switching gap $g(Q) := Q(x_0) - Q(x_1)$, Mode 1 ($g \ge 0$) has drift $v_{0,0} - v_{0,1} = -16 + \frac{35}{6} = -\frac{61}{6} < 0$, while Mode 2 ($g < 0$) has drift $+\frac{61}{6} > 0$, pushing $g(Q)$ strictly back toward $0$ from both sides.

**4.** In the adapted coordinates $(h, t)$ where $y = E_3 h + t v_0$, the drift of $h$ is $\dot{h}_i = A_i h + t b_i = (A_{\mathrm{slide}} + s_i \Delta_A) h + t b_i$ with $s_1 = +1$ and $s_2 = -1$. Along $V_0(y) = \|h\|_2^2 + M t^2$, at $t = 0$ (on the switching surface) the directional derivative is $2 h^T A_i h = 2 h^T A_{\mathrm{slide}} h + 2 s_i h^T \Delta_A h$. Because $A_2$ has positive diagonal entry $(A_2)_{00} = \frac{87}{61} > 0$, taking $h = (1, 0, 0)^T$ and $t = 0$ gives $2 h^T A_2 h = \frac{174}{61} > 0$—Mode 2 is *individually unstable* along $h_0$!

Replacing $h$ by $\Phi(y) = h - t \Delta_A h$ exploits $\dot{t}_i = s_i + O(\|h\| + |t|)$:
$$\dot{\Phi}_i = \dot{h}_i - \dot{t}_i \Delta_A h - t \Delta_A \dot{h}_i = (A_i - s_i \Delta_A) h + O(|t| + \|h\|^2) = A_{\mathrm{slide}} h + O(|t| + \|h\|^2).$$
The jump $\pm \Delta_A h$ cancels identically in both modes, leaving the strictly negative-definite sliding matrix $A_{\mathrm{slide}}$ ($2 h^T A_{\mathrm{slide}} h \le -\frac{7}{5}\|h\|_2^2$).

**5.** Let $A := \gamma \lambda P^{\pi \wedge \mu}$ for any policy pair $(\pi, \mu)$ with expected visit vector $N_\mu = (I - (P^\mu)^T)^{-1} \nu_0 > 0$. Because $A \mathbf{1} \le \gamma \lambda \mathbf{1}$ and $N_\mu^T A \le \gamma \lambda N_\mu^T P^\mu \le \gamma \lambda N_\mu^T$, AM–GM ($u_x u_y \le \frac{1}{2}(u_x^2 + u_y^2)$) yields for every $u \in \mathbb{R}^{\mathcal{X}}$:
$$u^T \operatorname{diag}(N_\mu)(I - A) u = \sum_x N_\mu(x) u_x^2 - \sum_{x, y} N_\mu(x) A_{xy} u_x u_y \ge (1 - \gamma \lambda) \sum_x N_\mu(x) u_x^2.$$
For any $v \neq 0$, setting $u := (I - A)^{-1} v \neq 0$ gives $v^T \operatorname{diag}(N_\mu)(I - A)^{-1} v = u^T (I - A)^T \operatorname{diag}(N_\mu) u = u^T \operatorname{diag}(N_\mu)(I - A) u \ge (1 - \gamma\lambda)\|u\|_{N_\mu}^2 > 0$. Now suppose $\bar{Q} \neq Q^*$, so $v := T^* \bar{Q} - \bar{Q} \neq 0$. Under mode-independent relative gains $\alpha_k(x) = \eta_k w(x)$ with $w > 0$, any convex combination of expected drifts across tied greedy policies $\pi_1, \dots, \pi_m$ satisfies
$$v^T \operatorname{diag}(w)^{-1} \left(\sum_{i=1}^m \theta_i \operatorname{diag}(w) \operatorname{diag}(N_{\mu_i})(I - A_i)^{-1} v\right) = \sum_{i=1}^m \theta_i\, v^T \operatorname{diag}(N_{\mu_i})(I - A_i)^{-1} v > 0,$$
so $0$ cannot lie in the Filippov convex hull of drifts at any $\bar{Q} \neq Q^*$. (This rules out *stationary* sliding equilibria under mode-independent relative gains; whether scalar gains can still fail without commutation via a non-stationary limit cycle is a separate, narrower open question.)
