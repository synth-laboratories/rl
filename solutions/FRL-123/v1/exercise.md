# Worked Examples: Burst–Crash Dynamics, Hitting Probabilities, and the Case-4 Injection

To make the mechanism behind Theorem 1 transparent in concrete arithmetic, we trace the exact rational Bellman equations, the `opt`-regime hitting-probability amplification, the master linear supermartingale $H_k = 2 W_k - Y_k$, the pathwise Case-4 matching injection, and the shift-invariance property of the $3$-state counterexample $\mathcal{M}$.

### Reference Counterexample Parameters ($\mathcal{M}$)

Recall the exact rational specification of $\mathcal{M}$ on $\mathcal{S} = \{s, g, \perp\}$ with $\mathcal{A}(s) = \{0, 1, \dots, 20\}$, $\mathcal{A}(g) = \{0, 1\}$, $\mathcal{A}(\perp) = \{0\}$:
$$\gamma = \frac{99}{100}, \quad q = \frac{999}{1000}, \quad K = 20, \quad r_g = 1, \quad r_e = 5, \quad r_0 = -35, \quad \eta = \frac{1}{1000},$$
$$\theta = \frac{3}{5}, \qquad \mu_0(s) = \mu_s = \frac{1}{10000}, \quad \mu_0(g) = \mu_g = \frac{9998}{10000}, \quad \mu_0(\perp) = \mu_\perp = \frac{1}{10000},$$
with shorthand $h_{sg} = \mu_s + \mu_g = \frac{9999}{10000}$, $h_g^{\mathrm{cr}} = \mu_g + q\mu_s = \frac{9998999}{10000000}$, $q_s^* = \gamma r_e = \frac{99}{20} = 4.95$, and $\lambda = 1 + (K - 1)(1 - q) = \frac{1019}{1000}$.

## Common Mistakes

1. **Assuming an irreducible (unichain) counterexample can exist for Algorithm 2:** Because $\varepsilon_k(x) > 0$ at every state $x$ and episode $k$, every action has strictly positive selection probability under $\pi_k$. Therefore the directed graph of positive-probability transitions under $\pi_k$ is independent of $k$. If $\mathcal{M}$ were irreducible (a single closed communicating class), every infinite rollout would visit *every* state-action pair $(x, a)$ with probability $1$, forcing $N_k(x, a) = k$ identically and reducing Algorithm 2 to uniform synchronous Monte Carlo optimistic policy iteration (which converges almost surely by Tsitsiklis 2002). Transient states with an absorbing exit $\perp$ are therefore structurally essential so that first-visit probabilities $p^{\pi_k}(x, a)$ can drop to $O(k^{-\theta})$ during `wait` and jump back to $\Theta(1)$ during `opt`.
2. **Confusing per-pair sample averaging $1/N_k(x, a)$ with a shared scalar stepsize $\alpha_k$:** In Yuanlong Chen's (2026) counterexample, nonuniform state-selection probabilities $\mu_0$ multiply a *shared* scalar stepsize $\alpha_k$ to create persistent diagonal scaling $\mathrm{diag}(\mu_0)$ across states. In Delattre–Fournier's Algorithm 2, every pair $(x, a)$ uses its own empirical count $1/N_k(x, a)$, which normalizes away constant state-frequency differences on recurrent pairs. Instead, $\mu_s \ll \mu_g$ enters through the **exploration-rate ratio** $\kappa_k = \varepsilon_k(s)/\varepsilon_k(g) \approx (h_{sg}/\mu_s)^\theta \gg 1$, causing `opt` episodes to loop $\Theta(\kappa_k)$ times through $s \leftrightarrow g$ and sweep all $K = 20$ suboptimal actions before exiting at $g$.
3. **Treating Case 4 (`sub, exit`, policy $(j_0, 1)$) as negligible without proving a pathwise bound:** In Case 4, $\Delta W_{t+1} = 0$ and $\Delta Y_{t+1, j_0} \le -34.999 < 0$, so $H_k = 2 W_k - Y_k$ *increases* by up to $+39.951$ on every non-empty Case-4 episode! Because $H_k$ drifts upward in Case 4, ignoring Case 4 would break the supermartingale bound. Lemma 6(3) closes this rigorously by proving an exact pathwise pigeonhole injection: every non-empty Case-4 visit to action $j$ drives $Y_j$ strictly below $0$, so action $j$ must subsequently cross $0$ upward (possible only in `opt`, where $W > 0$) and then $W$ must cross $0$ downward back to Case 4 (possible only in `crash`), guaranteeing $m_j(n) \le T_n^{\mathrm{cr}}$ for every $j \in \{1, \dots, K\}$.
4. **Thinking negative rewards $r_0 = -35$ violate a bounded-reward assumption:** Algorithm 2 depends only on order comparisons within $M_k(x) = \arg\max_a Q_k(x, a)$. Adding $+36$ to every transition reward (including $(\perp, 0) \to \perp$) and dividing by $42$ maps all rewards into $[0.02, 0.98] \subset [0, 1]$. Once every state-action pair has been visited at least once (which happens in the first $K + 2 = 22$ rollouts of Lemma 10 with positive probability regardless of $Q$), every $Q_k(x, a)$ shifts by the identical affine transformation $q \mapsto \frac{1}{42}(q + \frac{36}{1-\gamma})$, leaving all maximizing sets $M_k(x)$ and policies $\pi_k$ unchanged.

## Questions

1. **Exact Bellman policy values (Lemma 1):** Solve the $2$-state Bellman equations on $\{s, g\}$ (with $V(\perp) = 0$) to compute the exact rational values of $V^*(g)$, $V^*(s)$, $Q^*(s, j)$, $V^{\pi_{\mathrm{wait}}}(g)$, $Q^{\pi_{\mathrm{wait}}}(g, 0)$, $Q^{\pi_{\mathrm{wait}}}(s, j)$, $V^{\mathrm{cr}}(s)$, and $V^{\mathrm{cr}}(g)$. Verify that $\pi^* = (0, 0)$ is the unique optimal deterministic policy and compute the exact suboptimality gap $V^*(g) - V^{\pi_{\mathrm{wait}}}(g)$.
2. **Hitting-probability amplification in `opt` (Lemma 5(2)):** Suppose at episode $k$ in Regime 2 (`opt`, $M_k(s) = \{0\}$, $M_k(g) = \{0\}$), we have exploration ratio $\kappa_k = 250$ and $d_s = \varepsilon_k(s)/21 = 10^{-5}$, so $d_g = \varepsilon_k(g)/2 = \frac{21}{2} d_s / \kappa_k = 4.2 \times 10^{-7}$. Solve the $2$-state hitting linear system $u_g = (1 - d_g) u_s$, $u_s = d_s + (1 - \lambda d_s)(1 - d_g) u_s$ for $u_s = \Pr_s^{\pi_k}(\sigma(s, j) < \infty)$ and $p^{\pi_k}(s, j) = (h_{sg} - \mu_g d_g) u_s$, and compare against the lower bound $\frac{h_{sg} - \mu_g d_g}{\lambda + (K + 1)/(2\kappa_k)}$. Why does $p^{\pi_k}(s, j)$ stay above $0.94$ even though the single-step probability of choosing $(s, j)$ is only $10^{-5}$?
3. **Verifying the negative drift signs of $H_k = 2 W_k - Y_k$ (Section 5.1 & Lemma 7):** Using the leading drift constants on the count tube ($a_{11} \approx 45.2467$, $a_{21,\min} \approx 9.1405$, $a_{12} \approx 1616.4205$, $a_{22} \approx 1633.6576$, $B_{\max, Y}^{\mathrm{se}} = 39.951$), verify that $\alpha = 2, \beta = 1$ yields strictly positive drift margins $\delta_{\mathrm{opt}} = \beta K a_{21,\min} - \alpha a_{11} > 0$, $\delta_{\mathrm{cr}} = \alpha a_{12} - \beta a_{22} > 0$, and net crash margin $\tilde\delta_{\mathrm{cr}} = \delta_{\mathrm{cr}} - \beta K B_{\max, Y}^{\mathrm{se}} > 0$. Show why choosing $\alpha = 1, \beta = 1$ would fail in `crash`, while choosing $\alpha = 5, \beta = 1$ would fail in `opt`.
4. **Tracing the Case-4 pigeonhole injection (Lemma 6(3)):** Suppose on a clean-exploration trajectory ($B_t = D_t^{\mathrm{dbl}} = 0$, no ties) starting in $\mathcal{B}(k_0)$, action $j = 1$ experiences two non-empty Case-4 episodes at times $w_1 < w_2$ (so $w_\ell \in \text{Case 4}$, $M_{w_\ell}(s) = \{1\}$, and $S_0^{(w_\ell + 1)} = s$). Using $E_{w_\ell, 1} < J_{\max} \approx 9.8495$, $\Delta E_{w_\ell + 1, 1} < -B_{\min}^{\mathrm{se}} = -34.999$, and the tube bound $N_t(s, 1)(Q_t(s, 0) - q_s^*) \le 1$, prove step-by-step why:
   (a) $Y_{w_1 + 1, 1} < 0$ and $w_1 + 1 \le w_2 - 1$;
   (b) the last non-positive time $s_2 := \max\{t \in [k_0, w_2 - 1] : Y_{t, 1} \le 0\}$ lies in $[w_1 + 1, w_2 - 1]$ and must be an `opt` step;
   (c) there exists a `crash` step $t_2^* \in [s_2, w_2 - 1]$ strictly after $w_1$.
5. **Verifying the explicit reachability prefix at $k_0 = 10^{55}$ (Lemma 10):** Check that the $7$-block rollout sequence in Lemma 10 sums to exactly $k_0$ episodes, gives $N_{k_0}(s, 0) = m_s = 10^{51}$, $N_{k_0}(g, 1) = m_g = 9999 \cdot 10^{51}$, $N_{k_0}(g, 0) = 2$, $N_{k_0}(s, j) = 1$ ($1 \le j \le 20$), and satisfies $X_{k_0} \in (0, 1]$, $W_{k_0} < 0$, $Y_{k_0, j} < 0$, and $H_{k_0} \le 726$ for every realization of the noises $\xi, \xi' \in [-10^{-3}, 10^{-3}]$.

## Worked answers

**1.** With $V(\perp) = 0$ and $\gamma = \frac{99}{100}$, $1 - \gamma^2 = 1 - \frac{9801}{10000} = \frac{199}{10000}$ and $1 - \gamma^2 q = 1 - \frac{9801}{10000}\cdot\frac{999}{1000} = \frac{208801}{10000000}$:
- **Optimal policy $\pi^* = (0, 0)$:** $V^*(s) = \gamma V^*(g)$ and $V^*(g) = r_g + \gamma V^*(s) = 1 + \gamma^2 V^*(g)$, hence
  $$V^*(g) = \frac{1}{1 - \gamma^2} = \frac{10000}{199} \approx 50.251256, \qquad V^*(s) = \frac{9900}{199} \approx 49.748744,$$
  $$Q^*(s, j) = r_0 + \gamma q V^*(g) = -35 + \frac{99}{100}\cdot\frac{999}{1000}\cdot\frac{10000}{199} = \frac{29251}{1990} \approx 14.698995.$$
  Because $V^*(g) = \frac{10000}{199} > 5 = Q^*(g, 1)$ and $V^*(s) = \frac{9900}{199} > \frac{29251}{1990} = Q^*(s, j)$ for every $j \ge 1$, the Bellman optimality equation holds strictly at both $s$ and $g$, confirming $\pi^* = (0, 0)$ is the unique optimal deterministic policy.
- **Wait policy $\pi_{\mathrm{wait}} = (0, 1)$:**
  $$V^{\pi_{\mathrm{wait}}}(g) = r_e = 5, \qquad V^{\pi_{\mathrm{wait}}}(s) = \gamma r_e = \frac{99}{20} = 4.95,$$
  $$Q^{\pi_{\mathrm{wait}}}(g, 0) = 1 + \gamma^2(5) = \frac{11801}{2000} = 5.9005, \qquad Q^{\pi_{\mathrm{wait}}}(s, j) = -35 + \frac{99}{100}\cdot\frac{999}{1000}\cdot 5 = -\frac{601099}{20000} = -30.05495.$$
  The suboptimality gap is $V^*(g) - V^{\pi_{\mathrm{wait}}}(g) = \frac{10000}{199} - 5 = \frac{9005}{199} \approx 45.251256$.
- **Crash policy $\pi_{\mathrm{cr}, j_0} = (j_0, 0)$:** $V^{\mathrm{cr}}(g) = 1 + \gamma V^{\mathrm{cr}}(s)$ and $V^{\mathrm{cr}}(s) = -35 + \gamma q V^{\mathrm{cr}}(g)$, giving
  $$V^{\mathrm{cr}}(s) = \frac{r_0 + \gamma q r_g}{1 - \gamma^2 q} = -\frac{340109900}{208801} \approx -1628.871030, \qquad V^{\mathrm{cr}}(g) = \frac{r_g + \gamma r_0}{1 - \gamma^2 q} = -\frac{336500000}{208801} \approx -1611.582320.$$

**2.** Substituting $u_g = (1 - d_g) u_s$ into $u_s = d_s + (1 - \lambda d_s)(1 - d_g) u_s$ gives
$$\big(\lambda d_s + d_g - \lambda d_s d_g\big) u_s = d_s \implies u_s = \frac{d_s}{\lambda d_s + d_g - \lambda d_s d_g}.$$
With $\lambda = 1.019$, $d_s = 10^{-5}$, and $d_g = 4.2 \times 10^{-7}$:
- $\lambda d_s = 1.019 \times 10^{-5}$, $d_g = 0.042 \times 10^{-5}$, and $\lambda d_s d_g \approx 4.2798 \times 10^{-12}$, so
  $$u_s = \frac{10^{-5}}{1.061 \times 10^{-5} - 4.2798 \times 10^{-12}} \approx 0.9425074, \qquad p^{\pi_k}(s, j) = (0.9999 - 0.9998 \cdot 4.2 \times 10^{-7}) u_s \approx 0.9424128.$$
- Dropping the tiny negative term $-\lambda d_s d_g$ in the denominator yields the clean lower bound
  $$\frac{h_{sg} - \mu_g d_g}{\lambda + (K + 1)/(2\kappa_k)} = \frac{0.9999 - 0.9998 \cdot 4.2 \times 10^{-7}}{1.019 + 21/500} = \frac{0.99989958}{1.061} \approx 0.9424124.$$
Even though action $j$ has single-step probability $d_s = 10^{-5}$, the chain exits to $\perp$ from $g$ at the *much smaller* rate $d_g = 4.2 \times 10^{-7}$ (and from $s$ via other suboptimal actions at rate $(K - 1)(1 - q) d_s = 0.019 d_s$). Thus before absorbing at $\perp$, the rollout executes on the order of $1/d_g \approx 2.38 \times 10^6$ cycles through $s$, so the hazard of hitting $(s, j)$ per cycle ($d_s$) overwhelmingly dominates the hazard of absorbing before hitting $(s, j)$ ($d_g + 0.019 d_s$), making first-visit probability $\frac{1}{1.019 + 0.042} \approx 0.9425$!

**3.** At $\alpha = 2, \beta = 1$, $K = 20$:
- `opt` margin: $\delta_{\mathrm{opt}} = (1)(20)(9.1405) - (2)(45.2467) = 182.810 - 90.493 = +92.317 > 0$ (more precisely $+92.3157$).
- Raw `crash` margin: $\delta_{\mathrm{cr}} = (2)(1616.4205) - (1)(1633.6576) = 3232.841 - 1633.658 = +1599.183 > 0$.
- Net `crash` margin after Case-4 matching: $\tilde\delta_{\mathrm{cr}} = 1599.1834 - (1)(20)(39.951) = 1599.1834 - 799.020 = +800.1634 > 0$.
Why the window for $\alpha/\beta$ is bounded on both sides:
- If $\alpha = 1, \beta = 1$: $\delta_{\mathrm{cr}} = 1616.42 - 1633.66 = -17.24 < 0$ (already negative even before subtracting the Case-4 allowance $799.02$, because $h_g^{\mathrm{cr}}(r_e - V^{\mathrm{cr}}(g)) < h_{sg}(q_s^* - V^{\mathrm{cr}}(s))$).
- If $\alpha = 5, \beta = 1$: $\delta_{\mathrm{opt}} = 182.81 - 5(45.247) = -43.42 < 0$ (the upward drift of $W$ in `opt` overwhelms the upward drift of $Y$).
The ratio $\alpha/\beta$ must satisfy $\frac{a_{22} + K B_{\max, Y}^{\mathrm{se}}}{a_{12}} \approx 1.505 < \frac{\alpha}{\beta} < \frac{K a_{21,\min}}{a_{11}} \approx 4.040$; $\alpha = 2, \beta = 1$ sits comfortably inside $(1.505, 4.040)$.

**4.**
- **(a)** By Lemma 6(2), $E_{w_1, 1} < J_{\max} \approx 9.8495$. Because $w_1$ is a non-empty Case-4 step targeting $j = 1$, Lemma 6(1) gives $\Delta E_{w_1 + 1, 1} < -B_{\min}^{\mathrm{se}} = -34.999$, so $E_{w_1 + 1, 1} < 9.8495 - 34.999 = -25.1495 < -1$. Using $(\star)$ at $w_1 + 1$,
  $$Y_{w_1 + 1, 1} = E_{w_1 + 1, 1} + N_{w_1 + 1}(s, 1)\big(Q_{w_1 + 1}(s, 0) - q_s^*\big) < -1 + 1 = 0.$$
  In particular, $E_{w_1 + 1, 1} < 0$ means action $1$ is strictly below action $0$ at step $w_1 + 1$, so $M_{w_1 + 1}(s) \neq \{1\}$; hence $w_2 \neq w_1 + 1$, giving $w_1 + 1 \le w_2 - 1$.
- **(b)** At step $w_2$, $M_{w_2}(s) = \{1\}$ implies $E_{w_2, 1} > 0$, hence $Y_{w_2, 1} = E_{w_2, 1} + N_{w_2}(s, 1)(Q_{w_2}(s, 0) - q_s^*) > 0$ (as $X_{w_2} > 0$). Since $w_1 + 1 \in [k_0, w_2 - 1]$ satisfies $Y_{w_1 + 1, 1} < 0$, the maximum $s_2 := \max\{t \in [k_0, w_2 - 1] : Y_{t, 1} \le 0\}$ exists and satisfies $w_1 + 1 \le s_2 \le w_2 - 1$. By maximality, $Y_{s_2, 1} \le 0 < Y_{s_2 + 1, 1}$, so $\Delta Y_{s_2 + 1, 1} > 0$. Inspecting all four regimes of Lemma 6(1), $\Delta Y_{t+1, 1} \le 0$ in `wait`, `crash`, and Case 4; thus $s_2$ *must* be an `opt` step (in particular $W_{s_2} > 0$).
- **(c)** We have $W_{s_2} > 0$ and $W_{w_2} < 0$ (since $w_2 \in \text{Case 4}$), with $W_t \neq 0$ for every $t \in [s_2, w_2]$ (no ties). Setting $t_2^* := \max\{t \in [s_2, w_2 - 1] : W_t > 0\}$ gives $W_{t_2^*} > 0 > W_{t_2^* + 1}$, so $\Delta W_{t_2^* + 1} < 0$. Because $W_{t_2^*} > 0$ rules out `wait` and Case 4, and $\Delta W \ge 0$ in `opt` (Lemma 6(1)), $t_2^*$ must be a `crash` step in $[s_2, w_2 - 1] \subseteq [w_1 + 1, w_2 - 1]$, strictly after $w_1$ (and hence strictly distinct from $t_1^* \in [s_1, w_1 - 1]$).

**5.** With $m_s = 10^{51}$ and $m_g = 9999 \cdot 10^{51}$ at $k_0 = 10^{55}$:
- **Episode count check:** $1 + 1 + 19 + 1 + (m_s - 1) + (m_g - m_s - 1) + (k_0 - m_g - 20) = 22 + m_g - 2 + k_0 - m_g - 20 = k_0$.
- **Pair counts:**
  - $(s, 0)$ is visited in rollout $22$ and the next $m_s - 1$ rollouts $\implies N_{k_0}(s, 0) = m_s = \mu_s k_0 \in [0.95\mu_s k_0, 1.05\mu_s k_0]$.
  - $(g, 1)$ is visited in rollout $1$, rollout $22$, the $m_s - 1$ rollouts, and the $m_g - m_s - 1$ rollouts $\implies N_{k_0}(g, 1) = 1 + 1 + (m_s - 1) + (m_g - m_s - 1) = m_g = h_{sg} k_0 \in [0.95 h_{sg} k_0, 1.05 h_{sg} k_0]$.
  - $(g, 0)$ is visited in rollouts $2$ and $22 \implies N_{k_0}(g, 0) = 2 \le \frac{1}{4} c_+^{\mathrm{cyc}} k_0^{1-\theta}$.
  - $(s, 1)$ is visited in rollout $2$ and $(s, j)$ ($2 \le j \le 20$) in rollout $j + 1 \implies N_{k_0}(s, j) = 1 \le \frac{1}{4} c_+^{\mathrm{sub}} k_0^{1-\theta}$.
- **Coordinate bounds for every $\xi, \xi' \in [-10^{-3}, 10^{-3}]$:**
  - $X_{k_0} = \gamma(1 + \xi' - (1 - \gamma^2) r_e) = 0.99(0.9005 + \xi') \in [0.890505, 0.892485] \subset (0, 1]$.
  - $W_{k_0} = (1 + \xi'_2 + \gamma(-35 + \xi_2) - 5) + (1 + \xi'_{22} + \gamma^2(5) - 5) = -37.7495 + \xi'_2 + 0.99\xi_2 + \xi'_{22} \in [-37.75249, -37.74651] \subset [-(r_e + B_{\max}), 0)$.
  - $Y_{k_0, j} = -35 + \xi - 4.95 = -39.95 + \xi \in [-39.951, -39.949] \subset (-\infty, 0)$ for each $j = 1, \dots, 20$.
  - $H_{k_0} = 2 W_{k_0} - \sum_{j=1}^{20} Y_{k_0, j} \le 2(-37.74651) - 20(-39.951) = 723.52698 < 726$.
Every box inequality of $\mathcal{B}(k_0)$ holds with margin across all bounded noise realizations!
