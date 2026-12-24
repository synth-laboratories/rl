# Worked Example: Report-Blindness and Non-Transitive Bandit Dice at $\Delta = 1/3$

Take $K = 2$ strategic arms, dimension $d = 1$ (or any $d \ge 1$ with $\theta^* = e_1$, identifying $x \in [-1, 1]$ with $x e_1 \in B_2^d(0, 1)$), gap $\Delta = 1/3$, and sub-Gaussian noise bound $\nu = 2$ (so the Gaussian smoothing scale is $\sigma = \nu / 2 = 1$ and $G_\sigma = \mathcal{N}(0, 1)$).

The open non-tie context region is
$$\mathcal{R} = \mathcal{R}_+ \cup \mathcal{R}_-, \qquad \mathcal{R}_+ = \{(x, y) \in (-1, 1)^2 : \tfrac{1}{3} < x - y < 1\}, \qquad \mathcal{R}_- = \{(x, y) \in (-1, 1)^2 : \tfrac{1}{3} < y - x < 1\},$$
and admissible ties are $(\mu, \mu)$ with $\mu \in [-1, 1]$.

## Common Mistake

A natural first attempt to achieve exact truthfulness under noisy rewards is to **audit reports against observed rewards** using a proper scoring rule or Grim Trigger—for instance, selecting the arm with the higher reported mean $x_t$ vs. $y_t$, and then reducing an arm's future selection probability whenever its observed noisy reward $r_t = \mu^*_{t, i_t} + \xi_t$ deviates too far from its report. Why does this fail **exact** truthfulness?

1. **Grim Trigger / threshold audits** leave a nonzero false-positive probability on honest reports under Gaussian noise, and small upward lies raise immediate selection probability by $\Omega(1)$ while changing the Gaussian tail exceedance probability only smoothly, yielding a positive unilateral gain (which is why GGTM and OptGTM achieve only *approximate* Nash equilibria).
2. **Smooth proper scoring bonuses** (such as adding a Gaussian-kernel bonus $\alpha\big(e^{-\gamma(r - x)^2} - (1 + 2\gamma)^{-1/2}\big)$ to future selection probability) can cancel out bias for **one known** noise law $P = \mathcal{N}(0, 1)$, but fail exact truthfulness as soon as the noise law $P$ is unknown within the $\nu$-sub-Gaussian class: shifting to a slightly heavy-tailed 3-point perturbation $Q(u, v; q) * \mathcal{N}(0, 1)$ changes the expectation of $e^{-\gamma(\xi)^2}$, breaking exact indifference and making lying strictly profitable.

## Questions

1. **Base case ($T = 1$):** Suppose a single-round mechanism $M_1$ with Arm-1 selection probability $p_1(x, y) \in [0, 1]$ makes truthful reporting an exact Nash equilibrium on all admissible pairs $(x, y)$ (both non-ties in $\mathcal{R}$ and ties $(\mu, \mu)$). Show directly that $p_1(x, y)$ must be constant across all of $\mathcal{R}$ (not merely separately constant on $\mathcal{R}_+$ and $\mathcal{R}_-$!). Where do ties enter?
2. **Explicit 3-point sub-Gaussian test law:** For $\nu = 2$, $u = 1$, and $v = 1$, evaluate the explicit threshold $q_0(1, 1, 2)$ from Lemma 1, write down the resulting 3-point distribution $Q(1, 1; q)$, and check directly that it is centered, has positive weights, and has variance $2q$.
3. **Constructing the jittered zigzag dice at $\Delta = 1/3$:** Choose the rational $r/s = 1/2 \in (1/3, 1)$ ($r = 1, s = 2, L = 3$), with $S = \{-1, 0, 1\}$ and zigzag map $\tau(-1) = 0$, $\tau(0) = 1$, $\tau(1) = -1$. Compute $\rho$, $M'_{\mathrm{eff}}$, $\delta'_{\mathrm{eff}}$, $c_0$, the three embedded centers $z(-1), z(0), z(1)$, and the jitter half-width $\rho / 4$. Verify that every realization of Process 1 and Process 2 lies strictly inside open $\mathcal{R}$.
4. **Bandit indistinguishability and regret calculation:** For the two processes constructed in Question 3, write down the exact one-round marginal distribution $\Lambda$ of $\mu_t$ and $\nu_t$ under Process 1 and Process 2. Show that any mechanism satisfying report-blindness `(Blind)` must suffer expected regret at least $\frac{1}{18} T$ on at least one of the two processes (hence on some deterministic admissible sequence $\mathbf{x}^*$). How does this improve when replacing $(r, s) = (1, 2)$ by $(r, s) = (2, 5)$, and what is the supremum limit as $r/s \downarrow 1/3$?
5. **Why $K = 2$ and unknown noise law are both used:** What happens to the base case ($T = 1$) if ties $(\mu, \mu)$ are excluded from the admissible set? What happens at $T \ge 2$ if the noise law $P = \mathcal{N}(0, 1)$ is known in advance, or if $K = 3$ in a 1-round + $B$-bonus-round game?

## Worked answers
**1.** At $T = 1$, Arm 1's utility is simply $p_1(x, y)$ and Arm 2's utility is $1 - p_1(x, y)$ (no future rounds exist, so rewards do not affect utilities).
- For any $(x_1, y), (x_2, y) \in \mathcal{R}_+$, Arm 1's IC at $(x_1, y)$ deviating to $x_2$ gives $p_1(x_2, y) \le p_1(x_1, y)$, and symmetrically at $(x_2, y)$ deviating to $x_1$ gives $p_1(x_1, y) \le p_1(x_2, y)$, so $p_1(x_1, y) = p_1(x_2, y)$.
- Symmetrically, Arm 2 minimizes $p_1(x, y)$, so for $(x, y_1), (x, y_2) \in \mathcal{R}_+$, Arm 2's IC in both directions gives $p_1(x, y_1) = p_1(x, y_2)$. Since $\mathcal{R}_+$ is open and connected, $p_1(x, y) = c_+$ is constant on $\mathcal{R}_+$. Identically, $p_1(x, y) = c_-$ is constant on $\mathcal{R}_-$.
- **Role of ties:** Pick $\mu = 0 \in (-2/3, 2/3)$ so the tie $(0, 0)$ is admissible. Then $(1/2, 0) \in \mathcal{R}_+$ and $(0, -1/2) \in \mathcal{R}_+$. At true tie $(0, 0)$, Arm 1 can unilaterally report $1/2$, forcing $c_+ = p_1(1/2, 0) \le p_1(0, 0)$; Arm 2 can unilaterally report $-1/2$, forcing $p_1(0, 0) \le p_1(0, -1/2) = c_+$. Thus $p_1(0, 0) = c_+$. Symmetrically, Arm 1 reporting $-1/2$ and Arm 2 reporting $+1/2$ jump into $\mathcal{R}_-$, giving $p_1(0, 0) = c_-$. Hence $c_+ = c_-$, so $p_1$ is globally constant across all of $\mathcal{R}$.

**2.** For $u = 1, v = 1, \nu = 2$: $M_0 = \max(1, 1, 1) = 1$ and $R_0 = 1 + u/v = 2$. Lemma 1 gives
$$q_0(1, 1, 2) = \min\!\left(\frac{1}{4}, \;\; \frac{4}{4 e}, \;\; \frac{1 - e^{-1}}{2 e^{1/4}}\right) = \frac{1 - e^{-1}}{2 e^{1/4}} \approx 0.2463.$$
For any rational $q \in (0, q_0(1, 1, 2)]$,
$$Q(1, 1; q) = (1 - 2q)\delta_0 + q\delta_{-1} + q\delta_{1}.$$
Since $q \le 1/4$, the weight at $0$ is $1 - 2q \ge 1/2 > 0$, all three weights are positive and sum to $1$, the mean is $q(-1) + q(1) = 0$, and the variance is $q(-1)^2 + q(1)^2 = 2q > 0$. Convolving with $\mathcal{N}(0, 1)$ gives a smooth, strictly positive density whose MGF satisfies $\mathbb{E}[e^{\lambda \xi}] \le e^{\frac{3}{8}(4)\lambda^2} = e^{\frac{3}{2}\lambda^2} \le e^{2\lambda^2} = e^{\nu^2 \lambda^2 / 2}$.

**3.** Substituting $\Delta = 1/3$, $M' = 1$, $r = 1$, $s = 2$:
$$\rho = \frac{1}{8}\min\!\left(\frac{1}{2} - \frac{1}{3},\; 1 - \frac{1}{2}\right) = \frac{1}{8}\cdot\frac{1}{6} = \frac{1}{48}, \qquad M'_{\mathrm{eff}} = 1 - 2\rho = \frac{23}{24}, \qquad \delta'_{\mathrm{eff}} = \frac{1}{2}\cdot\frac{23}{24} = \frac{23}{48},$$
and $c_0 = \frac{M'_{\mathrm{eff}}}{4}(1 - 2 + 1) = 0$. The three centers are
$$z(-1) = -\frac{23}{48}, \qquad z(0) = 0, \qquad z(1) = +\frac{23}{48},$$
and the jitter half-width is $\rho/4 = \frac{1}{192}$. The three unjittered pairs $(z(\tau(a)), z(a))$ for $a \in \{-1, 0, 1\}$ are:
- $a = -1$: $(0, -\frac{23}{48})$, difference $+\frac{23}{48} \approx +0.4792$;
- $a = 0$: $(+\frac{23}{48}, 0)$, difference $+\frac{23}{48} \approx +0.4792$;
- $a = 1$: $(-\frac{23}{48}, +\frac{23}{48})$, difference $-\frac{23}{24} \approx -0.9583$.

Since $|\alpha_t|, |\beta_t| \le \frac{1}{192}$ and $|\alpha_t - \beta_t| \le \frac{1}{96}$:
- Every coordinate satisfies $|\mu_t|, |\nu_t| \le \frac{23}{48} + \frac{1}{192} = \frac{31}{64} < 1$.
- Every gap satisfies $|\mu_t - \nu_t| \ge \frac{23}{48} - \frac{1}{96} = \frac{15}{32} = 0.46875 > \frac{1}{3} = \Delta$ and $|\mu_t - \nu_t| \le \frac{23}{24} + \frac{1}{96} = \frac{31}{32} = 0.96875 < 1$.

Hence every realization lies strictly inside open $\mathcal{R}^T$ (and is therefore admissible).

**4.** Because $\tau$ is a bijection on $\{-1, 0, 1\}$, both $\mu_t$ and $\nu_t$ have the **exact same marginal distribution** under both Process 1 and Process 2:
$$\Lambda = \frac{1}{3}\,\mathrm{Unif}\!\left[-\frac{93}{192}, -\frac{91}{192}\right] + \frac{1}{3}\,\mathrm{Unif}\!\left[-\frac{1}{192}, +\frac{1}{192}\right] + \frac{1}{3}\,\mathrm{Unif}\!\left[+\frac{91}{192}, +\frac{93}{192}\right].$$
Under fixed reports $(\mathbf{x}^0, \mathbf{y}^0)$, whatever arm $i_t \in \{1, 2\}$ the mechanism pulls in round $t$, it observes an independent draw from $\Lambda * \mathcal{N}(0, 1)$, so the full transcript distribution is identical under Process 1 and Process 2, forcing $\mathbb{E}_{\mathrm{P1}}[U_1] = \mathbb{E}_{\mathrm{P2}}[U_1]$ by `(Blind)`. Yet $\mathbb{P}_{\mathrm{P1}}(\mu_t > \nu_t) = 2/3$ while $\mathbb{P}_{\mathrm{P2}}(\mu_t > \nu_t) = 1/3$, and every wrong arm incurs regret at least $\Delta = 1/3$. Thus
$$\frac{2}{3} T - \frac{\mathbb{E}_{\mathrm{P1}}[R_T]}{1/3} \le \mathbb{E}_{\mathrm{P1}}[U_1] = \mathbb{E}_{\mathrm{P2}}[U_1] \le \frac{1}{3} T + \frac{\mathbb{E}_{\mathrm{P2}}[R_T]}{1/3},$$
giving $\mathbb{E}_{\mathrm{P1}}[R_T] + \mathbb{E}_{\mathrm{P2}}[R_T] \ge \frac{1}{3}\cdot\frac{1}{3} T = \frac{1}{9} T$, so at least one deterministic admissible sequence $\mathbf{x}^*$ satisfies $R_T \ge \frac{1}{18} T \approx 0.0556\, T$.
- Taking $(r, s) = (2, 5)$ ($r/s = 2/5 \in (1/3, 1)$) sharpens the bound to $\frac{\Delta(s - r)}{2(r + s)} T = \frac{1}{3}\cdot\frac{3}{14} T = \frac{1}{14} T \approx 0.0714\, T$.
- Letting $r/s \downarrow 1/3$ approaches the sharp supremum constant $\frac{\Delta(1 - \Delta)}{2(1 + \Delta)} T = \frac{1}{12} T \approx 0.0833\, T$.

**5.** Each relaxation breaks a specific pillar of the disproof:
- **Without ties at $T = 1$:** If ties are disallowed, $p_1(x, y) = 1$ on $\mathcal{R}_+$ and $p_1(x, y) = 0$ on $\mathcal{R}_-$ (greedy selection) is **not** truthful when $\Delta < 1/2$ because an arm at $(x, y) \in \mathcal{R}_-$ with $y < 1 - \Delta$ can still unilaterally report $x' > y + \Delta$ to jump directly into $\mathcal{R}_+$! However, when $\Delta \ge 1/2$ and ties are disallowed, for $(x, y) \in \mathcal{R}_-$ with $y > 1 - \Delta$ no such $x' \in [-1, 1]$ exists, and at $\Delta = 1$ (no open $\mathcal{R}_\pm$ exists at all) greedy selection becomes vacuous on non-ties. In the full model, ties are explicitly admissible and glue $\mathcal{R}_+$ and $\mathcal{R}_-$ for all $\Delta \in (0, 1)$.
- **Known noise law $P = \mathcal{N}(0, 1)$:** In a 1-round + $B$-bonus-round model, dead-zone greedy selection coupled with the centered Gaussian-kernel bonus $W_1(x, y, r) = \frac{B}{2}p(x, y) + \alpha p(x, y)\big(e^{-\gamma(r - x)^2} - (1 + 2\gamma)^{-1/2}\big)$ achieves exact truthfulness and zero round-1 regret for $P = \mathcal{N}(0, 1)$ alone, because the constant $(1 + 2\gamma)^{-1/2}$ is calibrated to that single noise law.
- **$K = 3$ arms in 1 round + $B$ bonus rounds:** Because $U_1 + U_2 + U_3 = T$ is no longer two-player constant-sum, Arm 3 can serve as a budget sink for cyclic `tanh` transfers between Arm 1 and Arm 2, achieving exact truthfulness across all centered $1$-sub-Gaussian laws in the 1-round + $B$-bonus-round model—demonstrating that the two-player constant-sum box identity in Step C uses $K = 2$ essentially.
