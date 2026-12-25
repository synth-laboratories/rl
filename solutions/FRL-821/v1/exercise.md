# Worked Examples: Strong Gradient-Mapping Domination, Proximal-PL, and Finite-Horizon Policy Gradient Dominance

To make the sharp constants, exactness witnesses, exponent trichotomy, and finite-horizon dominance mechanisms concrete, we work through explicit parameter instances of Theorems 1.1–1.3 and Theorems 2.1–2.3 in closed-form arithmetic.

*Human technical review is pending; no priority claim is made.*

### Reference Definitions

For $F(x) = f(x) + \Psi(x)$ with $L$-smooth $f$ and proper closed convex $\Psi$:
$$T_\beta(x) = \arg\min_{y \in \mathrm{dom}\,\Psi} \left\{\langle \nabla f(x), y - x\rangle + \frac{\beta}{2}\|y - x\|_2^2 + \Psi(y) - \Psi(x)\right\}, \qquad G_\beta(x) = \beta(x - T_\beta(x)), \qquad P_\beta(x) = -2\beta\, q_{\beta, x}(T_\beta(x)).$$
At $\beta = L$, $x^+ = T_L(x)$, $\mathrm{PPL}(L, \mu_{\mathrm{PL}})$ is $\frac{1}{2}P_L(x) \ge \mu_{\mathrm{PL}}(F(x) - F^\star)$, and $\mathrm{SGMD}(L, \mu_{\mathrm{GM}})$ is $\frac{1}{2}\|G_L(x)\|_2^2 \ge \mu_{\mathrm{GM}}(F(x^+) - F^\star)$.

## Common Mistakes

1. **Confusing the shifted-point interlacing chain with a direct implication:** Because $\frac{1}{2}P_L(x) \ge \frac{1}{2}\|G_L(x)\|_2^2$ and $F(x) - F^\star \ge F(x^+) - F^\star$, $\mathrm{PPL}$ bounds the *larger* left-hand side against the *larger* right-hand side, while $\mathrm{SGMD}$ bounds the *smaller* left-hand side against the *smaller* right-hand side. Neither implies the other by direct comparison at a single point $x$: the forward direction ($\mathrm{PPL} \implies \mathrm{SGMD}$) must evaluate $\mathrm{PPL}$ at the *next iterate* $x^+$ and bridge $P_L(x^+) \le 4\|G_L(x)\|_2^2$ via Lemma 1.2, while the converse ($\mathrm{SGMD} \implies \mathrm{PPL}$) must add the two-sided smoothness bound $F(x) - F(x^+) \le \frac{3}{2L}P_L(x)$ from Lemma 1.3.
2. **Assuming the unconstrained constants carry over to composite problems:** When $\Psi \equiv 0$, $P_L(x) = \|G_L(x)\|_2^2 = \|\nabla f(x)\|_2^2$, so $\mathrm{PPL} \implies \mathrm{SGMD}$ actually *improves* the constant to $\frac{L\mu_{\mathrm{PL}}}{L - \mu_{\mathrm{PL}}} > \mu_{\mathrm{PL}}$ (Theorem 1.2(6)). With a nonsmooth convex $\Psi$, the proximal step can jump across a kink where the slope doubles, degrading $\mu_{\mathrm{GM}}$ all the way down to $\mu_{\mathrm{PL}}/4$ (Witness 1), and in the reverse direction capping $\mu_{\mathrm{PL}}$ at $L/3$ even when $F(x^+) \equiv F^\star$ (Witness 2).
3. **Treating Xiao's Weak Gradient-Mapping Domination ($\theta = 1$) as globally equivalent to $\mathrm{PPL}_1$:** Unlike $\theta = 1/2$, global equivalence *fails* for every $\theta \neq 1/2$: on the simple quadratic $F(x) = \frac{L}{2}x^2$ ($\Psi \equiv 0$), $x^+ \equiv 0$ satisfies $\mathrm{GMD}_\theta(c)$ globally for every $c > 0$, yet $\mathrm{PPL}_\theta$ fails as $|x| \to \infty$ for $\theta > 1/2$ and fails in every neighborhood of $0$ for $\theta < 1/2$ (Theorem 1.3). Sublevel-set equivalence for $\theta \in (1/2, 1]$ holds only once $F(x) - F^\star \le \Delta$ bounds $P_L(x) \le 2L\Delta$.
4. **Using Rockafellar's subdifferential sum rule without qualification conditions:** When $\partial\Psi(x) = \emptyset$ (e.g., $\Psi(y) = -\sqrt{y}$ at $y = 0$), a sum-rule proof of $\mathrm{KL}_{1/2}$ properties stalls. Proving $G_\beta(x) - \nabla f(x) \in \partial\Psi(x_\beta)$ directly via directional perturbation $y_t = (1 - t)x_\beta + t y$ (Lemma 1.1) automatically guarantees $\partial F(x_\beta) \neq \emptyset$ with zero constraint qualifications.
5. **Omitting boundary-vanishing ($f_W(0) = f_W(w_{\max}) = 0$) in inventory-control KGS, or assuming stage-exploratory $\rho$ alone prevents exponential horizon blow-up:** For discontinuous demand densities such as $\mathrm{Uniform}[0, 1]$, differentiating the transition kernel produces boundary delta terms that violate $L^1(\nu_{\pi_\theta, h+1})$ KGS. Likewise, even when full-support stage-exploratory $\rho$ and uniform KGS $\Lambda_h \le \Lambda$ both hold, dropping policy-improvement closure still admits an intrinsic $\Omega((\gamma\Lambda)^{H-1})$ global blow-up (Theorem 2.3(2)), whereas restricting to the explicit local basin $\mathcal{S}_{\Delta_0}$ collapses the amplification factor below $e$ (Theorem 2.2(2)).

## Questions

1. **Exactness Witness 1 ($\mu_{\mathrm{GM}} = \mu_{\mathrm{PL}}/4$, Theorem 1.1(1)):** Take $L = 4$ and $\mu = 1$ (so $\lambda = 1/4$). Compute the threshold penalty slope $M = \frac{3L + \mu}{L - \mu}$, the global minimizer $x^\star$, and $F^\star$. Evaluate $T_L(x)$, $\frac{1}{2}\|G_L(x)\|_2^2$, $\frac{1}{2}P_L(x)$, and the $\mathrm{PPL}$ / $\mathrm{SGMD}$ ratios at $x = 0$, $x = 1/2$, and $x = 1$. Confirm exact attainment $\mu_{\mathrm{PL}} = 1$ at $x = 1$ and $\mu_{\mathrm{GM}} = 1/4$ at $x = 0$.
2. **Exactness Witness 2 ($\mu_{\mathrm{PL}} = \frac{L\mu_{\mathrm{GM}}}{L + 3\mu_{\mathrm{GM}}}$, Theorem 1.1(2)):** Take $L = 6$ and $\mu_{\mathrm{GM}} = 2$. Compute the interval endpoint $b = 2 + \frac{L}{4\mu_{\mathrm{GM}}}$, $F^\star$, and the exact Theorem 1.1(2) lower bound on $\mu_{\mathrm{PL}}$. Evaluate $T_L(1)$, $\frac{1}{2}\|G_L(1)\|_2^2$, $\frac{1}{2}P_L(1)$, $F(2) - F^\star$, and $F(1) - F^\star$, confirming exact attainment of both constants at $x = 1$. Also check the limiting case $b = 2$ ($\mu_{\mathrm{GM}} = \infty$).
3. **Optimized Single-Step $\mathrm{KL}_{1/2} \implies \mathrm{PPL}(L)$ Bound (Theorem 1.2(4)):** For $L = 1$ and $\tilde{\mu} \in \{0.5, 1, 4, 100\}$, compute the optimal step-size ratio $t^\star = \sqrt{1 + \tilde{\mu}/L}$, the two-step bound $\frac{L\tilde{\mu}}{4L + 3\tilde{\mu}}$, and the optimized single-step bound $\frac{L\tilde{\mu}}{2(\tilde{\mu} + L + \sqrt{L(L + \tilde{\mu})})}$. Check the limiting ceiling as $\tilde{\mu} \to \infty$ for both formulas.
4. **Weak Gradient-Mapping Domination Sublevel Equivalence (Theorem 1.3(3)):** Take $L = 4$ and WGMD constant $\omega = 1$. Compute the explicit $\mathrm{PPL}_1$ constant $c_{\mathrm{PL}}(\Delta) = \frac{L\omega}{(3\sqrt{\omega\Delta} + \sqrt{L})^2}$ on sublevel sets $\mathcal{S}_\Delta$ for $\Delta \in \{1, 4, 16\}$. Explain why $c_{\mathrm{PL}}(\Delta) \to 0$ as $\Delta \to \infty$ is unavoidable.
5. **Horizon-Free Local Degree-2 PL Factor (Theorem 2.2(2)):** Evaluate the upper bound $(1 + 1/H)^{H-1}$ on the amplification factor $K_{\mathrm{FH}}$ inside $\mathcal{S}_{\Delta_0}$ ($\Delta_0 = 1/(H\Gamma)$) for $H \in \{2, 4, 10, 50, 100\}$, and confirm that it stays strictly below $e \approx 2.718282$ for every finite horizon $H \ge 2$.
6. **Non-Closed Stage-Exploratory Exponential Lower Bound (Theorem 2.3(2)):** Take $\gamma = 1$, $\Lambda = 3$ ($\varepsilon = 1/4$), and $r = 1/2 \in (1/3, 1)$. For $H \in \{2, 3, 5, 8\}$, evaluate the exact gradient-dominance ratio $\frac{1 - r^H}{(1 - r) r^{H-1}}$ at $\theta = (1, \dots, 1)$ and verify that $\frac{\partial L}{\partial \theta_h} < 0$ for all $h < H$.

## Worked answers
**1.** With $L = 4$ and $\mu = 1$ ($\lambda = 1/4$):
- $M = \frac{3(4) + 1}{4 - 1} = \frac{13}{3} \approx 4.333333$, $x^\star = 1 + \frac{2(4)}{1} = 9$, and $F^\star = -2 - \frac{32}{1} = -34$.
- **At $x = 1$:** $T_L(1) = 1 + 2(1) = 3$, $G_L(1) = -4(2) = -8$, $\frac{1}{2}P_L(1) = \frac{1}{2}(-8)^2 = 32$, and $F(1) - F^\star = (-2 + 0) - (-34) = 32$. Thus $\frac{\frac{1}{2}P_L(1)}{F(1) - F^\star} = \frac{32}{32} = 1 = \mu$.
- **At $x = 0$:** $T_L(0) = 1$, $G_L(0) = -4$, $\frac{1}{2}\|G_L(0)\|_2^2 = 8$, and $F(T_L(0)) - F^\star = F(1) - F^\star = 32$. Thus $\frac{\frac{1}{2}\|G_L(0)\|_2^2}{F(T_L(0)) - F^\star} = \frac{8}{32} = \frac{1}{4} = \frac{\mu}{4}$ (exact attainment). Meanwhile $\frac{1}{2}P_L(0) = 16(\frac{13}{3} - \frac{1}{2}) = \frac{184}{3} \approx 61.333$ and $F(0) - F^\star = \frac{52}{3} + 2 + 32 = \frac{154}{3} \approx 51.333$, so $\frac{1}{2}P_L(0) - \mu(F(0) - F^\star) = 10 > 0$.
- **At $x = 1/2$:** $T_L(1/2) = 2$, $G_L(1/2) = -6$, $\frac{1}{2}\|G_L(1/2)\|_2^2 = 18$, and $F(2) - F^\star = (-2 - 4 + \frac{1}{2} - 4) - (-34) = 24.5$, giving SGMD ratio $\frac{18}{24.5} \approx 0.734694 > \frac{1}{4}$.

**2.** With $L = 6$ and $\mu_{\mathrm{GM}} = 2$:
- $b = 2 + \frac{6}{4(2)} = 2.75$, $F^\star = -12 - 12(0.75) = -21$, and the Theorem 1.1(2) bound is $\frac{L\mu_{\mathrm{GM}}}{L + 3\mu_{\mathrm{GM}}} = \frac{12}{6 + 6} = 1$.
- **At $x = 1$:** $T_L(1) = \min(2.75, 2) = 2$, $G_L(1) = -6$, $\frac{1}{2}\|G_L(1)\|_2^2 = 18$, and $\frac{1}{2}P_L(1) = 18$. Also $F(2) - F^\star = (-12) - (-21) = 9$ and $F(1) - F^\star = (-3) - (-21) = 18$. Thus:
  - SGMD ratio at $x = 1$: $\frac{18}{9} = 2 = \mu_{\mathrm{GM}}$ (exact).
  - PPL ratio at $x = 1$: $\frac{18}{18} = 1 = \frac{L\mu_{\mathrm{GM}}}{L + 3\mu_{\mathrm{GM}}}$ (exact).
- **Limiting case $b = 2$ ($\mu_{\mathrm{GM}} = \infty$):** $F^\star = -12$ and $T_L(x) = 2$ for all $x \in [1, 2]$, so $F(T_L(x)) - F^\star \equiv 0$. At $x = 1$, $\frac{1}{2}P_L(1) = 18$ and $F(1) - F^\star = 9$, attaining exact $\mu_{\mathrm{PL}} = \frac{18}{9} = 2 = \frac{L}{3}$.

**3.** For $L = 1$:
- $\tilde{\mu} = 0.5$: $t^\star \approx 1.224745$, two-step $= 0.090909$, optimized $= 0.091752$ ($+0.93\%$).
- $\tilde{\mu} = 1.0$: $t^\star \approx 1.414214$, two-step $= 0.142857$, optimized $= 0.146447$ ($+2.51\%$).
- $\tilde{\mu} = 4.0$: $t^\star \approx 2.236068$, two-step $= 0.250000$, optimized $= 0.276393$ ($+10.56\%$).
- $\tilde{\mu} = 100$: $t^\star \approx 10.049876$, two-step $= 0.328947$, optimized $= 0.450248$ ($+36.88\%$).
As $\tilde{\mu} \to \infty$, the two-step bound saturates at $\frac{L}{3} \approx 0.3333$, whereas the optimized single-step bound raises the asymptotic ceiling by $50\%$ to $\frac{L}{2} = 0.5$.

**4.** With $L = 4$ and $\omega = 1$, $c_{\mathrm{PL}}(\Delta) = \frac{4}{(3\sqrt{\Delta} + 2)^2}$:
- $\Delta = 1$: $c_{\mathrm{PL}}(1) = \frac{4}{25} = 0.160000$.
- $\Delta = 4$: $c_{\mathrm{PL}}(4) = \frac{4}{64} = 0.062500$.
- $\Delta = 16$: $c_{\mathrm{PL}}(16) = \frac{4}{196} \approx 0.020408$.
The decay $c_{\mathrm{PL}}(\Delta) = \Theta(1/\Delta)$ as $\Delta \to \infty$ is unavoidable because $F(x) = \frac{L}{2}x^2$ satisfies $\mathrm{WGMD}(\omega)$ globally for every $\omega > 0$, yet $\frac{\frac{1}{2}P_L(x)}{(F(x) - F^\star)^2} = \frac{L}{F(x) - F^\star} = \frac{L}{\Delta}$ on the boundary of $\mathcal{S}_\Delta$.

**5.** Evaluating $(1 + 1/H)^{H-1}$:
- $H = 2$: $(3/2)^1 = 1.500000$.
- $H = 4$: $(5/4)^3 = 1.953125$.
- $H = 10$: $(11/10)^9 \approx 2.357948$.
- $H = 50$: $(51/50)^{49} \approx 2.638812$.
- $H = 100$: $(101/100)^{99} \approx 2.678033$.
Because $(1 + 1/H)^{H-1} < (1 + 1/H)^H < e \approx 2.718282$, the local amplification factor stays strictly below $e$ uniformly for all $H \ge 2$.

**6.** With $\gamma = 1$, $\Lambda = 3$ ($\varepsilon = 1/4$), and $r = 1/2$:
- For every $h < H$, $\varepsilon - \gamma(1 - \varepsilon)r = \frac{1}{4} - \frac{3}{4}\cdot\frac{1}{2} = -\frac{1}{8} < 0$, so $\frac{\partial L}{\partial \theta_h} = -\frac{r^{h-1}}{16H} < 0$ at $\theta = (1, \dots, 1)$, forcing $s_h(\theta) = 0$ for all $h < H$.
- The exact ratio $\frac{1 - (1/2)^H}{(1/2)(1/2)^{H-1}} = 2^H - 1$ equals:
  - $H = 2$: $3$.
  - $H = 3$: $7$.
  - $H = 5$: $31$.
  - $H = 8$: $255$.
Sending $r \downarrow 1/3$ increases the ratio to $\frac{3^H - 1}{2} = \Omega(3^{H-1})$, matching the exponential base $\gamma\Lambda$ in Theorem 2.2(1).
