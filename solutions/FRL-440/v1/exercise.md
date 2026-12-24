# Worked Example: Failure of $\ell_\infty$ Contraction and Decay of the Asymmetric Lyapunov Functional

Consider the 1-state, 2-action discounted MDP $\mathcal{S} = \{s\}$, $\mathcal{A} = \{a_1, a_2\}$ with discount factor $\gamma = \tfrac{1}{2}$, trace coefficient $\lambda = 1$, and rewards
$$r(a_1) = 0, \qquad r(a_2) = \frac{3}{2}.$$
Because there is only one state, the optimal action-value table is
$$Q^* = \left(\frac{3}{2},\; 3\right),$$
since $(T Q^*)(a_1) = 0 + \tfrac{1}{2} \cdot 3 = \tfrac{3}{2}$ and $(T Q^*)(a_2) = \tfrac{3}{2} + \tfrac{1}{2} \cdot 3 = 3$. Note that Harutyunyan et al.'s (2016, Theorem 2) uniform control condition $\lambda < \frac{1 - \gamma}{2\gamma} = \tfrac{1}{2}$ **fails** here because $\lambda = 1 > \tfrac{1}{2}$.

Take the initial table
$$Q_0 = \left(\frac{5}{2},\; 2\right),$$
which has $\|Q_0 - Q^*\|_\infty = 1$ and selects the suboptimal action $a_1$ as its unique greedy action ($\pi_0 = \mathrm{det}(a_1)$). For any behavior policy $\mu = (\mu(a_1), \mu(a_2))$ on this 1-state MDP, $(P^\mu w)(a) = \bar w := \mu(a_1) w(a_1) + \mu(a_2) w(a_2)$ is constant across actions, so solving $(I - \lambda \gamma P^\mu) w = \Delta$ yields the closed-form exact naive-$Q(\lambda)$ update
$$w(a) = \Delta(a) + \frac{\lambda \gamma}{1 - \lambda \gamma}\, \bar\Delta, \qquad \bar\Delta := \mu(a_1)\Delta(a_1) + \mu(a_2)\Delta(a_2).$$

## Common Mistake

A natural first attempt to prove FRL-440 is to show that exact naive-$Q(\lambda)$ is a one-step contraction in $\|\cdot\|_\infty$ around $Q^*$ whenever $d_k = \max_s \|\mu_k(\cdot \mid s) - \pi_k(\cdot \mid s)\|_1$ is sufficiently small. Why does this strategy fail completely? On the example above, **even with zero off-policy mismatch** ($d_0 = 0$, $\mu_0 = \pi_0 = (1, 0)$), we have $\Delta_0 = (-\tfrac{5}{4}, \tfrac{3}{4})$, $\bar\Delta_0 = -\tfrac{5}{4}$, and $w_0 = (-\tfrac{5}{2}, -\tfrac{1}{2})$, giving
$$Q_1 = Q_0 + w_0 = \left(0,\; \frac{3}{2}\right), \qquad \|Q_1 - Q^*\|_\infty = \frac{3}{2} > 1 = \|Q_0 - Q^*\|_\infty.$$
The symmetric $\ell_\infty$ error jumps **up by 50%** in one step even on-policy! The difficulty is not off-policy exploration—it is that subtracting a large negative Bellman residual along an initially wrong greedy action temporarily undershoots $Q^*$. Once undershoot $a_k$ and negative residual $b_k$ are combined into $V_k = a_k + \frac{b_k}{1 - \gamma}$, the contraction becomes monotone at every step.

## Questions

1. For $\gamma = \tfrac{1}{2}$ and $\lambda = 1$, compute Theorem 1's critical mismatch threshold $\epsilon_{\mathrm{crit}} = \frac{2(1 - \gamma)^2(1 - \lambda \gamma)}{\lambda \gamma}$, Corollary 1's explicit tolerance $\epsilon(\gamma, \lambda) = \frac{(1 - \gamma)^2(1 - \lambda \gamma)}{\gamma}$, and the guaranteed contraction rate $\theta$ at $\epsilon = \tfrac{1}{4}$.
2. At $Q_0 = (\tfrac{5}{2}, 2)$, compute $\Delta_0$, $a_0$, $b_0$, $u_0$, and $V_0 = a_0 + \frac{b_0}{1 - \gamma}$, and verify all four inequalities of Lemma 3.
3. Run the exact naive-$Q(1)$ iteration from $Q_0 = (\tfrac{5}{2}, 2)$ with persistent $\epsilon$-greedy exploration $d_k \equiv \epsilon = \tfrac{1}{4}$—that is, $\mu_k$ puts probability $\tfrac{7}{8}$ on the current greedy action $\pi_k$ and $\tfrac{1}{8}$ on the other action at **every** step $k \ge 0$. Compute $Q_1, Q_2$, $\|Q_k - Q^*\|_\infty$, and $V_k$ for $k = 0, 1, 2$, and verify Lemma 4, Lemma 5, and $V_{k+1} \le \theta V_k$ at $k = 0$.
4. Verify the exact residual identity $T^{\pi_0} Q_1 - Q_1 = \gamma(P^{\pi_0} - \lambda P^{\mu_0}) w_0$ from Lemma 5 Step 1 at $k = 0$ (with $\epsilon = \tfrac{1}{4}$), and explain why $T^{\pi_0} Q_1 - Q_1$ is strictly negative even though $b_1 = 0$.
5. Repeat with $\lambda = \tfrac{3}{4}$ (still exceeding the 2016 bound $\frac{1 - \gamma}{2\gamma} = \tfrac{1}{2}$) and persistent exploration $d_k \equiv \tfrac{1}{4}$ for steps $k = 0, 1, 2, 3$. Check that $Q_k$ decays geometrically without terminating in two steps, and compare the actual decay factor against Theorem 1's rate $\theta$.

## Worked answers
**1.** Substituting $\gamma = \tfrac{1}{2}$ and $\lambda = 1$:
- Critical threshold: $\epsilon_{\mathrm{crit}} = \frac{2(1/2)^2(1/2)}{1 \cdot (1/2)} = \tfrac{1}{2}$.
- Corollary 1 tolerance: $\epsilon(\tfrac{1}{2}, 1) = \frac{(1/2)^2(1/2)}{1/2} = \tfrac{1}{4}$ (which also equals the $\lambda$-uniform tolerance $\epsilon_0(\tfrac{1}{2}) = \frac{(1/2)^3}{1/2} = \tfrac{1}{4}$).
- Contraction rate at $\epsilon = \tfrac{1}{4}$:
  $$\theta = \frac{1}{2} + \frac{1 \cdot (1/2) \cdot (1/4)}{2(1/2)(1/2)} = \frac{1}{2} + \frac{1}{4} = \frac{3}{4} = \frac{1 + \gamma}{2} < 1.$$

**2.** Since $\max_a Q_0(a) = \tfrac{5}{2}$, we have $T Q_0 = \bigl(0 + \tfrac{5}{4},\; \tfrac{3}{2} + \tfrac{5}{4}\bigr) = \bigl(\tfrac{5}{4},\; \tfrac{11}{4}\bigr)$, so
$$\Delta_0 = T Q_0 - Q_0 = \left(-\frac{5}{4},\; \frac{3}{4}\right), \qquad Q^* - Q_0 = \left(-1,\; 1\right).$$
Therefore $a_0 = 1$, $b_0 = \tfrac{5}{4}$, $u_0 = \tfrac{3}{4}$, and
$$V_0 = a_0 + \frac{b_0}{1 - \gamma} = 1 + \frac{5/4}{1/2} = \frac{7}{2}.$$
Checking Lemma 3:
- (1) $Q_0 - Q^* = (1, -1) \le \frac{5}{2}\mathbf{1} = \frac{b_0}{1 - \gamma}\mathbf{1}$.
- (2) $\|Q_0 - Q^*\|_\infty = 1 \le \max(1, \tfrac{5}{2}) = \tfrac{5}{2} \le \tfrac{7}{2} = V_0$.
- (3) $u_0 = \tfrac{3}{4} \le a_0 + \frac{\gamma}{1 - \gamma} b_0 = 1 + \tfrac{5}{4} = \tfrac{9}{4}$, and $b_0 + u_0 = 2 \le \tfrac{7}{2} = V_0$.
- (4) $V_0 = \tfrac{7}{2} \le \frac{2}{1 - \gamma}\|Q_0 - Q^*\|_\infty = 4 \cdot 1 = 4$.

**3.** For deterministic $\pi_k$ and $\mu_k(a_{\pi_k}) = \tfrac{7}{8}$, $\mu_k(\text{other}) = \tfrac{1}{8}$, the $\ell_1$ mismatch is $d_k = 2(1 - \tfrac{7}{8}) = \tfrac{1}{4}$ at every step.
- **Step $k = 0 \to 1$:** $\pi_0 = a_1$, $\mu_0 = (\tfrac{7}{8}, \tfrac{1}{8})$, $\frac{\lambda \gamma}{1 - \lambda \gamma} = 1$. Thus
  $$\bar\Delta_0 = \frac{7}{8}\left(-\frac{5}{4}\right) + \frac{1}{8}\left(\frac{3}{4}\right) = -1, \qquad w_0 = \Delta_0 + (-1)\mathbf{1} = \left(-\frac{9}{4},\; -\frac{1}{4}\right),$$
  $$Q_1 = Q_0 + w_0 = \left(\frac{1}{4},\; \frac{7}{4}\right).$$
  Notice $\|Q_1 - Q^*\|_\infty = \tfrac{5}{4} > 1 = \|Q_0 - Q^*\|_\infty$ (the $\ell_\infty$ error still **increases** by $25\%$!). Now $\pi_1 = a_2$, $T Q_1 = (\tfrac{7}{8}, \tfrac{19}{8})$, $\Delta_1 = (\tfrac{5}{8}, \tfrac{5}{8}) \ge 0$, so $a_1 = \tfrac{5}{4}$, $b_1 = 0$, $u_1 = \tfrac{5}{8}$, and $V_1 = \tfrac{5}{4}$.
  - Lemma 4: $a_1 = \tfrac{5}{4} \le \tfrac{1}{2}(1) + 1(\tfrac{5}{4}) = \tfrac{7}{4}$.
  - Lemma 5: $b_1 = 0 \le 0 + \frac{1 \cdot (1/2) \cdot (1/4)}{2(1/2)} \cdot \tfrac{7}{2} = \tfrac{7}{16}$.
  - Theorem 1: $V_1 = \tfrac{5}{4} = 1.25 \le \theta V_0 = \tfrac{3}{4} \cdot \tfrac{7}{2} = \tfrac{21}{8} = 2.625$.
- **Step $k = 1 \to 2$:** $\pi_1 = a_2$, $\mu_1 = (\tfrac{1}{8}, \tfrac{7}{8})$, $\bar\Delta_1 = \tfrac{5}{8}$, $w_1 = (\tfrac{5}{4}, \tfrac{5}{4})$, so
  $$Q_2 = Q_1 + w_1 = \left(\frac{3}{2},\; 3\right) = Q^*, \qquad \|Q_2 - Q^*\|_\infty = V_2 = 0.$$
  Notice that even though $\mu_k$ never becomes greedy ($d_k \equiv \tfrac{1}{4}$ forever), $Q_k = Q^*$ is an exact fixed point because $\Delta_k = 0 \implies w_k = 0$ for every behavior policy.

**4.** At $k = 0$, $\pi_0 = a_1$ and $Q_1 = (\tfrac{1}{4}, \tfrac{7}{4})$, so $T^{\pi_0} Q_1 = (0 + \tfrac{1}{8},\; \tfrac{3}{2} + \tfrac{1}{8}) = (\tfrac{1}{8}, \tfrac{13}{8})$, giving
$$T^{\pi_0} Q_1 - Q_1 = \left(-\frac{1}{8},\; -\frac{1}{8}\right).$$
Meanwhile $\bar w_0 = \tfrac{7}{8}(-\tfrac{9}{4}) + \tfrac{1}{8}(-\tfrac{1}{4}) = -2$, so
$$\gamma(P^{\pi_0} - \lambda P^{\mu_0}) w_0 = \frac{1}{2}\bigl(w_0(a_1) - \bar w_0\bigr)\mathbf{1} = \frac{1}{2}\left(-\frac{9}{4} + 2\right)\mathbf{1} = \left(-\frac{1}{8},\; -\frac{1}{8}\right),$$
confirming Lemma 5 Step 1 with exact equality. Here the off-policy mismatch ($\mu_0(a_2) = \tfrac{1}{8} > 0$) genuinely injects a negative residual $-\tfrac{1}{8}$ into $T^{\pi_0} Q_1 - Q_1$ (at $\epsilon = 0$ we had $T^{\pi_0} Q_1 - Q_1 = 0$), which Lemma 5 bounds by $\frac{\lambda \gamma d_0}{2(1 - \lambda \gamma)} V_0 = \tfrac{7}{16}$. Because greedy improvement switches from $a_1$ to $a_2$, $T Q_1 \ge T^{\pi_0} Q_1$ lifts $\Delta_1$ to $(\tfrac{5}{8}, \tfrac{5}{8})$, making $b_1 = 0$.

**5.** With $\gamma = \tfrac{1}{2}$, $\lambda = \tfrac{3}{4}$, and $\epsilon = \tfrac{1}{4}$, we have $\frac{\lambda \gamma}{1 - \lambda \gamma} = \frac{3/8}{5/8} = \tfrac{3}{5}$, Theorem 1's critical threshold is $\epsilon_{\mathrm{crit}} = \frac{2(1/4)(5/8)}{3/8} = \tfrac{5}{6} > \tfrac{1}{4}$, and the guaranteed contraction rate is
$$\theta = \frac{1}{2} + \frac{(3/4)(1/2)(1/4)}{2(1/2)(5/8)} = \frac{1}{2} + \frac{3}{20} = \frac{13}{20} = 0.65.$$
Starting from $Q_0 = (\tfrac{5}{2}, 2)$ ($V_0 = \tfrac{7}{2}$):
- **$k = 0 \to 1$:** $\bar\Delta_0 = -1$, $w_0 = \Delta_0 + \tfrac{3}{5}(-1)\mathbf{1} = (-\tfrac{37}{20}, \tfrac{3}{20})$, so $Q_1 = (\tfrac{13}{20}, \tfrac{43}{20})$, $\|Q_1 - Q^*\|_\infty = V_1 = \tfrac{17}{20} = 0.85 \le 0.65 \cdot 3.5 = 2.275$.
- **$k = 1 \to 2$:** $\pi_1 = a_2$, $\Delta_1 = (\tfrac{17}{40}, \tfrac{17}{40})$, $w_1 = \tfrac{8}{5} \Delta_1 = (\tfrac{17}{25}, \tfrac{17}{25})$, so $Q_2 = (\tfrac{133}{100}, \tfrac{283}{100})$ and $\|Q_2 - Q^*\|_\infty = V_2 = \tfrac{17}{100} = 0.17$.
- **$k = 2 \to 3$:** $Q_3 = (\tfrac{733}{500}, \tfrac{1483}{500})$ and $\|Q_3 - Q^*\|_\infty = V_3 = \tfrac{17}{500} = 0.034$.

For all $k \ge 1$, $V_{k+1} = \tfrac{1}{5} V_k$, strictly faster than the universal guarantee $\theta = \tfrac{13}{20} = 0.65$.
