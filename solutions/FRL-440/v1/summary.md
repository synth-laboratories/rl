# Can naive Q-learning converge with long traces and persistent exploration?

**Yes.** For every discount factor $\gamma \in (0, 1)$ and every trace coefficient $\lambda \in [0, 1]$—including uncut full-return traces at $\lambda = 1$ and the entire regime $\lambda \ge \frac{1 - \gamma}{2\gamma}$ where one-step $\ell_\infty$ contraction fails—the exact naive-$Q(\lambda)$ control iteration
$$Q_{k+1} = Q_k + (I - \lambda \gamma P^{\mu_k})^{-1}(T Q_k - Q_k)$$
converges geometrically to $Q^*$ on every finite discounted MDP, from every finite initial table $Q_0$, and for every admissible greedy tie-breaking and non-stationary behavior sequence $(\mu_k)_{k \ge 0}$ whose persistent $\ell_1$ mismatch $d_k = \max_s \sum_a |\mu_k(a \mid s) - \pi_k(a \mid s)|$ stays below an explicit positive threshold depending only on $(\gamma, \lambda)$.

Specifically, **every** tolerance $\epsilon \ge 0$ satisfying
$$\lambda \gamma \epsilon < 2(1 - \gamma)^2(1 - \lambda \gamma)$$
guarantees the geometric error bound
$$\|Q_k - Q^*\|_\infty \le \theta^k V_0 \le \frac{2}{1 - \gamma}\,\theta^k\,\|Q_0 - Q^*\|_\infty \xrightarrow{k \to \infty} 0, \qquad \theta := \gamma + \frac{\lambda \gamma \epsilon}{2(1 - \gamma)(1 - \lambda \gamma)} \in [\gamma, 1).$$
In particular, $\epsilon(\gamma, \lambda) := \frac{(1 - \gamma)^2(1 - \lambda \gamma)}{\gamma} > 0$—and even the **$\lambda$-independent** tolerance $\epsilon_0(\gamma) := \frac{(1 - \gamma)^3}{\gamma} > 0$—yields uniform contraction $\theta \le \frac{1 + \gamma}{2} < 1$ across all $\lambda \in [0, 1]$ simultaneously. The behavior sequence $(\mu_k)$ may change arbitrarily at every step, need never approach greediness, and the result holds identically for stochastic greedy policies as well as deterministic ones.

## Why one-step $\ell_\infty$ contraction fails, and why an asymmetric Lyapunov functional works

Earlier analyses of exact naive-$Q(\lambda)$ control (Harutyunyan et al., 2016, Theorem 2) bounded $\|Q_{k+1} - Q^*\|_\infty$ directly in one step and therefore hit a hard barrier at $\lambda < \frac{1 - \gamma}{2\gamma}$. That barrier is intrinsic to the symmetric $\ell_\infty$ norm: for every $\lambda > \frac{1 - \gamma}{2\gamma}$, even on a 1-state, 2-action MDP with **zero** off-policy mismatch ($d_0 = 0$), a single exact naive-$Q(\lambda)$ step can strictly increase $\|Q_k - Q^*\|_\infty$ by up to a factor of $\frac{\gamma(1 + \lambda)}{1 - \lambda \gamma} > 1$ whenever the initial greedy action differs from the optimal action.

The proof resolves this obstacle by replacing $\|Q_k - Q^*\|_\infty$ with the **asymmetric Lyapunov functional**
$$V_k := a_k + \frac{b_k}{1 - \gamma}, \qquad a_k := \max\!\bigl(0,\, \max_x (Q^*(x) - Q_k(x))\bigr), \qquad b_k := \max\!\bigl(0,\, \max_x (Q_k(x) - (T Q_k)(x))\bigr),$$
which tracks **undershoot** $a_k$ below $Q^*$ separately from the **negative Bellman residual** $b_k$ (which controls overshoot above $Q^*$ via $Q_k - Q^* \le \frac{b_k}{1 - \gamma}\mathbf{1}$). Two elementary one-step bounds then close the system:
1. **Undershoot bound (independent of $d_k$):** $a_{k+1} \le \gamma a_k + \frac{\lambda \gamma}{1 - \lambda \gamma} b_k$.
2. **Negative-residual bound (via the exact identity $T^{\pi_k} Q_{k+1} - Q_{k+1} = \gamma(P^{\pi_k} - \lambda P^{\mu_k}) w_k$):**
   $$b_{k+1} \le \frac{\gamma(1 - \lambda)}{1 - \lambda \gamma} b_k + \frac{\lambda \gamma d_k}{2(1 - \lambda \gamma)} V_k.$$

Combining $a_{k+1} + \frac{b_{k+1}}{1 - \gamma}$ triggers an exact algebraic cancellation:
$$\frac{\lambda \gamma}{1 - \lambda \gamma} + \frac{\gamma(1 - \lambda)}{(1 - \gamma)(1 - \lambda \gamma)} = \frac{\gamma}{1 - \gamma},$$
showing that $(1, \frac{1}{1 - \gamma})$ is an exact left Perron–Frobenius eigenvector of the coupled $2 \times 2$ comparison matrix and yielding $V_{k+1} \le \theta V_k$ in one line.

## Safe persistent-mismatch tolerances beyond the 2016 uniform control range

For every $(\gamma, \lambda)$ below, Harutyunyan et al. (2016, Theorem 2) requires $\lambda < \frac{1 - \gamma}{2\gamma}$ (which fails for every row with $\lambda \ge \frac{1 - \gamma}{2\gamma}$), whereas Theorem 1 and Corollary 1 certify geometric convergence at arbitrary persistent mismatch up to $\epsilon_{\mathrm{crit}} = \frac{2(1 - \gamma)^2(1 - \lambda \gamma)}{\lambda \gamma}$:

| Discount $\gamma$ | Trace $\lambda$ | 2016 limit $\frac{1 - \gamma}{2\gamma}$ | Critical threshold $\epsilon_{\mathrm{crit}}$ | Explicit $\epsilon(\gamma, \lambda)$ | $\lambda$-uniform $\epsilon_0(\gamma)$ | Guaranteed rate $\theta$ at $\epsilon(\gamma, \lambda)$ |
| --- | --- | --- | --- | --- | --- | --- |
| $0.5$ | $0.5$ | $0.5000$ | $1.5000$ | $0.3750$ | $0.2500$ | $0.6250$ |
| $0.5$ | $1.0$ | $0.5000$ | $0.5000$ | $0.2500$ | $0.2500$ | $0.7500$ |
| $0.8$ | $0.5$ | $0.1250$ | $0.1200$ | $0.0300$ | $0.0100$ | $0.8500$ |
| $0.8$ | $0.9$ | $0.1250$ | $0.0311$ | $0.0140$ | $0.0100$ | $0.8900$ |
| $0.8$ | $1.0$ | $0.1250$ | $0.0200$ | $0.0100$ | $0.0100$ | $0.9000$ |
| $0.9$ | $1.0$ | $0.0556$ | $0.0022$ | $0.0011$ | $0.0011$ | $0.9500$ |

This result complements the oscillating fixed-behavior example of Kozuno et al. (2021, Proposition 5) at $\lambda = 1$ (which uses large persistent mismatch) and recovers uniform $\gamma$-geometric convergence of exact $\lambda$-policy iteration at $\epsilon = 0$.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
