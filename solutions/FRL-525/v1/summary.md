# Can exact truthfulness coexist with low regret under noisy rewards?

**No.** Even when the learner knows the true reward parameter $\theta^*$ exactly and rewards are observed under pure Gaussian noise, **no** mechanism for $K = 2$ strategic arms can make honest reporting an exact Nash equilibrium uniformly across admissible contexts and positive-variance $\nu$-sub-Gaussian noise laws without suffering **linear expected regret**.

Specifically, for $K = 2$, any dimension $d \ge 1$, any gap $\Delta \in (0, 1)$, any sub-Gaussian parameter $\nu > 0$, and any unit-norm $\theta^*$ (more generally any $\|\theta^*\|_2 > \Delta$ with $M' := \min(1, \|\theta^*\|_2)$), every measurable randomized mechanism $M_T$—including mechanisms with arbitrarily correlated internal random seeds—that makes truthful reporting $\sigma^\star$ an exact Nash equilibrium over all admissible deterministic context sequences and i.i.d. positive-variance centered $\nu$-sub-Gaussian noise laws must incur linear truthful-equilibrium regret already under pure Gaussian noise $\mathcal{N}(0, \nu^2 / 4)$:
$$\sup_{\mathbf{x}^* \text{ admissible}} R_T\!\left(M_T, \sigma^\star; \mathbf{x}^*, \mathcal{N}(0, \nu^2/4)\right) \ge \frac{\Delta(1 - \Delta)}{2(1 + \Delta)}\, T,$$
with an explicit single admissible context sequence attaining at least $\frac{\Delta(1 - \Delta)}{2(3 + \Delta)}\, T$. Since $\sigma^\star \in \operatorname{NE}(M_T)$, worst-equilibrium regret is at least truthful-equilibrium regret, ruling out $o(T)$ regret for every mechanism family $(M_T)_{T \ge 1}$.

## Why exact truthfulness under unknown noise collapses all reports

The proof proceeds in two completely general phases after reducing any correlated-seed randomized mechanism to a realization-equivalent behavioral mechanism via Kuhn's theorem:

1. **Exact backward report-collapse (Theorem 1):** Using a countable rational family of 3-point discrete distributions convolved with $G_\sigma = \mathcal{N}(0, \nu^2 / 4)$ (all valid centered, positive-variance, $\nu$-sub-Gaussian laws), we show that any bounded Gaussian-convolved function whose expectation vanishes under all such 3-point perturbations on an open shift box must vanish identically (by polynomial coefficient extraction, a total-variation tail limit, binomial telescoping, and 1D power-series analyticity). Running backward induction from round $T$ down to round $1$, the exact incentive-compatibility sandwich for Arm 1 and Arm 2 produces pointwise envelope identities on the open non-tie regions $\mathcal{R}_+$ and $\mathcal{R}_-$. Because $K = 2$ is constant-sum ($U_1 + U_2 = T$), Arm 1 maximizes $U_1$ while Arm 2 minimizes $U_1$; combining their opposite-sign 2-point monotonicity limits with a two-player rectangular box identity forces both cross-effects to vanish, eliminating all report dependence within $\mathcal{R}_+$ and $\mathcal{R}_-$. Unilateral jumps through admissible ties $(\mu, \mu)$ glue the two regions together. At round $1$, truthful utility equals a fixed-report utility almost everywhere under $\mathcal{N}(0, \nu^2 / 4)$—the mechanism is **effectively report-blind**.
2. **Jittered zigzag non-transitive bandit dice (Theorem 2):** A report-blind learner receives only bandit feedback $r_t = \mu^*_{t, i_t} + \xi_t$. We build two i.i.d. continuous context processes supported strictly inside $\mathcal{R}^T$ whose one-round marginal distributions for Arm 1 and Arm 2 are **identical** across both arms and both processes—making every fixed-report transcript distribution identical under both processes—yet Arm 1 strictly beats Arm 2 with probability $s/(r+s) > 1/2$ under Process 1 and only $r/(r+s) < 1/2$ under Process 2 for any rational $r/s \in (\Delta, 1)$. Any report-blind learner must therefore suffer linear regret on at least one of the two processes.

## Explicit linear regret constants ($\|\theta^*\|_2 = 1$, $K = 2$)

| Gap $\Delta$ | Certified single-instance lower bound $\frac{\Delta(1-\Delta)}{2(3+\Delta)}\, T$ | Certified sharp supremum lower bound $\frac{\Delta(1-\Delta)}{2(1+\Delta)}\, T$ | Worst-case regret at $T = 10{,}000$ (sharp) |
| --- | --- | --- | --- |
| $0.10$ | $\frac{9}{620}\, T \approx 0.0145\, T$ | $\frac{9}{220}\, T \approx 0.0409\, T$ | $\ge 409.1$ |
| $0.25$ | $\frac{3}{104}\, T \approx 0.0288\, T$ | $\frac{3}{40}\, T = 0.0750\, T$ | $\ge 750.0$ |
| $0.50$ | $\frac{1}{28}\, T \approx 0.0357\, T$ | $\frac{1}{12}\, T \approx 0.0833\, T$ | $\ge 833.3$ |
| $0.75$ | $\frac{1}{40}\, T = 0.0250\, T$ | $\frac{3}{56}\, T \approx 0.0536\, T$ | $\ge 535.7$ |

The sharp constant peaks at $\Delta = \sqrt{2} - 1 \approx 0.4142$, yielding $\frac{3 - 2\sqrt{2}}{2}\, T \approx 0.0858\, T$.

Every hypothesis in FRL-525 plays a sharp structural role: removing noise ($\nu = 0$) admits exact truthfulness with regret $\le K + 1$; relaxing exact equilibrium to approximate equilibrium permits the sublinear regret bounds of GGTM, OptGTM, and COBRA; fixing a single known Gaussian noise law breaks the 3-point sub-Gaussian test family; and $K = 2$ supplies the constant-sum duality driving the two-player box squeeze.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
