# Can one fixed-budget learner attain the best error exponent on every thresholding instance?

**No.** For every number of arms $K \ge 2$, no single consistent fixed-budget learner can attain the pointwise supremum error exponent across all unit-variance Gaussian thresholding instances $\mu \in (\mathbb{R}\setminus\{0\})^K$.

We establish two exact results that resolve FRL-348 quantitatively for every $K \ge 2$:

1. **Exact pointwise supremum over consistent learners (Theorem 1).** At every admissible instance $\mu \in (\mathbb{R}\setminus\{0\})^K$,
   $$\sup_{A \text{ consistent}} \Gamma_A(\mu) = \frac{1}{2}\min_{1 \le i \le K} \mu_i^2.$$
   Every consistent family is bounded above by $\frac{1}{2}\min_i \mu_i^2$ via a single-arm sign-flip change of measure, and for each sign vector $s \in \{-1, +1\}^K$, an explicit deterministic consistent family $A^{(s)}$ attains $\frac{1}{2}\min_i \mu_i^2$ simultaneously on the entire orthant $\{\mu : \operatorname{sgn}(\mu) = s\}$. In particular, on every instance with $K \ge 2$, adaptive consistent learners can strictly beat the static oracle exponent $\Gamma_{\mathrm{sp}}(\mu) = (2\sum_{i=1}^K \mu_i^{-2})^{-1}$—by a full factor of $K$ on equal-magnitude instances.

2. **Uniform hypercube minimax ceiling (Theorem 2).** For every adaptive, possibly randomized policy $A_T$ at any budget $T \ge K$—without even assuming consistency—the average error probability over the $2^K$ vertices of the hypercube $\{-1, +1\}^K$ satisfies
   $$\frac{1}{2^K}\sum_{s \in \{-1,+1\}^K} p_{A_T}(s) \ge 2^{-K}\exp\!\left(-\frac{2K}{(K+1)^2} T - 3\sqrt{T} - 2\right).$$
   By pigeonhole over the finite hypercube, every policy family $A = (A_T)_{T \ge K}$ has at least one vertex $s^\star \in \{-1, +1\}^K$ where
   $$\Gamma_A(s^\star) \le \frac{2K}{(K+1)^2}.$$

Since $\sup_{B \text{ consistent}} \Gamma_B(s^\star) = \frac{1}{2}$ on $\{-1, +1\}^K$ and
$$\frac{1}{2} - \frac{2K}{(K+1)^2} = \frac{(K-1)^2}{2(K+1)^2} > 0 \qquad (\forall K \ge 2),$$
every consistent family falls strictly short of the pointwise supremum at some vertex of $\{-1, +1\}^K$ (and by rescaling, at every positive signal scale $c > 0$).

## Why adaptivity can beat the static oracle locally but not everywhere

To see why $\frac{1}{2}\min_i \mu_i^2$ is achievable on one orthant at a time, fix a target sign vector $s \in \{-1, +1\}^K$. The deterministic learner $A^{(s)}$ scans arms $1, \dots, K-1$ sequentially during the main phase of budget $B_T = T - K\lfloor\sqrt{T}\rfloor$, pulling arm $i$ until its signed cumulative reward $s_i Y_i$ crosses the sublinear threshold $\Delta_T = T^{3/4}$, and then spends the remaining budget on arm $K$ (reserving $\lfloor\sqrt{T}\rfloor$ pulls per uncertified arm in a brief safeguard phase to guarantee global consistency across all $2^K$ orthants). When $\operatorname{sgn}(\mu) = s$, each arm $1, \dots, K-1$ certifies in $O(T^{3/4}/|\mu_i|) = o(T)$ pulls, leaving essentially the entire budget $T - o(T)$ to eliminate any rare slow-arm deviation—so the only way to err is for the total signed drift across the active arms to lag behind $T^{3/4}$ across roughly $T$ pulls, an event of probability $\exp(-\frac{1}{2}(\min_i \mu_i^2) T + o(T))$.

Why can no single learner replicate this exponent $\frac{1}{2}$ on every vertex of $\{-1, +1\}^K$? Under a uniform prior over $\{-1, +1\}^K$, the likelihood ratio under $\mathbb{P}_0$ yields an average error lower bounded by $2^{-K} e^{-T/2}\,\mathbb{E}_0[\exp(\sum_{i \neq J} Y_i(T) - |Y_J(T)|)]$ for **any** random arm $J$ chosen adaptively after the first $t_1 = \lfloor \frac{K}{K+1} T \rfloor$ rounds. Selecting $J$ to be the arm pulled *least* during the first $t_1$ rounds forces $n_J^{(1)} \le t_1 / K \le T/(K+1)$. Under a two-phase tilted Gaussian law $\mathbb{Q}$ with drift $+\alpha$ on every pull in Phase 1 (where $\alpha = \frac{K-1}{K+1}$) and drift $-\alpha$ solely on arm $J$ in Phase 2, the learner cannot prevent $Y_J(T)$ from drifting near zero while all other arms accumulate strong positive sums: whether $J$ is pulled rarely or heavily in Phase 2, the deterministic drift balance forces $\mathbb{E}_{\mathbb{Q}}[R] \ge \frac{1}{2}\alpha^2 T - 3\sqrt{T} - 2$. Changing measure and applying Jensen's inequality leaves an unavoidable error exponent ceiling of $\frac{1}{2} - \frac{1}{2}\alpha^2 = \frac{2K}{(K+1)^2} < \frac{1}{2}$.

## Exact Separation on the Hypercube $\{-1, +1\}^K$

For every $K \ge 2$, the static oracle exponent $\Gamma_{\mathrm{sp}}(s) = \frac{1}{2K}$, the uniform hypercube minimax ceiling $\frac{2K}{(K+1)^2}$, and the consistent pointwise supremum $\frac{1}{2}$ are strictly ordered:

| Arms $K$ | Static oracle $\Gamma_{\mathrm{sp}}(s) = \frac{1}{2K}$ | Hypercube ceiling $\frac{2K}{(K+1)^2}$ | Pointwise supremum $\frac{1}{2}$ | Strict shortfall $\frac{(K-1)^2}{2(K+1)^2}$ |
| --- | --- | --- | --- | --- |
| $2$ | $1/4 = 0.2500$ | $4/9 \approx 0.4444$ | $1/2 = 0.5000$ | $1/18 \approx 0.0556$ |
| $3$ | $1/6 \approx 0.1667$ | $3/8 = 0.3750$ | $1/2 = 0.5000$ | $1/8 = 0.1250$ |
| $4$ | $1/8 = 0.1250$ | $8/25 = 0.3200$ | $1/2 = 0.5000$ | $9/50 = 0.1800$ |
| $5$ | $1/10 = 0.1000$ | $5/18 \approx 0.2778$ | $1/2 = 0.5000$ | $2/9 \approx 0.2222$ |
| $10$ | $1/20 = 0.0500$ | $20/121 \approx 0.1653$ | $1/2 = 0.5000$ | $81/242 \approx 0.3347$ |

Notably, on $\{-1, +1\}^K$ the ceiling $\frac{2K}{(K+1)^2}$ lies strictly *above* the static oracle rate $\frac{1}{2K}$ (highlighting how adaptive thresholding genuinely surpasses static proportions on symmetric instances) yet strictly *below* the pointwise supremum $\frac{1}{2}$ (which is why Degenne's local hyperplane theorem alone could not resolve FRL-348, and why a global two-phase hypercube obstruction is essential).

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
