# How quickly does cross-entropy TD approach zero successor probabilities?

**Sharp four-regime asymptotic rates with a sharp crossover at $b = 2/3$.** For every fixed finite tabular MDP, policy $\pi$, discount $\gamma \in (0, 1)$, deterministic finite initial logits $\phi_0$, and power-law step size $\alpha_k = c(k+1)^{-b}$ with $c > 0$ and $b \in (1/2, 1)$, the last-iterate expected squared probability error $R_k = \mathbb{E}[\sum_{x,a}\|\mu_k(\cdot \mid x, a) - \mu_\gamma^\pi(\cdot \mid x, a)\|_2^2]$ of synchronous sampled cross-entropy TD falls into exactly **four exhaustive, mutually exclusive regimes**, governed by two $\gamma$-independent graph predicates:

- **Boundary condition $(\mathrm{Z})$:** some state $z$ is unreachable in $\ge 1$ steps from some state-action pair $r = (x, a)$, i.e., $\mu_\gamma^\pi(z \mid r) = 0$.
- **Backup-variance condition $(\mathrm{V})$:** the sampled target backup $(1-\gamma)e_{X'} + \gamma e_Y$ at $\mu_\gamma^\pi$ has nonzero covariance for at least one row $r$ (equivalently, it is *not* true that from every $r$, $X_1$ is deterministic and $X_t$ is constant for all $t \ge 2$).

| Regime | Predicates | Sharp asymptotic order of $R_k$ | Dominant mechanism |
| --- | --- | --- | --- |
| **1. Single-state** | $\neg(\mathrm{Z}) \wedge \neg(\mathrm{V})$ (iff $\|X\| = 1$) | $R_k = 0$ identically for all $k \ge 0$ | Simplex is a singleton |
| **2. Strictly interior** | $\neg(\mathrm{Z}) \wedge (\mathrm{V})$ | $\Theta(k^{-b})$ for all $b \in (1/2, 1)$ | Sampled backup variance |
| **3. Boundary, deterministic backup** | $(\mathrm{Z}) \wedge \neg(\mathrm{V})$ | $\Theta(k^{-2(1-b)})$ for all $b \in (1/2, 1)$ | Softmax boundary logit damping |
| **4. Mixed boundary & noisy backup** | $(\mathrm{Z}) \wedge (\mathrm{V})$ | $\Theta\!\big(k^{-\min(b,\, 2(1-b))}\big)$ | **Crossover at $b = 2/3$**: $\Theta(k^{-b})$ for $b \in (1/2, 2/3)$, $\Theta(k^{-2/3})$ at $b = 2/3$, $\Theta(k^{-2(1-b)})$ for $b \in (2/3, 1)$ |

**Universal zero-entry boundary rate.** Whenever $(\mathrm{Z})$ holds (Regimes 3 and 4), the zero-entry squared error $R_k^{(Z)} = \mathbb{E}[\sum_r \sum_{z : \mu^*(z \mid r) = 0} \mu_k(z \mid r)^2]$—and likewise the zero-entry squared error of *every individual row* $r$ possessing a zero target—decays at the exact rate
$$
R_k^{(Z)} = \Theta\!\big(k^{-2(1-b)}\big) \qquad \text{for every } b \in (1/2, 1),
$$
regardless of whether backup variance $(\mathrm{V})$ is present.

---

## Why the two exponents compete and cross at $b = 2/3$

Two fundamentally opposing forces act on the softmax logit recursion $\phi_{k+1}(r) = \phi_k(r) + \alpha_k[(1-\gamma)e_{X'} + \gamma e_Y - \mu_k(\cdot \mid r)]$:

1. **Softmax logit damping at zero targets ($k^{-2(1-b)}$).** Because unreachable targets never appear as $X'$, the shifted zero-entry logits satisfy an exact pathwise cancellation of positive-support noise and decay at a speed proportional to the current zero probability $\epsilon_k(r)$ itself. That yields a quadratic ODE $\dot{\epsilon} \asymp -\epsilon^2$ in cumulative step-size time $\Gamma_k = \sum_{j=0}^{k-1} \alpha_j \asymp k^{1-b}$, forcing $\epsilon_k(r) \asymp \Gamma_k^{-1} \asymp k^{-(1-b)}$ and squared error $\Theta(k^{-2(1-b)})$. Larger $b$ shrinks $\Gamma_k$ and *slows* boundary decay toward $k^0$.
2. **Sampled backup variance on interior supports ($k^{-b}$).** Whenever $(\mathrm{V})$ holds, the sampled categorical draws inject $\Theta(1)$ conditional variance into the positive-support logits, where the softmax Jacobian is uniformly nondegenerate. Standard stochastic-approximation fluctuation scaling then produces squared error $\Theta(\alpha_k) = \Theta(k^{-b})$. Larger $b$ shrinks $\alpha_k$ and *accelerates* variance decay toward $k^{-1}$.

Equating the two competing exponents $b = 2(1-b)$ yields the unique optimal step-size exponent **$b = 2/3$** in Regime 4, attaining the minimax power-law rate **$R_k = \Theta(k^{-2/3})$**—strictly slower than the classical $\Theta(k^{-1})$ parametric rate achievable without simplex-boundary damping.

## Explaining Thakoor et al.'s empirical observation at $c = 0.75, b = 0.6$

In [Appendix C.1, Figure 9 of Thakoor et al. (2022)](https://arxiv.org/pdf/2206.08736v1#page=27), the authors use $\alpha_k = 0.75(k+1)^{-0.6}$ and report strikingly slow convergence of zero successor probabilities. Our classification explains both facets of this behavior:

- In deterministic-backup environments with unreachable states (Regime 3, such as an absorbing chain or short deterministic feeder), there is no asymptotic variance floor and total error is locked at $R_k = \Theta(k^{-0.8})$ for $b = 0.6$.
- In mixed environments (Regime 4), even though $k^{-0.8}$ asymptotically beats $k^{-0.6}$ at $b = 0.6$, a heuristic mean-field/Lyapunov leading-constant analysis predicts $R_k \approx \|B\|_F^2 / \Gamma_k^2 + \alpha_k \operatorname{tr}(V)$ with boundary prefactor $\|B\|_F^2 = \|(I - \gamma Q)^{-1} D\|_F^2 = \Theta((1-\gamma)^{-2})$. At large discounts $\gamma$, this $(1-\gamma)^{-2}$-inflated boundary bias dominates $R_k$ over vast finite horizons (e.g., $k \lesssim 10^{14}$ at $\gamma = 0.9$ on a 3-state chain; see [exercise.md](exercise.md)).

---

## Verification and Scope

- **Machine-checked proof:** [Solution.lean](Solution.lean) (8,803 lines, Lean 4.24.0, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only) formally verifies all four regimes, the structural classification, super-polynomial high-probability localization, and the rowwise and aggregate zero-entry rate $\Theta(k^{-2(1-b)})$. See [review/scope.md](review/scope.md) for the line-by-line correspondence audit and independent replay confirmation.
- **Written manuscript & exercises:** [manuscript.md](manuscript.md) gives the full self-contained proof (explicitly separating formally verified $\Theta(\cdot)$ rates from the heuristic leading-constant formula); [exercise.md](exercise.md) works out concrete Regime 2, 3, and 4 chains and the $b = 0.6, 2/3, 0.8$ crossover.
- **Literature & priority:** [review/literature.md](review/literature.md) documents our search through 2026-12-23 across Thakoor et al. (2022), Mei et al. (2020), Kastner et al. (2025), Rowland et al. (2018, 2024), Bellemare–Dabney–Rowland (2023), and Farebrother et al. (2024, 2025). No matching resolution was located; human technical review and independent priority confirmation remain pending. These results govern the unmodified tabular softmax CETD recursion and do not directly bound function-approximation, preconditioned, or learned-policy variants.
