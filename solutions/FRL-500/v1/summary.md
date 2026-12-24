# When does offline forward-KL learning leave the fast-rate regime?

**Rate: $\mathcal{R}_n(S, A, \eta, C) = \widetilde{\Theta}\!\left(\min\!\left\{1,\; \sqrt{\frac{C S A}{n}},\; \frac{\eta S A C^2}{n}\right\}\right)$ uniformly across all $S \ge 1$, $A \ge 3$, $n \ge 1$, $\eta \ge 4$, and $C \ge 4$.** Offline forward-KL learning leaves the fast $1/n$ regime at **exactly** $n \asymp \eta^2 C^3 S A$, transitions smoothly into the slow $1/\sqrt{n}$ rate across $C S A \lesssim n \lesssim \eta^2 C^3 S A$, and saturates at constant order $\widetilde{\Theta}(1)$ for $1 \le n \lesssim C S A$.

Specifically, for every admissible tuple $(S, A, n, \eta, C)$, letting $M := \min\{1, \sqrt{CSA/n}, \eta SAC^2/n\}$ and $L_m := \log(8\lfloor(A-1)/2\rfloor) < \log(e n S A \eta C)$,
$$
\frac{1}{2{,}211{,}840\, L_m^2}\, M
\;\le\;
\mathcal{R}_n(S, A, \eta, C)
\;\le\;
\min\!\left\{1,\; \sqrt{\frac{C S A}{2(n+1)}},\; \frac{\eta S A C^2}{8(n+1)}\right\}
\;\le\;
M.
$$

## Three complete regimes

Because $\eta \ge 4$ and $C \ge 4$, we always have $C S A < \eta^2 C^3 S A$. No fourth intermediate regime exists anywhere between the two thresholds:

| Sample-size regime | Condition on $n$ | Sharp minimax order $\mathcal{R}_n(S, A, \eta, C)$ | Optimal behavior |
| --- | --- | --- | --- |
| **Saturation** | $1 \le n \le C S A$ | $\widetilde{\Theta}(1)$ | Outputting the reference policy $\hat\pi = b$ already achieves risk $\le 1$. |
| **Slow rate** | $C S A \le n \le \eta^2 C^3 S A$ | $\widetilde{\Theta}\!\left(\sqrt{\dfrac{C S A}{n}}\right)$ | Regularization is too weak to beat the unregularized coverage-weighted $1/\sqrt{n}$ frontier. |
| **Fast rate** | $n \ge \eta^2 C^3 S A$ | $\widetilde{\Theta}\!\left(\dfrac{\eta S A C^2}{n}\right)$ | Forward-KL curvature turns reward MSE into a fast $1/n$ rate, paying the unavoidable quadratic coverage cost $C^2$. |

## Why the crossover sits at $\eta^2 C^3 S A$

Under **reverse KL** ($\mathrm{KL}(\pi \| b)$), the fast rate scales linearly in coverage ($\eta S A C / n$), so equating $\eta S A C / n$ with $\sqrt{C S A / n}$ puts the fast-to-slow crossover at $n \asymp \eta^2 C S A$. Under **forward KL** ($\mathrm{KL}(b \| \pi)$), Erol and Guo (Dec 2026) showed that the fast rate pays a **quadratic** coverage price $\eta S A C^2 / n$ when $n \ge \eta^2 S \lfloor (A-1)/2 \rfloor C^3$. Equating $\eta S A C^2 / n$ with the slow rate $\sqrt{C S A / n}$ yields the shifted cubic-in-coverage threshold
$$
n \asymp \eta^2 C^3 S A.
$$
Earlier coordinate-wise Assouad lower bounds broke down below this threshold because decoupling the action pairs drops the global simplex constraint $\sum_a \hat\pi(a \mid s) = 1$, allowing an unconstrained comparator to shrink active-pair mass to its harmonic mean and collapse the apparent separation. Enforcing the simplex constraint globally via a Bayes-posterior reduction, dual monotonicity of the forward-KL water-filling value, and an exact Bregman gap bound shows that the true separation remains linear in the reward gap $\Delta$ throughout the entire slow regime—including the subtle intermediate window $\frac{1}{\eta C} \ll \Delta \ll \frac{1}{\eta}$ where forward-KL curvature might have been suspected to interfere.

On the upper-bound side, a single log-free plug-in policy—Laplace-smoothed empirical rewards plugged into coverage-capped forward-KL water-filling, falling back to $\hat\pi = b$ below $n + 1 \le \frac{1}{2} C S A$—simultaneously attains both $\sqrt{CSA / (2(n+1))}$ and $\eta SAC^2 / (8(n+1))$ with no logarithmic losses. Conversely, a birthday-paradox high-count subsampling effect at $n \asymp C A$ shows that a $\mathrm{polylog}(A)$ factor in the lower bound is structurally real when $\eta$ is huge.

[Lean checks](review/scope.md) both the upper and lower bounds end-to-end on the exact minimax risk definition in [FRL-500 v1](statement.md) across all $S \ge 1, A \ge 3, n \ge 1, \eta \ge 4, C \ge 4$. The [literature audit](review/literature.md) documents the relation to Zhao, Ji, Zhao, and Gu (May/Nov 2026) and Erol and Guo (Dec 2026). The [written proof](manuscript.md) gives the self-contained derivation, and the [worked exercise](exercise.md) illustrates the three-action water-filling failure of decoupled Assouad and the cubic-$C$ shift of the crossover.
