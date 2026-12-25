# What is the optimal instance-dependent sample complexity for finding an ε-approximate Nash equilibrium in general noisy two-player zero-sum matrix games?

FRL-832 · Revision 1 · Open question · Adapted from the formulation of Jun 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-832.html)

Learning theory › Instance-dependent zero-sum matrix-game sample complexity · Noisy adaptive entry queries on general n × m two-player zero-sum matrices · Instance complexity (H_1(A, ε), H_2(A, ε)) and uncoupled no-regret optimality

Two worst-case no-regret learners find an ε-approximate Nash equilibrium of an n × m noisy zero-sum matrix game in Õ((n + m) log(1/δ) / ε^2) queries, ignoring game structure. While strict pure-strategy equilibria and unique-equilibrium n × 2 games admit sharp gap-based bounds, the general instance-dependent complexity functional (H_1(A, ε), H_2(A, ε))—including non-unique and degenerate games—and whether uncoupled no-regret learners can match it remain open.

## Formulation

Let A in ℝ^{n × m} be an unknown two-player zero-sum payoff matrix. In each round t, a learner adaptively queries an entry (i_t, j_t) in [n] × [m] and observes Y_t = A_{i_t, j_t} + η_t with zero-mean 1-subgaussian noise η_t. Given positive ε and δ in (0, 1), an (ε, δ)-PAC algorithm stops at random time τ and outputs (x̂, ŷ) in Δ_n × Δ_m satisfying max_{x in Δ_n} ⟨x, A ŷ⟩ − ε ≤ ⟨x̂, A ŷ⟩ ≤ min_{y in Δ_m} ⟨x̂, A y⟩ + ε with probability at least 1 − δ. Distinct from exact equilibrium support identification for unique equilibria, approximate equilibrium identification remains well-posed even when A has multiple or degenerate equilibria.

$$
\inf_{\mathcal{A}\text{ is }(\varepsilon,\delta)\text{-PAC}}\mathbb{E}_A[\tau_{\mathcal{A}}]=\widetilde{\Theta}\Bigl(H_1(A,\varepsilon)\log\frac{1}{\delta}+H_2(A,\varepsilon)\Bigr),\quad A\in\mathbb{R}^{n\times m}.
$$

Characterize the instance-dependent complexity functionals H_1(A, ε) and H_2(A, ε) governing optimal (ε, δ)-PAC Nash equilibrium identification for arbitrary n × m zero-sum matrices—capturing support size k, interior submatrix conditioning, non-support gaps, and non-unique or degenerate equilibria—and determine whether uncoupled no-regret learners can close the √(n + m) suboptimality gap relative to centralized algorithms even on strict pure-strategy Nash instances.

## What the evidence establishes

- **Maiti et al. · Apr 2023** · [Theorems 7–8 and Section 4, pp. 8–10, p. 8](<https://proceedings.mlr.press/v206/maiti23a/maiti23a.pdf#page=8>) — Resolves n × 2 noisy zero-sum matrix games with a unique Nash equilibrium using the non-support gap Δ_g, establishing an Õ(1/ε^2 + n/Δ_g^2) upper bound and a matching Ω(1/Δ_g^2) lower bound for 3 × 2 games.
- **Maiti et al. · May 2024** · [Theorem 1, p. 3, p. 3](<https://proceedings.mlr.press/v238/maiti24a/maiti24a.pdf#page=3>) — Achieves near-optimal instance-dependent sample complexity Õ(H* log(1/δ)) for strict pure-strategy Nash equilibria (k = 1) via centralized median-of-means and MidSearch, removing earlier O(n m / Δ) burn-in terms.
- **Ito et al. · Jun 2025** · [Theorem 8 and Section 4.3, pp. 10–11, p. 10](<https://raw.githubusercontent.com/mlresearch/v291/main/assets/ito25a/ito25a.pdf#page=10>) — Proves uncoupled Tsallis-INF self-play under bandit feedback achieves instance-dependent external regret depending on support size and non-support gaps, yet remains suboptimal by a √(n + m) factor for strict-PSNE sample complexity.
- **Maiti · Jun 2025** · [Section 2, boxed Open Problem, p. 2, and Section 3, p. 4, p. 2](<https://raw.githubusercontent.com/mlresearch/v291/main/assets/maiti25b/maiti25b.pdf#page=2>) — Poses the general n × m instance-dependent characterization of (H_1(A, ε), H_2(A, ε)) for ε-approximate Nash equilibrium identification (including non-unique equilibria) and highlights the √(n + m) uncoupled-versus-centralized gap on p. 4.

Exact noiseless entry-query bounds, exact equilibrium support identification restricted to unique-equilibrium matrices, strict pure-strategy (k = 1) or n × 2 special cases, and worst-case Õ((n + m) log(1/δ) / ε^2) minimax bounds do not characterize (H_1(A, ε), H_2(A, ε)) for general noisy n × m games or close the uncoupled no-regret gap.

## Source

Arnab Maiti · [Open Problem: Optimal Instance-Dependent Sample Complexity for finding Nash Equilibrium in Two Player Zero-Sum Matrix games](<https://raw.githubusercontent.com/mlresearch/v291/main/assets/maiti25b/maiti25b.pdf#page=2>) · COLT 2025 · PMLR 291 · Section 2, boxed Open Problem, p. 2, and Section 3, p. 4.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-832) · [All questions](../../../README.md)
