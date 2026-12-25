# Can a single dueling bandit algorithm achieve best-of-both-worlds regret for von Neumann or Copeland winners without a Condorcet winner?

FRL-629 · Revision 1 · Open question · Adapted from the formulation of 14 Feb 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-629.html)

Exploration › Dueling bandits · Cyclic preferences without Condorcet winner · Best-of-both-worlds regret

Best-of-both-worlds optimality in dueling bandits has been achieved when a Condorcet winner exists. When preferences are cyclic and evaluated against the von Neumann or Copeland winner, can one algorithm simultaneously achieve optimal stochastic logarithmic regret and square-root adversarial regret?

## Formulation

In a K-armed dueling bandit over T rounds, each round t specifies a skew-symmetric preference matrix P_t in [0, 1]^(K×K) with P_t(i, j) + P_t(j, i) = 1 (constant P_t = P in the stochastic regime, oblivious sequence in the adversarial regime). The learner queries a pair (x_t, y_t) in [K]² and observes a Bernoulli(P_t(x_t, y_t)) outcome. Let p^* in Δ_K be a von Neumann winner (minimax equilibrium of the average preference matrix P̄) with support S^* and positive gaps Δ_i = P̄(p^*, i) − 1/2 for i not in S^*, and define R_T^vN = (1/2) ∑_{t=1}^T (P̄(p^*, x_t) + P̄(p^*, y_t) − 1).

$$
R_T^{\mathrm{vN}} = O\!\left(\sum_{i \notin S^*} \frac{\log T}{\Delta_i}\right)\ \text{(stoch.)}\quad\text{and}\quad R_T^{\mathrm{vN}} = \widetilde{O}\bigl(\sqrt{KT}\bigr)\ \text{(adv.)}.
$$

Without prior knowledge of whether preferences are stochastic or adversarial and without assuming a Condorcet winner exists, does there exist a single dueling bandit algorithm achieving the displayed best-of-both-worlds regret for von Neumann winners, and analogously what is the optimal best-of-both-worlds regret frontier for Copeland winners?

## What the evidence establishes

- **Dudík et al. · 26 Jun 2015** · [Theorem 2, p. 7, p. 7](<https://proceedings.mlr.press/v40/Dudik15.pdf#page=7>) — Introduces the von Neumann winner for general non-transitive dueling bandits and proves Õ(√(KT)) adversarial regret via two-player no-regret self-play.
- **Saha & Gaillard · 14 Feb 2022** · [Section 1, p. 3, and Section 8, p. 15, p. 15](<https://arxiv.org/pdf/2202.06694v1#page=15>) — Establishes best-of-both-worlds regret for Condorcet dueling bandits via reduction to Tsallis-INF, leaving cyclic tournaments under von Neumann and Copeland winners open.

Instances guaranteed to have a Condorcet winner are already resolved by Versatile Dueling Bandits. Borda-score formulations suffer Ω(K^(1/3) T^(2/3)) adversarial regret and measure a different solution concept.

## Source

Aadirupa Saha, Pierre Gaillard · [Versatile Dueling Bandits: Best-of-both-World Analyses for Online Learning from Preferences](<https://arxiv.org/pdf/2202.06694v1#page=15>) · arXiv 2202.06694v1 · Section 1, p. 3, and Section 8, Discussions, p. 15.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-629) · [All questions](../../../README.md)
