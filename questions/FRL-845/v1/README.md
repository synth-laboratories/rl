# When are an evaluator’s partial observations enough to learn a good policy?

FRL-845 · Revision 1 · Open question · Adapted from the formulation of 28 Feb 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-845.html)

Learning theory › Partial observation · Pairwise feedback from an imperfect evaluator · Label complexity and the irreducible loss

A human evaluator judges observations, while the learner must choose a policy based on full trajectories. Both representations may be approximate. How many comparisons suffice to choose a policy with small regret?

## Formulation

Fix a known finite-horizon MDP and initial law, the set Ξ of feasible full state-action trajectories, a finite observation set O, and the class Π of stationary randomized state policies. An unknown bounded true return G assigns a value to each trajectory, and J_G(π) is its expectation for policy π. The learner knows bounded maps x: Ξ → ℝᵈ and b: O → ℝᵈ, a radius R, a design D on ordered observation pairs, and nonnegative tolerances η_ret and η_obs. Its only reward data consist of n independent pairs (o,o′) drawn from D, with a conditionally independent Bernoulli label per pair of mean σ(s(o)−s(o′)), where σ is the known logistic link and s is an unknown evaluator score. A pair (G,s) is compatible if some single w of Euclidean norm at most R satisfies |G(ξ)−x(ξ)ᵀw| ≤ η_ret for every feasible trajectory and |s(o)−s(o′)−(b(o)−b(o′))ᵀw| ≤ η_obs for every pair in the support of D. Absolute score offsets carry no information. The output is a policy in Π and receives no numeric rewards in deployment.

$$
\sup_{(G,s)\ \mathrm{compatible}}\Pr\!\left(\sup_{\pi\in\Pi}J_G(\pi)-J_G(\widehat{\pi})>\varepsilon\right)\le\delta
$$

Characterize, up to constants or logarithms, the least number of labels required for the displayed guarantee, with infinity allowed. Establish how the accuracy floor and statistical cost depend on the actual design and the attainable trajectory laws, including designs whose feature differences do not span the coefficient space. Computation is unrestricted.

## What the evidence establishes

- **Lang & Forré · 20 Oct 2025** · [Definition 3.1 and Theorem 3.2, pp. 18–19; Appendix B, Theorem B.8, p. 46, p. 46](<https://arxiv.org/pdf/2502.21262v2#page=46>) — Exact covering matches the two feature representations with the same reward object. For a complete balanced cover, exact choice probabilities recover trajectory returns up to an additive constant.
- **Lang et al. · 17 Nov 2024** · [Theorem 5.4, PDF and printed p. 12, p. 12](<https://arxiv.org/pdf/2402.17747v5#page=12>) — With injectivity on the Markov-return subspace and exact scores, a small additive perturbation of a specified belief matrix gives controlled error in the inferred returns.
- **Zolnouri & Cayci · 8 Nov 2026** · [Theorem 6.9, pp. 13–14; Corollary G.5, p. 59, p. 13](<https://arxiv.org/pdf/2606.30271v2#page=13>) — Bounds regularized covariance-norm estimation error from perturbed logistic belief features and gives a value perturbation bound stated for the data-generating policy.
- **Jun et al. · Jul 2021** · [Sections 2–3; Section 3.1 and Theorem 2, pp. 4–5, p. 5](<https://proceedings.mlr.press/v139/jun21a/jun21a.pdf#page=5>) — Gives fixed-design confidence bounds and adaptive transductive pure exploration with distinct measurement and decision sets for the correctly specified logistic model.

Section 4.3.1 proposes approximate belief covering and asks how training observation distributions affect policy regret. The fixed design, pairwise logistic labels, common Euclidean coefficient ball, two uniform approximation tolerances and matching minimax criterion are editorial specifications. Results for exact choice probabilities or evaluation of a given policy leave this question open.

## Source

Leon Lang, Patrick Forré · [Modeling Human Beliefs about AI Behavior for Scalable Oversight](<https://arxiv.org/pdf/2502.21262v2#page=31>) · TMLR August 2025 · arXiv 2502.21262v2 · Section 4.3.1, Theory extensions, PDF and printed p. 31.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-845) · [All questions](../../../README.md)
