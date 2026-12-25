# Can a linear bandit algorithm with unknown misspecification simultaneously match linear and finite-arm minimax regret?

FRL-627 · Revision 1 · Open question · Adapted from the formulation of 12 Jul 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-627.html)

Exploration › Misspecified linear bandits · Unknown uniform misspecification · Simultaneous linear-tabular regret

Online regression reductions adapt to unknown misspecification ε in d-dimensional contextual linear bandits at rate Õ(d√n + ε√d n), matching the known-ε optimal bound. When K finite arms are fixed and ε is unknown and large, can one algorithm simultaneously fall back to Õ(√(Kn)) without paying any extra dimension penalty?

## Formulation

Consider a K-armed stochastic bandit over n rounds with known action features x_1, …, x_K in the unit Euclidean ball of R^d and mean rewards μ in [0, 1]^K. Define the unknown uniform linear misspecification level ε^*(μ) = inf_{θ in R^d} max_{a in [K]} |μ_a − ⟨x_a, θ⟩|. At each round t the learner pulls an arm A_t in [K] and observes Y_t = μ_{A_t} + η_t with 1-subgaussian noise. Regret is R_n(μ) = E[∑_{t=1}^n (max_a μ_a − μ_{A_t})].

$$
R_n(\mu) \le \widetilde{O}\!\left(\min\Bigl\{\sqrt{d n \log K} + \varepsilon^*(\mu)\sqrt{d}\,n,\;\sqrt{K n}\Bigr\}\right).
$$

Without prior knowledge of ε^*(μ) in [0, 1], does there exist an algorithm that simultaneously achieves the displayed minimum of the optimal misspecified linear rate and the minimax K-arm rate for every feature set and reward vector μ, or does adapting to unknown ε enforce a strict Pareto separation between the ε = 0 linear rate and the large-ε fallback?

## What the evidence establishes

- **Lattimore et al. · Jul 2020** · [Section 4 and Corollary 3.3, pp. 3–7, p. 3](<https://proceedings.mlr.press/v119/lattimore20a/lattimore20a.pdf#page=3>) — Proves that G-optimal phased elimination achieves Õ(√(dn log K) + ε√d n) when ε is known and establishes matching lower bounds for misspecified linear bandits.
- **Foster et al. · 12 Jul 2021** · [Section 1.1, p. 2, and Theorem 1, p. 5, p. 2](<https://arxiv.org/pdf/2107.05745v1#page=2>) — Resolves adapting to unknown misspecification with changing action sets via online regression at rate Õ(d√n + ε√d n), without guaranteeing a simultaneous Õ(√(Kn)) tabular fallback.

Algorithms that assume ε^*(μ) is given in advance, or that inflate the linear misspecification term from ε√d n to ε d n or ε√K n, do not resolve the question. Both fixed finite action sets and adversarially changing K-arm sets are of interest.

## Source

Dylan J. Foster, Claudio Gentile, Mehryar Mohri, Julian Zimmert · [Adapting to Misspecification in Contextual Bandits](<https://arxiv.org/pdf/2107.05745v1#page=2>) · arXiv 2107.05745v1 · Section 1.1, p. 2, and Theorem 1, p. 5.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-627) · [All questions](../../../README.md)
