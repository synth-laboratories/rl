# Do Gittins index policies satisfy provable regret bounds in Bayesian optimization and Pandora's box, and can the Gittins index be efficiently computed for continuous-state Markov chains?

FRL-734 · Revision 1 · Open question · Adapted from the formulation of 12 Jun 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-734.html)

Exploration › Gittins index regret and continuous-state computation · Correlated GP Bayesian optimization, Pandora's box and continuous Markov chains · Simple or cumulative regret and index approximation runtime

Gittins index policies are exact Bayes-optimal solutions for discounted independent bandits and show strong empirical performance in Bayesian optimization, yet lack provable regret guarantees in correlated Gaussian-process optimization and even simple-regret Pandora's box—and lack curse-of-dimensionality-free computation on continuous-state Markov chains.

## Formulation

For a Markov chain (S, ∂S, p, r) and alternative reward α in ℝ, define the (s, α)-local two-action MDP with optimal value V_loc*(s; α) and continuation value V_loc^▷(s; α). The Gittins index G(s) is the unique fixed point G(s) = V_loc^▷(s; G(s)) = inf{g in ℝ : V_loc*(s; g) = g}. Extending Gittins policies to correlated Gaussian-process Bayesian optimization f ~ GP(μ, k) with horizon T (such as Pandora's-Box Gittins Index) and to continuous state spaces S ⊆ ℝ^d raises both regret and algorithmic questions.

$$
G(s)=V_{\mathrm{loc}}^{\triangleright}\bigl(s;\,G(s)\bigr),\qquad \mathbb{E}\bigl[\max_{x\in\mathcal{X}}f(x)-f(\hat{x}_T)\bigr]\le \widetilde{O}\bigl(\sqrt{\gamma_T/T}\bigr).
$$

First, do Gittins index policies satisfy provable simple or cumulative regret bounds in correlated Gaussian-process Bayesian optimization (matching √(γ_T / T)-type rates) and in simple-regret Pandora's box? Second, for continuous-state Markov chains S ⊆ ℝ^d, does there exist an efficient algorithm computing ε-approximate Gittins indices Ĝ(s) without exponential state discretization?

## What the evidence establishes

- **Lattimore · Jun 2016** · [Section 3, Theorem 12, p. 11, and Section 4, p. 12, p. 11](<https://proceedings.mlr.press/v49/lattimore16.pdf#page=11>) — Proves the first non-Bayesian minimax O(√(K T log K)) regret bound for the finite-horizon Gittins policy in uncorrelated K-armed bandits, leaving correlated optimization and Pandora's box open.
- **Xie et al. · 28 Jun 2024** · [Section 3, pp. 4–6, and Section 6, p. 10, p. 10](<https://arxiv.org/pdf/2406.20062v1#page=10>) — Introduces the Pandora's-Box Gittins Index acquisition function for cost-aware and standard Bayesian optimization with strong empirical performance, without proving finite-horizon regret bounds.
- **Scully & Terenin · 1 Aug 2025** · [Equations (3.5)–(3.6), p. 13, Section 3.4, p. 14, and Section 6.2, pp. 31–32, p. 31](<https://arxiv.org/pdf/2506.10872v3#page=31>) — Synthesizes Gittins index theory across bandits, queues, and Bayesian optimization, explicitly posing regret bounds for GP-Gittins and simple-regret Pandora's box plus continuous-state Gittins computation as open.

Exact Bayes-optimality proofs for discounted independent arms, regret bounds restricted to uncorrelated finite-horizon K-armed bandits, or finite-state sub-cubic Gittins solvers requiring discrete enumeration of S do not settle these questions.

## Source

Ziv Scully, Alexander Terenin · [The Gittins Index: A Design Principle for Decision-Making Under Uncertainty](<https://arxiv.org/pdf/2506.10872v3#page=31>) · arXiv 2506.10872v3 · Section 3.4, p. 14, and Section 6.2, pp. 31–32.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-734) · [All questions](../../../README.md)
