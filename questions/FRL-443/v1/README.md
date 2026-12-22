# Can regularized policy iteration preserve signed error cancellation after multiple evaluation steps?

FRL-443 · Revision 1 · Open question · Posed 31 Mar 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-443.html)

Optimization › Approximate dynamic programming · Tabular discounted MDP · Last-policy error bound

A KL penalty that discourages changes of policy can make one-step value iteration cancel estimation errors across training rounds. Does the same advantage survive when every policy receives several evaluation steps?

## Formulation

In a finite discounted MDP with common finite action set A, transition kernel P, expected rewards r bounded in absolute value by R and γ in (0,1), fix λ strictly positive and an integer m≥2. Start with uniform π_0. Choose π_{j+1}(a|s) proportional to π_j(a|s) exp(q_j(s,a)/λ). Define T^λ_{π|μ}q=r+γP(E_πq−λ KL(π||μ)), where expectation and divergence give state functions and P maps these to state-action functions. Set q_{j+1}=(T^λ_{π_{j+1}|π_j})^m q_j+ε_{j+1}. Assume ||q_j||∞≤R/(1−γ) for 0≤j≤k, with arbitrary additive errors ε_j subject to this bound. Let B_λ=(R+λ log|A|)/(1−γ); q^π and q* are the usual unregularized action values.

$$
\|q^*-q^{\pi_k}\|_\infty\le\frac{C_m}{1-\gamma}\left(\left\|\frac1k\sum_{j=1}^k\epsilon_j\right\|_\infty+\frac{B_\lambda}{k}\right)
$$

For each fixed finite m≥2, can a constant C_m depending only on m make this inequality hold for every such instance, k≥1 and admissible error sequence? This is a quantitative formulation of the authors’ multi-step extension question, specializing to the KL-only scheme and the norm corollary of Theorem 1. The sum of signed errors is taken before the norm.

## What the evidence establishes

- **Geist et al. · Jun 2019** · [Corollaries 2 and 3 and Proposition 4, p. 7](<https://proceedings.mlr.press/v97/geist19a/geist19a.pdf#page=7>) — General mirror-descent modified policy iteration has bounds on cumulative policy loss, including in the exact case. This controls the best policy seen but does not give the same signed-error bound on the final policy.
- **Vieillard et al. · 6 Jan 2021** · [Theorem 1 and following norm bound, p. 4](<https://arxiv.org/pdf/2003.14089v5#page=4>) — For m=1 in the KL-only scheme, the authors give the displayed type of bound with constants 2 and 4 for its two terms.
- **Kitamura et al. · Nov 2021** · [Theorem 2, p. 5](<https://proceedings.mlr.press/v157/kitamura21a/kitamura21a.pdf#page=5>) — In the one-step scheme the KL weight can change in time, giving a bound that depends on the norm of a weighted sum of errors. The multi-step case remains outside that result.
- **Liu et al. · 23 Sept 2025** · [Theorem 3.6 and Remark 3.4, p. 9](<https://arxiv.org/pdf/2509.18822v1#page=9>) — Exact policy mirror descent with ordinary, unregularized TD evaluation attains a sublinear last-policy bound. The authors also state a multi-step TD(n) extension. Their bound does not address arbitrary signed errors in the KL-regularized evaluation scheme.
- **Liu et al. · 23 Sept 2025** · [Algorithm 3 and Theorem G.5; see also Theorem G.15 (p. 46), p. 40](<https://arxiv.org/pdf/2509.18822v1#page=40>) — The action-value version also gives a last-policy sublinear bound for its exact ordinary one-step evaluation. Its inexact adaptive-rate theorem instead uses a uniform error level with a quadratic horizon factor.

Ordinary Bellman evaluation omits the KL penalty in the evaluation operator. Taking individual error norms also loses the signed cancellation in the proposed bound.

## Source

Nino Vieillard, Tadashi Kozuno, Bruno Scherrer, Olivier Pietquin, Rémi Munos, Matthieu Geist · [Leverage the Average: an Analysis of KL Regularization in Reinforcement Learning](<https://arxiv.org/pdf/2003.14089v5#page=4>) · arXiv 2003.14089v5 (NeurIPS 2020 version) · Section 4, opening paragraph and Theorem 1, p. 4.

[Original formulation · March 2020 preprint, p. 3](<https://arxiv.org/pdf/2003.14089v1#page=3>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-443) · [All questions](../../../README.md)
