# How fast can a mean-field policy gradient approach optimal return?

FRL-115 · Revision 1 · Open question · Posed 22 Oct 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-115.html)

Optimization › Mean-field policy gradient · Entropy-regularized control · Time to near-optimal return

A wide neural policy can adjust the features it uses to choose actions. How quickly can that feature-learning process reach a near-optimal policy?

## Formulation

Take an infinite-horizon discounted MDP with compact Euclidean state and action spaces, bounded continuous rewards and an absolutely continuous start law ρ. Assume the policy-induced transition operator is Lipschitz in the policy as in Section 2. Let Jτ be return from ρ with a positive per-step entropy penalty τ relative to Lebesgue measure on actions. Use the softmax of the logit ∫uϕᵥ(s,a)dν(u,v), where ν is a probability law with finite second moment. With a feature family ϕ satisfying Assumption 1, evolve ν by the exact Wasserstein ascent flow in Equation (10). Initially its support lies in a slab and intersects every path joining the two faces of the slab.

$$
t_\varepsilon=\inf\{t\ge0:J_\tau^*-J_\tau(\pi_{\nu_t})\le\varepsilon\}
$$

What bound on the time to reach an ε-optimal regularized return holds for this flow and how does it depend on ε and the initialization? Jτ* optimizes entropy-regularized return over all policies. The hitting-time metric specifies the quantitative question in the paper. Assumption 1 includes density of the feature span in L² and regular-value conditions on feature correlations and their directional limits.

## What the evidence establishes

- **Agazzi & Lu · May 2021** · [Theorem 4.2, p. 7](<https://openreview.net/references/pdf?id=0GD5epfQeM#page=7>) — When the parameter-measure flow converges, its limit induces the optimal regularized policy under the stated assumptions.
- **Kerimkulov et al. · Jul 2022** · [Theorem 2.12, p. 8](<https://proceedings.mlr.press/v162/leahy22a/leahy22a.pdf#page=8>) — Sufficient entropy regularization of the parameter law yields exponential convergence to the optimum of an objective with two entropy terms.
- **Šiška & Zhang · 21 May 2026** · [Theorem 3.4, p. 6](<https://arxiv.org/pdf/2605.22622v1#page=6>) — With regularity and coverage assumptions, a Wasserstein flow that directly transports the action law has exponential value convergence.
- **Chen et al. · 25 Nov 2026** · [Theorems 5 and 9, pp. 6–7, p. 7](<https://arxiv.org/pdf/2605.24939v2#page=7>) — Fixed-feature log-linear policies attain exponential value convergence under the stated regularized Q-function realizability and feature conditions.

The flow moves the parameters that define the features and uses only the policy entropy penalty.

## Source

Andrea Agazzi, Jianfeng Lu · [Global Optimality of Softmax Policy Gradient with Single Hidden Layer Neural Networks in the Mean-Field Regime](<https://openreview.net/references/pdf?id=0GD5epfQeM#page=9>) · ICLR 2021 · Section 6, Conclusions and Future Work, using the flow in Equation (10), p. 9.

[Original formulation · October 2020 preprint, p. 8](<https://arxiv.org/pdf/2010.11858v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-115) · [All questions](../../../README.md)
