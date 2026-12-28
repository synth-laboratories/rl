# How many policies are needed to preserve a mixture’s global stability?

FRL-857 · Revision 1 · Open question · Adapted from the formulation of 6 Sept 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-857.html)

Learning theory › Performative reinforcement learning · Finite mixtures of deployed policies · Support required for a global gap guarantee

Every deployment can use a different policy. Mandal asks when a stable mixture can use fewer policies than the number of training rounds suggests. This version asks for the optimal worst-case support size.

## Formulation

Consider a finite discounted Markov decision process with S states, A actions, a fixed initial law, discount γ, and rewards in [0,1]. Each deployment draws a stationary randomized policy π. An arbitrary measurable response sets its reward and transition kernel. Every induced transition row lies within ℓ₁ distance ε_P of one common reference row. The comparator is a single stationary randomized policy evaluated in the response to π. The global gap uses its value improvement. The local gap uses its action advantage under the deployed policy's discounted state occupancy, scaled by h = 1/(1−γ). Fix S and A at least two, a discount γ in (0,1) and a positive radius ε_P. An input is a finite mixture μ of deployed policies. Its global gap is the largest expected value improvement over μ from using one fixed comparator in every response. Use the signed gap without truncation. A smaller mixture ν may reweight a subset of the input policies. The initial law is fixed within an instance.

$$
\mathrm{Gap}_{\mathrm{glob}}(\nu)\le\mathrm{Gap}_{\mathrm{glob}}(\mu)+\delta
$$

As δ decreases to zero, determine the worst-case minimum support size for ν satisfying the inequality, up to constants depending only on S, A, γ and ε_P. Take the supremum over all admissible response maps, fixed initial laws and finite input mixtures μ. Does the support bound improve on inverse-square dependence?

## What the evidence establishes

- **Mandal · 6 Sept 2026** · [Section 7, item (iii), p. 13, p. 13](<https://arxiv.org/pdf/2609.06467v1#page=13>) — Asks when a support bound inferred from inverse-square convergence can be improved. The section suggests stronger response assumptions as one direction.
- **Farina & Perdomo · 12 Sept 2026** · [Theorem 3, Section 3.2, PDF pp. 18–19, p. 18](<https://arxiv.org/pdf/2609.14065v1#page=18>) — Produces a small-support stable mixture with logarithmic accuracy dependence in deployment count for convex performative prediction, and gives separate per-deployment sample budgets.

The question concerns deployment support, independently of the computation and samples needed for training. Classical moment matching can already compress finitely many comparator evaluations. The requested sharp order concerns the global gap against every stationary randomized comparator. The additive slack, subset constraint and matching lower bound are editorial specifications of the author’s direction.

## Source

Debmalya Mandal · [Local and Global Stability in Performative Reinforcement Learning](<https://arxiv.org/pdf/2609.06467v1#page=13>) · arXiv 2609.06467v1 · Section 7, item (iii), p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-857) · [All questions](../../../README.md)
