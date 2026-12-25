# Does minimax regret for weakly observable feedback graphs depend on the fractional or integer weak domination number?

FRL-609 · Revision 1 · Open question · Adapted from the formulation of 29 May 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-609.html)

Exploration › Feedback-graph bandits · Weakly observable graphs · Domination-number scaling

In weakly observable feedback graphs, minimax regret scales as T^(2/3), with upper bound O((δ⋆ log K)^(1/3) T^(2/3)) in the fractional weak domination number δ⋆ and lower bound Ω((δ⋆/α_IG)^(1/3) T^(2/3)) separated by the set-cover LP integrality gap. Is δ⋆ or the integer domination number tight?

## Formulation

Let G=(V,E) be a known directed weakly observable feedback graph on K=|V| actions (every action has at least one in-neighbor, and at least one action lacks a self-loop). Let δ⋆(G) be the fractional weak domination number (value of the LP relaxation of covering all non-self-looped vertices by out-neighborhoods) and let δ(G) be the integer weak domination number (with integrality gap α_IG = δ(G)/δ⋆(G) ≤ O(log K)). Over T rounds an oblivious adversary chooses losses in [0,1]^K.

$$
\Omega\!\left((\delta^\star/\alpha_{\mathrm{IG}})^{1/3}T^{2/3}\right)\le R^\star(G,T)\le O\!\left((\delta^\star\log K)^{1/3}T^{2/3}\right).
$$

Determine the sharp dependence of the T^(2/3) minimax regret on G for weakly observable feedback graphs, closing the factor of (α_IG log K)^(1/3) between the lower and upper bounds.

## What the evidence establishes

- **Alon et al. · Jul 2015** · [Theorem 2, pp. 4–5, p. 4](<https://proceedings.mlr.press/v40/Alon15.pdf#page=4>) — Establishes the Θ̃(δ^(1/3) T^(2/3)) horizon scaling for weakly observable feedback graphs.
- **Chen et al. · 1 Nov 2021** · [Section 1, pp. 1–3, and Theorems 1–2, p. 2](<https://arxiv.org/pdf/2105.14260v2#page=2>) — Refines the upper bound to O((δ⋆ log K)^(1/3) T^(2/3)) using the fractional weak domination number δ⋆ and leaves closing the integrality-gap factor against the lower bound open.

The question concerns fixed, known weakly observable graphs with oblivious adversarial losses in [0,1] and worst-case regret over all graphs of size K.

## Source

Houshuang Chen, Zengfeng Huang, Shuai Li, Chihao Zhang · [Understanding Bandits with Graph Feedback](<https://arxiv.org/pdf/2105.14260v2#page=2>) · arXiv 2105.14260v2 · Section 1, Introduction, p. 2.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-609) · [All questions](../../../README.md)
