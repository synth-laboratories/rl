# Can directed feedback graphs achieve small-loss regret without time logarithms?

FRL-858 · Revision 1 · Open question · Adapted from the formulation of 29 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-858.html)

Learning theory › Feedback graphs · Adversarial losses with directed observations · Regret when the best action loses little

Side observations reduce exploration costs. Can strongly observable directed graphs retain the best known small-loss dependence without an extra logarithm of the number of rounds?

## Formulation

Fix a known directed graph on K ≥ 2 actions with independence number α, defined by absence of edges in both directions between distinct vertices in the independent set. Each vertex has a self-loop or receives edges from all other vertices. A loss sequence in [0,1]^K is fixed before play. On playing I_t the learner incurs its loss and observes only the losses of outgoing neighbors. The horizon T ≥ 3 is given. Let L* be the cumulative loss of the best fixed action and R_T the expected excess cumulative loss. The learner receives neither L* nor α as a supplied bound.

$$
R_T\le O((\sqrt{\alpha L^*}+\alpha)\log^c(eK))
$$

Is there a universal exponent c ≥ 0 for which an algorithm meets the displayed expected regret bound on this class? A lower bound showing unavoidable time logarithms after controlling K and L* also resolves the test.

## What the evidence establishes

- **Zhang et al. · 29 Oct 2026** · [Theorem 4.3 and Section 5, PDF p. 14, p. 14](<https://arxiv.org/pdf/2610.40861v1#page=14>) — Obtains the independence-number first-order rate with logarithms in K and T and asks to reduce the logarithms.
- **Zhang · 29 Oct 2026** · [Theorem 3.1, PDF p. 6, p. 6](<https://arxiv.org/pdf/2610.39457v1#page=6>) — Removes the time logarithms for ordinary adversarial bandits, corresponding to a graph of self-loops alone.
- **Yin et al. · 21 Dec 2026** · [Section 2 and Theorems 6 and 14, PDF p. 3 and later, p. 3](<https://arxiv.org/pdf/2612.34157v1#page=3>) — Develops first-order bounds under realizability and regression-oracle access for contextual and combinatorial feedback. Its related work cites the directed-graph rate.

The conclusion asks generally to reduce logarithms. This version isolates those in T and permits powers of log(eK). Undirected minimax rates, full-information results, and algorithms that optimize a clique-partition dependence address other bounds.

## Source

Mengxiao Zhang, Yuheng Zhang, Haipeng Luo, Paul Mineiro · [Near-Optimal First-Order Regret for Bandits with Feedback Graphs](<https://arxiv.org/pdf/2610.40861v1#page=14>) · arXiv 2610.40861v1 · Theorem 4.3 and Section 5, PDF p. 14.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-858) · [All questions](../../../README.md)
