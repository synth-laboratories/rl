# Can top-k certification count only items within one confidence radius?

FRL-540 · Revision 1 · Open question · Adapted from the formulation of 28 Jan 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-540.html)

Learning theory › Pure exploration · Exact top-k selection after noisy screening · Exact oracle calls

Noisy measurements screen a list of items before costly exact reviews. Oettershagen’s upper bound counts items within four confidence radii of the threshold. Can one radius suffice?

## Formulation

There are n items with unknown values vᵢ in [0,1]. The learner must identify the set of the k largest values, where k is positive and strictly smaller than n and the kth largest value t⋆ strictly exceeds the next. The learner starts with one closed interval [Lᵢ,Uᵢ] for each vᵢ. All intervals contain their values. In the two-oracle model the intervals come from weak samples, and this question starts on their simultaneous coverage event. After that stage each query reveals the exact value of one selected item, at unit cost. Define ε as the largest interval half-width and m(r) as the number of true values within absolute distance r of t⋆.

$$
Q(v;L,U)\le C\,m(\varepsilon),\qquad m(r)=\bigl|\{i:|v_i-t^\star|\le r\}\bigr|
$$

Is there one adaptive certification algorithm and an absolute constant C that always return the exact top-k set within the displayed number of exact queries for every n, k, interval family and admissible value vector? If the algorithm uses randomness, require this guarantee almost surely. The algorithm sees the intervals, k and its exact query answers.

## What the evidence establishes

- **Oettershagen · 28 Jan 2026** · [Theorem 5, with Lemma 1 on p. 4 and Theorems 4 and 7 on pp. 6 and 8, p. 7](<https://arxiv.org/pdf/2601.20989v1#page=7>) — Adaptive certification uses at most m(4ε) exact queries on the simultaneous coverage event. The lower bound of order m(ε) comes from a worst-case family. The two counts can differ substantially across instances.
- **Diwan et al. · 8 Apr 2026** · [Theorem 20 and Section 5.1, including Lemma 22 on p. 14, p. 13](<https://arxiv.org/pdf/2512.17116v2#page=13>) — Minimum-cost certificates for a minimum-weight matroid basis can be computed using all exact weights. Their online guarantee studies the task of verifying a basis supplied to the algorithm.
- **Sui & Tang · 10 Oct 2026** · [Proposition C.1 and Appendix H on p. 28, p. 19](<https://arxiv.org/pdf/2610.14996v1#page=19>) — For empirical expected shortfall, a hindsight certificate can use far fewer evaluations than an online procedure. Each query reveals one scenario value within a row. Here it reveals a whole item’s score.
- **Ren et al. · Jul 2020** · [Theorem 8, with the exact-selection lower bound in Theorem 6 on p. 6, p. 7](<https://proceedings.mlr.press/v119/ren20a/ren20a.pdf#page=7>) — Exact best-k selection under strong stochastic transitivity and a stochastic triangle inequality has gap-dependent query bounds when each observation is a noisy duel.

The budget counts exact scalar reveals after the intervals have been supplied. Its guarantee is conditional on all intervals being valid and uniform over the permitted value vectors. The strict boundary gap avoids a tie in set membership.

## Source

Lutz Oettershagen · [Top-k on a Budget: Adaptive Ranking with Weak and Strong Oracles](<https://arxiv.org/pdf/2601.20989v1#page=10>) · arXiv 2601.20989v1 · Section 7, with the same question in Section 9 on p. 12, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-540) · [All questions](../../../README.md)
