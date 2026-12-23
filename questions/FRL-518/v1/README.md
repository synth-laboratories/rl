# How many comparisons are needed to rank items with several noisy judges?

FRL-518 · Revision 1 · Open question · Adapted from the formulation of Jul 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-518.html)

Learning theory › Pure exploration · Active pairwise comparisons with multiple judges · Expected comparisons for exact ranking

Judges may agree on the better item yet differ in how often they make mistakes on each pair. How many comparisons does exact ranking require when a learner can choose both the pair and the judge?

## Formulation

There are N labeled items and M labeled judges with one unknown strict total order, written ≻. Judge u returns one Bernoulli comparison of i with j with mean pᵘᵢⱼ, independent of earlier outcomes given the current choice. The unknown means are fixed, satisfy pᵘᵢⱼ+pᵘⱼᵢ=1, and exceed one half whenever i ≻ j. Each judge satisfies strong stochastic transitivity. If i ≻ j ≻ k, then pᵘᵢₖ is at least the larger of pᵘᵢⱼ and pᵘⱼₖ. The learner adaptively selects a pair and a judge at unit cost. It is given N, M and the error tolerance δ in (0,1/8] and knows the model class. A δ-correct algorithm terminates and returns the entire true order with probability at least 1−δ on every admissible instance. Let τ count all queries and let P denote the full array of means.

$$
\mathcal Q_\delta(P)=\inf_{\mathcal A:\,\delta\text{-correct}}\mathbb E_{P,\mathcal A}[\tau]
$$

Give an explicit finite-sample lower bound for each instance in terms of the judge-by-pair gaps Δᵘᵢⱼ=|pᵘᵢⱼ−1/2|. Determine the sharp gap dependence up to logarithms, allowing N, M and 1/δ to grow. Compare to the high-probability upper bound with scale Σᵢ Hᵢ, where Hᵢ is the maximum over j distinct from i of M divided by Σᵤ(Δᵘᵢⱼ)². The benchmark need not be sharp on every instance. This version of the authors’ question asks for pointwise rates in expectation, beyond the general optimization over alternative instances.

## What the evidence establishes

- **Jin et al. · Jul 2025** · [Theorems 5.4 and 5.8, with Appendices B.3 and B.5 (pp. 14–16), p. 7](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/jin25h/jin25h.pdf#page=7>) — Theorem 5.4 gives a high-probability upper bound based on the sum of the Hᵢ up to logarithmic factors for exact ranking under strong stochastic transitivity. Theorem 5.8 gives a worst-case lower bound for approximate ranking under weak stochastic transitivity, using identical judges in its hard family.
- **Ren et al. · Dec 2019** · [Theorem 2, p. 4](<https://papers.neurips.cc/paper_files/paper/2019/file/be3087e74e9100d4bc4c6268cdbe8456-Paper.pdf#page=4>) — The lower bound for exact ranking depends on the gaps of adjacent items in a single pairwise comparison channel. It addresses learners without prior knowledge of those gaps.
- **Wu et al. · Mar 2022** · [Theorem 5, pp. 5–6, with the model on p. 3, p. 5](<https://proceedings.mlr.press/v151/wu22f/wu22f.pdf#page=5>) — Adaptive judge sampling approaches the best-judge comparison rate under the paper's conditions. Its model assigns each judge a single accuracy shared across all item pairs.
- **Degenne et al. · Dec 2019** · [Equation (1) and discussion, with Theorem 2 on p. 6, p. 2](<https://papers.neurips.cc/paper_files/paper/2019/file/8d1de7457fa769ece8d93a13a59c8552-Paper.pdf#page=2>) — A general allocation game over alternative models lower bounds expected query count. Under regularity assumptions, Theorem 2 matches its leading term as confidence tends to one. The judge-by-pair gap dependence remains implicit.

All judges share the same ranking, and each comparison reveals a single Bernoulli outcome. The scope includes pair-specific judge accuracy, exact recovery and finite-confidence query counts. A judge's label is observable and the identities of its most reliable pairs are unknown.

## Source

Tao Jin, Yue Wu, Quanquan Gu, Farzad Farnoud · [Ranking with Multiple Oracles: From Weak to Strong Stochastic Transitivity](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/jin25h/jin25h.pdf#page=8>) · ICML 2025 · PMLR 267 · Section 7, question after the discussion of strong stochastic transitivity, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-518) · [All questions](../../../README.md)
