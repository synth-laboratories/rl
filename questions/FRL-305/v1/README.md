# Can two latent product mixtures be compared deterministically in polynomial time?

FRL-305 · Revision 1 · Open question · Posed 5 May 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-305.html)

Learning theory › Latent model comparison · Known mixture models · Total variation distance

Two models can predict nearly identical observation sequences despite very different hidden mixture components. An efficient comparison would allow these predictions to be checked directly from the compact models.

## Formulation

Take two explicitly specified distributions P and Q over observation vectors in [q]ⁿ. Each is a finite mixture of product distributions. The input gives the k₁ nonnegative mixing weights summing to one and all n coordinate probability vectors for each component of P, and analogously k₂ components for Q. A latent component is fixed for the whole vector and the coordinates are independent conditional on it. Let K=k₁+k₂, with n, q, k₁ and k₂ positive and variable. For ε in (0,1), seek a deterministic algorithm with arithmetic cost polynomial jointly in n, q, K and 1/ε. Use Fu’s extended real-arithmetic model on PDF page 2, which allows unit-cost comparisons, addition, subtraction, multiplication, division, square root and exponentiation, and exact symmetric inverse square root of a positive-definite m×m matrix at cost O(m³).

$$
(1-\varepsilon)D\le\widehat D\le(1+\varepsilon)D,\qquad D=\tfrac12\sum_x|P(x)-Q(x)|
$$

Can this relative accuracy be achieved deterministically for every input, including zero distance and arbitrarily small positive distances, with polynomial dependence on all four parameters? The original paper asks about deterministic approximation and polynomial component dependence. Fu later poses the joint target in the stated arithmetic model.

## What the evidence establishes

- **Bhattacharyya et al. · Apr 2025** · [Theorem 1, p. 2](<https://proceedings.iclr.cc/paper_files/paper/2025/file/af9c083d5d6bf8b860dbe57051c65984-Paper-Conference.pdf#page=2>) — Exact equality of two mixtures can be checked deterministically in polynomial time. When they differ, the algorithm finds a prefix whose marginal probabilities differ.
- **Feng et al. · 9 Sept 2026** · [Theorem 2, p. 3](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol392-approx-random2026/LIPIcs.APPROX-RANDOM.2026.51/LIPIcs.APPROX-RANDOM.2026.51.pdf#page=3>) — A randomized relative approximation has polynomial dependence on vector length and alphabet size for a fixed number of components.
- **Bhattacharyya et al. · 1 Oct 2026** · [Theorem 3.1, Theorem 1.1 on PDF page 2, p. 8](<https://arxiv.org/pdf/2609.18707v2#page=8>) — A randomized relative approximation now has polynomial arithmetic cost in all parameters including component count, with success probability at least 1−η for arbitrary prescribed η in (0,1).
- **Fu · 21 Sept 2026** · [Theorem 1.2, open problems on PDF page 6, p. 3](<https://arxiv.org/pdf/2609.24235v1#page=3>) — For fixed K, a deterministic relative approximation is known with time Õ(nq(n/ε)^{2K}), where the notation suppresses logarithmic and K-dependent factors. The author asks whether a polynomial bound can also accommodate variable K.

This comparison uses known product-mixture laws with a fixed latent context for each vector. It does not quantify sample complexity of identifying unknown models or the distance between adaptive controlled trajectory distributions.

## Source

Weiming Feng, Yucheng Fu, Minji Yang, Anqi Zhang · [On Computing Total Variation Distance Between Mixtures of Product Distributions](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol392-approx-random2026/LIPIcs.APPROX-RANDOM.2026.51/LIPIcs.APPROX-RANDOM.2026.51.pdf#page=4>) · APPROX/RANDOM 2026, LIPIcs 392 · Section 1, Open problems, and Problem 1 on PDF page 2, p. 4.

[Original formulation · May 2026 preprint, p. 4](<https://arxiv.org/pdf/2605.03839v1#page=4>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-305) · [All questions](../../../README.md)
