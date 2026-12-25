# Does spiked order-p Tensor PCA below λ ≍ n^{−p/4} reduce from standard Planted Clique, or admit a polynomial-time algorithm?

FRL-684 · Revision 1 · Open question · Adapted from the formulation of 16 May 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-684.html)

Learning theory › Computational-statistical gaps · Spiked order-p Tensor PCA · Standard average-case reducibility

Late 2025 breakthroughs via hypergraph counting and sharp Kikuchi matrix bounds settled the smooth n^{O(ℓ)}-time trade-off for order-p Tensor PCA at λ ≍ n^{−p/4} ℓ^{1/2−p/4}. Proving average-case hardness below n^{−p/4} from standard unmodified Planted Clique—or beating n^{−p/4} in polynomial time—remains open.

## Formulation

Fix integer tensor order p ≥ 3 and dimension n → ∞. In spiked Gaussian order-p Tensor PCA, one observes a tensor Y in (R^n)^{⊗p} drawn either from pure i.i.d. N(0, 1) noise W (null P_0) or from Y = λ v^{⊗p} + W with hidden spike v drawn uniformly from {±1}^n (alternative P_1(λ)). Information-theoretic detection and recovery succeed down to λ = Θ(n^{−(p−1)/2}), whereas low-degree polynomials, Sum-of-Squares, and Kikuchi spectral methods require λ = Ω(n^{−p/4}) in polynomial time.

$$
Y = \lambda\,v^{\otimes p} + W,\qquad n^{-(p-1)/2}\ll \lambda \ll n^{-p/4}\ \text{from standard PC or in }\operatorname{poly}(n)\text{ time}.
$$

For fixed order p ≥ 3 and signal strength λ = n^{−α} with p/4 strictly below α strictly below (p−1)/2, does there exist a randomized polynomial-time average-case reduction from standard (unmodified) Planted Clique—or a standard cryptographic or worst-case assumption—to spiked Tensor PCA without secret-leakage hypergraph assumptions? Conversely, does any polynomial-time algorithm outside the low-degree and Kikuchi hierarchies succeed at λ = o(n^{−p/4})?

## What the evidence establishes

- **Kunisky et al. · 26 Jul 2019** · [Section 1, Conjecture 1.16, p. 9, and Section 3, pp. 20–21, p. 9](<https://arxiv.org/pdf/1907.11636v1#page=9>) — Formulates the low-degree likelihood-ratio framework predicting the n^{−p/4} polynomial-time computational barrier and smooth degree–SNR transition in spiked Tensor PCA.
- **Brennan & Bresler · 16 May 2020** · [Section 2, Conjecture 2.2, p. 11, Section 3.8, pp. 22–23, and Section 5, pp. 33–34, p. 34](<https://arxiv.org/pdf/2005.08099v1#page=34>) — Reduces Tensor PCA below n^{−p/4} from Secret-Leakage Planted Clique (k-HPC_s), highlighting reductions from unmodified standard Planted Clique as a central open problem.
- **Li · 12 Sept 2025** · [Section 1, Theorem 1.1, p. 3, and Section 1.2, p. 6, p. 3](<https://arxiv.org/pdf/2509.09904v1#page=3>) — Establishes the log-free smooth computational transition in order-p Tensor PCA via weighted hypergraph counting in time n^{O(ℓ)}.
- **Kothari & Xu · 3 Oct 2025** · [Section 1, Theorem 1.1, p. 3, and Theorems 1.7–1.9, p. 6, p. 6](<https://arxiv.org/pdf/2510.03061v1#page=6>) — Proves sharp log-free spectral norm bounds for Kikuchi matrices matching the smooth n^{O(ℓ)} trade-off for Tensor PCA while leaving standard average-case hardness below n^{−p/4} open.

Low-degree likelihood-ratio lower bounds, statistical-query or Sum-of-Squares barriers, smooth subexponential trade-offs at time n^{O(ℓ)}, and reductions relying on secret-leakage hypergraph planted-clique assumptions do not resolve standard average-case hardness or polynomial-time solvability.

## Source

Matthew Brennan, Guy Bresler · [Reducibility and Statistical-Computational Gaps from Secret Leakage](<https://arxiv.org/pdf/2005.08099v1#page=34>) · arXiv 2005.08099v1 · Section 3.8, pp. 22–23, and Section 5, Further Directions and Open Problems, pp. 33–34, p. 34.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-684) · [All questions](../../../README.md)
