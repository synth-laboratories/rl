# Does a mixing bound control spectral concentration after twice as many steps?

FRL-025 · Revision 1 · Open question · Posed 5 Sept 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-025.html)

Successor representations › Spectral compression · Markov chain · Weighted row norm

Skipping the first few steps can make future visits easier to represent. Can a bound on the spread of each transition row certify this improvement for directional dynamics?

## Formulation

Let P be a finite row-stochastic matrix with a strictly positive invariant probability ν. Use the inner product weighted by ν, with adjoint P† = diag(ν)⁻¹ Pᵀ diag(ν). For a matrix A, let σᵢ and ψᵢ be its singular values and orthonormal left singular functions. Set ξ(A) = maxₓ ∑ᵢ σᵢ ψᵢ(x)². The squared norm from L²(ν) to the maximum norm is the largest, over rows x, of ∑ᵧ A(x,y)²/ν(y).

$$
\xi(P^{2k})\le \lVert P^k\rVert_{2\to\infty}^{2}
$$

Can the normal-chain inequality hold as written for every such chain and integer k ≥ 1, even when PP† differs from P†P? We test the constant one from Lemma 15. The authors ask more broadly how the bound extends. Failure at one would leave room for a larger universal factor.

## What the evidence establishes

- **Dubail et al. · Dec 2025** · [Appendix G.2, normal-chain proof, p. 55](<https://papers.nips.cc/paper_files/paper/2025/file/68c5d2f918adf5638071fd4191c91145-Paper-Conference.pdf#page=55>) — For normal chains, the calculation in the proof of Lemma 15 gives equality in the transition comparison.
- **Dubail et al. · 28 Aug 2026** · [Theorem 2, p. 7](<https://arxiv.org/pdf/2509.05193v3#page=7>) — A type-II Poincaré inequality controls the weighted row norm of Pᵏ. The theorem leaves the step from that row norm to ξ(P²ᵏ) for general chains unresolved.

This is the transition-power part of the question behind shifted successor measures. The discounted successor matrix is a separate case. In that case the printed statement and proof use different right-hand sides. A bound that grows with the state count or the smallest stationary mass would also change this question.

## Source

Bastien Dubail, Stefan Stojanovic, Alexandre Proutière · [Shift Before You Learn: Enabling Low-Rank Representations in Reinforcement Learning](<https://arxiv.org/pdf/2509.05193v1#page=56>) · arXiv 2509.05193v1 · Appendix G, discussion after the normal-chain bound, p. 56.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-025) · [All questions](../../../README.md)
