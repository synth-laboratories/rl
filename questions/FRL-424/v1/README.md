# Can a deterministic agent always match the exact lower bound for chasing small sets?

FRL-424 · Revision 1 · Conjecture · Posed 11 May 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-424.html)

Planning › Online layered navigation · Successive small target sets · Competitive movement cost

An agent must repeatedly choose one destination from a small revealed set, while future sets are unknown. The sharp worst-case travel ratio is known for set sizes at most three, and the authors propose an exact recurrence for larger sizes.

## Formulation

In an arbitrary metric space (M,d), an agent starts at y₀. At step j it receives a nonempty finite request set S_j with at most k points and chooses y_j in S_j before seeing the next request. It pays d(y_{j−1},y_j). Neither k nor the finite sequence length T is supplied to the agent in advance. OPT is the minimum total travel of a trajectory from y₀ serving the requests in order with advance knowledge. A strategy is ρ-competitive on width k if its total travel is at most ρ times OPT on every such metric and every such input sequence, including those with OPT zero. Let R_det(k) denote the infimum achievable deterministic competitive factor.

$$
R_{\rm det}(k)=D_k,\qquad D_1=1,\qquad D_{k+1}=2D_k+\sqrt{8+8D_k}+3
$$

For every positive integer k, is D_k the infimum deterministic competitive factor? The authors conjecture that this recursive lower bound is sharp. A deterministic strategy with factor D_k would establish equality. The strategy receives neither the width nor the sequence length in advance. The exact competitive ratio is known for widths one through three.

## What the evidence establishes

- **Fiat et al. · 28 Jul 1998** · [Theorem 10, p. 10](<https://faculty.wharton.upenn.edu/wp-content/uploads/2012/04/Competitive-algorithms-for-layered.pdf#page=10>) — For weighted layered graph traversal of width k, an equivalent online problem, the earlier deterministic lower bound was 2 to the power k−2.
- **Coester & Tudose · 1 Jul 2026** · [Theorem 1, p. 4](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/LIPIcs.ICALP.2026.67/LIPIcs.ICALP.2026.67.pdf#page=4>) — A deterministic strategy attains an upper bound of order 2 to the power k, matching the growth order of the deterministic lower bound.
- **Coester & Tudose · 1 Jul 2026** · [Theorems 3 and 4, p. 4](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/LIPIcs.ICALP.2026.67/LIPIcs.ICALP.2026.67.pdf#page=4>) — The new lower bound is D_k for every deterministic strategy. The paper attains D_3, establishing the exact values for k=1,2,3 together with the prior width-two result.
- **Bai et al. · 20 Oct 2024** · [Proposition A.1, p. 18](<https://arxiv.org/pdf/2404.16176v2#page=18>) — For unweighted layered graph traversal the optimal deterministic factor is 2k − 1. The edge-weight restriction makes that problem much easier.

Unit-weight layered graphs or randomized strategies against an oblivious adversary change the scope of the bound.

## Source

Christian Coester, Alexa Tudose · [Chasing Small Sets Optimally Against Adaptive Adversaries](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/LIPIcs.ICALP.2026.67/LIPIcs.ICALP.2026.67.pdf#page=4>) · ICALP 2026, LIPIcs 374 · Section 1.1, Equation 1 and paragraph after Theorem 3, p. 4.

[Original formulation · May 2026 preprint, p. 4](<https://arxiv.org/pdf/2605.10927v1#page=4>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-424) · [All questions](../../../README.md)
