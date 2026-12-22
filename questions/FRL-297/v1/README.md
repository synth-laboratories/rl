# Can weaker preference transitivity keep the cost of replicable duels quadratic?

FRL-297 · Revision 1 · Open question · Posed 14 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-297.html)

Learning theory › Replicable preference learning · Stochastic dueling bandits · Gap-dependent regret

A preference learner may repeatedly choose which two candidate policies to compare. Even with the same seed, different judgments can change which policies it compares next.

## Formulation

There are K arms with an unknown strict preference order. Label them by rank for analysis and set Δᵢⱼ=Pᵢⱼ−1/2, where the win probabilities are in (0,1), better-ranked arms win with probability above 1/2, and opposite probabilities sum to one. For every rank-ordered triple i,j,k, require max(Δᵢⱼ,Δⱼₖ) ≤ γΔᵢₖ and Δᵢₖ ≤ Δᵢⱼ+Δⱼₖ. At each round up to the known horizon T, choose an ordered pair and receive an independent Bernoulli outcome conditional on the chosen pair of distinct arms. Self-duels have known win probability 1/2 and carry no information about the order. Two runs with the same random seed and independent feedback must select identical ordered pairs throughout with probability at least 1−ρ. Regret R_T sums (Δ₁ᵢ+Δ₁ⱼ)/2 over the chosen pairs. Let H_p=∑_{i=2}^K 1/Δ₁ᵢ.

$$
\mathbb E[R_T]\le \widetilde O_{\gamma}\!\left(\frac{K^2 H_{\mathrm p}}{\rho^2}\right)
$$

For each known γ greater than one, can a single algorithm obtain this bound uniformly for all admissible matrices, K ≥ 2, T ≥ K and ρ in [1/(2T),1)? The rate uses the authors’ gap complexity and the parameter range of Theorem 3.2. Constants may depend on γ, and the bound suppresses polylogarithmic factors in K, T and 1/ρ.

## What the evidence establishes

- **Deb et al. · 14 Oct 2026** · [Theorem 3.2, p. 5](<https://arxiv.org/pdf/2610.20908v1#page=5>) — RepBTM eliminates one arm at a time under relaxed transitivity. Its expected regret is bounded by γ⁸K⁴H_p/ρ² up to logarithms, with the full agreement guarantee.
- **Deb et al. · 14 Oct 2026** · [Theorem 3.4, p. 6](<https://arxiv.org/pdf/2610.20908v1#page=6>) — Simultaneous elimination achieves K²H_p/ρ² up to logarithms under strong transitivity and the triangle inequality on triples containing the best arm.
- **Deb & Banerjee · 1 Dec 2026** · [Theorem 7, p. 9](<https://arxiv.org/pdf/2612.00944v1#page=9>) — With fixed numerical reward distributions and a unique best arm, joint elimination bounds expected regret by K times inverse-gap complexity divided by ρ², up to logarithms.
- **Yue & Joachims · Jun 2011** · [Theorem 1 and Corollary 1, p. 4](<https://icml.cc/2011/papers/200_icmlpaper.pdf#page=4>) — When the transitivity and triangle conditions hold for triples containing the best arm, the original Beat the Mean analysis gives a gap-dependent logarithmic regret bound on mistake-free runs. Its guarantee concerns regret and winner identification.

Agreement on the final winning arm allows earlier comparison choices to differ.

## Source

Rohan Deb, Aadirupa Saha, Udaya Ghai, Karan Singh, Arindam Banerjee · [Replicable Dueling Bandits](<https://arxiv.org/pdf/2610.20908v1#page=8>) · arXiv 2610.20908v1 · Section 6, first open question. See the Open Problem on p. 3 and Remark 3.3 on p. 7., p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-297) · [All questions](../../../README.md)
