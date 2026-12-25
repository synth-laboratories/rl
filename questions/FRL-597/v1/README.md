# What is the exact minimax exponent of sequential binary calibration?

FRL-597 · Revision 1 · Open question · Adapted from the formulation of 18 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-597.html)

Learning theory › Sequential calibration · Online binary prediction · Minimax calibration exponent

Sequential binary calibration error grows as a power T^(γ⋆) of the horizon, and recent reductions to the Sign-Preservation-with-Reuse game narrow the optimal exponent γ⋆ strictly inside (0.58008, 0.60791). What is the exact value of γ⋆?

## Formulation

Over T rounds, a possibly randomized forecaster outputs a prediction pₜ in [0,1] from the past history (p₁,y₁,…,pₜ₋₁,yₜ₋₁), and an adversary chooses a binary outcome yₜ in {0,1} (either obliviously or adaptively knowing the law of pₜ). The cumulative l₁ calibration error is CalErr_T = ∑_{v∈[0,1]} |∑_{t=1}^T 1{pₜ=v}(yₜ−v)|. Define the minimax exponent γ⋆ as the infimum of exponents γ in [1/2,2/3] for which some forecaster achieves expected calibration error O(T^γ) against every adversary.

$$
\gamma^\star:=\inf\left\{\gamma\in[1/2,2/3]:\inf_{\mathcal{F}}\sup_{\mathrm{Adv}}\mathbb{E}[\mathrm{CalErr}_T]=O(T^\gamma)\right\},\qquad 0.58008<\gamma^\star<0.60791.
$$

Determine the exact value of the minimax calibration exponent γ⋆ (equivalently, the asymptotic growth exponent of the Sign-Preservation-with-Reuse combinatorial game value), and in particular determine whether γ⋆ equals 3/5, is strictly below 3/5, or is strictly above 3/5.

## What the evidence establishes

- **Qiao & Valiant · 6 Oct 2023** · [Theorem 1.1 and Section 1, pp. 1–3, p. 2](<https://arxiv.org/pdf/2012.03454v3#page=2>) — Broke the 23-year √T lower-bound barrier by proving expected l₁ calibration error is Ω(T^0.528) via the Sign-Preservation game.
- **Noarov · 18 Dec 2026** · [Theorem 1.6 and Section 3, pp. 3 and 18, p. 18](<https://arxiv.org/pdf/2612.31356v1#page=18>) — Characterizes γ⋆ exactly via the Sign-Preservation-with-Reuse game and proves strict bounds γ⋆ strictly between 0.58008 and 0.60791 (including γ⋆ ≤ 200/329).

The metric is exact unbinned l₁ calibration error over [0,1]. Smooth, distance-to-calibration, or weak calibration relaxations achieve O(√T) and are excluded. Oblivious and adaptive adversaries share the same exponent γ⋆.

## Source

Georgy Noarov · [Optimal Sequential Calibration](<https://arxiv.org/pdf/2612.31356v1#page=18>) · arXiv 2612.31356v1 · Section 1, Theorem 1.6, pp. 3 and 18, p. 18.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-597) · [All questions](../../../README.md)
