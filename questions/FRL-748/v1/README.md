# Can polynomial-time autoregressive learners break the next-token misspecification barrier C_apx = Ω(H) via sublinear H^c factors, non-iterative interaction, or expert-density access?

FRL-748 · Revision 1 · Open question · Adapted from the formulation of 18 Feb 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-748.html)

Imitation learning › Autoregressive misspecification barrier · H-step autoregressive and imitation learning under model misspecification · Approximation amplification factor C_apx(H) versus polynomial runtime

In well-specified autoregressive imitation learning, log-loss behavior cloning suffers zero horizon amplification, whereas under misspecification every iterative next-token learner incurs C_apx = Ω(H) and offline linear models face sub-polynomial LPN hardness. Whether polynomial-time learners can achieve C_apx = H^c (c in (0, 1))—or break Ω(H) using interaction or expert densities—remains open.

## Formulation

Consider an H-step autoregressive MDP (context x, tokens a_1, ..., a_H in A), a policy class Π (such as bounded-norm autoregressive linear models), and an arbitrary target policy π* with trajectory law P^{π*}. Given n i.i.d. trajectories from P^{π*} (or interactive/expert-density queries), a learner outputs a sampler π̂ satisfying D_H^2(P^{π̂}, P^{π*}) ≲ ε_stat(n) + C_apx · inf_{π in Π} D_H^2(P^π, P^{π*}), where D_H^2 is squared Hellinger distance and C_apx ≥ 1 is the misspecification amplification factor.

$$
D_{\mathrm{H}}^2(P^{\hat{\pi}},P^{\pi^*})\lesssim \varepsilon_{\mathrm{stat}}(n)+C_{\mathrm{apx}}(H)\inf_{\pi\in\Pi}D_{\mathrm{H}}^2(P^{\pi},P^{\pi^*}),\qquad C_{\mathrm{apx}}(H)=H^c\ (0<c<1).
$$

First, can a poly(d, H, ε^(−1))-time offline learner for autoregressive linear models attain C_apx = H^c for some c in (0, 1) (bridging sub-polynomial LPN hardness and ChunkKR's quasi-polynomial O(H/K) tradeoff)? Second, can non-iterative interactive learners or access to expert conditional densities π*(a_h | x, a_{1:h-1}) break C_apx = Ω(H) in polynomial time? Third, what is the sharp (Time(H), C_apx(H)) Pareto frontier for general policy classes Π given an MLE oracle?

## What the evidence establishes

- **Diakonikolas et al. · Mar 2022** · [Theorems 1.3–1.4, p. 2, and Section 3, pp. 5–9, p. 2](<https://proceedings.mlr.press/v151/diakonikolas22a/diakonikolas22a.pdf#page=2>) — Establishes single-step computational hardness for agnostically learning generalized linear and single-neuron models under adversarial label noise, forming the hardness primitive lifted across H autoregressive steps.
- **Foster et al. · 30 Nov 2024** · [Section 2, Theorem 2.1, pp. 5–7, p. 5](<https://arxiv.org/pdf/2407.15007v2#page=5>) — Proves that log-loss behavior cloning incurs no horizon amplification in well-specified autoregressive and imitation settings, isolating model misspecification as the source of compounding error.
- **Rohatgi et al. · 18 Feb 2025** · [Theorems 4.7, 5.3 and 5.4, pp. 10–11, Section 6, p. 12, and Appendix G.1, p. 44, p. 12](<https://arxiv.org/pdf/2502.12465v1#page=12>) — Proves the Ω(H) barrier for iterative learners, sub-polynomial LPN hardness for offline linear models, and binary ChunkKR tradeoffs, explicitly leaving H^c polynomial-time rates, interactive/expert-density bypasses, and general MLE-oracle classes open.

Well-specified imitation bounds with zero misspecification, computationally intractable global trajectory ρ-estimation achieving C_apx = O(1), iterative next-token learners suffering Ω(H), or binary-action chunking algorithms with runtime exponential in K do not settle these gaps.

## Source

Dhruv Rohatgi, Adam Block, Audrey Huang, Akshay Krishnamurthy, Dylan J. Foster · [Computational-Statistical Tradeoffs at the Next-Token Prediction Barrier: Autoregressive and Imitation Learning under Misspecification](<https://arxiv.org/pdf/2502.12465v1#page=12>) · COLT 2025 · arXiv 2502.12465v1 · Section 5.2, p. 11, Section 6, p. 12, and Appendix G.1, p. 44.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-748) · [All questions](../../../README.md)
