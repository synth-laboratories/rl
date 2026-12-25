# What complexity measure closes the quadratic convex-class gap and non-convex hull barrier between the DEC and the fractional covering number?

FRL-726 · Revision 1 · Open question · Adapted from the formulation of 7 Oct 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-726.html)

Learning theory › Minimax interactive learnability · General DMSO and structured bandits under Le Cam and Fano bounds · Tight minimax sample complexity

The interactive Fano method replaced the loose log |M| estimation factor in DEC bounds with the intrinsic fractional covering number log N_frac(M, Δ). Yet two sharp structural barriers remain: a quadratic product gap between max{T^DEC, log N_frac} and T^DEC · log N_frac on convex classes, and an unavoidable convex-hull inflation co(M) on non-convex classes.

## Formulation

In Decision-Making with Structured Observations with model class M, decision space Π, risk L(M, π), and minimax sample complexity T*(M, Δ), let T^DEC(M, Δ) = inf{ε^(−2) : r-dec_ε^c(M) ≤ Δ} and define the fractional covering number N_frac(M, Δ) = inf_{p in Δ(Π)} sup_{M in M} 1 / p(π : L(M, π) ≤ Δ). Under bounded KL diameter and moderate DEC decay, Chen et al. prove max{T^DEC(M, Δ), log N_frac(M, 2Δ)} ≲ T*(M, Δ) ≲ T^DEC(co(M), Δ) · log N_frac(M, Δ/2).

$$
\max\bigl\{T^{\mathrm{DEC}}(\mathcal{M},\Delta),\,\log N_{\mathrm{frac}}(\mathcal{M},2\Delta)\bigr\}\lesssim T^*(\mathcal{M},\Delta)\lesssim T^{\mathrm{DEC}}(\mathrm{co}(\mathcal{M}),\Delta)\cdot\log N_{\mathrm{frac}}(\mathcal{M},\Delta/2).
$$

What single interactive complexity measure tightly characterizes T*(M, Δ) across all DMSO and structured-bandit classes, simultaneously eliminating both (1) the quadratic product gap between max{T^DEC, log N_frac} and T^DEC · log N_frac for convex classes M = co(M) and (2) the superpolynomial convex-hull separation between T^DEC(M, Δ) and T^DEC(co(M), Δ) for non-convex classes such as POMDPs?

## What the evidence establishes

- **Foster et al. · 19 Jan 2023** · [Section 1.3, p. 5, and Theorem 3.1, p. 5](<https://arxiv.org/pdf/2301.08215v1#page=5>) — Proves T^DEC(M, Δ) ≲ T*(M, Δ) ≲ T^DEC(M, Δ) · log |M| via the Constrained DEC, leaving the estimation-complexity gap from log |M| open.
- **Chen et al. · 2 Feb 2023** · [Section 1, pp. 1–4, and Appendix I, p. 1](<https://arxiv.org/pdf/2302.01333v1#page=1>) — Constructs non-convex partially observable model classes whose minimax sample complexity cannot be bounded polynomially in T^DEC(M, Δ) and log |Π|, showing co(M) cannot simply be dropped.
- **Chen et al. · 6 Dec 2024** · [Sections 4.1–4.3, Theorems 16, 19 and 22, pp. 18–25, and Remark 20, p. 25, p. 25](<https://arxiv.org/pdf/2410.05117v2#page=25>) — Introduces the interactive Fano method and fractional covering number, characterizing finite-time structured bandit learnability while leaving the quadratic convex-class product gap and non-convex hull barrier open.

Bounds that tighten only the log |M| factor to log N_frac while retaining the multiplicative T^DEC · log N_frac product, or bounds restricted to convex model classes without addressing non-convex co(M) inflation, do not close both gaps.

## Source

Fan Chen, Dylan J. Foster, Yanjun Han, Jian Qian, Alexander Rakhlin, Yunbei Xu · [Assouad, Fano, and Le Cam with Interaction: A Unifying Lower Bound Framework and Characterization for Bandit Learnability](<https://arxiv.org/pdf/2410.05117v2#page=25>) · arXiv 2410.05117v2 · Sections 4.1–4.3, Theorems 16, 19 and 22, pp. 18–25, and Remark 20, p. 25.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-726) · [All questions](../../../README.md)
