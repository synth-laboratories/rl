# What is the sharp horizon–particle frontier, N-rate, and weaker-than-χ^2 accuracy law for parallel particle filtering with imperfect process verifiers?

FRL-800 · Revision 1 · Open question · Adapted from the formulation of 9 Mar 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-800.html)

Exploration › Horizon–particle frontier for parallel particle filtering · Autoregressive parallel reasoning with imperfect process reward models · Myopic particle count N*_myopic(H), TV N-rate and weaker-than-χ^2 accuracy laws

Sequential Monte Carlo and SMC with Rejection Sampling achieve Õ(H)-particle upper bounds and O(1/√N) total-variation decay under χ^2 or L_∞ process-verifier error, while myopic particle filters require at least Ω(log H / log log H) particles and vanilla SMC faces an Ω(√H / N) lower bound. Closing the exponential horizon gap, the 1/√N vs. 1/N rate gap, and explaining low-temperature PRM success beyond χ^2 divergence remain open.

## Formulation

Given an autoregressive base policy π_ref in Δ(A^H), terminal reward r*, exact value V*(a_{1:h}) = E_{π_ref}[r* | a_{1:h}], and imperfect process reward model V inducing π_h ∝ π_ref V with action coverage C_act = O(1) and either L_∞ error C_∞ or χ^2 error D_{χ^2}(π*_h ‖ π_h), a myopic particle filter maintains at most N particles per step h using only π_ref and V up to depth h (no lookahead to k exceeding h) and outputs x_H from the final particle set.

$$
\Omega\Bigl(\frac{\log H}{\log\log H}\Bigr)\le N^*_{\mathrm{myop}}\le\widetilde{O}(HC_{\infty}^4C_{\mathrm{act}}^2),\quad \Omega\Bigl(\frac{\sqrt{H}}{N}\Bigr)\le D_{\mathrm{TV}}(\mathbb{E}[\nu_H],\pi_H^*)\le O\Bigl(\sqrt{\frac{H+\sum_h D_{\chi^2}}{N}}\Bigr).
$$

Close three sharp open gaps in parallel particle filtering for language-model reasoning: (1) tighten the myopic particle-count horizon dependence between Ω(log H / log log H) and Õ(H) (and between Ω(√H) and O(H^2) for vanilla SMC even when V = V*); (2) determine whether the tight TV decay in particle count N is 1/√N or 1/N; and (3) formulate weaker-than-χ^2 discrepancy and non-TV accuracy criteria explaining why low-temperature PRMs succeed when D_{χ^2} far exceeds N.

## What the evidence establishes

- **Rohatgi et al. · 3 Oct 2025** · [Theorems 4.1–4.2, pp. 8–10, and Section 6, p. 13, p. 13](<https://arxiv.org/pdf/2510.03149v1#page=13>) — Introduces verifier-guided backtracking avoiding exponential horizon amplification in O(H^2)–O(H^3) sequential queries, motivating parallel particle alternatives.
- **Golowich et al. · 9 Mar 2026** · [Theorems 3.2–3.9 and Footnote 5, pp. 6–8, Section 5, p. 12, and Remark F.3, p. 31, p. 7](<https://arxiv.org/pdf/2603.07887v1#page=7>) — Establishes SMC and SMC-RS bounds under χ^2 and L_∞ error and proves the Ω(log H / log log H) myopic impossibility, explicitly leaving the H-gap, N-rate, and weaker-than-χ^2 accuracy laws open.
- **Golowich et al. · 9 Jun 2026** · [Theorem 1.1, p. 7, p. 7](<https://arxiv.org/pdf/2606.11437v1#page=7>) — Proves an Ω̃(H^2) total-query lower bound for unrestricted non-TTT algorithms under L_∞ error, which remains formally incomparable to myopic particle counts and leaves χ^2 and non-TV regimes open.
- **Iyengar · 16 Oct 2026** · [Sections 3–4, pp. 4–10, p. 5](<https://arxiv.org/pdf/2610.23255v1#page=5>) — Analyzes allocating test-time compute among sampling, mixing, and imperfect outcome verification without settling multi-step myopic particle-filter horizon scaling.

Outcome-only Best-of-N bounds without per-step resampling, non-myopic L_∞ total-query lower bounds incomparable to per-step particle counts under unconstrained depth-h queries, or TV bounds requiring D_{χ^2} strictly below N do not resolve these questions.

## Source

Noah Golowich, Carles Domingo-Enrich, Fan Chen, Dhruv Rohatgi, Dylan J. Foster, Raghav Singhal, Akshay Krishnamurthy · [Reject, Resample, Repeat: Understanding Parallel Reasoning in Language Model Inference](<https://arxiv.org/pdf/2603.07887v1#page=12>) · arXiv 2603.07887v1 · Section 5, p. 12, Theorems 3.2–3.9 and Footnote 5, pp. 6–8, and Remark F.3, p. 31.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-800) · [All questions](../../../README.md)
