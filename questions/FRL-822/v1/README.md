# Can computationally tractable parametric Policy Mirror Descent overcome contextual coupling for deterministic and implicit generative (diffusion) policies?

FRL-822 · Revision 1 · Open question · Adapted from the formulation of 27 Feb 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-822.html)

Optimization › Parametric PMD for deterministic and diffusion actors · Standalone parametric actor-critic with contextual coupling across states · Tractable Õ(1/√N) regret without explicit log-density score functions

Standalone parametric actors suffer Ω(1) contextual-coupling regret under naive local updates, and recent breakthroughs (LSPU, DRPU, AMPO) resolve this only for explicit log-density stochastic policies with smooth score functions ∇_θ log π_θ or exact mirror-projection oracles. Extending parametric PMD theory to deterministic and implicit diffusion or flow-matching policies remains open.

## Formulation

Let Π_Θ = {π_θ : θ in Θ ⊂ ℝ^d} be a standalone parametric actor class (distinct from the critic class F) trained from offline data D with single-policy concentrability C = ‖d^(π_cp) / d_D‖_∞ (or online rollouts). Unlike tabular state-wise PMD, shared parameters θ couple updates across states. While LSPU and DRPU eliminate contextual coupling for explicit log-density classes using ∇_θ log π_θ, deterministic actors π_θ(s) = δ_{μ_θ(s)} and implicit generative diffusion policies π_θ(·|s) = (T_{θ,s})_# N(0, I) lack tractable log-densities and score functions.

$$
J(\pi_{\mathrm{cp}})-J(\hat{\pi})\le\widetilde{O}\!\Bigl(\frac{\mathrm{poly}(C,H,d_{\mathrm{eff}})}{\sqrt{N}}\Bigr)+O(\varepsilon_{\mathrm{approx}})\quad\text{for }\pi_\theta=\delta_{\mu_\theta}\text{ or diffusion }\pi_\theta.
$$

Does there exist a computationally tractable parametric Policy Mirror Descent or actor-critic update (avoiding state-wise enumeration, explicit log-density regularity, and exact inner projection oracles) that neutralizes contextual coupling and achieves Õ(poly(C, H, d_eff) / √N) + O(ε_approx) regret for deterministic policies and implicit generative policies such as diffusion or flow-matching actors?

## What the evidence establishes

- **Lan · 6 Apr 2022** · [Sections 3–5, Lemma 4, p. 8, p. 8](<https://arxiv.org/pdf/2102.00135v6#page=8>) — Establishes linear convergence and O(ε^(−2)) sample complexity for tabular state-wise Policy Mirror Descent without parameter coupling across states.
- **Cheng et al. · 5 Jul 2022** · [Section 3–4, pp. 4–7, p. 5](<https://arxiv.org/pdf/2202.02446v2#page=5>) — Proves offline actor-critic regret guarantees only for implicit state-wise mirror-descent policies rather than standalone parametric actors.
- **Alfano et al. · 13 Feb 2024** · [Theorems 4.2–4.4 and Appendix A.3, Future work, p. 23, p. 23](<https://arxiv.org/pdf/2301.13139v4#page=23>) — Proves linear convergence for general-parameterization PMD (AMPO) using exact mirror-projection oracles, explicitly leaving explicit-update implementability and sample complexity open.
- **Li et al. · 10 Nov 2026** · [Proposition 2, Section 5, pp. 7–9, and Section 6, p. 10, p. 10](<https://arxiv.org/pdf/2602.23811v6#page=10>) — Identifies Ω(1) contextual-coupling regret for naive parametric updates, resolves explicit log-density policies via LSPU and DRPU, and explicitly poses deterministic and diffusion policies as an open problem.

State-wise tabular PMD analyses, offline actor-critic bounds for implicit non-parametric policies, general-parameterization AMPO bounds assuming exact inner mirror projections, or parametric PMD guarantees requiring bounded smooth log-density scores ∇_θ log π_θ do not resolve deterministic or implicit generative actors.

## Source

Xiang Li, Yuheng Zhang, Nan Jiang · [Beyond State-Wise Mirror Descent: Offline Policy Optimization with Parametric Policies](<https://arxiv.org/pdf/2602.23811v6#page=10>) · arXiv 2602.23811v6 · Proposition 2, Section 5, pp. 7–9, and Section 6, Conclusion, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-822) · [All questions](../../../README.md)
