# What geometric criterion characterizes unhackable proxy rewards on infinite zero-measure policy manifolds, and what is the tight non-pessimistic Goodhart regret frontier?

FRL-760 · Revision 1 · Open question · Adapted from the formulation of 27 Sept 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-760.html)

Optimization › Unhackable proxy geometry and Goodhart regret frontier · Infinite zero-measure policy manifolds and STARC-bounded reward uncertainty · Necessary-and-sufficient unhackability criterion and tight Goodhart regret

Unhackable proxy rewards are completely characterized on finite policy sets and on policy sets with nonempty occupancy interior, yet realistic RL optimizes over infinite zero-measure policy manifolds where unhackability hinges on uncharacterized boundary geometry. In parallel, worst-case STARC/angular Goodhart safeguards are overly pessimistic, leaving the sharp Goodhart regret frontier open.

## Formulation

In a finite discounted MDP (S, A, T, μ_0, γ) with occupancy polytope Ω = {η^π : π in Π} and return J_R(π) = ⟨η^π, R⟩, proxy reward R̃ is unhackable for true reward R on policy subset Π̂ ⊆ Π if J_{R̃}(π_1) strictly below J_{R̃}(π_2) implies J_R(π_1) ≤ J_R(π_2) for all π_1, π_2 in Π̂. Under canonical occupancy-subspace projection M_τ (STARC metrics), define the angular uncertainty cone F_{R̃}^θ = {R_0 : ∠(M_τ R_0, M_τ R̃) ≤ θ, ‖M_τ R_0‖_2 = ‖M_τ R̃‖_2}.

$$
\mathfrak{R}^*(\Omega,\widetilde{R},\theta):=\inf_{\mathcal{A}}\sup_{R_0\in\mathcal{F}_{\widetilde{R}}^{\theta}}\bigl[J_{R_0}(\pi^*_{R_0})-J_{R_0}(\mathcal{A})\bigr]\quad \text{s.t.}\quad J_{R_0}(\mathcal{A})\ge J_{R_0}(\pi_{\mathrm{ref}}).
$$

First, give a necessary and sufficient geometric characterization of pairs (Π̂, R) on infinite zero-measure policy sets (int_Ω(η(Π̂)) = ∅) that admit non-trivial exact or ε-approximate unhackable proxy rewards R̃ not order-equivalent to R. Second, determine the tight minimax Goodhart regret frontier R*(Ω, R̃, θ) and sharp phase-transition threshold separating safe proxy optimization from catastrophic Goodhart degradation under STARC or correlation bounds.

## What the evidence establishes

- **Skalse et al. · 5 Mar 2025** · [Theorems 1–3, Figure 5, p. 8, and Section 6.1, p. 9, p. 9](<https://arxiv.org/pdf/2209.13085v2#page=9>) — Characterizes unhackable proxies on open-interior and finite policy sets while demonstrating via Figure 5 that infinite zero-measure policy sets exhibit unresolved geometric behavior.
- **Karwowski et al. · 13 Oct 2023** · [Theorem 1, Corollary 1, Propositions 4–5, pp. 8–9, and Section 6, pp. 9–10, p. 10](<https://arxiv.org/pdf/2310.09144v1#page=10>) — Derives worst-case Goodhart-free early stopping and cone regularization but notes 10%–44% true-reward forfeiture and leaves a tight proxy-discrepancy Goodhart characterization open.
- **Skalse et al. · 12 Dec 2024** · [Sections 3–4, pp. 5–9, p. 6](<https://arxiv.org/pdf/2309.15257v3#page=6>) — Proves STARC metrics are sound, complete, and bilipschitz-universal for worst-case regret across reward differences, without sharp constants or non-pessimistic Goodhart phase transitions.
- **Laidlaw et al. · 13 Mar 2025** · [Section 5, Theorem 5.1, p. 7, p. 7](<https://arxiv.org/pdf/2403.03185v4#page=7>) — Proves a sufficient χ² occupancy-regularized lower bound mitigating reward hacking for r-correlated proxies, without matching tightness across arbitrary MDP geometries.

Impossibility theorems requiring η(Π̂) to contain a relatively open subset of Ω, finite-set indifference-span characterizations, bilipschitz worst-case STARC bounds with loose constants, or sufficient-only χ²-regularized proxy bounds do not resolve either problem.

## Source

Joar Skalse, Nikolaus H. R. Howe, Dmitrii Krasheninnikov, David Krueger · [Defining and Characterizing Reward Hacking](<https://arxiv.org/pdf/2209.13085v2#page=9>) · arXiv 2209.13085v2 · Sections 5–6.1, pp. 8–9, and Figure 5, p. 8, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-760) · [All questions](../../../README.md)
