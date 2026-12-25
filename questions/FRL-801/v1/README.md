# What distribution-level threshold separates multi-class finite-sample convergence from class collapse in unsupervised Test-Time Adaptation, and does momentum accelerate recovery?

FRL-801 · Revision 1 · Open question · Adapted from the formulation of 18 Oct 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-801.html)

Optimization › Multi-class recovery versus collapse in unsupervised TTA · Non-stationary unlabeled multi-class streams under covariate and label shift · Distribution-level collapse threshold Γ_K, endogenous alignment and momentum speedup

Population gradient descent with conjugate pseudo-labels is understood only for binary classification, while minimax recovery-complexity bounds for streaming unsupervised Test-Time Adaptation assume exogenous local gradient alignment and strong convexity that fail empirically under temporal correlation and label shift. Sharp multi-class finite-sample convergence-vs-collapse thresholds, endogenous alignment conditions, and momentum speedups remain open.

## Formulation

A pretrained classifier f_{θ_1} : X → ℝ^K (K ≥ 2) receives a non-stationary unlabeled test stream {D_t}_{t=1}^T of mini-batches |D_t| = B from shifting φ-mixing distributions {P_t} under covariate and label shift, updating θ_{t+1} = θ_t − η ∇_θ ψ̂_t(θ_t) via an unsupervised proxy loss ψ such as Shannon entropy or convex-conjugate pseudo-labels. Under local (α, ζ)-gradient alignment ⟨∇ψ_t, ∇ℓ_t⟩ ≥ α ‖∇ℓ_t‖^2 − ζ and strong convexity, (ε, δ)-recovery time τ(ε, δ) lies between Ω(C_φ / (B α (√(ζ + 2 α ε) + √ζ)^2)) and O((C_φ / (B α^2 ε)) log((Δ_W + ε)/ε)).

$$
\tau(\varepsilon,\delta)\in\Bigl[\Omega\Bigl(\frac{C_{\phi}}{B\alpha(\sqrt{\zeta+2\alpha\varepsilon}+\sqrt{\zeta})^2}\Bigr),\ O\Bigl(\frac{C_{\phi}}{B\alpha^2\varepsilon}\log\frac{\Delta_W+\varepsilon}{\varepsilon}\Bigr)\Bigr],\quad \Gamma_K(B,\psi).
$$

Establish distribution-level necessary and sufficient conditions (without assuming exogenous local (α, ζ)-alignment or strong convexity) determining when multi-class (K ≥ 3) finite-sample mini-batch unsupervised TTA converges toward Bayes risk versus suffering single-class collapse under combined covariate and label shift, and determine whether momentum or second-order TTA provably beats vanilla GD recovery and Ω(log t) logistic-conjugate rates.

## What the evidence establishes

- **Sun et al. · 1 Jul 2020** · [Section 3, Theorem 1, pp. 4–5, p. 4](<https://arxiv.org/pdf/1909.13231v3#page=4>) — Proves one-step risk reduction for self-supervised Test-Time Training under convex losses assuming positive inner product between main and auxiliary gradients.
- **Wang & Wibisono · 26 Feb 2023** · [Propositions 1–3, pp. 6–8, and Section 6, pp. 9–10, p. 8](<https://arxiv.org/pdf/2210.10019v4#page=8>) — Analyzes binary population gradient descent for hard and conjugate pseudo-labels, explicitly leaving multi-class dynamics, finite-sample SGD, and momentum acceleration open.
- **Hardt & Sun · 2 Feb 2024** · [Sections 2–4, pp. 3–8, p. 4](<https://arxiv.org/pdf/2305.18466v3#page=4>) — Demonstrates online test-time fine-tuning on retrieved neighbors for language models without establishing unsupervised multi-class collapse boundaries.
- **Zhou et al. · 9 Jun 2026** · [Theorems 3.3 and 3.9, pp. 5–7, Section 5.2, p. 9, and Section 7, p. 9, p. 6](<https://arxiv.org/pdf/2605.28057v2#page=6>) — Establishes minimax (ε, δ)-recovery complexity under assumed local (α, ζ)-alignment and strong convexity, while empirically showing alignment turns negative and Tent collapses under correlated streams.

Binary population-only analyses, recovery bounds that assume exogenous local (α, ζ)-alignment and strong convexity rather than deriving them from shift geometry, or heuristic reset/filtering recipes without collapse thresholds do not settle the problem.

## Source

Jun-Kun Wang, Andre Wibisono · [Towards Understanding GD with Hard and Conjugate Pseudo-labels for Test-Time Adaptation](<https://arxiv.org/pdf/2210.10019v4#page=9>) · ICLR 2023 · arXiv 2210.10019v4 · Section 6, pp. 9–10, and Proposition 3, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-801) · [All questions](../../../README.md)
