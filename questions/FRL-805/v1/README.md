# When do non-convex neural optimization dynamics achieve coherence-based Bregman self-improvement, and how does generator-invariant rigidity extend to general convex sets?

FRL-805 · Revision 1 · Open question · Adapted from the formulation of 11 Nov 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-805.html)

Learning theory › Parametric dynamics and convex rigidity of coherence self-improvement · Label-free Bregman coherence projection for non-convex neural models and convex constraints · First-order SGD suboptimality threshold η_T and general convex generator-invariant rigidity

In distribution space, Bregman projection onto a convex coherence set C_coh is the unique mechanism guaranteeing Pythagorean label-free self-improvement, and exhibits generator-invariant rigidity on affine and polyhedral constraint sets. Bridging this theory to non-convex neural SGD dynamics, general curved convex constraints, and jointly learned invariance maps Φ remains open.

## Formulation

Let π_0 : X → Δ(Y) be a baseline model, π* an unknown ground truth in a closed convex coherence set C_coh ⊂ Π_all (e.g., π(x) = π(Φ(x)) or logical/calibration constraints), and B_F the Bregman divergence of a Legendre generator F. Exact projection π̂_F satisfies E[B_F(π* ‖ π̂_F)] ≤ E[B_F(π* ‖ π_0)] − E[B_F(π̂_F ‖ π_0)], while parametric training minimizes J_λ(θ) = E[B_F(π_θ(x) ‖ π_0(x))] + λ E[D(π_θ(x), π_θ(Φ(x)))] with suboptimality η = J_λ(θ̃) − inf_{π in Π_all} J_λ(π) and improvement margin −√(2η/α).

$$
\eta_T:=J_{\lambda}(\theta_T)-J_{\lambda}(\hat{\pi}_{\lambda})<\frac{\alpha}{2}\mathrm{Improv}_{\pi^*}(\hat{\pi}_{\lambda})^2,\quad \mathcal{T}(\Pi,\pi_0):=\{(x,x'):\hat{\pi}_F(x)=\hat{\pi}_F(x')\ \forall F\}.
$$

Resolve three open problems in coherence-based self-improvement: (1) analyze first-order non-convex neural SGD dynamics on J_λ(θ) to prove when optimization error η_T stays strictly below (α/2) Improv_{π*}(π̂_λ)^2; (2) extend dual-subspace parametrization and local generator-invariant rigidity beyond affine and polyhedral sets to general curved convex constraint sets (such as spectral, entropic, calibration, or KL-ball constraints); and (3) characterize joint learning of Φ and π without transformation bias overwhelming the coherence gain.

## What the evidence establishes

- **Huang et al. · 4 Dec 2024** · [Sections 3–4, pp. 7–13, p. 8](<https://arxiv.org/pdf/2412.01951v2#page=8>) — Analyzes label-free self-improvement through likelihood sharpening rather than convex coherence projections or Bregman Pythagorean guarantees.
- **Cordero-Encinar & Duncan · 23 Oct 2025** · [Sections 3–4, pp. 10–13, p. 11](<https://arxiv.org/pdf/2510.17472v2#page=11>) — Studies KL-tilted self-consistency updates without establishing general Bregman uniqueness, rigidity, or non-convex parametric coherence dynamics.
- **Block et al. · 25 Nov 2026** · [Sections 3–4, pp. 4–10, p. 5](<https://arxiv.org/pdf/2611.35277v1#page=5>) — Applies Bregman tilting to inference-time iterative LLM guidance with environment feedback rather than label-free parametric coherence projection.
- **Mohri et al. · 7 Dec 2026** · [Theorems 6.5, 8.4, 8.6, 9.1–9.2, Lemma 9.4, pp. 22–36, and Sections 11–12, pp. 51–52, p. 51](<https://arxiv.org/pdf/2511.08440v2#page=51>) — Proves Bregman projection uniqueness, multi-divergence orbit-averaging dichotomies, and affine/polyhedral rigidity, explicitly posing parametric SGD dynamics, general convex rigidity, and joint invariance learning as open.

Distribution-space projection proofs treating suboptimality η as a black box, rigidity proofs restricted to affine or polyhedral constraints with relative-interior solutions, or fixed known invariance maps Φ do not settle these open problems.

## Source

Mehryar Mohri, Jon Schneider, Yifan Wu · [Coherence Mechanisms for Provable Self-Improvement](<https://arxiv.org/pdf/2511.08440v2#page=51>) · arXiv 2511.08440v2 · Sections 11–12, pp. 51–52, Theorem 6.5, p. 22, and Theorems 9.1–9.2 and Lemma 9.4, pp. 32–36.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-805) · [All questions](../../../README.md)
