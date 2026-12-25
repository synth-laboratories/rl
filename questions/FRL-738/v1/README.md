# What is the exact stability–approximation–sample-complexity Pareto frontier for learning reward-agnostic off-policy TD(0)-stable representations without paying the non-normal eigenbasis condition number?

FRL-738 · Revision 1 · Open question · Adapted from the formulation of 10 Jul 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-738.html)

Representation learning › Off-policy TD(0)-stable representations · Non-reversible Markov chains under mismatched off-policy sampling · Stability–approximation–sample-complexity frontier

In off-policy linear TD(0), SVD and Successor Representations minimize value error yet can diverge, safe symmetrized Laplacians guarantee stability yet approximate poorly, and invariant Schur subspaces suffer perturbation fragility scaling with the non-normal eigenbasis condition number κ_Ξ(A). Whether any reward-agnostic spectral learner escapes this three-way barrier remains open.

## Formulation

Consider off-policy linear TD(0) evaluation of target policy π (transition matrix P^π in ℝ^{n × n}, discount γ in (0, 1)) under a mismatched sampling distribution ξ in Δ(S) with Ξ = diag(ξ). A d-dimensional Ξ-orthonormal representation Φ in ℝ^{n × d} is off-policy TD(0)-stable (Φ in S_d(P^π, γ, Ξ)) if every eigenvalue of A_Φ = Φ^T Ξ (I − γ P^π) Φ has strictly positive real part. Let Π_Φ = Φ Φ^T Ξ be the Ξ-orthogonal projector and define E_stab(d) = inf_{Φ in S_d} sup_{‖r‖_Ξ ≤ 1} ‖(I − Π_Φ)(I − γ P^π)^(−1) r‖_Ξ.

$$
\mathcal{E}_{\mathrm{stab}}(d;P^{\pi},\gamma,\Xi):=\inf_{\Phi\in\mathcal{S}_d}\sup_{\|r\|_{\Xi}\le 1}\bigl\|(I-\Pi_{\Phi})(I-\gamma P^{\pi})^{-1}r\bigr\|_{\Xi},\qquad \kappa_{\Xi}(A)\text{-free }N_{\mathrm{stab}}(d,\varepsilon,\delta).
$$

First, what is the sharp approximation penalty E_stab(d; P^π, γ, Ξ) relative to the unconstrained optimal singular value σ_{d+1}((I − γ P^π)^(−1))? Second, can a reward-agnostic sample-based algorithm learn a provably off-policy TD(0)-stable representation Φ̂_N achieving near-optimal value approximation with sample complexity poly(d, (1 − γ)^(−1), ε^(−1)) independent of the non-normal eigenbasis condition number κ_Ξ(A)?

## What the evidence establishes

- **Ghosh & Bellemare · 2 Oct 2020** · [Propositions 3.3–3.4, p. 5, Theorems 4.1–4.3 and Proposition 4.3, pp. 5–7, and Section 5, p. 8, p. 8](<https://arxiv.org/pdf/2007.05520v2#page=8>) — Establishes stability criteria for SVD, SR, Schur, Krylov, and safe Laplacian bases, proves SR/SVD can destabilize off-policy TD(0), and exposes the κ_Ξ(A) perturbation barrier for invariant subspaces.
- **Lyle et al. · Apr 2021** · [Section 4, Theorems 4.1 and 4.3, pp. 5–6, p. 5](<https://proceedings.mlr.press/v130/lyle21a/lyle21a.pdf#page=5>) — Analyzes spectral alignment of auxiliary tasks in continuous-time representation dynamics under on-policy/uniform weighting, without proving off-policy TD(0) stability or finite-sample guarantees for non-normal P^π.
- **Le Lan et al. · 1 Mar 2022** · [Section 1, pp. 1–3, and Section 4, pp. 6–8, p. 1](<https://arxiv.org/pdf/2203.00543v1#page=1>) — Quantifies generalization and effective dimension of fixed state representations in batch evaluation, without addressing off-policy TD(0) bootstrapping stability.

Modified off-policy TD algorithms with fixed features (such as GTD, TDC, or emphatic TD), on-policy coupled TD feature-flow results, or stability guarantees restricted to reversible/normal transition matrices do not resolve representation-induced off-policy TD(0) stability.

## Source

Dibya Ghosh, Marc G. Bellemare · [Representations for Stable Off-Policy Reinforcement Learning](<https://arxiv.org/pdf/2007.05520v2#page=8>) · arXiv 2007.05520v2 · Propositions 3.3–3.4, p. 5, Theorems 4.1–4.3, pp. 5–7, and Section 5, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-738) · [All questions](../../../README.md)
