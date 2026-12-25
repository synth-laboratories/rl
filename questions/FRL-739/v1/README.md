# What is the minimax model-free trajectory sample complexity of learning the top-k Laplacian eigenbasis via Graph Drawing Objectives in non-reversible MDPs?

FRL-739 · Revision 1 · Open question · Adapted from the formulation of 9 Mar 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-739.html)

Representation learning › Model-free Laplacian representation learning · Non-reversible ergodic MDPs under trajectory sampling · Minimax trajectory sample complexity in (k, λ_2, Δ_k, ε)

Graph Drawing Objectives (GDO, GGDO, and ALLO) eliminate rotational ambiguity and yield population value-approximation bounds governed by Fiedler algebraic connectivity λ_2 and spectral gap λ_{k+1} − λ_k. Yet the sharp model-free trajectory sample complexity of learning the top-k Laplacian eigenbasis in non-reversible MDPs remains open.

## Formulation

Consider an ergodic Markov chain induced by a possibly non-reversible policy π with transition matrix P and stationary distribution φ (Φ = diag(φ)), and define the Φ-self-adjoint symmetrized MDP Laplacian L = I − (P + Φ^(−1) P^T Φ)/2 with eigenvalues 0 = λ_1 strictly below λ_2 ≤ ... ≤ λ_{|S|} and Φ-orthonormal eigenvectors Ψ = [u_1, ..., u_k]. Given only model-free trajectory transitions (s_t, s_{t+1}), let Δ_k = λ_{k+1} − λ_k strictly above 0 and let N_Lap(k, ε, δ) denote the trajectory sample complexity required to learn a rank-k representation Ψ̂_N achieving ‖Π_Ψ^Φ − Π_{Ψ̂_N}^Φ‖_Φ ≤ ε and matching the connectivity-governed value error bound.

$$
\|v-\hat{v}_k\|_{\Phi}\le \frac{\|\bar{r}\|_{\Phi}}{\sqrt{\lambda_2\lambda_{k+1}}}+\|v\|_{\Phi}\sqrt{\frac{2\varepsilon_{\mathrm{GDO}}}{\Delta_k}},\qquad N_{\mathrm{Lap}}=\Theta\bigl(\mathrm{poly}(k,\lambda_2^{-1},\Delta_k^{-1},\varepsilon^{-1})\bigr).
$$

What is the tight minimax model-free trajectory sample complexity N_Lap(k, ε, δ; λ_2, Δ_k) (both from a single Markovian trajectory and with episodic resets) of learning the top-k Laplacian eigenbasis via GDO, ALLO, or AGDO in non-reversible MDPs—pinning down the sharp exponents in (k, λ_2^(−1), Δ_k^(−1), ε^(−1), log |S|) and certifying convergence of dual/barrier variables without reversibility?

## What the evidence establishes

- **Wu et al. · 10 Oct 2018** · [Sections 3–4, pp. 4–6, p. 4](<https://arxiv.org/pdf/1810.04586v1#page=4>) — Introduces the sample-based Graph Drawing Objective (GDO) for learning Laplacian eigenfunctions from transitions, without finite-sample rates or rotational-ambiguity elimination.
- **Wang et al. · 12 Jul 2021** · [Appendix Theorem 1, pp. 11–14, p. 11](<https://arxiv.org/pdf/2107.05545v1#page=11>) — Introduces Generalized Graph Drawing (GGDO) eliminating rotational ambiguity at the population level, without finite-sample trajectory complexity guarantees.
- **Gomez et al. · 3 Apr 2024** · [Section 6, p. 9, p. 9](<https://arxiv.org/pdf/2310.10833v2#page=9>) — Introduces Augmented Lagrangian Laplacian Optimization (ALLO) recovering exact ordered eigenpairs without sensitive penalty tuning, explicitly leaving dual-variable convergence theory open.
- **Giorgi et al. · 10 Jun 2026** · [Section 3, Theorem 3.3 and Lemmas 3.4–3.6, pp. 4–6, and Section 7, p. 9, p. 9](<https://arxiv.org/pdf/2603.08558v3#page=9>) — Proves value-approximation bounds linking GDO error and truncation to (λ_2, Δ_k) under oracle Assumptions 3.1–3.2 for non-reversible chains, explicitly leaving model-free trajectory sample complexity open.

Population-level eigenvector uniqueness proofs, oracle bounds assuming ε_GDO-accurate representations and exact Φ-projections, or model-based matrix-perturbation bounds requiring explicit access to P do not establish the model-free trajectory sample complexity.

## Source

Tommaso Giorgi, Pierriccardo Olivieri, Keyue Jiang, Laura Toni, Matteo Papini · [Impact of Connectivity on Laplacian Representations in Reinforcement Learning](<https://arxiv.org/pdf/2603.08558v3#page=9>) · arXiv 2603.08558v3 · Section 3, Theorem 3.3 and Lemmas 3.4–3.6, pp. 4–6, and Section 7, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-739) · [All questions](../../../README.md)
