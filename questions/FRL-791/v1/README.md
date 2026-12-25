# Do nonlinear loss-of-plasticity manifolds trap finite-step SGD, what normal-curvature law governs escape time, and does recovery restore fresh-initialization generalization?

FRL-791 · Revision 1 · Open question · Adapted from the formulation of 1 Oct 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-791.html)

Optimization › Nonlinear loss-of-plasticity manifolds and escape dynamics · Continual non-stationary deep learning under finite-step SGD and Adam · Curved LoP manifold existence, normal-curvature escape time and OOD recovery

Affine frozen-unit and cloned-unit manifolds are invariant traps for gradient descent, SGD, momentum, and Adam across arbitrary continual task sequences, yet practical neural training exhibits broader plasticity collapse. Whether curved nonlinear LoP manifolds exist, how normal-bundle curvature governs perturbation escape time, and whether recovered networks match fresh-initialization generalization remain open.

## Formulation

Let parameters θ(t) in Θ ⊆ ℝ^p evolve under gradient flow or discrete SGD/Adam across a non-stationary sequence of tasks τ = 1, 2, .... A submanifold M ⊂ Θ is a functional Loss-of-Plasticity (LoP) manifold if ∇_θ L_τ(θ) in T_θ M for all θ in M and all tasks τ. While affine frozen-unit manifolds M_F and equitable cloned-unit manifolds M_C are exact invariant traps (Theorem 2.1) approached by rich-regime rank dynamics (Theorem 3.1), curved manifolds, normal-bundle Hessian spectra ∇^2_⊥ L|_M, and post-escape generalization risk R_gen remain uncharacterized.

$$
\nabla_{\theta}L_{\tau}\in T_{\theta}\mathcal{M}_{\mathrm{NL}},\quad T_{\mathrm{esc}}(\sigma,\nabla^2_{\perp}L|_{\mathcal{M}}),\quad \mathbb{E}[\mathcal{R}(\theta_{\mathrm{rec}})]\le\mathbb{E}[\mathcal{R}(\theta_{\mathrm{fresh}})]+o(1).
$$

Resolve three coupled dynamical-systems questions for continual loss of plasticity: (1) do non-affine curved LoP manifolds exist and attract finite-step SGD or Adam in practical deep networks; (2) how does the normal-bundle Hessian spectrum ∇^2_⊥ L|_M determine the minimum perturbation scale and step count required to escape a saddle LoP manifold; and (3) once escaped via noise, shrink-and-perturb, or neuron regeneration, can post-recovery trajectories match the out-of-distribution generalization of a freshly initialized network?

## What the evidence establishes

- **Abel et al. · 1 Dec 2023** · [Sections 2–4, pp. 3–8, p. 5](<https://arxiv.org/pdf/2307.11046v2#page=5>) — Formalizes continual reinforcement learning as perpetual non-stationary adaptation where agents must retain ongoing learning capacity across unbounded experience.
- **Dohare et al. · 9 Apr 2024** · [Sections 2–4, pp. 3–10, p. 4](<https://arxiv.org/pdf/2306.13812v3#page=4>) — Establishes continual plasticity collapse across supervised and RL benchmarks and introduces Continual Backpropagation empirically without manifold escape proofs.
- **Lyle et al. · 29 Feb 2024** · [Sections 3–5, pp. 5–12, p. 6](<https://arxiv.org/pdf/2402.18762v1#page=6>) — Empirically disentangles normalization, weight decay, and feature-rank pathologies behind plasticity loss without proving escape-time or post-recovery generalization laws.
- **Joudaki et al. · 17 May 2026** · [Definition 2.1, p. 3, Theorems 2.1–2.2, pp. 4–5, Theorem 3.1, p. 6, and Section 5, p. 9, p. 4](<https://arxiv.org/pdf/2510.00304v3#page=4>) — Proves affine frozen- and cloned-unit LoP manifolds trap first-order optimizers and explicitly poses curved nonlinear LoP manifolds, normal-curvature escape dynamics, and post-recovery generalization equivalence as open.

Analyses restricted to affine frozen- or cloned-unit subspaces, training-loss-only recovery experiments that do not certify out-of-distribution generalization, or empirical perturbation benchmarks where Vision Transformers fail to leave cloned manifolds do not settle these questions.

## Source

Amir Joudaki, Giulia Lanzillotta, Mohammad Samragh Razlighi, Iman Mirzadeh, Keivan Alizadeh, Thomas Hofmann, Mehrdad Farajtabar, Fartash Faghri · [Barriers for Learning in an Evolving World: Mathematical Understanding of Loss of Plasticity](<https://arxiv.org/pdf/2510.00304v3#page=9>) · ICLR 2026 · arXiv 2510.00304v3 · Section 5, p. 9, Definition 2.1, p. 3, and Theorem 2.1, p. 4.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-791) · [All questions](../../../README.md)
