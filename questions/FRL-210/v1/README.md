# How many reconstruction steps let latent feedback stabilize the original system?

FRL-210 · Revision 1 · Open question · Posed 29 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-210.html)

Representation learning › Latent feedback control · Two-state nonnormal dynamics · Minimum reconstruction horizon

Even if feedback stabilizes a learned one-dimensional model, it can leave the original system unstable. How far ahead should the training loss evaluate reconstruction to guarantee stability in both systems?

## Formulation

Take the noiseless system xₜ₊₁=Aηxₜ+Buₜ, where Aη is upper triangular with diagonal entries λᵤ and λₛ and positive off-diagonal entry η. Assume λᵤ exceeds one, |λₛ| is below one, and B=(b₁,b₂)ᵀ with b₁≥0 and positive b₂. Draw x₀∼N(0,σₓ²I) and each uₜ∼N(0,σᵤ²/T) independently with positive variances. Let M_T be the set of global minimizers over a linear encoder E, decoder D and scalar latent dynamics zₜ₊₁=Lzₜ+Huₜ. Use the same inputs and z₀=Ex₀ in the latent rollout. The population loss averages squared reconstruction error between Dzₜ and xₜ over t=0,…,T, adds λ_f times the averaged squared error between zₜ and Exₜ over t=1,…,T, and adds λ_r R(E). Fix positive weights λ_f, λ_r and an admissible regularizer R from Definition 4.7.

$$
T_*=\min\{T\ge1:\mathcal M_T\ne\varnothing,\ \forall (E,D,L,H)\in\mathcal M_T,\ \varnothing\ne\mathcal K(L,H)\subseteq\{K:\rho(A_\eta+BKE)<1\}\}
$$

Let K(L,H) denote the gains that minimize sup over complex |z|≥1 of |z−L−HK|⁻¹ among gains |K|≤M₀ with |L+HK| strictly below one. Use M₀=λᵤ√(Δ²+η²)/[(b₁Δ+b₂η)√σ₀], with Δ=λᵤ−λₛ and σ₀ from admissibility. In this scalar latent model, R is nonnegative and vanishes when EEᵀ=1. Admissibility gives σ₀≤EEᵀ≤σ₁ whenever R(E)≤ε₀ for some positive ε₀ and positive σ₀≤1≤σ₁. Characterize the first horizon at which every global training minimizer admits this controller and every minimizing gain also stabilizes the original system. The display makes first success the convention and assigns infinity if no horizon qualifies.

## What the evidence establishes

- **Lutkus et al. · 29 Oct 2026** · [Theorem 5.8 and Equation (5.12), p. 17](<https://arxiv.org/pdf/2610.40931v1#page=17>) — With one reconstruction step and sufficiently severe nonnormality relative to the loss parameters, every learned model has disjoint sets of gains that stabilize its latent dynamics and gains that stabilize the original system.
- **Lutkus et al. · 29 Oct 2026** · [Section 5.2 specialization of Corollary F.9 on p. 44, p. 18](<https://arxiv.org/pdf/2610.40931v1#page=18>) — The authors give a joint sufficient choice. With other plant and data parameters fixed, take T and λ_f above constant multiples of η⁸ and λ_r above a constant times η²/T for large η. Figure 3 reports stability at horizon two for one fixed η.
- **Lutkus et al. · 7 Jan 2026** · [Theorem 2, Stability Guarantee (Discrete Time), p. 6](<https://arxiv.org/pdf/2505.23210v2#page=6>) — An available latent Lyapunov certificate and a bound on conjugacy error give an invariant, attractive sublevel region of the original system. This transfer theorem takes the latent certificate and error bound as inputs.
- **Toso et al. · 6 Oct 2026** · [Theorem 1, Eq. (16), p. 8](<https://arxiv.org/pdf/2610.07540v1#page=8>) — With rich enough action inputs, exact recovery of an action sequence from endpoint latent states forces the encoder to be injective on the finite-horizon reachable subspace. This theorem concerns an endpoint inverse-dynamics loss.

The horizon counts training prediction steps in an exact population loss. Sample counts and numerical optimization errors are separate.

## Source

Paul Lutkus, Lars Lindemann, Stephen Tu · [Learning Stabilizing Latent Feedback Controllers via Multi-Step Backward Losses](<https://arxiv.org/pdf/2610.40931v1#page=18>) · arXiv 2610.40931v1 · Section 5.2, discussion following Figure 3, with Equation (5.10) on p. 17, p. 18.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-210) · [All questions](../../../README.md)
