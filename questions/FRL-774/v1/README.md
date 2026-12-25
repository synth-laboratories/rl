# When do jointly trained nonlinear self-predictive latent world models converge without collapse, and what separates EMA from detached stop-gradient target encoders?

FRL-774 · Revision 1 · Open question · Adapted from the formulation of 17 Jan 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-774.html)

Representation learning › Nonlinear convergence and EMA rank preservation in self-predictive RL · Joint actor-critic and self-predictive latent world-model optimization under sparse rewards · Nonlinear non-collapse convergence and EMA-versus-stop-gradient latent rank separation

In the idealized linear continuous-time regime without RL losses, self-predictive latent dynamics preserve representation rank identically for detached stop-gradient and exponential moving average (EMA) target encoders. Yet under nonlinear joint RL-plus-auxiliary training with sparse rewards, EMA preserves rank while detached targets collapse—and nonlinear convergence and non-contractive latent value bounds remain open.

## Formulation

A self-predictive RL agent jointly optimizes an encoder f_φ : H_t → Z, latent transition model g_θ : Z × A → Z, and actor-critic (π_ν, Q_ω) via L_RL(φ, ω, ν) + λ L_ZP(φ, θ), where L_ZP = E[‖g_θ(f_φ(h), a) − sg(f_{φ̄}(h'))‖_2^2] uses either a detached target (φ̄ = φ) or an EMA target (φ̄ ← (1 − τ) φ̄ + τ φ). In continuous-time linear ODEs with L_RL = 0 and equilibrium θ, d(Φ^T Φ)/dt = 0 holds identically for detached and EMA targets, contradicting the stark empirical rank separation in sparse-reward POMDPs, while DeepMDP value-difference bounds additionally require contractive latent Lipschitz constants K_{P̄} strictly below 1/γ.

$$
\text{Linear, }\mathcal{L}_{\mathrm{RL}}=0:\ \frac{d}{dt}(\Phi_t^{\top}\Phi_t)=0\quad\text{vs.}\quad\text{Nonlinear }\nabla(\mathcal{L}_{\mathrm{RL}}+\lambda\mathcal{L}_{\mathrm{ZP}}):\ \mathrm{rank}(Z_{\mathrm{EMA}})\gg\mathrm{rank}(Z_{\mathrm{det}}).
$$

First, establish convergence and non-collapse guarantees for joint nonlinear optimization of L_RL(φ, ω, ν) + λ L_ZP(φ, θ) beyond linear auxiliary-only ODEs. Second, mathematically characterize the finite-step or nonlinear mechanism separating EMA target encoders (τ strictly below 1) from detached stop-gradient targets (τ = 1) in preserving latent rank under sparse rewards. Third, relax the contractive condition K_{P̄} strictly below 1/γ in latent DeepMDP value-difference bounds.

## What the evidence establishes

- **Ni et al. · 21 Apr 2024** · [Theorem 3, p. 6, and Sections 5.3 and 6, p. 10, p. 10](<https://arxiv.org/pdf/2401.08898v3#page=10>) — Proves linear rank preservation for action-conditioned POMDP self-prediction, empirically documents the EMA-versus-detached rank gap under sparse rewards, and explicitly poses joint nonlinear convergence and the EMA separation.
- **Tang et al. · 6 Dec 2022** · [Sections 4–5, pp. 4–5, and Section 8, p. 10, p. 10](<https://arxiv.org/pdf/2212.03319v1#page=10>) — Derives continuous-time linear ODE dynamics for self-predictive RL under symmetric transitions without RL losses, leaving non-symmetric and nonlinear joint dynamics open.
- **Gelada et al. · 6 Jun 2019** · [Lemma 1 and Theorem 1, p. 4, p. 4](<https://arxiv.org/pdf/1906.02736v1#page=4>) — Proves DeepMDP latent value-difference bounds under contractive latent dynamics K_{P̄} strictly below 1/γ, explicitly leaving non-contractive dynamics open.
- **Kemertas & Aumentado-Armstrong · 27 Oct 2021** · [Section 5, p. 10, p. 10](<https://arxiv.org/pdf/2110.14096v1#page=10>) — Documents sparse-reward embedding collapse in bisimulation-based latent dynamics and shows empirical norm constraints mitigate collapse without a nonlinear convergence theory.

Linear auxiliary-only ODE stability analyses (including suboptimal equilibrium characterization under frozen RL losses), empirical rank ablations without finite-step nonlinear separation proofs, or contractive latent-dynamics guarantees do not settle these questions.

## Source

Tianwei Ni, Benjamin Eysenbach, Erfan Seyedsalehi, Michel Ma, Clement Gehring, Aditya Mahajan, Pierre-Luc Bacon · [Bridging State and History Representations: Understanding Self-Predictive RL](<https://arxiv.org/pdf/2401.08898v3#page=10>) · ICLR 2024 · arXiv 2401.08898v3 · Section 4.2, Theorem 3, p. 6, and Sections 5.3 and 6, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-774) · [All questions](../../../README.md)
