# What stochastic gradient dynamics drive Hessian spectral collapse across continual tasks, and how do they generalize to non-symmetric bootstrapped RL semi-gradients?

FRL-792 · Revision 1 · Open question · Adapted from the formulation of 26 Sept 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-792.html)

Optimization › Hessian spectral collapse in bootstrapped continual RL · Continual deep learning and non-stationary semi-gradient TD/actor-critic RL · Dynamical GGN fast-eigenspace decay and non-symmetric RL learnability threshold

In linearized supervised continual learning, collapsing the fast eigenspace of the Generalized Gauss–Newton matrix limits K-step task learnability, yet the causal link from finite-width SGD to spectral collapse remains empirical and the theory breaks down in deep RL where semi-gradient TD operators are non-symmetric and driven by moving targets and shifting policy occupancies.

## Formulation

Across continual tasks τ = 1, ..., T with step size η and K updates per task, let G_{LW, τ} = C_τ^{1/2} J_τ J_τ^T C_τ^{1/2} be the loss-weighted Gram matrix (spectrally equivalent to the Generalized Gauss–Newton matrix H_{GGN, τ} = J_τ^T C_τ J_τ), with fast eigenspace F_τ = {q : λ_q ≥ (1 − γ^{1/K})/η} and slow projector P_τ^S = I − P_τ^F. In linearized supervised regression, K-step υ-learnability requires γ ‖P_τ^S r_τ^{(0)}‖_2 ≤ √(2υ) (Lemma 4.7), whereas bootstrapped RL updates follow asymmetric semi-gradient Jacobians A_{TD}(θ) under endogenous policy shift d^{π_k} and moving Bellman targets.

$$
\frac{d}{d\tau}\mathrm{erank}_{\varepsilon}\bigl(H_{\mathrm{RL}}(\theta_{\tau},d^{\pi_{\tau}})\bigr)<0\quad\text{vs.}\quad\bigl\|P_{\mathcal{F}_{\tau}}^{\mathrm{RL}}\delta_{\mathrm{TD}}^{(0)}\bigr\|_2\ge c(\tau,K,\gamma)\|\delta_{\mathrm{TD}}^{(0)}\|_2.
$$

First, prove from stochastic gradient dynamics or singular learning theory why finite-width nonlinear continual training drives monotonic decay of the fast Hessian and GGN eigenspace rank. Second, extend the spectral-collapse learnability threshold and curvature-preserving regularization (such as L_2-ER) to non-symmetric bootstrapped RL semi-gradient operators under coupled policy and Bellman-target non-stationarity.

## What the evidence establishes

- **Lyle et al. · 27 Nov 2023** · [Sections 3–4, pp. 4–7, p. 5](<https://arxiv.org/pdf/2303.01486v4#page=5>) — Introduces empirical neural-tangent-kernel rank diagnostics and links curvature degradation to plasticity loss in deep reinforcement learning.
- **Lewandowski et al. · 5 Oct 2024** · [Sections 3–4, pp. 3–7, p. 4](<https://arxiv.org/pdf/2312.00246v4#page=4>) — Empirically links declining partial-Hessian stable rank and vanishing curvature directions to plasticity loss in continual supervised training.
- **Joudaki et al. · 17 May 2026** · [Section 3, Theorem 3.1, pp. 5–7, p. 6](<https://arxiv.org/pdf/2510.00304v3#page=6>) — Analyzes rank-expansion and invariant-manifold attraction in continual gradient dynamics without characterizing full GGN spectral collapse under RL semi-gradients.
- **Prakash et al. · 29 May 2026** · [Lemmas 4.6–4.7, p. 5, Section 6, pp. 6–8, and Sections 8–9, p. 9, p. 5](<https://arxiv.org/pdf/2509.22335v3#page=5>) — Proves linearized NTK fast-eigenspace learnability bounds, proposes L_2-ER, and explicitly leaves dynamical proofs of Hessian spectral collapse and adaptation to non-stationary RL dynamics open.

Static frozen-gate NTK proofs under squared supervised loss, deep-linear KFAC regularizer analyses with i.i.d. targets, or purely empirical Hessian-rank correlations do not establish causal finite-width SGD collapse dynamics or non-symmetric RL semi-gradient thresholds.

## Source

Arjun Prakash, Naicheng He, Kaicheng Guo, Saket Tiwari, Tyrone Serapio, Ruo Yu Tao, Amy Greenwald, George Konidaris · [Spectral Collapse Drives Loss of Plasticity in Deep Continual Learning](<https://arxiv.org/pdf/2509.22335v3#page=9>) · ICML 2026 · arXiv 2509.22335v3 · Sections 8–9, p. 9, Lemmas 4.6–4.7, p. 5, and Section 6, pp. 6–8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-792) · [All questions](../../../README.md)
