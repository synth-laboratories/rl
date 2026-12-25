# What decoder-free latent world-model loss and learned-model regularity condition achieve polynomial sample complexity under state-action coverage in stochastic MDPs?

FRL-771 · Revision 1 · Open question · Adapted from the formulation of 15 Apr 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-771.html)

Learning theory › Decoder-free latent world-model losses under state-action coverage · Offline model-based RL in general stochastic MDPs under state-action coverage C_sa · Polynomial sample complexity via decoder-free losses and learned-model regularity

Observation-level MLE attains polynomial offline sample complexity under state-action coverage, whereas both standard decoder-free latent losses fail: self-predictive latent MLE suffers double-sampling entropy bias in stochastic MDPs, and multi-step reward prediction fails even with infinite stochastic data and needs Ω(2^H) samples even in deterministic MDPs with coverage two. Designing a tractable decoder-free loss—and verifiable model-side regularity conditions—that achieves polynomial sample complexity in general stochastic MDPs remains open.

## Formulation

Consider offline model-based RL from dataset D collected by behavior policy π_D with bounded state-action coverage C_sa(π) := max_{h,s,a} d_{M*}^π(s_h, a_h) / d_{M*}^{π_D}(s_h, a_h) ≤ C. A decoder-free latent world model learns an encoder φ : S → X and latent transitions P_lat : X × A → Δ(X) without modeling raw observations in S. Self-predictive latent MLE suffers unknown conditional-entropy bias H(P*_φ(· | s, a)), while multi-step open-loop reward regression (MuZero-style loss) fails under stochasticity with infinite data (Proposition 2) and incurs Ω(2^H) sample complexity under C_sa(π) ≤ 2 even in deterministic MDPs (Proposition 3) unless trajectory-level coverage holds.

$$
|J_M(\pi)-J_{M^*}(\pi)|\le\varepsilon\quad\text{in }\mathrm{poly}(H,|\mathcal{X}|,|\mathcal{A}|,C_{\mathrm{sa}},\log|\Phi|,\varepsilon^{-1})\text{ samples via decoder-free }\mathcal{L}(\phi,P_{\mathrm{lat}};\mathcal{D}).
$$

Design a tractable decoder-free loss L(φ, P_lat; D)—and identify verifiable model-side structural conditions on the learned model M (such as model-side coverage d_M^π / d_D or smoothness of V_M^π beyond linear-quadratic systems)—that guarantees |J_M(π) − J_{M*}(π)| ≤ ε with poly(H, |X|, |A|, C_sa, log|Φ|, ε^(−1)) samples in general stochastic MDPs under state-action coverage.

## What the evidence establishes

- **Jiang · 15 Apr 2024** · [Sections 4.1–4.2, Propositions 2–3, pp. 4–7, and Section 5, p. 8, p. 8](<https://arxiv.org/pdf/2404.09946v1#page=8>) — Proves the stochastic infinite-data failure and deterministic Ω(2^H) state-action-coverage lower bound for multi-step reward-prediction losses, diagnoses self-predictive latent MLE bias, and poses model-side regularity and general decoder-free losses as open.
- **Mhammedi et al. · Jul 2023** · [Theorem 3.2, p. 6, p. 6](<https://proceedings.mlr.press/v202/mhammedi23a/mhammedi23a.pdf#page=6>) — Shows contrastive multistep inverse kinematics recovers decoder-free latent states in Block MDPs using online exploration rather than general offline state-action coverage.
- **Misra et al. · 13 Nov 2019** · [Section 4, Theorem 1, p. 11, p. 11](<https://arxiv.org/pdf/1911.05815v1#page=11>) — Constructs decoder-free kinematic state abstractions in Block MDPs under online policy-cover exploration without addressing general stochastic offline coverage.
- **Somalwar et al. · 2 Apr 2025** · [Sections 3–4, pp. 4–7, p. 5](<https://arxiv.org/pdf/2504.01766v1#page=5>) — Characterizes when multi-step prediction mitigates compounding error in continuous control without establishing polynomial decoder-free latent learning under general stochastic state-action coverage.

Observation-space generative MLE, linear-quadratic-Gaussian (LQG) special cases, online Block MDP inverse-kinematics learners relying on disjoint emission supports, or offline bounds requiring exponential trajectory-level importance weights do not settle general stochastic decoder-free latent world-model learning.

## Source

Nan Jiang · [A Note on Loss Functions and Error Compounding in Model-based Reinforcement Learning](<https://arxiv.org/pdf/2404.09946v1#page=8>) · arXiv 2404.09946v1 · Sections 4.1–4.2, Propositions 2–3, pp. 4–7, and Section 5, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-771) · [All questions](../../../README.md)
