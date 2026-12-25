# Is the matrix-PSD condition necessary for zero incrementality loss in capacity-constrained LQG continual learning, and what is the optimal low-capacity rate-distortion and continual-RL frontier?

FRL-815 · Revision 1 · Open question · Adapted from the formulation of 29 Jul 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-815.html)

Learning theory › Capacity-constrained continual learning and RL · Linear-Gaussian dynamical systems under mutual-information state budget I(S_t; H_t) ≤ B · Necessity of PSD condition, incremental rate-distortion gap and control extension

Under a mutual-information agent-state capacity constraint I(S_t; H_t) ≤ B on linear-Gaussian dynamics, an incremental linear-Gaussian agent matches the non-incremental rate-distortion optimum whenever a matrix-PSD condition holds—always true in 1D, yet failing in coupled higher dimensions at low capacity. Necessity of this condition, the exact low-capacity incrementality gap, and the active-control RL extension remain open.

## Formulation

Let latent state θ_t in ℝ^d follow linear-Gaussian dynamics θ_{t+1} = A θ_t + ω_t and observations Y_{t+1} = C θ_{t+1} + ν_{t+1}. The Capacity-Constrained LQG Continual Learning problem (C^3L-LQG) minimizes Σ_{t=1}^T E[‖θ_t − θ̂_t‖_2^2] over incremental Markov encoders S_{t+1} ~ p_t(· | S_t, Y_{t+1}) and decoders θ̂_t ~ q_t(· | S_t) subject to I(S_t; H_t) ≤ B. Dropping the Markov incrementality constraint gives the one-step rate-distortion benchmark C^2P-LQG with water-filling optimal encoder θ̂_t = F_t θ̄_t + ε_t, ε_t ~ N(0, Ψ_t), Kalman gain K_t, and Theorem 3 sufficient PSD condition (I − K_t C) A F_t^(−1) Ψ_t F_t^(−1) A^T (I − K_t C)^T ⪯ F_{t+1}^(−1) Ψ_{t+1} F_{t+1}^(−1).

$$
(I-K_t C)AF_t^{-1}\Psi_t F_t^{-1}A^{\top}(I-K_t C)^{\top}\preceq F_{t+1}^{-1}\Psi_{t+1}F_{t+1}^{-1},\qquad \mathrm{Val}(\mathrm{C}^3\mathrm{L})-\mathrm{Val}(\mathrm{C}^2\mathrm{P})\ge 0.
$$

First, in dimension d ≥ 2, are invertibility of F_t and the Theorem 3 matrix-PSD inequality necessary for zero incrementality penalty Val(C^3L-LQG) = Val(C^2P-LQG) (or for optimality of linear-Gaussian incremental agents)? Second, in the coupled low-capacity regime where the condition fails, what is the exact optimal incremental continual learner and rate-distortion incrementality gap? Third, how does this capacity-allocation law extend to capacity-constrained continual RL where actions affect transitions and information gathering?

## What the evidence establishes

- **Kumar et al. · 26 Jun 2025** · [Section 3, pp. 10–11, p. 10](<https://arxiv.org/pdf/2307.04345v3#page=10>) — Formulates continual learning as computationally and capacity-constrained infinite-horizon reinforcement learning under bounded agent state, motivating mutual-information capacity constraints without deriving closed-form optimal encoders.
- **Elelimy et al. · 15 Jul 2025** · [Section 2–3, pp. 5–10, p. 5](<https://arxiv.org/pdf/2504.08161v3#page=5>) — Reframes continual reinforcement learning foundations around non-resetting histories and hindsight rationality for bounded agents, highlighting the gap between prediction and active continual control.
- **Wen et al. · 29 Jul 2025** · [Equation (6), p. 5, Theorem 3, pp. 7–8, Figure 7, p. 20, and Section 8, p. 21, p. 8](<https://arxiv.org/pdf/2507.21479v1#page=8>) — Derives the first analytical solution to C^3L-LQG under the Theorem 3 PSD inequality, proves scalar universality, exposes the low-capacity coupled breakdown in Figure 7, and explicitly leaves necessity and continual RL open.

Scalar (d = 1) exact solutions, high-capacity regimes where Theorem 3 holds, or non-incremental one-step rate-distortion bounds that ignore Markov state updates S_{t+1} ~ p_t(· | S_t, Y_{t+1}) do not resolve the coupled low-capacity gap, necessity of Theorem 3, or active continual RL.

## Source

Zheng Wen, Doina Precup, Benjamin Van Roy, Satinder Singh · [Capacity-Constrained Continual Learning](<https://arxiv.org/pdf/2507.21479v1#page=8>) · arXiv 2507.21479v1 · Equation (6), p. 5, Theorem 3 and Equation (14), pp. 7–8, Figure 7, p. 20, and Section 8, p. 21, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-815) · [All questions](../../../README.md)
