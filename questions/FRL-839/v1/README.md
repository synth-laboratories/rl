# What is the exact system-theoretic parameter dependence in finite-sample adaptive LQR regret?

FRL-839 · Revision 1 · Open question · Adapted from the formulation of 12 Sept 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-839.html)

Optimization › Control-theoretic parameter optimality in adaptive LQR · Single-trajectory fully observed unknown stabilizable stochastic LQR · Exact local minimax regret scaling in ‖P*‖_op, controllability Gramians and γ_sta

Online state-feedback LQR settles dimension-and-horizon scaling at Θ̃(√(d_u^2 d_x T)), yet certainty-equivalent upper bounds pay an eleventh-power Riccati factor ‖P*‖_op^11 (and γ_sta^(−11) versus γ_sta^4 in lower bounds)—translating into an exponential-in-dimension gap on weakly controllable plants. Matching upper and lower bounds in control-theoretic quantities remains open.

## Formulation

Consider single-trajectory adaptive control of an unknown stabilizable LTI system x_{t+1} = A* x_t + B* u_t + w_t (w_t i.i.d. N(0, Σ_w)) with known quadratic costs Q, R ≻ 0, unique DARE solution P*, optimal gain K*, closed-loop matrix A_{cl, *} = A* + B* K*, and optimal stationary state covariance Σ_X*. Measure local minimax regret R_T^{LQR}(θ*) = inf_π sup_{θ in B(θ*, ε_T)} E_θ^π[∑_{t=0}^{T−1} (x_t^T Q x_t + u_t^T R u_t) + x_T^T P(θ) x_T − V_T*(θ)] with ε_T = o_T(1).

$$
c_2 f_{\mathrm{LQR}}(\theta^*,T)\le\inf_\pi\sup_{\theta\in\mathcal{B}(\theta^*,\varepsilon_T)}\mathbb{E}_\theta^\pi[\mathrm{Reg}_T(\theta)]\le c_1 f_{\mathrm{LQR}}(\theta^*,T),\ \|P^*\|_{\mathrm{op}}^{11}\text{ vs. }D_\theta\mathrm{vec}(K^*).
$$

Identify a single system-theoretic functional f_LQR(A*, B*, Q, R, Σ_w, T) with universal constants c_1, c_2 that matches both upper and lower local minimax regret bounds for fully observed adaptive LQR—closing the massive polynomial gap in ‖P*‖_op, controllability Gramians, and stability margin γ_sta, and resolving whether isotropic white-noise exploration is strictly suboptimal relative to control-oriented active experiment design.

## What the evidence establishes

- **Dean et al. · 13 Dec 2018** · [Theorem 4.1, p. 19, and Corollary 4.3, p. 20, p. 20](<https://arxiv.org/pdf/1710.01688v3#page=20>) — Establishes non-asymptotic robust LQR sample-complexity guarantees via system-level synthesis with polynomial dependence on plant conditioning and Riccati quantities.
- **Simchowitz & Foster · 4 Oct 2023** · [Theorems 1–2 and Corollaries 1–2, pp. 8–11, p. 10](<https://arxiv.org/pdf/2001.09576v4#page=10>) — Settles the optimal Θ̃(√(d_u^2 d_x T)) dimension-horizon rate for online LQR via naive Gaussian exploration, while incurring an upper-bound factor of Ψ_{B*}^2 ‖P*‖_op^11 (and γ_sta^(−11) vs. γ_sta^4 in Corollaries 1–2).
- **Tsiamis et al. · 27 Apr 2023** · [Section State Feedback Systems, p. 19, and Open Problem 4, p. 25, p. 25](<https://arxiv.org/pdf/2209.05423v2#page=25>) — Explicitly highlights the large polynomial mismatch in Riccati and stability parameters even for fully observed state-feedback LQR and poses matching upper and lower bounds in system-theoretic quantities as Open Problem 4.
- **Ziemann & Sandberg · 12 Jun 2024** · [Theorem 4.1 and Corollary 4.1, pp. 16–18, p. 17](<https://arxiv.org/pdf/2201.01680v4#page=17>) — Derives local minimax Van Trees lower bounds expressed explicitly via the trace of (Σ_X* ⊗ (B*^T P* B* + R)) acting on the Riccati Jacobian D_θ vec(K*) and Fisher-information nullspace, exposing how control difficulty drives learning difficulty.

Dimension-only Θ̃(√(d_u^2 d_x T)) results hiding high powers of ‖P*‖_op or γ_sta^(−1), known-A or known-B logarithmic-regret regimes, pure stabilization sample complexity, and partially observed adaptive LQG regret gaps do not settle the exact system-theoretic functional of state-feedback adaptive LQR.

## Source

Anastasios Tsiamis, Ingvar Ziemann, Nikolai Matni, George J. Pappas · [Statistical Learning Theory for Control: A Finite-Sample Perspective](<https://arxiv.org/pdf/2209.05423v2#page=25>) · IEEE Control Systems 43(6), 2023 · arXiv 2209.05423v2 · Section State Feedback Systems, p. 19, and Open Problem 4, p. 25.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-839) · [All questions](../../../README.md)
