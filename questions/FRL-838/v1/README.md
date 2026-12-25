# What is the optimal non-asymptotic sample complexity of partially observed linear system identification under process noise, and how do weighted subspace realizations compare?

FRL-838 · Revision 1 · Open question · Adapted from the formulation of 12 Sept 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-838.html)

Partial observability › Non-asymptotic partially observed linear system identification · Single-trajectory minimal stable LTI systems with process and measurement noise · Horizon-independent 1/ε^2 sample complexity and weighted subspace SVD thresholds

A minimal partially observed LTI system of order d_x has Θ(d_x^2 + d_x (d_y + d_u)) parameters, yet finite-sample subspace estimators lift identification to an unstructured p-step Markov matrix and pay linear p (d_y + d_u)/ε^2 sample complexity under process noise—or degrade to (log p)/ε^4 under ℓ_1 regularization. Matching asymptotic MLE non-asymptotically and distinguishing MOESP/N4SID from Ho–Kalman remain open.

## Formulation

Consider single-trajectory identification of a minimal stable (ρ(A*) ≤ 1) partially observed LTI system x_{t+1} = A* x_t + B* u_t + w_t, y_t = C* x_t + v_t with state dimension d_x, input dimension d_u, output dimension d_y, Gaussian process and measurement noise (w_t, v_t), and Kalman predictor matrix A_{cl, *} = A* − L* C*. Standard subspace methods estimate the p-step Markov matrix G_p in ℝ^{d_y × p (d_y + d_u)} with p = Ω(log T) via least squares and apply SVD realization to Hankel matrix Ĥ_{k_1, p}, requiring the robustness threshold ‖Ĝ_{p, T} − G_p‖_op ≤ O(σ_{d_x}(H_{k_1, p})).

$$
N_{\mathrm{sysID}}(\varepsilon,\delta)=\widetilde{O}\Bigl(\frac{d_x^2+d_x(d_y+d_u)}{\varepsilon^2}\Bigr)\ \text{vs.}\ \widetilde{O}\Bigl(\frac{p(d_y+d_u)}{\varepsilon^2}\Bigr),\ \widetilde{O}\Bigl(\frac{\log p}{\varepsilon^4}\Bigr).
$$

First, for known (or unknown) order d_x under process noise, can a non-asymptotic estimator match asymptotic maximum likelihood with 1/ε^2 sample complexity scaling only with the intrinsic state-space degrees of freedom d_x^2 + d_x (d_y + d_u) and independent of the past horizon p? Second, how do classical weighted subspace methods (MOESP, N4SID) compare to Ho–Kalman in finite samples on the Hankel singular-value robustness condition, and can alternative realizations bypass the σ_{d_x}(H_{k_1, p})^(−2) burn-in?

## What the evidence establishes

- **Sarkar et al. · Jan 2021** · [Theorem 5.1, p. 11, p. 11](<https://www.jmlr.org/papers/volume22/19-725/19-725.pdf#page=11>) — Proves finite-time single-trajectory Hankel estimation for stable partially observed LTI systems with unknown order, attaining logarithmic past-horizon dependence without process noise while still scaling linearly in p under process noise.
- **Tsiamis et al. · 27 Apr 2023** · [Equation (24) and Open Problem 1, pp. 14–15, and Open Problem 2, p. 16, p. 16](<https://arxiv.org/pdf/2209.05423v2#page=16>) — Pinpoints the linear-in-p bias–variance trade-off of unstructured Markov regression under process noise and formally poses finite-sample comparison of weighted subspace algorithms (Open Problem 1) and non-asymptotic MLE optimality (Open Problem 2).
- **Ziemann et al. · 16 Jun 2024** · [Section 6, pp. 30–32, p. 31](<https://arxiv.org/pdf/2309.03873v2#page=31>) — Surveys non-asymptotic single-trajectory identification rates and highlights the statistical gap between unstructured high-dimensional regression and intrinsic low-dimensional dynamical parameterizations.
- **He et al. · 17 Sept 2025** · [Theorem 4.2, Eq. (39), p. 7, p. 7](<https://arxiv.org/pdf/2501.16639v2#page=7>) — Derives finite-sample open-loop subspace predictor bounds whose estimation error still scales with the truncated predictor horizon under process noise, leaving p-independent 1/ε^2 optimality open.

Zero-process-noise (w_t = 0) multiscale denoising bounds, ℓ_1-regularized estimators incurring 1/ε^4 accuracy, explosive unstable system identification, sparse state-feedback identification, and purely asymptotic Cramér–Rao MLE theorems do not resolve Open Problems 1 and 2 under process noise.

## Source

Anastasios Tsiamis, Ingvar Ziemann, Nikolai Matni, George J. Pappas · [Statistical Learning Theory for Control: A Finite-Sample Perspective](<https://arxiv.org/pdf/2209.05423v2#page=16>) · IEEE Control Systems 43(6), 2023 · arXiv 2209.05423v2 · Equation (24) and Open Problem 1, pp. 14–15, and Open Problem 2, p. 16.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-838) · [All questions](../../../README.md)
