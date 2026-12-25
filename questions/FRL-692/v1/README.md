# What are the necessary and sufficient effective-rank conditions for benign overfitting in bootstrapped Markovian linear TD(0) and overparameterized LSTD?

FRL-692 · Revision 1 · Open question · Adapted from the formulation of 3 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-692.html)

Learning theory › Overparameterized RL · Bootstrapped linear TD and LSTD · Benign-overfitting effective ranks

Effective-rank conditions tightly characterize benign overfitting for i.i.d. ridgeless regression and non-bootstrapped linear time series. When Bellman bootstrapping (γ strictly above 0) introduces an asymmetric cross-covariance Σ_1 and mismatched Σ_0 evaluation risk, no necessary-and-sufficient spectral characterization is known for overparameterized LSTD or TD(0).

## Formulation

Let (s_t, r_t, s_{t+1})_{t=1}^n be a stationary Markovian trajectory (mixing time τ_mix) with discount γ in (0, 1) and high-dimensional features φ : S → R^d in the overparameterized regime d ≫ n, stationary covariance Σ_0 = E_π[φ(s)φ(s)^T], and asymmetric one-step cross-covariance Σ_1 = E_π[φ(s)φ(s')^T]. Assume realizable value function V^π(s) = φ(s)^T θ^* with noisy rewards r_t = E[r_t | s_t] + ε_t (variance σ^2 strictly above 0). Consider the minimum-ℓ_2-norm interpolating LSTD estimator θ̂_LSTD = (Φ − γ Φ')^† r and its out-of-sample excess risk R(θ̂_LSTD) = E[(φ(s_new)^T (θ̂_LSTD − θ^*))^2].

$$
\widehat{\theta}_{\mathrm{LSTD}} = (\Phi-\gamma\Phi')^{\dagger} r,\qquad \mathcal{R}(\widehat{\theta}_{\mathrm{LSTD}})=\mathbb{E}\bigl[(\widehat{\theta}_{\mathrm{LSTD}}-\theta^*)^{\top}\Sigma_0(\widehat{\theta}_{\mathrm{LSTD}}-\theta^*)\bigr]\to 0.
$$

Establish exact necessary and sufficient spectral or effective-rank conditions jointly on (Σ_0, Σ_1, γ, τ_mix) under which minimum-norm interpolating LSTD and overparameterized multi-pass TD(0) exhibit benign overfitting (vanishing excess value-prediction risk despite zero empirical Bellman residual on noisy rewards). Determine whether bootstrapping (γ strictly above 0) strictly contracts, preserves, or expands the benign-overfitting covariance cone relative to i.i.d. regression.

## What the evidence establishes

- **Bartlett et al. · 26 Jun 2019** · [Section 2, Theorem 4, pp. 6–7, and Section 5, p. 19, p. 6](<https://arxiv.org/pdf/1906.11300v1#page=6>) — Proves sharp necessary and sufficient effective-rank (r_k(Σ), R_k(Σ)) conditions for benign overfitting in i.i.d. minimum-norm linear regression.
- **Nakakita & Imaizumi · 18 Apr 2022** · [Section 3, Theorem 4, p. 7, Theorem 8, p. 12, and Section 4, p. 18, p. 12](<https://arxiv.org/pdf/2204.08369v1#page=12>) — Extends benign-overfitting excess-risk bounds to dependent time-series linear regression without Bellman bootstrapping.
- **Mijares & Firoozye · 29 Jan 2026** · [Section 4, Theorem 1, p. 19, and Section 6, Discussion, p. 27, p. 19](<https://arxiv.org/pdf/2601.22200v1#page=19>) — Analyzes overparameterized minimum-norm recursive least squares for non-stationary online time series without bootstrapped targets.
- **Li et al. · 3 Nov 2026** · [Section 5, Theorem 5.2, p. 7, Corollary 5.12, p. 12, and Section 6, Conclusion, p. 13, p. 13](<https://arxiv.org/pdf/2611.04158v1#page=13>) — Analyzes feature evolution and prediction risk in overparameterized neural temporal-difference learning under bootstrapped targets, leaving sharp necessary-and-sufficient benign-overfitting spectra for interpolating LSTD/TD(0) open.

Non-bootstrapped regression bounds (γ = 0), underparameterized d ≪ n linear TD convergence rates, and regularized or early-stopped neural TD bounds without zero-residual interpolation do not settle benign overfitting for bootstrapped TD.

## Source

Shangzhe Li, Dechen Zhang, Difan Zou, Weitong Zhang · [On the Feature Evolution of Temporal Difference Learning](<https://arxiv.org/pdf/2611.04158v1#page=13>) · arXiv 2611.04158v1 · Section 5, Corollary 5.12, p. 12, and Section 6, Conclusion, p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-692) · [All questions](../../../README.md)
