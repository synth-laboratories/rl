# Can past observations give a reliable hint for unknown oscillatory modes?

FRL-252 · Revision 1 · Open question · Posed 6 May 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-252.html)

Partial observability › Predictive state · Unknown linear dynamics · Prediction regret

A model-based observer can provide forecasts with uniformly bounded errors even when the observations grow. Pai and Zheng ask whether past observations can supply the same kind of forecast when the system has unknown oscillatory modes.

## Formulation

Let xₜ₊₁=Axₜ+wₜ and yₜ=Cxₜ+vₜ from x₀=0. The pair (A,C) is observable and unknown. The spectral radius of A is at most one, with bounded Jordan block size and possible nonreal unit-modulus modes. Each round the learner chooses its hint ỹₜ from y₁,…,yₜ₋₁. After it commits to the prediction, an adversary selects the bounded disturbances wₜ₋₁ and vₜ, and the learner observes yₜ. There is no horizon-independent bound on the outputs. The regret benchmark is the best fixed gain L in hindsight with ‖L‖≤κ and (κ,γ)-strongly stable A−LC, using the same observed sequence.

$$
\max_{1\le t\le T}\|y_t-\widetilde y_t\|=O\!\left((\log(2+T))^b\right)
$$

Can a causal hint rule attain this bound for a fixed exponent b against every allowed disturbance sequence, without knowing either matrix or the oscillation frequencies? Constants may depend on fixed system bounds. This residual condition would give polylogarithmic squared-loss regret against the benchmark through Theorem 2.

## What the evidence establishes

- **Pai & Zheng · 6 May 2026** · [Theorem 2 and Corollary 1, p. 6](<https://arxiv.org/pdf/2605.04364v1#page=6>) — Finite-memory predictive least squares gives polylogarithmic regret if the maximum hint error grows at most polylogarithmically. A stable observer using the true matrices supplies a bounded-error hint.
- **Pai & Zheng · 6 May 2026** · [Theorem 4 and Section 4.2, p. 8](<https://arxiv.org/pdf/2605.04364v1#page=8>) — High-order differencing gives bounded hint errors for real spectra, including bounded-size Jordan blocks. A single fixed polynomial cannot cancel every possible oscillatory mode on the unit circle.
- **Ran-Milo et al. · 5 Nov 2026** · [Theorem 22 and Assumption 2 on p. 4, p. 28](<https://arxiv.org/pdf/2607.02050v3#page=28>) — A predictor combining spectral features and autoregression covers complex modes with polylogarithmic cumulative loss when observed inputs generate uniformly bounded outputs in a noiseless model.
- **Ghai et al. · Jul 2020** · [Theorem 8, p. 10](<https://proceedings.mlr.press/v125/ghai20a/ghai20a.pdf#page=10>) — Online least squares attains polylogarithmic regret for a partially observed system under the stated stochastic assumptions. It competes against the Kalman predictor.

Revealing the disturbances, supplying a stabilizing observer or imposing uniformly bounded outputs changes the information or trajectory class.

## Source

Chih-Fan Pai, Yang Zheng · [Online Nonstochastic Prediction: Logarithmic Regret via Predictive Online Least Squares](<https://arxiv.org/pdf/2605.04364v1#page=8>) · arXiv 2605.04364v1 · Section 4.2, Complex Marginal Eigenvalues, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-252) · [All questions](../../../README.md)
