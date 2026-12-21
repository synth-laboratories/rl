# Can a learner handle long memory when hidden states are noisy?

FRL-077 · Revision 1 · Open question · Posed 7 Mar 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-077.html)

Partial observability › System identification · Noisy hidden dynamics · Impulse-response error

A small hidden system can remember an input for a long time. How much does the memory length slow learning when fresh disturbances enter the hidden state?

## Formulation

Observe one trajectory of T input–output pairs from x₀ = 0, with xₜ₊₁ = Axₜ + Buₜ + wₜ and yₜ = Cxₜ + Duₜ + vₜ. The unknown stable system has state, input and output dimensions d, dᵤ and dᵧ, and rank(D) ≤ d. The inputs are i.i.d. standard Gaussian. The process and measurement noises are independent i.i.d. centered Gaussian sequences with covariances Σₓ ≠ 0 and Σᵧ, independent of the inputs. The learner estimates the entire input response F, given by F₀ = D and Fⱼ = CAʲ⁻¹B for j ≥ 1. Let Gⱼ = CAʲ and let Mₗ be the vertical stack of 0, C, CA, …, CAᴸ⁻¹. Use the operator norm for Mₗ. The truncation length L may be supplied along with d and the confidence parameter δ.

$$
\|\widehat F-F\|_{\mathcal H_2}\lesssim\sigma_0\sqrt{d(d_u+d_y)/T}\,\operatorname{polylog}(2Ld_ud_y/\delta)+\sqrt d\,\varepsilon_{\rm trunc}+\|F1_{(L,\infty)}\|_{\mathcal H_2}
$$

Can a polynomial-time estimator attain this bound with probability at least 1−δ, uniformly over the stated model for δ in (0, 1/2] and T ≥ cLdᵤ log(Ldᵤ/δ) with a universal c? Set σ₀² = ‖Σᵧ‖ + ‖Σₓ‖‖Mₗ‖², with operator norms for the covariances. The term ε_trunc is √dᵤ times the H∞ norm of the input response from lag 2L onward plus the Frobenius norm of Σₓ¹ᐟ² times the H∞ norm of the process response G from lag 2L onward. The bound hides only universal constants and the displayed logarithmic factors. Theorem 2.2 has an additional explicit √L factor on the process-noise scale. Removing this factor at a fixed ‖Mₗ‖ gives a precise benchmark for the author’s request for mild memory dependence.

## What the evidence establishes

- **Lee · 7 Mar 2022** · [Theorem 2.2 and Remarks 1–2, pp. 5–6, p. 5](<https://proceedings.mlr.press/v167/lee22a/lee22a.pdf#page=5>) — With no process disturbances the bound has only logarithmic memory factors. With process noise its statistical term picks up a square-root memory factor multiplying the state-to-output norm.
- **Bakshi et al. · 23 Jan 2023** · [Theorems 6.5–6.6, pp. 21–22, p. 21](<https://arxiv.org/pdf/2301.09519v1#page=21>) — A method of moments learns finitely many response coefficients and a realization under quantitative observability and controllability conditions.
- **He et al. · 17 Sept 2025** · [Theorem 4.2, equation (39), p. 7](<https://arxiv.org/pdf/2501.16639v2#page=7>) — A subspace method controls the estimation error of a finite matrix of predictor coefficients. Its bound depends on the past and future windows.
- **Petreczky et al. · 7 Nov 2026** · [Corollary 3.4, equation (14), p. 9](<https://arxiv.org/pdf/2609.08740v2#page=9>) — A stationary model with independent innovations and spectral coverage admits a transfer-function bound for the predictor that sees past outputs.

The target is the plant response to inputs at every lag. Forecasting future measurements from previously observed outputs uses a different transfer function.

## Source

Holden Lee · [Improved rates for prediction and identification of partially observed linear dynamical systems](<https://proceedings.mlr.press/v167/lee22a/lee22a.pdf#page=13>) · ALT 2022 · Section 6, Process noise, p. 13.

[Original formulation · March 2022 preprint, p. 13](<https://arxiv.org/pdf/2011.10006v3#page=13>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-077) · [All questions](../../../README.md)
