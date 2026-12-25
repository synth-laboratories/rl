# What is the exact minimax regret exponent for semiparametric contextual dynamic pricing with m-smooth unknown valuation noise?

FRL-658 · Revision 1 · Open question · Adapted from the formulation of 13 Sept 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-658.html)

Learning theory › Dynamic pricing · Semiparametric censored feedback · Smoothness minimax exponent

In semiparametric contextual dynamic pricing with binary purchase feedback, Lipschitz (m = 1) unknown noise is settled at Θ̃(T^(2/3)). For m-times differentiable noise distributions (m ≥ 2), the best known upper bound is Õ(T^((2m+1)/(4m−1))) versus the nonparametric lower bound Ω(T^((m+1)/(2m+1))). What is the exact minimax exponent?

## Formulation

Over T rounds, buyers arrive with i.i.d. bounded feature vectors x_t in R^d and unobserved valuations v_t = ⟨θ^*, x_t⟩ + ξ_t, where θ^* in R^d is unknown and the idiosyncratic noise ξ_t has an unknown m-times differentiable c.d.f. F in C^m(R) (m ≥ 2) yielding a regular revenue curve. The seller posts price p_t in [0, B] and observes only binary purchase feedback y_t = 1{v_t ≥ p_t}. Regret R_T compares expected revenue against the clairvoyant Bayes-optimal price p^*(x_t).

$$
\Omega\!\left(T^{\frac{m+1}{2m+1}}\right) \le \inf_{\mathrm{alg}}\sup_{(\theta^*, F\in\mathcal{C}^m)} \mathbb{E}[R_T] \le \widetilde{O}_d\!\left(T^{\frac{2m+1}{4m-1}}\right)\qquad (m \ge 2).
$$

For every smoothness order m ≥ 2, determine the exact minimax regret exponent γ^*(m) in [(m+1)/(2m+1), (2m+1)/(4m−1)]—specifically whether an online contextual pricing policy achieves the nonparametric optimal rate Õ_d(T^((m+1)/(2m+1))) despite jointly estimating θ^* and F from censored binary feedback.

## What the evidence establishes

- **Fan et al. · 13 Sept 2021** · [Remark 4.5, p. 17, and Section 6, p. 21, p. 21](<https://arxiv.org/pdf/2109.06368v1#page=21>) — Proves Õ_d(T^((2m+1)/(4m−1))) regret for m-smooth semiparametric contextual dynamic pricing via kernel estimation of F and F', leaving tightness in m open.
- **Gong et al. · 24 Jun 2024** · [Section 6, Conclusion, p. 24, p. 24](<https://arxiv.org/pdf/2406.17184v1#page=24>) — Closes the minimax Lipschitz (m = 1) rate at Θ̃(T^(2/3)) for general valuation classes and notes open lower bounds beyond Lipschitz smoothness.

The Lipschitz case m = 1 is already closed at Θ̃(T^(2/3)). Parametric known-noise families (such as known logistic or Gaussian c.d.f.) yield Õ(d√T) and are excluded.

## Source

Jianqing Fan, Yongyi Guo, Mengxin Yu · [Policy Optimization Using Semi-parametric Models for Dynamic Pricing](<https://arxiv.org/pdf/2109.06368v1#page=21>) · arXiv 2109.06368v1 · Theorem 4.1 and Section 6, Discussion, pp. 17 and 21, p. 21.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-658) · [All questions](../../../README.md)
