# How fast does averaged TD approach its limiting Gaussian law?

FRL-580 · Revision 1 · Open question · Adapted from the formulation of 19 Feb 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-580.html)

Optimization › Temporal-difference learning · Linear policy evaluation · Gaussian approximation error

One trajectory supplies every update of a linear value estimate. At a step size proportional to t⁻³⁄⁴, the published Gaussian approximation bound contains a logarithm. Is that loss necessary?

## Formulation

Use a time-homogeneous Markov reward process with a unique stationary law μ, the positive L²(μ) spectral gap of Appendix A.1 and uniform geometric total variation mixing as in Assumption 4.1. The initial distribution has a density in Lᵖ(μ) for some p above one, possibly infinity. Rewards r(s) lie in [0,1]. The discount γ lies in [0,1). Use fixed-dimensional features φ(s) with Euclidean norm at most one and positive definite stationary second moment. Write xₜ=φ(Sₜ), Aₜ=xₜ₋₁(xₜ₋₁−γxₜ)ᵀ and bₜ=xₜ₋₁r(Sₜ₋₁). Let A and b be their stationary means and θ⋆=A⁻¹b. Start at zero and add ηt⁻³⁄⁴(bₜ−Aₜθₜ₋₁) at each step t, with η fixed strictly between zero and 1/2. Average the iterates from 1 through T. Assume the stationary long-run covariance Γ of the residuals bₜ−Aₜθ⋆ is positive definite, using the autocovariance sum in Eq. (22). The limiting covariance is Λ=A⁻¹ΓA⁻ᵀ.

$$
D_I(T)=\sup_{C\ \mathrm{convex\ Borel}}\left|\Pr_I\!\left(\sqrt T(\bar\theta_T-\theta^\star)\in C\right)-\Pr(G\in C)\right|,\quad G\sim\mathcal N(0,\Lambda).
$$

Find a positive rate f(T) such that the distance in the display is at most a constant times f(T) on every fixed admissible instance I, and at least a positive constant times f(T) for all sufficiently large T on one fixed instance. Constants and thresholds may depend on I. All parameters of I, including dimension and step coefficient, are independent of T.

## What the evidence establishes

- **Wu et al. · 21 May 2026** · [Theorem 4.3, pp. 11–12, and Appendix C.4–C.5, p. 62, p. 12](<https://arxiv.org/pdf/2502.13822v3#page=12>) — At exponent 3/4 the upper bound is T⁻¹⁄⁴ log T. The lower-bound discussion treats larger exponents. Theorem A.13 on pp. 21–22 gives a leading covariance correction for the weighted statistic.
- **Cai et al. · 26 Oct 2026** · [Theorem 2.1, Corollary 2.2 and Eqs. (3.35)–(3.36), pp. 5 and 14, p. 14](<https://arxiv.org/pdf/2610.35538v1#page=14>) — A shift appears for scalar Markov linear approximation. At the zero threshold the normalizing variance drops out. A uniform comparison over convex sets in several dimensions must also control the covariance.
- **Wu · 13 Dec 2026** · [Theorem 2.1 and Corollary 2.2, p. 2 of arXiv v1, p. 2](<https://arxiv.org/pdf/2612.21113v1#page=2>) — A December follow-up by the first author reaches a square-root Gaussian approximation rate up to logs for suitable martingale sums with deterministic terminal predictable variance. It does not state an improved bound for the full TD iterate.
- **Butyrin et al. · 11 Nov 2026** · [Theorems 2.1–2.2 and Eq. (14), pp. 3–4, arXiv v1, p. 4](<https://arxiv.org/pdf/2611.15442v1#page=4>) — A sharp multivariate convex-set rate with a leading covariance expansion is proved for bounded i.i.d. linear stochastic approximation coefficients. The upper bound for general Markov TD data is outside its hypotheses.

The authors ask whether their T⁻¹⁄⁴ log T bound in Theorem 4.3 is sharp. This formulation asks for the exact order and spells out sharpness as a class-wide rate with instance-dependent constants and a matching fixed example. It keeps the theorem's step size, full average and limiting Gaussian target. Any logarithmic factor is part of the order.

## Source

Weichen Wu, Yuting Wei, Alessandro Rinaldo · [Uncertainty Quantification for Markov Chain Induced Martingales with Application to Temporal Difference Learning](<https://arxiv.org/pdf/2502.13822v3#page=12>) · arXiv 2502.13822v3 · Section 4, p. 12, after Theorem 4.3 and before Eq. (25). The question also appears in v1 after Theorem 4. The earlier passage is on p. 11 of v1.

[Original question · v1, p. 11, after Theorem 4](<https://arxiv.org/pdf/2502.13822v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-580) · [All questions](../../../README.md)
