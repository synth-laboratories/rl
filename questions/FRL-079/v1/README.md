# How long does quantile TD take to approach its target?

FRL-079 · Revision 1 · Open question · Posed 27 Aug 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-079.html)

Optimization › Quantile prediction · Synchronous QTD · First entrance time

One learning update moves all the return quantiles at a state. How does the time needed to bring even the hardest quantile near its target grow with the number of quantiles?

## Formulation

Run synchronous tabular QTD to evaluate a fixed policy in a finite MDP with discount γ. Each round, sample independently once per state, giving reward r and successor s′. Coordinate i adds the step size times the difference between (i−1/2)/m and the fraction of targets r+γθ(s′,j) below it. Let θₘ be the projected Bellman fixed point. Use v2 Assumptions 1(ii) and 2 at every resolution, with common reward-density bounds C₀ and L, endpoint neighborhood κ and a positive lower bound on CDF growth cℳ. Start anywhere in [0,1/(1−γ)] in each coordinate. Use steps c/(t+t₀), c=K/μ, t₀=K′cC₀ with fixed admissible constants and μ=cℳ(1−γ)/(4m). Set rₒᵤₜ to the smaller of 1/[8mC₀(1+γ)] and cℳ(1−γ)/[32mL(1+γ)²].

$$
\Pr\!\left(\min_{0\le t\le T}\|\theta^{(t)}-\theta_m\|_\infty\le r_{\mathrm{out}}/2\right)\ge 3/4
$$

How large must T be for this probability bound to hold for every MDP and deterministic initialization in the class, with state and action counts, discount and regularity bounds fixed? First entry under a fixed harmonic tuning is one version of the authors’ broader global burn-in question.

## What the evidence establishes

- **Cheng et al. · 17 Sept 2026** · [Appendix C, equations (33)–(34), pp. 37–38, p. 37](<https://arxiv.org/pdf/2608.27313v2#page=37>) — For harmonic steps, the analysis guarantees first entrance and initial capture within order m⁴ rounds up to logarithms. The sufficient burn-in for the sharp last-iterate bound has the larger exponent 13/3.
- **Cheng et al. · 17 Sept 2026** · [Corollary 3.3, pp. 8–9, p. 8](<https://arxiv.org/pdf/2608.27313v2#page=8>) — After a sufficient burn-in, the harmonic last iterate reaches the inverse-square-root sample rate up to logarithms at fixed quantile resolution.
- **Cheng et al. · 12 Jul 2026** · [Theorem 3.1, p. 15](<https://arxiv.org/pdf/2607.08444v2#page=15>) — A model-based estimator using generative samples gives maximum W∞ error of order √(m/n) up to logarithms. It directly solves an empirical fixed-point equation.
- **Cheng & Zhang · 3 Nov 2026** · [Theorems 3.4–3.5, pp. 15–16, p. 16](<https://arxiv.org/pdf/2610.29595v2#page=16>) — The fixed-resolution local asymptotic minimax risk grows nearly as √m in W∞ along a subsequence on one MDP. The result concerns estimation from generative samples.

The first entry time is a property of the specified QTD recursion. Accuracy of a different estimator or staying near the target afterward gives a different guarantee.

## Source

Zijie Cheng, Xiang Li, Yang Peng, Zhihua Zhang · [A Finite Sample Analysis for Quantile Temporal Difference Learning in Distributional Reinforcement Learning](<https://arxiv.org/pdf/2608.27313v1#page=16>) · arXiv 2608.27313v1 · Conclusion, lower bounds for global burn-in, p. 16.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-079) · [All questions](../../../README.md)
