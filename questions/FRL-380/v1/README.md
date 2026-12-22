# Can bandit policy evaluation adapt to an unknown minimum logging probability?

FRL-380 · Revision 1 · Open question · Posed 19 Jan 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-380.html)

Learning theory › Off-policy estimation · Multi-armed bandit logs · Mean squared error

With many actions and limited logs, estimates of a new policy's reward can be sensitive to how often the old policy chose its rarest action. A minimax-rate estimator is known when a lower bound on those probabilities is supplied. Can the data themselves suffice?

## Formulation

There are k≥2 actions and unknown reward laws f=(f_a), each supported on [0,R] for known positive R. The evaluator knows a target distribution t and observes N action–reward pairs, where N is Poisson with mean a positive integer n and, conditional on N, the pairs are independent draws from an unknown logging distribution b and reward laws f. Write V_f(t)=∑_a t_a E_f[Y|a] and Π(ν)={b:min_a b_a≥ν}. The target satisfies ∑_a t_a²≤k^(−γ) for a fixed γ in (0,1]. Let R_n*(t;b) be the minimax mean squared error over f with exactly n independent logged pairs when b is supplied to the estimator. The proposed evaluator knows k,n,t,R,γ but neither b nor ν.

$$
\sup_{b\in\Pi(\nu),f}\mathbb E[(\hat V-V_f(t))^2]\lesssim_\gamma R^2e^{-c_\gamma\sqrt{n\nu\log k}}+\sup_{b\in\Pi(\nu)}R_n^*(t;b)
$$

Can a single estimator, independent of ν, achieve this bound simultaneously for every ν in the informative low-exploration range C/(n log k)≤ν≤1/(2k) with ν below (log k)/n? The positive constants may depend on γ alone. The range and Poisson experiment specify a quantitative version of the authors’ question over the nested classes Π(ν). The benchmark preserves the constants-in-the-exponent precision of equation (33). If simultaneous adaptation is impossible, how much extra risk is necessary?

## What the evidence establishes

- **Li et al. · May 2015** · [Theorem 3, p. 5](<https://proceedings.mlr.press/v38/li15b.pdf#page=5>) — Action-wise empirical reward means can be computed without logging probabilities. Their large-sample risk is asymptotically optimal under the stated coverage conditions, while finite-sample performance can lose a factor that grows with action count.
- **Ma et al. · 19 Jan 2021** · [Theorem 4, equation (26b), p. 15](<https://arxiv.org/pdf/2101.07781v1#page=15>) — When the minimum logging probability is at least log(k)/n, ordinary reward regression attains the fixed-sample worst-case oracle benchmark up to constants.
- **Ma et al. · 19 Jan 2021** · [Theorem 5, equation (28), p. 15](<https://arxiv.org/pdf/2101.07781v1#page=15>) — In the low-exploration range, the fixed-sample minimax lower bound includes an extra exponential term with exponent proportional to the square root of nν log(k).
- **Ma et al. · 19 Jan 2021** · [Theorem 6, equation (33), p. 17](<https://arxiv.org/pdf/2101.07781v1#page=17>) — A count-modulated estimator tuned to the supplied ν achieves the displayed upper rate in the Poisson experiment for diffuse target policies, with possibly different constants in the exponent.

The target policy is fixed and must be evaluated using the existing log without adaptive sampling or knowledge of the logging distribution.

## Source

Cong Ma, Banghua Zhu, Jiantao Jiao, Martin J. Wainwright · [Minimax Off-Policy Evaluation for Multi-Armed Bandits](<https://arxiv.org/pdf/2101.07781v1#page=18>) · arXiv 2101.07781v1; later IEEE TIT 68(8), 2022 · Section 3.3.3, remarks after Theorem 6 (also Section 5, p. 35), p. 18.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-380) · [All questions](../../../README.md)
