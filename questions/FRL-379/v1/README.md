# How does the full target distribution determine the cost of unknown logging?

FRL-379 · Revision 1 · Open question · Posed 19 Jan 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-379.html)

Learning theory › Off-policy estimation · Multi-armed bandit logs · Competitive MSE ratio

Current guarantees for bandit policy evaluation use the number of actions to which the target policy assigns any positive mass. This count jumps even when the policy changes by a minute amount. The authors ask for a smoother measure of the disadvantage of lacking logging probabilities.

## Formulation

There are k≥2 actions, a fixed known target distribution t and n independent logged pairs (A,Y) drawn from an unknown fixed logging distribution b and unknown conditional reward laws f_a supported on [0,R], with positive R. The target value is V_f(t)=∑_a t_a E_f[Y|a]. Let R_n*(t;b) be the minimax MSE over the reward laws when b is supplied. Define C_n*(t) by first taking the supremum over (b,f) of E[(Vhat−V_f(t))²]/R_n*(t;b), then taking the infimum over Vhat. The infimum is over estimators using only the logged pairs and known t,k,n,R. The supremum permits all logging distributions, and the reward laws may differ arbitrarily across actions.

$$
\frac{cG_{n,k}(t)}{\log(2k)}\le C_n^*(t)\le C G_{n,k}(t)
$$

Can one find an explicit function G of the target probabilities and sample size that satisfies the display uniformly for all t, k≥2 and n at least a sufficiently large constant times k/log k? Here c and C are universal positive constants. The function should be continuous on the target probability simplex, symmetric under relabeling, and evaluable from the known parameters without optimizing over statistical estimators or unknown reward laws. Continuity, symmetry and the logarithmic accuracy in the display are editorial interpretations of the authors’ request for a smooth characterization.

## What the evidence establishes

- **Li et al. · May 2015** · [Theorem 3, p. 5](<https://proceedings.mlr.press/v38/li15b.pdf#page=5>) — Empirical action-wise reward means have an asymptotic optimality guarantee under the stated coverage conditions, along with finite-sample risk bounds depending on the number of actions.
- **Ma et al. · 19 Jan 2021** · [Equation (15), following Theorem 1, p. 9](<https://arxiv.org/pdf/2101.07781v1#page=9>) — When logging probabilities are supplied, switching between action-wise regression and importance sampling gives an explicit finite-sample minimax risk up to universal constants.
- **Ma et al. · 19 Jan 2021** · [Theorem 2, equation (24), p. 13](<https://arxiv.org/pdf/2101.07781v1#page=13>) — The empirical reward-mean estimator has competitive ratio at most a constant times the support size of every target distribution.
- **Ma et al. · 19 Jan 2021** · [Theorem 3, equation (25), p. 14](<https://arxiv.org/pdf/2101.07781v1#page=14>) — For every support size s there is a uniform-on-s target for which all estimators must pay a competitive ratio at least of order max(1,s/log k) in the stated sample regime.

This estimates the value of a given target policy from one log with an unknown logging distribution and squared estimation error.

## Source

Cong Ma, Banghua Zhu, Jiantao Jiao, Martin J. Wainwright · [Minimax Off-Policy Evaluation for Multi-Armed Bandits](<https://arxiv.org/pdf/2101.07781v1#page=35>) · arXiv 2101.07781v1; later IEEE TIT 68(8), 2022 · Section 5, paragraph Known and unknown behavior-policy cases, p. 35.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-379) · [All questions](../../../README.md)
