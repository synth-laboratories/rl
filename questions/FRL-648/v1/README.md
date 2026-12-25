# Does plain frequentist information-directed sampling achieve a non-asymptotic finite-time instance-dependent regret bound in linear bandits?

FRL-648 · Revision 1 · Open question · Adapted from the formulation of 11 Nov 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-648.html)

Exploration › Linear bandits · Frequentist IDS · Finite-time instance-dependent regret

Frequentist information-directed sampling achieves minimax Õ(d√T) regret and, with specialized information gains, matches the asymptotic instance-optimal lower bound as T approaches infinity. Does plain frequentist IDS satisfy a non-asymptotic finite-time instance-dependent logarithmic regret bound in linear bandits?

## Formulation

Consider a d-dimensional stochastic linear bandit with finite action set X ⊂ R^d of size K, unknown parameter θ^* in the unit Euclidean ball, Gaussian noise N(0, 1), unique optimal arm x^*, and positive suboptimality gaps Δ_x = ⟨x^* − x, θ^*⟩ for x ≠ x^*. At round t, plain frequentist IDS chooses p_t in Δ(X) minimizing the information ratio Ψ_t(p) = (∑_x p(x) Δ̂_t(x))² / (∑_x p(x) I_t(x)), where Δ̂_t(x) is the regularized least-squares gap upper bound and I_t(x) = log(1 + ||x||_{V_t^(−1)}²) is the arm information gain, without phased elimination or forced-exploration switches.

$$
\mathbb{E}[R_T] \le O\!\left(c^*(\mathcal{X}, \theta^*)\log T + \operatorname{poly}(d, \log K, \Delta_{\min}^{-1})\right)\quad \text{or}\quad O\!\left(\frac{\operatorname{poly}(d)\log T}{\Delta_{\min}}\right).
$$

Does plain frequentist IDS satisfy a non-asymptotic finite-time logarithmic regret bound of the displayed form for every finite-action linear bandit (X, θ^*) and every finite horizon T ≥ 1, or does there exist an instance on which plain IDS incurs super-logarithmic finite-time regret by over-exploring informative suboptimal arms?

## What the evidence establishes

- **Kirschner et al. · 11 Nov 2020** · [Section 3.1, p. 14, p. 14](<https://arxiv.org/pdf/2011.05944v1#page=14>) — Proves asymptotic instance optimality and worst-case Õ(d√T) regret for frequentist IDS using an asymptotic-lower-bound information potential, leaving non-asymptotic regime-free bounds open.
- **Kirschner et al. · 11 Nov 2020** · [Section 6, Discussion, p. 37, p. 37](<https://arxiv.org/pdf/2011.05944v1#page=37>) — Highlights extending non-asymptotic frequentist IDS analysis to finite-time instance-dependent and contextual linear settings as an open question.

Asymptotic T-to-infinity guarantees with unspecified instance-dependent burn-in times and algorithms augmented with explicit phased-elimination or forced-exploration wrappers do not settle the question for plain IDS.

## Source

Johannes Kirschner, Tor Lattimore, Claire Vernade, Csaba Szepesvári · [Asymptotically Optimal Information-Directed Sampling](<https://arxiv.org/pdf/2011.05944v1#page=14>) · arXiv 2011.05944v1 · Section 3.1, p. 14, and Section 6, p. 37.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-648) · [All questions](../../../README.md)
