# Which policy limits regret when the proxy’s correlation with true reward is unknown?

FRL-844 · Revision 1 · Open question · Adapted from the formulation of 13 Apr 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-844.html)

Optimization › Robust reward optimization · Uncertain correlation with a proxy · Worst-case policy regret

When the true correlation of a proxy reward is uncertain, different plausible correlations can favor different policies. Liu, Sun and Zheng propose comparing one chosen policy with the best worst-case policy at each plausible correlation.

## Formulation

Take a finite discounted MDP with known dynamics and initial law, a known reference policy, and a known proxy standardized to mean zero and variance one under the reference policy’s normalized state–action occupancy. Let Π_ref be the stationary randomized policies with occupancy supported by the reference occupancy. Fix the hidden reward’s mean and positive standard deviation under the reference occupancy. For r in a supplied closed interval I of admissible correlations inside [−1,1], let R_corr(r) be all rewards with those moments and Pearson correlation exactly r with the proxy under the reference occupancy. Assume each set is nonempty. J is expected reward under the policy’s normalized discounted occupancy. The learner receives no samples of the hidden reward.

$$
\min_{\pi\in\Pi_{\rm ref}}\max_{r\in I}\left\{\max_{\sigma\in\Pi_{\rm ref}}J_r(\sigma)-J_r(\pi)\right\},\qquad J_r(\pi)=\min_{R\in\mathcal R_{\rm corr}(r)}J(\pi,R).
$$

Compute a minimax-regret policy for the displayed objective, with a guarantee over the entire interval I. A quantitative approximate solution should certify its error in that same objective. At each r, the benchmark is the maximum of J_r over the same policy class. Its reward minimization and that for the chosen policy are separate. A finite MDP with known dynamics and a supplied interval is a specified subcase of the Appendix I proposal.

## What the evidence establishes

- **Liu et al. · 13 Apr 2026** · [Section 3.1, Equation (9) and Theorem 1, p. 5; Appendix E.1, Equation (27), p. 26, p. 5](<https://arxiv.org/pdf/2604.12086v1#page=5>) — Gives the worst-case return for a fixed correlation and a policy supported by the reference occupancy. Appendix I proposes the cross-correlation regret objective.
- **Laidlaw et al. · 13 Mar 2025** · [Section 5, Theorem 5.1, p. 7, p. 7](<https://arxiv.org/pdf/2403.03185v4#page=7>) — Bounds the true return relative to the reference policy from proxy return, correlation and occupancy divergence. This uses a reference benchmark.
- **Regan & Boutilier · Jul 2010** · [Minimax-regret formulation and Equations (1)–(3), PDF p. 2, p. 2](<https://www.cs.toronto.edu/~cebly/Papers/Regan_Boutilier_aaai10.pdf#page=2>) — Optimizes regret in a reward-uncertain MDP using occupancy measures, with the same linear reward used to compare benchmark and candidate in each scenario.
- **Liu et al. · 4 Aug 2026** · [Section 3.1, Equation (2); Appendix B.5, Algorithm 4; Appendix B.8, Algorithm 5 and Theorem 5, p. 22](<https://arxiv.org/pdf/2608.03562v1#page=22>) — Handles uncertain occupancy utilities under stated regularity conditions. The tabular saddle-gap theorem assumes strong concavity in the adversary parameter. Its applicability to the full correlation objective is not established in the paper.

The main paper solves the inner worst-case return at a supplied correlation. The target here optimizes against the full uncertainty interval with a correlation-dependent benchmark. A shared adverse reward for both policies, a baseline safety constraint, a distribution over correlations, and regret relative to a true-reward-optimal policy give different objectives.

## Source

Zixuan Liu, Xiaolin Sun, Zizhan Zheng · [Robust Optimization for Mitigating Reward Hacking with Correlated Proxies](<https://arxiv.org/pdf/2604.12086v1#page=59>) · ICLR 2026 · arXiv 2604.12086v1 · Appendix I, “A min-max regret approach,” pp. 59–60. Sections 2 and 3.1, pp. 3–4, Equation (4).

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-844) · [All questions](../../../README.md)
