# Can delayed bandit reports cost only one logarithmic factor in the number of arms?

FRL-168 · Revision 1 · Open question · Posed 8 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-168.html)

Learning theory › Reward-dependent delays · Stochastic multi-armed bandit · Expected gap regret

A bandit reward can arrive late or never arrive, and its value can affect the delay. Can the regret due to waiting scale with the largest gap-weighted delay times the logarithm of the number of arms?

## Formulation

A bandit has K≥2 arms and known horizon T. After each choice, an independent, identically distributed vector of arm reward-delay pairs is drawn. Rewards Yᵢ lie in [0,1], and delays Dᵢ are nonnegative integers or infinity. A finite-delay pull at t reports its arm and reward after the decision in round t+Dᵢ, without a pull identifier. Let Δᵢ be the gap from the largest mean and let I consist of the arms with a positive gap. For c∈[0,1), let hᵢ be the first nonnegative integer h for which the expected loss 1−Yᵢ, counted as zero on outcomes with Dᵢ≤h, is at most cΔᵢ. Assume I is nonempty and these cutoffs are finite. Put G=maxᵢ∈I Δᵢhᵢ and S_T=log(eKT)∑ᵢ∈I 1/Δᵢ. Regret R_T is the expected sum of the chosen arms’ gaps over T pulls.

$$
R_T\le\min\{T,\,C[S_T/(1-c)^2+G\log K]\}.
$$

Can a horizon-aware learner achieve this with a universal constant C over all arm counts, horizons and admissible reward-delay laws? The cutoffs and c specify the performance benchmark. The learner need not receive a report from any optimal arm.

## What the evidence establishes

- **Han · 8 Nov 2026** · [Theorem 7 and Corollary U.1 on pp. 42–43, p. 6](<https://arxiv.org/pdf/2611.11494v1#page=6>) — A family with growing arm count forces regret of order G log K even when the statistical term is negligible. The bound also holds on a family with finite delays for every arm.
- **Han · 8 Nov 2026** · [Theorem 2 and Proposition 1, p. 3](<https://arxiv.org/pdf/2611.11494v1#page=3>) — Theorem 2 uses the maximum cutoff without gap weights, with a squared cutoff logarithm and inverse slack. Proposition 1 controls the delay by the sum of the gap-weighted cutoffs.
- **Lancewicki et al. · Jul 2021** · [Theorem 5 and Eq. (8), p. 7](<https://proceedings.mlr.press/v139/lancewicki21a/lancewicki21a.pdf#page=7>) — Theorem 5 uses a quantile for the optimal arm together with the largest suboptimal quantile. Equation (8) states a separate bound with a sum of unweighted suboptimal cutoffs.

Reports preserve the arm label and reward, while the underlying pull time and reward-delay law are unknown.

## Source

Zhong Han · [Regret without Optimal-Arm Feedback under Reward-Dependent Delays](<https://arxiv.org/pdf/2611.11494v1#page=8>) · arXiv 2611.11494v1 · Section 8, first paragraph, with Section 2.1 and Appendix U, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-168) · [All questions](../../../README.md)
