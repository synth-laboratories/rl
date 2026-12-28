# How many audits suffice to pool proxy scores across sampling budgets?

FRL-843 · Revision 1 · Open question · Adapted from the formulation of 22 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-843.html)

Learning theory › Reward model audits · Selecting the best of several samples · True reward labels across sampling budgets

Misra et al. give one population pooling rule that maximizes expected true reward at every best-of-N budget among pooling rules. They ask how many true-reward labels are needed to approximate the population guarantees.

## Formulation

Fix one candidate distribution with a continuous proxy score and known proxy quantile transform. Each audit observation is an independent pair (U,Z), where U is the candidate's uniform proxy quantile on [0,1] and Z is its directly observed true reward in [0,1]. The conditional law of Z given U is unrestricted. A pooling rule is a collection of pairwise disjoint proxy-quantile intervals. Within each interval it ties scores, preserving proxy order elsewhere. At budget N it selects a highest pooled score among N fresh independent candidates, breaking ties uniformly. Let V^P(N) be its expected true reward and let P★ attain Theorem 4.2's population optimum simultaneously at all budgets.

$$
\max_{1\le N\le B}\bigl[V^{\mathcal P^\star}(N)-V^{\widehat{\mathcal P}}(N)\bigr]\le\varepsilon
$$

For an integer cap B≥2 and ε,δ in (0,1), determine the minimax number of audit pairs needed to return one pooling rule P̂ that satisfies the displayed value guarantee with probability at least 1−δ, uniformly over the stated joint laws.

## What the evidence establishes

- **Misra et al. · 22 Dec 2026** · [Definition 4.1 and Theorem 4.2, p. 11, and Appendix C.1–C.2, p. 11](<https://arxiv.org/pdf/2612.37479v1#page=11>) — The population optimizer pools the intervals where the least concave majorant of the tail-reward curve is strictly above the original curve. It is simultaneously optimal at all budgets.
- **Misra et al. · 22 Dec 2026** · [Appendix C.3, Definition C.5 and Proposition C.6, p. 44, p. 44](<https://arxiv.org/pdf/2612.37479v1#page=44>) — The same population rule is optimal against the larger class of score-monotone selection rules. This is a value benchmark when the joint law is known and gives no direct audit-label count.

This finite-budget value formulation fixes passive candidate-wise scalar labels, one population and known quantiles. Audit labels are independent of future candidate draws. The rule may only tie adjacent scores and may use any interval collection meeting the value criterion. The criterion concerns uniform near-optimality under the population comparator and imposes no exact monotonicity constraint on the learned curve.

## Source

Ujval Misra, Nivasini Ananthakrishnan, Meena Jagadeesan · [Nonmonotone Scaling of Best-of-N under Reward Misalignment](<https://arxiv.org/pdf/2612.37479v1#page=23>) · arXiv 2612.37479v1, 22 December 2026 · Section 6, first future direction, PDF and printed p. 23, following Definition 4.1 and Theorem 4.2, p. 11.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-843) · [All questions](../../../README.md)
