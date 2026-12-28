# Which missing time steps preserve the Reset Cliff imitation guarantee?

FRL-853 · Revision 1 · Open question · Adapted from the formulation of 11 Feb 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-853.html)

Imitation learning › Incomplete demonstrations · Reset Cliff with missing time steps · Horizon-independent sample complexity

Later observations can sometimes compensate for a missing early state and action. Which fixed observation schedules retain the full-data sample guarantee?

## Formulation

Take the known-transition tabular Reset Cliff model from Assumption 2 and Appendix D.6. The initial law is supported on good states. The expert action at a good state earns one and remains in the good region, with positive transition probability to each good state. Other actions earn zero and enter the absorbing bad region, where rewards are zero. For each H choose a deterministic mask B_H of retained stage indices, shared by all n independent expert runs and given to the learner. Use the empirical state-action law at retained stages. At each missing stage insert the uniform law over all state-action pairs. Minimize the sum of stagewise L1 errors between the candidate occupancy and these target laws, over randomized nonstationary Markov policies.

$$
\mathbb E[V^{\pi^*}-V^{\hat\pi}]\le\varepsilon\quad\text{if}\quad n\ge C_B|\mathcal S|/\varepsilon^2
$$

Characterize the mask families for which every exact minimizer has expected unnormalized value gap at most ε for all admissible models and horizons when n ≥ C_B |S|/ε². The constant C_B may depend on the family but must be uniform over the problem sizes, transition probabilities and ε.

## What the evidence establishes

- **Xu et al. · 11 Feb 2022** · [Section 3.2, Proposition 3 and Theorem 3, PDF p. 8, p. 8](<https://arxiv.org/pdf/2106.10424v3#page=8>) — Proves the full-data occupancy result and the horizon-free sample bound.
- **Xu et al. · 11 Feb 2022** · [Appendix F.2, Example 4 and Remark 2, PDF p. 50, p. 50](<https://arxiv.org/pdf/2106.10424v3#page=50>) — Analyzes first-stage deletion in a worked three-step example and reports a two-step failure.
- **Freund et al. · Jul 2023** · [Section 4, subsampled demonstrations, PDF p. 7, p. 7](<https://proceedings.mlr.press/v202/freund23a/freund23a.pdf#page=7>) — Evaluates periodic thinning with a different coupled-flow imitation objective.

The source asks for time-subsampling conditions. A common deterministic mask, uniform completion at every missing stage and the full-data rate give a specific test. Changing the occupancy estimator, picking a favorable tied minimizer or exploiting the known dynamics to bypass the specified objective changes the test.

## Source

Tian Xu, Ziniu Li, Yang Yu, Zhi-Quan Luo · [On Generalization of Adversarial Imitation Learning and Beyond](<https://arxiv.org/pdf/2106.10424v3#page=50>) · arXiv 2106.10424v3 · Appendix F.2, Example 4, Claim 4 and Remark 2, PDF p. 50.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-853) · [All questions](../../../README.md)
