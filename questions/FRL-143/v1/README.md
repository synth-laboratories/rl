# Can a posterior test replace scheduled exploration?

FRL-143 · Revision 1 · Conjecture · Posed 19 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-143.html)

Exploration › Posterior exploration · Tabular episodic MDPs · Logarithmic regret

A learner can compare its empirical model with one posterior draw and explore only when the draw suggests a better policy. Can that test provide enough coverage without scheduled exploration?

## Formulation

Use a finite tabular MDP with unknown time-homogeneous transitions and Bernoulli rewards, conditionally independent given the state and action. Episodes start at the same known state s₀ and have known length H. Every state is reachable from s₀ in fewer than H steps under some policy. There is a unique deterministic time-dependent Markov policy optimal from every initial state. Fix a randomized policy π₀ that visits every state–action pair with positive probability in an episode from s₀. Delete both count-based tests from Algorithm 1. Start with independent Beta(1,1) and Dirichlet(1,…,1) priors at each pair. Draw one model per episode and evaluate its optimal policy at s₀ in the empirical model. Play π₀ if that value is strictly below the empirical optimum, and play the empirical optimizer otherwise.

$$
\limsup_{K\to\infty}\frac{\mathbb E_M[R_K]}{\log K}\le C(M,\pi_0)
$$

For each such M with a confusing alternative in Definition 2 and each such π₀, does the rule preserve the instance-dependent coefficient of Theorem 2? This coefficient is the supremum, over those alternatives, of the value gap of π₀ divided by the total expected trajectory KL information gathered by π₀. R_K sums episode policy-value gaps. The restriction to a nonempty alternative set avoids an empty-supremum convention. Use a uniform transition law and reward mean one half in the empirical model at each unvisited pair, and a fixed ordering for ties. These are editorial conventions.

## What the evidence establishes

- **Boone et al. · 19 Oct 2026** · [Algorithm 1 and Theorem 2, p. 5](<https://arxiv.org/pdf/2610.26029v1#page=5>) — Theorem 2 establishes the coefficient with both count-based tests and f_exp(k) of order (log k)^α for α in (0,1). The analysis uses the resulting minimum visit counts in controlling exploratory and suboptimal exploitation episodes.
- **Boone et al. · 19 Oct 2026** · [Appendix E, discussion after Figure 3, p. 53](<https://arxiv.org/pdf/2610.26029v1#page=53>) — On RiverSwim and FrozenLake the authors report similar behavior with a fixed threshold of one and with a growing threshold. A fixed threshold can still trigger early forced visits, and the comparison uses a reference policy chosen with model knowledge.
- **Tiapkin et al. · Dec 2022** · [Theorem 3.1, p. 5](<https://proceedings.neurips.cc/paper_files/paper/2022/file/45e15bae91a6f213d45e203b8a29be48-Paper-Conference.pdf#page=5>) — An optimistic posterior method attains a worst-case regret bound in tabular episodic MDPs by planning across multiple posterior samples at each pair. Its guarantee and sampling rule differ from the single-draw test.
- **Kone & Jamieson · 5 May 2026** · [Theorems 3 and 4, p. 7](<https://arxiv.org/pdf/2605.03921v1#page=7>) — PIPS uses posterior contraction to identify the best policy at a data-dependent stopping time. Its sample bound concerns fixed-confidence identification with Gaussian rewards, while the question concerns regret under a fixed posterior trigger.

Learning the exploration policy itself would introduce a second inference problem beyond analyzing the fixed-policy rule.

## Source

Victor Boone, Cyrille Kone, Waris Radji, Odalric-Ambrym Maillard, Dorian Baudry · [Towards instance-dependent regret optimality in Episodic MDPs with Posterior Sampling](<https://arxiv.org/pdf/2610.26029v1#page=4>) · arXiv 2610.26029v1 · Section 3, final paragraph before Algorithm 1, p. 4.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-143) · [All questions](../../../README.md)
