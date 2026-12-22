# Can a learner eliminate a few actions with optimal cumulative regret?

FRL-313 · Revision 1 · Conjecture · Posed 29 Dec 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-313.html)

Exploration › Bandit arm retention · Stochastic bandits · Regret complexity

A learner wants to preserve most of its uncertain actions and discard only a few while keeping a good option for future use. Identifying which actions to keep has both a sample cost and a cumulative reward cost.

## Formulation

There are n≥2 arms with unknown reward laws on [0,1]. The learner can pull any arm and receives an independent fresh reward. It knows n, an output size m between 1 and n−1 and a tolerance r. It chooses arms until a stopping time τ and returns a set Sτ of exactly m arms. For every instance, E[μ*−maxᵢ∈Sτ μᵢ] must be strictly below r, where μ* is the largest mean and μᵢ is the mean of arm i. Let C(n,m,r) be the infimum over qualifying algorithms of their worst-case expected sum of the pulled arms’ mean gaps μ*−μᵢ up to τ. For this formulation, restrict to almost surely finite stopping times and r in (0,(n−m)/(16n)], the regime of the source’s finite-stopping lower-bound proof.

$$
C(n,m,r)=\Theta\!\left(\frac{(n-m)^2}{nr}\right)
$$

Is this the sharp minimax cumulative regret, with absolute constants uniformly in n, m and r? The conjecture is especially unresolved when the number n−m of removed arms is a small fraction of n.

## What the evidence establishes

- **Chen et al. · 16 Apr 2025** · [Theorem 3, p. 3](<https://arxiv.org/pdf/2504.11866v1#page=3>) — The minimax expected sample count for the same output-quality requirement scales as (n−m)³ divided by (nr)² in the stated tolerance regime.
- **Chen et al. · 16 Apr 2025** · [Theorem 4, p. 4](<https://arxiv.org/pdf/2504.11866v1#page=4>) — The conjectured lower bound is known. The existing upper bound is larger by a factor of one plus the square root of the ratio m/(n−m).
- **Chen et al. · 16 Apr 2025** · [Section 4.3, fixed-round regret comparison, p. 20](<https://arxiv.org/pdf/2504.11866v1#page=20>) — The paper identifies a limit of fixed-length sampling. Using the worst-case sample size on every instance leads to the larger regret scale.
- **He et al. · 6 Jul 2024** · [Section 1.2, large-memory case, p. 4](<https://arxiv.org/pdf/2405.19752v2#page=4>) — The multi-pass streaming application uses best-arm retention to control regret in the large-memory regime. Its objective concerns a fixed total pull budget over the stream.

The learner may access all n arms while deciding which m arms to retain.

## Source

Houshuang Chen, Yuchen He, Chihao Zhang · [On the Problem of Best Arm Retention](<https://arxiv.org/pdf/2504.11866v1#page=21>) · arXiv:2504.11866v1 · Section 4.3, Conjecture 17 in the April 2025 expanded version, p. 21.

[Original formulation · Minimum-regret question, July 2024 talk, p. 47](<https://yuchen-he00.github.io/slides/2024-faw-best-arm-retention.pdf#page=47>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-313) · [All questions](../../../README.md)
