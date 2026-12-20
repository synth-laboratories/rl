# Can one policy match an expert’s visitation probabilities at every step?

FRL-031 · Revision 1 · Open question · Posed 25 Feb 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-031.html)

Imitation learning › Occupancy matching · Known dynamics · Visitation bias

An imitation learner can target the chance of being in one state at one time. Can a single learned policy achieve the same small bias for every state and time?

## Formulation

In a finite tabular MDP of horizon H the initial law and possibly time-dependent transition kernels are known. Rewards are hidden. The learner observes N independent state and action trajectories from a deterministic Markov expert π⋆. On a subset S₀ of time-indexed states fixed before sampling, the learner also knows the expert actions and must match them. Write dₜ for the state distribution at step t and use a superscript to identify the policy.

$$
\max_{t,s}\left|\mathbb E[d_t^{\hat\pi}(s)]-d_t^{\pi^\star}(s)\right|\le C/N
$$

Is there one learning rule with this guarantee for every instance, expert, subset and N ≥ 1, for a universal constant C? Its output may randomize. Average over the demonstrations and learner randomness before taking the absolute value. The policy cannot depend on a target state or time.

## What the evidence establishes

- **Rajaraman et al. · 25 Feb 2021** · [Section 5.1, Theorem 5, p. 10](<https://arxiv.org/pdf/2102.12948v1#page=10>) — For one state at one time, a policy with bias of order 1/N exists. The construction depends on the chosen coordinate.
- **Rajaraman · 17 Jul 2025** · [Chapter 4, Theorem 4.2.1, printed page 35, p. 52](<https://www2.eecs.berkeley.edu/Pubs/TechRpts/2025/Archive/EECS-2025-142.pdf#page=52>) — The later dissertation still fixes one state and time before choosing the policy. It studies the separate optimal-expert problem in Section 4.3.
- **Foster et al. · 30 Nov 2024** · [Proposition 2.1 and Theorem 2.1, pp. 7–8, p. 7](<https://arxiv.org/pdf/2407.15007v2#page=7>) — For a deterministic expert, the performance bound uses a distance between trajectory distributions and depends on the total reward scale. The finite-class guarantee pays for the logarithm of the class size.

The time-indexed interpretation follows the layers used in Theorem 5. S₀ may be empty. Requiring agreement on every observed action would impose an additional constraint. Expected absolute error is a stronger target than bias.

## Source

Nived Rajaraman, Yanjun Han, Lin F. Yang, Kannan Ramchandran, Jiantao Jiao · [Provably Breaking the Quadratic Error Compounding Barrier in Imitation Learning, Optimally](<https://arxiv.org/pdf/2102.12948v1#page=13>) · arXiv 2102.12948v1 · Section 6, future work, p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-031) · [All questions](../../../README.md)
