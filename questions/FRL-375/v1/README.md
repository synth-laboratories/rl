# Can a sleeping bandit attain logarithm-free minimax regret for each arm?

FRL-375 · Revision 1 · Open question · Posed 2 Mar 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-375.html)

Learning theory › Sleeping bandits · Adversarial availability · Per-action regret

A learner may face a huge menu of actions even though only a few are offered on each round. Is the difficulty of competing with each individual action determined solely by the size of the largest available set?

## Formulation

There are K possible arm labels, T≥1 rounds and an availability cap 2≤A≤K. On round t a nonanticipating adversary determines a nonempty subset S_t of at most A labels and a loss vector ℓ_t in [0,1]^K before the learner samples its action. The learner sees S_t, chooses I_t from S_t, and observes only ℓ_t(I_t). The adversary may depend on the past. For each fixed comparator arm a, define R_T(a) as the sum of ℓ_t(I_t) minus ℓ_t(a) over just the rounds with a in S_t. The learner is given K, A and T. The goal is uniform worst-case control of the maximum, over fixed arm labels, of expected regret over the interaction randomness.

$$
\max_{a\in[K]}\mathbb E R_T(a)\le C\sqrt{TA}
$$

For every K, A and T, does there exist a learner, allowed to depend on these parameters, that satisfies the inequality against all nonanticipating adversaries with a universal constant C? The maximum is over fixed comparator arms after expectation. Nguyen and Mehta ask whether this upper bound holds or the minimax lower bound is larger in sparse availability regimes. Supplying K, A and T is an editorial convention.

## What the evidence establishes

- **Nguyen & Mehta · May 2024** · [Section 3, lower-bound discussion, p. 3](<https://proceedings.mlr.press/v238/nguyen24d/nguyen24d.pdf#page=3>) — Keeping A arms available and sleeping the rest gives the usual square-root TA minimax lower bound (for T at least A).
- **Nguyen & Mehta · May 2024** · [Theorem 2, p. 4](<https://proceedings.mlr.press/v238/nguyen24d/nguyen24d.pdf#page=4>) — The sleeping exponential-weights algorithm bounds the maximum expected individual regret by order the square root of TA log K. For fixed availability schedules the logarithm can depend on the number of distinct arms ever offered.
- **Nguyen & Mehta · May 2024** · [Theorem 7, p. 6](<https://proceedings.mlr.press/v238/nguyen24d/nguyen24d.pdf#page=6>) — Sleeping follow-the-regularized-leader with Tsallis entropy gives a bound of order √T·(AK)^(1/4). When A equals K this recovers the standard minimax scale.
- **Gaillard et al. · Apr 2023** · [Theorem 4 and Lemma 2 (p.5), p. 6](<https://proceedings.mlr.press/v206/gaillard23a/gaillard23a.pdf#page=6>) — An earlier algorithm controls individual regret indirectly by controlling pairwise internal regrets, yielding a bound of order K times square-root TA log K.

Simultaneous high-probability control and regret against a policy choosing the best available arm are different objectives.

## Source

Quan Nguyen, Nishant A. Mehta · [Near-optimal Per-Action Regret Bounds for Sleeping Bandits](<https://proceedings.mlr.press/v238/nguyen24d/nguyen24d.pdf#page=9>) · AISTATS 2024 · Section 6, conclusion, p. 9.

[Original formulation · March 2024 preprint, p. 11](<https://arxiv.org/pdf/2403.01315v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-375) · [All questions](../../../README.md)
