# Can a different learning-rate schedule beat the Q-learning lower bound?

FRL-023 · Revision 1 · Open question · Posed 17 Mar 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-023.html)

Optimization › Synchronous Q-learning · Generative model · Mean squared error

Two common learning-rate schedules have the same worst-case limitation. Does it persist for arbitrary schedules?

## Formulation

Consider a finite discounted MDP with known deterministic rewards in [0,1] and discount γ at least 3/4 and below one. Start Q at zero. At each round draw a fresh independent successor for every state and action, then simultaneously update each entry toward its reward plus γ times the previous maximum at that successor. Define V_T as the maximum over actions in the final table.

$$
\max_s\mathbb E\left[(V_T(s)-V^\star(s))^2\right]\ge\frac{c}{(1-\gamma)^4T\log^2 T}
$$

Does the lower bound extend to arbitrary learning rates for T at least a sufficiently large constant times (1 − γ)⁻²? A precise first case allows any predetermined scalar in (0,1] at each round, common to all entries. Identify whether one bounded-size hard instance works across schedules or the instance depends on the schedule.

## What the evidence establishes

- **Li et al. · 17 Mar 2023** · [Theorem 3, equation (22), p. 10](<https://arxiv.org/pdf/2102.06548v4#page=10>) — The stated lower bound uses four states and two actions, with either a constant step or a step of the form 1/(1 + cη(1 − γ)t) for a positive tuning constant cη.
- **Chen et al. · 30 Oct 2026** · [Theorem 4.7, equation (4.47), p. 79](<https://arxiv.org/pdf/2610.41903v1#page=79>) — The monograph retains the two schedule families. Its proof treats log T ≤ 1/(1 − γ) directly and invokes the minimax bound beyond that range in §4.8.

The risk is the largest statewise mean squared value error after T synchronous rounds. Average iterates, adaptive rates chosen from observations and error in the extracted policy require separate statements.

## Source

Gen Li, Changxiao Cai, Yuxin Chen, Yuting Wei, Yuejie Chi · [Is Q-Learning Minimax Optimal? A Tight Sample Complexity Analysis](<https://arxiv.org/pdf/2102.06548v4#page=10>) · arXiv 2102.06548v4 · Remark 8, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-023) · [All questions](../../../README.md)
