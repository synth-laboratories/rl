# How much can corrupted preferences distort an equilibrium?

FRL-059 · Revision 1 · Open question · Posed 30 Mar 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-059.html)

Learning theory › Preference feedback · Offline Markov games · Nash gap

Each player compares two trajectories. An adversary can replace a small fraction of these records. How much can that change the incentive to abandon a learned strategy?

## Formulation

Use the finite-horizon general-sum game in Section 2 with known bounded features and linear mean payoffs and transitions, and centered sub-Gaussian payoff noise. Each of m clean records has two trajectories from policies μ and μref and a Bradley–Terry label per player based on total payoff differences. An adversary sees all records and may replace up to εm of them, including trajectories. The learner knows ε below one half. Require Assumption 2 on the clean law. The stage features under μ and the trajectory feature differences for each pairing of the two policies must cover a Nash equilibrium and every unilateral deviation with fixed positive constants. At the initial state measure the sum of best-response gains for the output product Markov policy π.

$$
\mathrm{Gap}(\pi)=\sum_i\bigl[\max_{\nu_i}V_i(\nu_i,\pi_{-i})-V_i(\pi)\bigr]
$$

Is a worst-case gap of order √ε unavoidable up to logarithms? Allow unrestricted computation, fix confidence and the other model constants, and take m large enough to isolate corruption error.

## What the evidence establishes

- **Nika et al. · May 2024** · [Theorem 5, p. 8](<https://proceedings.mlr.press/v238/nika24a/nika24a.pdf#page=8>) — An earlier linear corruption bound uses numerical rewards, two opposing players and an additional feature condition.
- **Nika et al. · May 2026** · [Assumption 2, p. 5](<https://raw.githubusercontent.com/mlresearch/v300/main/assets/nika26a/nika26a.pdf#page=5>) — Coverage concerns one player deviating while the others follow the equilibrium. Many joint actions may have little data.
- **Nika et al. · May 2026** · [Theorem 4.1 and Remark 4, p. 7](<https://raw.githubusercontent.com/mlresearch/v300/main/assets/nika26a/nika26a.pdf#page=7>) — The reported gap bound has a square-root corruption term under unilateral coverage. The authors ask whether this exponent is necessary.

A guarantee under uniform coverage changes the data assumption. A lower bound must apply to any learner using these comparisons.

## Source

Andi Nika, Debmalya Mandal, Parameswaran Kamalaruban, Adish Singla, Goran Radanović · [Corruption-robust Offline Multi-agent Reinforcement Learning from Human Feedback](<https://raw.githubusercontent.com/mlresearch/v300/main/assets/nika26a/nika26a.pdf#page=7>) · AISTATS 2026 · Remark 4 and Section 7 on p. 9, p. 7.

[Original formulation · 2026 preprint, p. 9](<https://arxiv.org/pdf/2603.28281v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-059) · [All questions](../../../README.md)
