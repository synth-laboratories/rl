# Can a player compute its best long-run payoff against Hedge?

FRL-097 · Revision 1 · Open question · Posed 26 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-097.html)

Planning › Planning against learners · Repeated general-sum games · Lower average payoff

A player who knows how its opponent learns can choose actions that change the opponent’s future behavior. Can the player estimate the best average payoff it could sustain indefinitely?

## Formulation

Fix a finite two-player general-sum game with known rational payoff matrices A and B in [−1,1]. On round t = 0, 1, …, the optimizer selects a mixture xₜ over rows. The learner plays the softmax yₜ of Sₜ/√(t+1) over columns. It starts at S₀ = 0 and updates Sₜ₊₁ = Sₜ + Bᵀxₜ using the expected full payoff vector. The optimizer earns the expected payoff xₜᵀAyₜ. The benchmark ranges over all infinite sequences of optimizer mixtures.

$$
V_\infty(A,B)=\sup_{(x_t)_{t\ge0}}\liminf_{T\to\infty}\frac1T\sum_{t=0}^{T-1}x_t^\top A y_t
$$

Given A, B and a rational ε in (0,1), can an algorithm return an additive ε approximation to V∞ in time polynomial in the matrix encoding and 1/ε? Zero scores and the square-root schedule fix one version of the authors’ anytime Hedge example. Take the lower time-average for a single infinite sequence before optimizing over sequences.

## What the evidence establishes

- **Su & Vlatakis-Gkaragkounis · 26 Oct 2026** · [Theorem 1, p. 7](<https://arxiv.org/pdf/2610.36261v1#page=7>) — With a finite input horizon T and a sufficiently strongly mean-based learner family, there is an NP-hard additive cT approximation barrier for constructing a mixed-action plan even relative to the best pure plan. The proof permits learner parameters depending on T.
- **Su & Vlatakis-Gkaragkounis · 26 Oct 2026** · [Appendix E, Direction (C), using Proposition 5, p. 48](<https://arxiv.org/pdf/2610.36261v1#page=48>) — For zero-sum games and an anytime learner with sublinear external regret, V∞ equals the minimax value. A pure best response earns at least that value each round.
- **Deng et al. · Dec 2019** · [Section 4.2, through p. 8, p. 7](<https://proceedings.neurips.cc/paper/2019/file/8b6dd7db9af49e67306feb59a8bdc52c-Paper.pdf#page=7>) — A cumulative-utility control problem characterizes the asymptotic payoff guarantee of horizon-scaled plans against mean-based learners. The benchmark allows the plan to change with the horizon.
- **Masoumian & Wright · 30 Aug 2026** · [Corollary 5.3, p. 8](<https://raw.githubusercontent.com/mlresearch/v300/main/assets/masoumian26a/masoumian26a.pdf#page=8>) — With a bounded-memory opponent and the paper’s average-reward MDP assumptions, an online optimizer can compete with the best average-reward policy at square-root-in-T regret up to logarithms and memory-dependent factors.

The learner uses all past payoff vectors through the cumulative score, with the same update rule for every time horizon. A fresh learner tuned to each finite horizon changes the benchmark.

## Source

Yiheng Su, Emmanouil-Vasileios Vlatakis-Gkaragkounis · [The Complexity of Strategizing Against No-Regret Learners: Pure When It Is Easy, Hard Even When Mixed](<https://arxiv.org/pdf/2610.36261v1#page=48>) · arXiv 2610.36261v1 · Appendix E, Direction (C), p. 48.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-097) · [All questions](../../../README.md)
