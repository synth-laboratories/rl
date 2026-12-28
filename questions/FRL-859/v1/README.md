# What controls logarithmic regret in hard partial monitoring games?

FRL-859 · Revision 1 · Open question · Adapted from the formulation of Dec 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-859.html)

Learning theory › Partial monitoring · Stochastic games with indirect feedback · Finite-time minimax regret

A learner may have to play a costly action to distinguish two promising actions. How does its finite-time regret depend on the size of the game, its feedback, and the gap to the best action?

## Formulation

The learner knows the loss and symbol tables of a finite game. Losses lie in [0,1], and an outcome produces only the chosen action’s symbol as feedback. Restrict to globally observable and non-locally observable games with distinct loss rows and a full-dimensional optimality cell for every action. Bound actions by k, outcomes by d and distinct symbols per action by m. Outcomes are independent from one unknown law with a unique best action and minimum mean gap at least g. Also impose C(G) ≤ B, where C(G) is the smallest max(1, k_G times the sup norm of an estimator) over the valid rooted neighbor-tree estimators of Section 5.1, and k_G is the actual number of actions. The horizon and class bounds may be supplied.

$$
R_T(k,d,m,g;B)=\inf_{\mathcal A}\sup_{G,p}\mathbb E_{G,p,\mathcal A}\left[\sum_{t=1}^T\Delta_{I_t}\right]
$$

Determine matching finite-time bounds for the minimax expected excess loss to the best mean action in the logarithmic regime, with explicit dependence on k, d, m, g and B and any additive term. The supremum ranges over all games and outcome laws described above, and the learner receives the actual table.

## What the evidence establishes

- **Tsuchiya & Ito · 16 Feb 2025** · [Section 5.2, Corollary 9 and discussion, PDF p. 9, p. 9](<https://arxiv.org/pdf/2405.20028v2#page=9>) — Gives logarithmic stochastic regret with leading coefficient proportional to estimator norm squared, log of action count and inverse gap squared, plus an additive term.
- **Komiyama et al. · Dec 2015** · [Theorem 2, PDF p. 3, and Theorem 3, p. 3](<https://proceedings.neurips.cc/paper/2015/file/cd89fef7ffdd490db800357f47722b20-Paper.pdf#page=3>) — Identifies a fixed-instance asymptotic KL coefficient for strongly consistent policies and proves achievability under regularity conditions.
- **Kato & Nakagawa · 23 Dec 2026** · [Section 5.2, Corollary 5.2, PDF p. 18, p. 18](<https://arxiv.org/pdf/2612.38682v1#page=18>) — Matches corruption and time dependence for a fixed gap in one revealing game whose revealing action is dominated.

The authors explicitly ask about the action, symbol and outcome dimensions. Conditioning on an estimator cap, choosing the stochastic hard subclass and including an explicit gap floor refine that direction. Instance-specific asymptotic KL coefficients and lower bounds using a dominated revealing action have different scope.

## Source

Taira Tsuchiya, Shinji Ito · [A Simple and Adaptive Learning Rate for FTRL in Online Learning with Minimax Regret of Θ(T^(2/3)) and its Application to Best-of-Both-Worlds](<https://arxiv.org/pdf/2405.20028v2#page=9>) · arXiv 2405.20028v2 · Section 5.2, after Corollary 9, PDF p. 9, and Appendix A, PDF p. 15.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-859) · [All questions](../../../README.md)
