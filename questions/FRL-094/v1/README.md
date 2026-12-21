# Does tree search error grow only linearly with depth?

FRL-094 · Revision 1 · Conjecture · Posed 1 Sept 2015 · [FrontierRL](https://frontierrltheory.com/questions/frl-094.html)

Planning › Game tree search · Simultaneous moves · Limiting deviation gain

In a simultaneous-move game, Monte Carlo tree search can learn which actions to sample separately at every node. How much can small local regret compound across many moves?

## Formulation

Take any finite two-player zero-sum game tree of depth D, with no chance moves and terminal payoffs in [0,1] for player one. Both players observe the history and choose current actions simultaneously. Their joint action fixes the next node. In SM-MCTS-A, each player uses a separate copy at each node of a bandit algorithm whose average external regret has limsup at most ε almost surely against adaptive, nonanticipating payoffs. Both players use the same algorithm. Selectors act on local history, and the algorithm guarantees that every joint action at every node is sampled infinitely often almost surely in every such game. The selector update for the sampled move uses the running mean of raw rollout payoffs from its child. The output σ̂(t) consists of each player's empirical action frequencies at each node after t root simulations, including exploration.

$$
\limsup_{t\to\infty}\max_{h,i}\sup_{\tau_i}\big[u^h_i(\tau_i,\hat\sigma_{-i}(t))-u^h_i(\hat\sigma(t))\big]\le kD\varepsilon\quad\text{a.s.}
$$

Is there a universal positive constant k for which this bound holds for every ε ≥ 0, game tree and eligible selector? The gain is from an arbitrary unilateral strategy τ_i, measured from each subgame root h, including nodes that the output strategy never reaches. This is the SM-MCTS-A part of Problem 1.

## What the evidence establishes

- **Kovařík & Lisý · 25 Jul 2019** · [Theorem 2, p. 21](<https://link.springer.com/content/pdf/10.1007/s10994-019-05832-z.pdf#page=21>) — The averaging algorithm bounds the limiting gain from a deviation in every subgame by 2D(D+1)ε.
- **Kovařík & Lisý · 25 Jul 2019** · [Proposition 5, p. 28](<https://link.springer.com/content/pdf/10.1007/s10994-019-05832-z.pdf#page=28>) — There are trees and selectors for which the worst-case dependence on depth is at least linear, even if exploration moves are removed from the output.
- **Lisý et al. · Dec 2013** · [Theorem 4.11, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2013/file/1579779b98ce9edb98dd85606f2c119d-Paper.pdf#page=6>) — An earlier variant also achieves a quadratic depth bound for subgame-perfect approximation. In that variant the values passed up the tree are themselves averaged again at higher levels.
- **Kovařík & Lisý · 25 Jul 2019** · [Theorem 3, p. 26](<https://link.springer.com/content/pdf/10.1007/s10994-019-05832-z.pdf#page=26>) — Using the latest rollout payoff gives a bound exponential in depth for the whole game when the selectors satisfy an additional condition on payoff observations.

The bound concerns the limiting gain from deviations under the reported empirical strategy. Each update uses only the sampled move's feedback.

## Source

Vojtěch Kovařík, Viliam Lisý · [Analysis of Hannan consistent selection for Monte Carlo tree search in simultaneous move games](<https://link.springer.com/content/pdf/10.1007/s10994-019-05832-z.pdf#page=29>) · Machine Learning 109 · Section 5.3, Problem 1, p. 29.

[Original formulation · 2015 preprint, p. 22](<https://arxiv.org/pdf/1509.00149v1#page=22>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-094) · [All questions](../../../README.md)
