# Does Exp3 keep payoff estimates nearly unbiased in tree search?

FRL-184 · Revision 1 · Conjecture · Posed 1 Sept 2015 · [FrontierRL](https://frontierrltheory.com/questions/frl-184.html)

Planning › Simultaneous-move search · Finite zero-sum trees · Payoff observation bias

In simultaneous-move Monte Carlo tree search, the feedback from a joint move can count several times in the regret calculation at its parent. Does the standard Exp3 selector keep this reweighting from distorting the long-run mean by more than its exploration rate?

## Formulation

Take a finite two-player zero-sum game tree with simultaneous moves, revealed joint actions, deterministic successors, and terminal payoffs u and 1−u in [0,1]. Each player runs a separate local Exp3 at every node. For each fixed γ in (0,1), a copy with K actions starts with zero cumulative estimates and mixes exponential weights with scale γ/K with uniform exploration of weight γ. It adds the received payoff divided by the action probability to the selected estimate. Each visited copy gets that path's terminal payoff. At a node and joint move (i,j), x_m is player one's payoff on the m-th use. The weight w_m counts visits on which player two chose j after the previous use, through the current use.

$$
\limsup_{n\to\infty}\left|\frac{\sum_{m=1}^n w_m x_m}{\sum_{m=1}^n w_m}-\frac{1}{n}\sum_{m=1}^n x_m\right|\le\gamma\quad\text{a.s.}
$$

Does the bound hold almost surely for every node and joint move, with the symmetric count and payoff for player two? This uses the realized-payoff reading of UPO in the original preprint and the published regret calculation. Each copy counted by w_m uses the same realized x_m. The published footnote at Equation (19) describes independent copies.

## What the evidence establishes

- **Kovařík & Lisý · 25 Jul 2019** · [Theorem 1, p. 16](<https://link.springer.com/content/pdf/10.1007/s10994-019-05832-z.pdf#page=16>) — A constructed Hannan-consistent selector with guaranteed exploration can make raw-payoff tree search converge outside the set of one-fifth Nash equilibria.
- **Kovařík & Lisý · 25 Jul 2019** · [Theorem 3 and Appendix C.2, Proposition 3, p. 26](<https://link.springer.com/content/pdf/10.1007/s10994-019-05832-z.pdf#page=26>) — With the UPO condition, matching local regret control and guaranteed exploration, the empirical strategies approach a neighborhood of Nash equilibrium. The regret argument counts repeated appearances of the same realized payoff.
- **Kovařík & Lisý · 25 Jul 2019** · [Figure 6 and discussion, p. 33](<https://link.springer.com/content/pdf/10.1007/s10994-019-05832-z.pdf#page=33>) — In four-stage Goofspiel with exploration 0.001, observations supported the matching bias threshold for some actions. The least visited joint moves remained inconclusive after extensive simulations.
- **Lisý et al. · Dec 2013** · [Theorem 4.11 and its discussion, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2013/file/1579779b98ce9edb98dd85606f2c119d-Paper.pdf#page=6>) — An earlier variant that passes running payoff averages up the tree guarantees an approximate equilibrium under local no-regret control and sufficient exploration.

Feeding a running average into each local selector instead of the current rollout gives SM-MCTS-A, where a separate question concerns the effect of depth on equilibrium error.

## Source

Vojtěch Kovařík, Viliam Lisý · [Analysis of Hannan consistent selection for Monte Carlo tree search in simultaneous move games](<https://link.springer.com/content/pdf/10.1007/s10994-019-05832-z.pdf#page=39>) · Machine Learning 109 · Appendix B.1, Example 2 discussion, with Section 7.2 and Definition 7, p. 39.

[Original realized-payoff definition · September 2015 preprint, p. 17](<https://arxiv.org/pdf/1509.00149v1#page=17>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-184) · [All questions](../../../README.md)
