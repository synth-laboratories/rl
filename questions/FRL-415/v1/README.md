# Can a clock and finitely many memory states solve the Big Shift?

FRL-415 · Revision 1 · Open question · Posed 14 May 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-415.html)

Planning › Strategy memory · Two-live-state game · Long-run reward

The Big Shift is a tiny zero-sum game whose live states can return to each other before play is absorbed. Can a controller with an external round counter and a fixed set of private memory states play nearly optimally?

## Formulation

The players choose T or B and L or R simultaneously. The current game state and realized action pairs are public. Live states are + and −, paying +1 and −1 per stage to the row maximizer. In action order TL, TR, BL, BR, the next states from + are (−, absorb +1, +, −) and from − are (+, −, absorb −1, +). Absorbing states pay their indicated reward forever. Both live states have value zero. A controller begins at a fixed memory state in a finite set M. Its mixed action uses the round number, current game state and current memory state. Its randomized memory update uses the round number, old game and memory states, both realized actions and the new game state. The controller’s memory is private. The opponent observes the public play and uses unrestricted behavioral strategies.

$$
\inf_\tau\mathbb E_{\sigma,\tau}\liminf_{n\to\infty}\bar r_n\ge -\varepsilon,\quad\inf_\tau\mathbb E_{\sigma,\tau}\bar r_n\ge -\varepsilon\ (n\ge n_\varepsilon)
$$

For every positive ε and each starting live state, does each player have a finite-state controller meeting both guarantees simultaneously? The display is for the maximizer, with r̄ₙ the average payoff through round n and nε a cutoff independent of the opponent. The minimizer must instead bound the expected upper limiting average and all sufficiently long expected averages by ε. The memory size may depend on ε. The authors also ask whether this is possible for any ε in (0,1).

## What the evidence establishes

- **Hansen et al. · Feb 2023** · [Theorem 1, p. 5](<https://pure.au.dk/ws/portalfiles/portal/421718402/The_Big_Match_with_a_Clock_and_a_Bit_of_Memory.pdf#page=5>) — For the Big Match, the maximizer can meet both guarantees with a clock and just two private memory states.
- **Hansen et al. · 14 May 2021** · [Theorem 1, p. 4](<https://abrahamneyman.huji.ac.il/sites/default/files/aneyman/files/absorbing_games_with_a_clock_and_two_bits_of_memory.pdf#page=4>) — For every absorbing game with one live state and finite or compact action spaces, three memory states plus the clock suffice for each player.
- **Hansen et al. · 5 May 2025** · [Theorem 1 and Corollary 1 (p. 10), p. 9](<https://arxiv.org/pdf/2505.02623v1#page=9>) — In any finite zero-sum stochastic game, even against an opponent who observes the internal memory, uniform ε-optimality is possible using O(log n) memory states through round n with time-dependent memory updates. The number may grow with n.
- **Hansen et al. · 5 May 2025** · [Theorem 2, p. 18](<https://arxiv.org/pdf/2505.02623v1#page=18>) — In the Big Match with payoffs in [0,1], an opponent who observes the controller’s current memory can force the upper limit of expected average payoffs below any positive bound, despite a clock.

The clock is supplied outside the memory budget and the realized memory state stays private. Giving the opponent access to the current memory state or removing the clock changes the problem.

## Source

Kristoffer Arnsfelt Hansen, Rasmus Ibsen-Jensen, Abraham Neyman · [Absorbing games with a clock and two bits of memory](<https://abrahamneyman.huji.ac.il/sites/default/files/aneyman/files/absorbing_games_with_a_clock_and_two_bits_of_memory.pdf#page=17>) · Games and Economic Behavior 128 · Section 6, Figure 2 and the Big Shift question, p. 17.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-415) · [All questions](../../../README.md)
