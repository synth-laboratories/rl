# Does a one-sided regret prediction keep returning to pure play?

FRL-260 · Revision 1 · Conjecture · Posed 15 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-260.html)

Optimization › Regret matching dynamics · Two-action zero-sum games · Pure-strategy recurrence

Two self-play updates let the column player see the row player’s freshly computed policy. Keeping that information in the regret state and using it only for the next decision may lead to very different trajectories.

## Formulation

For each a in (1,4], play the zero-sum game ((a,−1),(−1,1)), with the row maximizing and the column minimizing. The regret vector is each action’s exact payoff minus the player’s mixed payoff at the specified profile. Start all regret states at zero. Add regrets and clip below at zero. To play, normalize the resulting vector or use uniform at zero. Both rules update the row using the old profile. ALT updates the column state with the new row and old column regrets. OS updates the column state with the old profile. For its next column play only, OS adds one full regret vector evaluated at the new row and old column to that clipped state, then clips and normalizes again.

$$
\forall a\in(1,4]\ \exists\delta>0,T_0:\quad y_t^{\rm ALT}\in[\delta,1-\delta],\ x_t^{\rm ALT}\in(0,1)\ (t\ge T_0),\quad y_t^{\rm OS}\in\{0,1\}\ \text{infinitely often}
$$

Here x and y are the first-action probabilities. Does ALT eventually keep its column in an interior band and its row strictly mixed, while OS plays a pure column strategy infinitely often? At each such pure visit in the tail the two column policies are at least 2δ apart in ℓ¹. Both δ and the start of the band may depend on a.

## What the evidence establishes

- **Li & Huang · 15 Oct 2026** · [Theorem 2 and Corollary 1, p. 9](<https://arxiv.org/pdf/2610.21970v1#page=9>) — Given the eventual interior band, infinitely many pure visits imply recurring distance at least 2δ. The row’s best-response payoff at any pure OS column iterate exceeds the game value by at least 4/7, regardless of the ALT band.
- **Nguyen et al. · 2 Nov 2026** · [Theorems 7.5 and 8.1, p. 18](<https://arxiv.org/pdf/2611.02521v1#page=18>) — Alternating half-prediction converges to a Nash equilibrium in finite two-player zero-sum matrix games. In a fixed four-action game the simultaneous half-prediction gap has limit inferior at least 1/√3 from standard initialization.
- **Li & Huang · 26 Nov 2026** · [Corollary 11 and Theorem 12, p. 9](<https://arxiv.org/pdf/2611.36410v1#page=9>) — For simultaneous scale-invariant IRO-PRM+, a test based on running regret norms and game geometry certifies a linear rate when its spectral threshold is met under the stated equilibrium and start conditions.

Replacing one-sided full prediction by alternating half prediction for both players changes the update being tested.

## Source

Boning Li, Longbo Huang · [Why Alternation Speeds Up Counterfactual Regret Minimization?](<https://arxiv.org/pdf/2610.21970v1#page=10>) · arXiv 2610.21970v1 · Section 5, Conjecture 1 (unconditional separation), p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-260) · [All questions](../../../README.md)
