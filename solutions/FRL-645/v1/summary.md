# A payoff hidden in one cell

Imagine observing a game where each player has a favorite move. A less popular move still occurs a quarter of the time. With ten independent opponents, the chance **all ten** take their less popular move is less than one in a million. Could the payoff in just that cell matter to the inverse problem?

For logit play, probabilities tell us differences of expected payoffs. If two rows differ in expectation by one and all payoffs lie in $[0,1]$, the high row must be all ones and the low row all zeros. Give the low row a bonus in that single rare cell. Its expectation hardly changes. The allowed payoff tables move a long way in the worst-entry metric. The proposed sharp one-stage sample count grows exponentially with the number of players, even at temperature one.

## What changes the answer?

* **An interior explanation.** If even one table explaining the policy stays a fixed distance from the cube boundary, that exponential cost disappears at fixed temperature. The target still includes every compatible boundary table.
* **Unregularized Nash.** A move played very rarely can look absent. Missing it can hide a required tie. A floor on positive probabilities makes a polynomial bound possible for independent players. [Barbara et al.](https://arxiv.org/abs/2602.04397) established this distinction for two players.
* **Coarse equilibrium.** Even with every move common, the direction of a small correlation can determine which rewards are possible. Two binary players are exceptional. There the only direction to learn is a sign.

For longer games the proposed rollout method learns what would happen under each player's unilateral actions, averaged over the other players. Its guarantee needs enough visits to each state. The paper also studies a stronger experiment in which a learner can set prices and compare plans from chosen starting points. Two fixed transition designs reveal all reward differences visible this way. For just the strategic type, one randomized design suffices with high probability for each fixed two-player game when the learner observes exact differences in value.

The [formal scope](review/scope.md) separates the statements checked in Lean from the statistical, dynamic and intervention arguments in the manuscript. Human review and priority are pending.
