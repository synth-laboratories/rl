# FRL-616 · How many times must the experiment change?

Two players face a zero-sum game over $H$ moves. The learner controls both players during training. At the end it must give them strategies that depend only on the state and time. With $S$ states and $A$ and $B$ possible actions, can it learn about the actions separately, at the best known dependence on the horizon?

A batch is a group of episodes planned before their results come in. A player can react to what happens inside an episode. The learner must wait for the next batch to change a plan using another episode's observations.

**On each fixed game, two batches suffice for the proposed leading rate.** After sufficiently many episodes $K$, the error is at most
$$
  100\sqrt{H^3 S(A+B)\log(32HS(A+B)/\delta)/K}
$$
with probability at least $1-\delta$. The first batch fits a rough model. In the second, hold one player's preliminary strategy fixed while the other explores, then reverse their roles in a separate group planned at the same time. This gives accurate measurements near the preliminary strategies. One batch alone can require $AB$ in place of $A+B$, even along infinitely many sample sizes on a fixed game.

**How large is sufficiently large?** A game can have nearly optimal actions far from any optimal strategy. Let $L$ bound the ratio of distance to optimality to the corresponding loss in each local matrix game. The threshold can grow as $L^2$. For a fixed batch budget this exponent is necessary in the sense made precise in [§8](manuscript.md). Two batches can have an exponential dependence on the horizon in that threshold. With $H+1$ batches the proposed threshold is polynomial in the dimensions. Neither procedure needs a lower bound on how likely a state is to be visited. The planning steps can be computationally expensive.

**There is no uniform guarantee of this form with a fixed number of batches.** The [paper](manuscript.md) hides a sequence of alternating row and column labels. Knowing one label tells you where to look for the next. On one family, $2k$ batches can still cost the action product, while $2k+1$ suffice for an exact equilibrium at an action-sum cost up to logarithms for fixed $k$.

The unrestricted uniform question remains open. See the [scope](review/scope.md) for the finite arguments checked by Lean, the [literature](review/literature.md) for earlier Markov output guarantees and the [exercise](exercise.md) for the first hidden path. Human review and priority are pending.
