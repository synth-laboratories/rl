# Does LUCB1 always stop with an exponential tail?

**No.** The [exponential tail proposed for LUCB1](../../../questions/FRL-316/v1/) fails on three independent coins. One lands heads with probability $3/4$. The other two are fair. The algorithm can spend a very long time comparing the two fair coins.

## How the better coin leaves the contest

Each round, LUCB1 compares the arm with the largest observed average to the competitor with the largest upper confidence bound. If the leader’s lower bound clears that challenger, the experiment ends. Otherwise it samples both.

Suppose the good coin starts with a run of tails. Its average is zero. On ordinary-looking sequences from the fair coins, their confidence intervals keep overlapping at $1/2$. One leads and the other can keep the contest alive. After enough tails on the good coin, its upper bound also falls below $1/2$.

There is a way back in. An ignored arm’s confidence interval widens as the round number grows. But to stay out until round $T$, the good coin needs only order $\log T$ early failures, provided the fair coins behave as above. A string of $k$ failures costs $4^{-k}$ in probability. At logarithmic length that probability is inverse-polynomial in $T$.

## A prediction from changing one coin

Leave the best coin and its closest rival unchanged. Lower the third coin’s chance of heads from $1/2$ to $0.49$. The [written proof](manuscript.md) predicts an eventual exponential upper bound on the stopping tail. The gap between first and second place has stayed at $1/4$. What changed is whether the two rivals can keep producing similar averages after many observations.

The [Lean proof](lean/Solution.lean) settles the yes-or-no question by counting a smaller family of bit strings. The exact polynomial exponent and the classification across the specified Bernoulli instances are proved in the manuscript. Both await human review.
