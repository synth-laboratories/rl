# How small can a visible payoff change be?

Three players choose between a high move and a low move. Initially every high move pays one and every low move pays zero. At temperature one let $b=1/(1+e)$ denote each player's low-move probability.

1. Increase the first player's low payoff by $u\in(0,1/2]$ only when both opponents choose low. Find the new probability of that player's low move.
2. Show that the altered payoff table is at least $u$ away in sup norm from every table explaining the original policy. Why does the reward range matter?
3. Drop regularization. On two binary signs $x,y$, put probability $(1+txy)/4$ on each pair. Player one gets $(1+xy)/2$ and player two gets zero. For which $t\in[-1/2,1/2]$ is this a coarse correlated equilibrium?

## Answer key

**1.** The other players' incentives stay fixed. The expected bonus is $ub^2$, so the new probability is $1/(1+\exp(1-ub^2))$.

**2.** The original log odds force a difference of one. Both opponents have full support, and the only way to reach that difference within the cube is with a one everywhere in the high row and a zero everywhere in the low row. One changed entry already costs $u$. Without the cube a small change to another entry could offset the mean change.

**3.** In the last example either fixed move of player one gives $1/2$ against the uniform marginal. Following the joint law gives $(1+t)/2$. The exact answer is $t\ge0$. Compare the stable marginals with the changing sign of the deviation gain.
