# A shorter route and a longer local visit

A hub $c$ has three leaf neighbors $s,u,v$ and one neighbor leading to the rest of a tree. A simple random walk starts at $s$. Add the edge $uv$ without changing any other edge.

## Questions

1. Before the addition, what are the distance and effective resistance between $u$ and $v$, with unit edge resistances?
2. Condition on a step from $c$ to $u$. Counting that step, how long does the walk take on average to return to $c$ before and after the addition?
3. After the addition, what is the probability of reaching $v$ before returning to $c$, given that first step?
4. Keep running independent departures from $c$ until the first remote departure. What is the chance of missing $v$ over this period, before and after adding the edge?

## Answer key

1. Both equal two. The tree has one path between the leaves, and all other branches carry zero current in this resistance experiment.
2. It took two steps before the change. Inside the triangle each next step hits $c$ with probability $1/2$. The mean remaining length is two, so the total is now three.
3. The first move out of $u$ goes to $v$ with probability $1/2$. Otherwise the walker immediately returns to $c$.
4. In units of one departure edge, the remote edge has weight one. The effective weight of finding $v$ is one before and $1+1/2$ after. A return without either event restarts the calculation. The two miss probabilities are $1/2$ and $2/5$.
