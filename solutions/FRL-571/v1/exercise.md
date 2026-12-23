# When a log hides the useful observations

A fair hidden bit $U$ stays fixed for an episode. Each of six early bits independently matches $U$ with probability $2/3$ conditional on $U$. Let $K$ count the ones. At a later query, the correct action is $U$ in model zero and $1-U$ in model one. The reward reveals whether the action was correct. The logger tries to reach this query quickly precisely when $K=3$.

## Questions

1. Why does a query reveal nothing about the model when the first six bits contain three ones?
2. Fix any three positions and the bits there. Conditional on $U$, lower bound the probability of $K=3$.
3. The target reaches the query with probability $p$ independent of the six bits and $U$. There it copies the first bit with probability $3/4$ and flips it otherwise. What is the gap in expected query reward between the models, counting zero for missed queries?

## Answer key

Each balanced ordered string has probability $(2/3)^3(1/3)^3$ in either context. The posterior is fair, so either action is correct with probability one half in each model. Reaching the query based on this observed string adds no evidence about the hidden bit.

If the specified positions contain $j$ ones, choose one assignment with $3-j$ ones in the other three positions. It has probability at least $(1/3)^3=1/27$. This lower bound holds separately in both contexts.

The probability of matching the hidden bit is $(3/4)(2/3)+(1/4)(1/3)=7/12$. The success probabilities given a query are therefore $7/12$ and $5/12$. The gap is $p/6$.
