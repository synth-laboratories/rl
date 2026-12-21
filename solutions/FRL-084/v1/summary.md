# Learning which decision helped from one final score

**Yes.** With unknown tabular dynamics, an agent can match the sharp leading regret rate using polynomial time. It sees the states and actions of every episode and just one reward total. The theorem assumes independent reward draws given the path. It allows different rules at different stages.

## What can the agent learn from a total?

Imagine that every trip passes through the same junction. The traveler earns something before reaching it, then picks a route by flipping a fresh fair coin. The average total score is 1.2 on trips that went left and 0.8 on trips that went right.

How much came from the first part of the trip? The averages leave that ambiguous. But both groups have the same expected past. Going left is worth 0.4 more in expectation than going right, including everything that happens downstream. Against the current 50–50 choice, going left gains 0.2.

That comparison works because the action at the junction depends only on the current state and a fresh draw. It can fail if the traveler looks at the earlier part of the trip to choose a route. It also gets noisy if a long trip contributes many unrelated rewards.

## What keeps the estimates useful?

The learner divides an epoch into three blocks.

1. **Find where to collect data.** Use earlier estimates to limit the cost of exploration. Favor routes that visit poorly measured choices. A linear program describes how often to visit states and take actions.
2. **Predict the total.** Fit a reward for each stage, state and action to predict the final score. Different fits can predict the same totals. The proof only needs a small error in predicting the mean of each path, averaged over the sampling policy.
3. **Compare what remains.** On fresh trips, subtract the prediction from each score. Compare the remaining totals at a junction just as above. Combine these differences with estimated transitions to score decisions for the next epoch.

The crucial link is a variance bound. A small error on whole paths also limits how much the expected remaining error can fluctuate when the next state is revealed. This controls the penalty from learning transitions at the same time.

## What the result buys

For $S$ states, $A$ actions, $H$ decisions per episode and $K$ episodes, cumulative expected shortfall is at most a constant times $\sqrt{SAH^3K}$ up to logarithms, with high probability after a fixed polynomial startup. The policy selection avoids enumerating exponentially many policies.

The startup polynomial has an exponent of 416. The proof gives no realistic estimate of how fast this method would learn in a game. Its contribution is a computational possibility result.

[Lean](lean/Solution.lean) checks the regret guarantee, finite readings and action draws, and planning bounds. The [paper](manuscript.md) supplies the bit-time proof using exact linear programming. [Human technical review is pending](review/scope.md).
