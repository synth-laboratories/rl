# One coin for the whole episode

An MDP has one state, two actions and two steps. Policy L always goes left. Policy R always goes right. The learner chooses L or R by one fair coin at the start of each episode.

1. Can a Markov policy on the single state, with action probabilities depending on the step, have exactly this trajectory distribution?
2. Suppose L is the clean teacher. In each visited state an auxiliary label is the correct action with probability \(3/4\) and the other action otherwise. The labels are independent. After four episodes, there have been six left and two right labels. Starting from equal weights, what are the final weights for L and R when each update uses the square root of the noisy likelihood?
3. What is the squared Hellinger error of the maximum-weight choice? What is the error of a fresh draw from the final weights when the output law averages over the draw?

## Answer key

1. No. Each step must have a fair marginal. A Markov policy in this one-state process would switch actions with probability \(1/2\). The episode-level draw never switches.
2. The likelihood ratio is \(3^{6-2}=81\). Taking the square root gives odds of \(9:1\) and hence weights \(0.9,0.1\).
3. The maximum-weight choice is L with zero error. The randomized output places probability \(0.9\) on the expert's only path. Its distance is \(1-\sqrt{0.9}\). If the learner instead draws a policy once and freezes it, its realized distance is either 0 or 1, with expectation \(0.1\). These are different deployment guarantees.

[Main proof](manuscript.md)
