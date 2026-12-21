# When prediction keeps a worse feature

**A feature space can be stable even when another space predicts better.** There is an exact test. Compare the effect of every action on each direction the learner keeps with its effect on each direction it leaves out.

## A world with two states

Each action either leaves the state alone or flips it. Action one stays with probability $1/4$, and action two stays with probability $3/8$. The rule is the same from either state.

Give the learner one feature. For each action, fit the best linear predictor of the next feature from its current value, using both states equally often. The score averages the squared prediction coefficients across actions. The constant feature is perfectly predictable. Its score is $1$. The contrast feature, positive in one state and negative in the other, gets multiplied in expectation by $-1/2$ or $-1/4$, depending on the action. Its average squared prediction score is just $5/32$.

Yet the contrast feature is stable. Mixing in a little of the constant feature moves both negative predictions toward zero. Their squares shrink. Learning locally favors the feature it already has. A better feature exists across a dip in the score.

## The test for many features

Assume the action matrices share an orthonormal eigenbasis. Each common eigenvector comes with a list of multipliers, one per action. Call this list its **profile**. A stable but suboptimal feature space must pass three tests.

1. **Invariance.** Applying any action matrix to a retained feature keeps it inside the feature space.
2. **Stability.** For every retained profile $x$ and every omitted profile $y$ different from it, the inner product $x\cdot y$ is strictly smaller than $\|x\|^2$. Rotating toward that omitted direction initially reduces predictability.
3. **Opportunity.** At least one omitted profile has larger squared length than a retained one. Swapping the two directions would improve the score.

The three tests together are sufficient. Directions with exactly the same profile can be exchanged freely. Distinct profiles at equality in the second test are unstable, even though the second derivative in that direction vanishes.

## What the answer predicts

The [paper](manuscript.md) derives an example with two actions that both have nonnegative eigenvalues. For a specified random starting angle, the learning dynamics select the worse space about 29.5% of the time.

The classification concerns the exact continuous-time population flow in [FRL-086](../../../questions/FRL-086/v1/). Stability means nearby feature spaces stay nearby. The probability in the example comes from its particular initialization. Predicting the behavior of a sampled neural network requires additional assumptions.
