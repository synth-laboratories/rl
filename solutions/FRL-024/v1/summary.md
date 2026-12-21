# Do tied optimal actions prevent convergence of the modified actor?

**No.** The action values converge even when the learner changes its mind at every tie. This requires exact evaluation and a divergent sum of nonnegative update weights at every state.

Imagine a junction with two equally good routes and a third route that costs time. The learner may alternate forever between the good routes. We only need to show that the chance of taking the costly route tends to zero.

## A logit that stops growing

At each state the actor stores one number per action, called a logit. The probability of an action is proportional to the exponential of its logit. Adding the same number to every logit changes none of these probabilities. In this choice of coordinates, the modified update raises only the selected action.

The policy values improve monotonically and have a limit. Once the action values are close enough to their limits, an action strictly below the limiting maximum is never selected again. Its logit stops growing.

If this action kept even one percent of the probability, the selected action could never have more than 99 percent. Each positive update would then add at least one percent of its weight to the sum of the logits. That sum would grow without bound. The largest logit would tend to infinity, driving the share of the frozen action to zero. This contradiction works for every action below the limiting maximum.

The limiting value must therefore be the best of its own one-step continuations. Discounting gives a unique such value, the optimum.

## What could still move?

Two identical actions can trade places forever. The [paper](manuscript.md) gives a one-state example with a constant step and a policy that repeats every two iterations. The theorem concerns the action values. It does not require convergence of the probabilities themselves.

[Lean proof](lean/Solution.lean) · [Scope](review/scope.md) · [Quiz](exercise.md)
