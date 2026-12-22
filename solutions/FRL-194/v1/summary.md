# When an exact teacher keeps changing its mind

**No.** A learner can identify the best action under its current policy every time, move toward that action, and return to exactly where it started three updates later. Even the action values cycle.

## The teacher is part of the loop

Imagine six rooms with three buttons each. The teacher knows the immediate reward for pressing a button and the expected return from following the current policy afterward. In every room it points to the best button. The learner increases that button’s probability.

An ordinary cross-entropy step cuts the logit of a common wrong choice more than the logit of a rare one. This raises the odds of the rare choice relative to the common one. Meanwhile the policy changes in the other rooms, so the teacher recalculates which button is best.

In one room the following pattern repeats. The probabilities are those **before** each update.

| Step | Best button | Probability of pressing button 0 |
|---|---|---|
| First | 0 | 14.1% |
| Second | 1 | Above 99.9% |
| Third | 2 | Above 99.9% |
| Fourth | 0 | 14.1% |

At the fourth step all six rooms have their original logits again. Each recommendation was strictly best at the time. The teacher made no estimation errors. The environment stayed fixed.

## What the example needs

The discount is 0.9999. Some updates are large. The scalar step stays fixed, while each room’s share of the update follows a three-step schedule. Every room gets positive weight on every step. Each has a unique optimal button under optimal continuation.

The [proof](manuscript.md) constructs one environment that makes these changing recommendations correct. It also explains why low discounts or just two rooms rule out this kind of failure. [Lean](lean/Solution.lean) checks the counterexample. The additional convergence arguments are written proofs. Human review is pending.
