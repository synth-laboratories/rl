# Can a different learning-rate schedule beat the Q-learning lower bound?

**No.** In the worst case, even a schedule chosen separately for each discount and training budget cannot avoid a fourth power of the effective discount horizon in the final mean squared value error. This holds for a single scalar step shared across the table and fixed before observing the samples.

## One example tests two ways of failing

Take $D=1/(1-\gamma)$. Two actions are available at each of three states.

| State | Reward | Next state |
|---|---|---|
| Empty | 0 | Always empty |
| Safe | 1 | Always safe |
| Risky | 1 | Usually risky, occasionally empty |

Even at the risky state the two actions are equally good. The learner samples their outcomes independently. Whenever their estimates differ, Q-learning takes the larger one as its estimate of the state value. For two numbers the maximum exceeds their average by half their absolute difference. This familiar maximization bias feeds into the next update.

**Small steps leave a deficit.** Starting from zero, the learner needs enough total step size to value the safe state correctly. This state has no noise. We can compute its remaining error exactly.

**Larger steps expose the bias.** Once the learner has made enough progress, random differences between the two risky action estimates keep reappearing. The proof counts how much step size must coincide with these differences, even if the schedule is irregular. If the learner tried to offset the resulting optimism by leaving a large initialization error, the safe state would reveal that error.

## What the exponent means

For $\gamma\ge 3/4$ and $T\ge D^2$ synchronous rounds, one of the three states has mean squared value error at least $cD^4/T$ for an absolute positive constant $c$. [Li et al.](https://arxiv.org/pdf/2102.06548v4#page=10) had established a bound with a logarithmic loss for two families of schedules. We use the same mechanism and three of their states. The result extends the range of schedules and removes the logarithmic loss.

Both actions are optimal here. The theorem concerns the accuracy of value predictions. It says nothing about the number of samples needed to choose a good action on this particular example.

[Full proof](manuscript.md) · [Lean certificate](lean/Solution.lean) · [Scope](review/scope.md) · [Quiz](exercise.md)
