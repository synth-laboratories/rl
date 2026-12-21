# What can a learning-rate schedule hide?

1. Let $\gamma=3/4$. Find $D$, the risky self-loop probability and the optimal values at empty, safe and risky.
2. If the two risky estimates are 4 and 2, by how much does taking the maximum lift the estimate above their average?
3. Why include the safe state if its transitions have no noise?
4. Suppose $T$ is multiplied by 16 and $D$ doubles, with both budgets in the theorem’s range. What happens to the stated lower bound?
5. The two actions in the risky state have the same return distribution. Does the theorem imply a lower bound on the greedy policy’s regret in this example?

## Answer key

1. $D=4$, $p=1-1/9=8/9$ and the three values are $0,4,3$.
2. One. This equals half of the absolute difference.
3. Starting from zero, the safe state has deficit $D\prod_i(1-\eta_i/D)$. This bounds the surviving negative initialization term at the risky state. A schedule leaving a large deficit to cancel optimism would therefore have a large error at safe.
4. The lower bound is unchanged because $2^4/16=1$. This comparison alone is no prediction of the achieved error.
5. No. Every policy is optimal here. Statewise value estimates can still be inaccurate.
