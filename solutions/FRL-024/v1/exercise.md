# What does the choice between ties change?

1. At a state with three actions the selected action has probability $1/2$ and the weight is $2$. What are the three changes in logits? After recentering, how much does the selected logit gain?
2. Suppose an action is never selected again and retains probability at least $0.1$. Which quantity grows without bound?
3. Why is it premature to let $G$ denote the maximizers of $Q^\star$ at the start of the limit argument?
4. Can the selected maximizer change forever while the values are optimal? Give a constant-weight example.

## Answer key

1. The selected logit gains one. The other two each lose one half. Adding one half to every logit gives an equivalent update with selected gain $3/2$ and no other change.
2. Each selected increment in the shifted coordinates is at least $0.1$ times the weight. The sum of shifted logits diverges, hence so does the largest shifted logit. The unselected action’s numerator stays fixed, contradicting the probability floor.
3. At that point monotone improvement has given a limit $Q_\infty$. The identity $Q_\infty=Q^\star$ is still to be proved. Eliminating strictly inferior actions for $Q_\infty$ gives the optimality equation that proves it.
4. Yes. Give two self-loop actions identical rewards. Start with a logit difference of $\log 2$. The less probable action has probability $1/3$. Selecting it with weight $(3/2)\log 2$ reverses the difference at each update and returns to the same probabilities after two updates.
