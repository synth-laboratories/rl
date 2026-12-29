# FRL-633 · When regression hides progress

Imagine a game in which one action advances you and every wrong move sends you back to level zero or one. You see the name of your state. You can restart there and try a different action. You can even start a simulator at **any name on the list**. Does an oracle for fitting action values let you learn which move advances you?

The [manuscript](manuscript.md) proposes a negative answer. The problem arises even if each fit uses a convex loss that looks at all the actions in a state, and the learner can read the entire fitted table.

## A public average and a hidden maximum

At a state with $A$ actions the best action is worth $Mv$. Each other action is worth
$$
 M\left(1-\frac{v-1}{A-1}\right).
$$
The average is always $M$. The clock tells the learner $M$. The hidden level determines $v$.

The process makes one correct move preserve the best achievable return, even as $M$ decreases. Wrong moves erase most of that advantage. Except for a rare reward, a restart typically leads to a new state name, which carries no obvious sign of progress.

For any proposed fit, one of a public list of tables is likely to score at least as well as the truth. The list allows a few rows to change freely, so putting almost all the weight on a few states need not help. A separate averaging argument handles the other rows. The proof compares the entire sequence of calls with a run in which the oracle always uses the public list.

## What changes the outcome?

The horizon is $k^2+1$. The number of actions, coverage bound and logarithm of the class size all grow polynomially in $k$. Even $2^{\lfloor k/4\rfloor}$ calls of each kind can fail at fixed accuracy. One version even has a small pushforward coefficient, which controls the next-state laws from individual states.

Now fit the **maximum over actions** at each visited state to a target of one. For the true table many of those maxima are elevated. On every public alternative only a few can be. With this added oracle the learner recovers the value functions it needs and can use resets to learn an optimal policy on these examples. The loss on the maximum need not be convex as a function of the action values.

This distinction limits the conclusion. The submission concerns black-box access to action-value regression. It leaves the statistical guarantee of [SimGolf](https://arxiv.org/pdf/2404.15417v2#page=5) intact. [RVFS](https://arxiv.org/pdf/2404.15417v2#page=8) uses different access and further assumptions. The gap in the examples can be exponentially small.

The [formal scope](review/scope.md) identifies the finite comparisons checked in Lean. The learning results rely on the manuscript. Human review and priority remain pending.
