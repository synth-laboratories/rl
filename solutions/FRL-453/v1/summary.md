# Does exact TD InfoNCE fitting always recover the right future?

**No.** With two candidates the update can shrink its distance to a fixed point by almost half at every step, yet assign the wrong probabilities to future states. Under the [specified sampling rule](../../../questions/FRL-453/v1), the error survives even when every expectation is evaluated exactly and each fit is globally optimal.

## Two rooms and a random clock

Imagine a chain with two rooms. From room zero you switch rooms with probability $1/3$. From room one you switch with probability $1/6$. The replay frequencies and reference distribution use the stationary proportions, one third in room zero and two thirds in room one. After each move, stop with probability $1/2$. How likely is it that the clock stops in room zero?

There are two answers because you know your starting room. From room zero the chance is $5/9$. From room one it is $2/9$. These numbers follow from conditioning on the first move. A correct successor representation for this geometric clock would give both probabilities.

## What the classifier sees

Instead of directly predicting the final room, fit a classifier on pairs of candidates. Half the objective rewards identifying a next room among a pair consisting of that next room and a stationary draw. The other half uses two stationary draws and the old classifier at the next room to weight how much credit the new classifier gets for choosing the first slot.

With two slots the old weight is twice the probability of the first slot. This weight uses the **same two draws** as the new classifier. Even an infinite stream of independent pairs preserves that dependence within each pair. If the two slots both show the same room, each receives probability one half regardless of the logits. Those pairs cannot teach a preference. For a pair of different rooms the old prediction enters the update directly.

Write $z_s$ for the probability assigned to slot one when the ordered pair is $(0,1)$ and the current room is $s$. The [exact update](manuscript.md) is
$$
 \begin{aligned}
 z'_0&=4/9+(8/27)z_0+(4/27)z_1,\\
 z'_1&=2/15+(4/45)z_0+(4/9)z_1 .
 \end{aligned}
$$
It moves every initial prediction toward $(12/17,6/17)$. In maximum absolute error the contraction factor is $8/15$.

The classifier distinguishes candidate slots. To predict which room the clock stops in, exponentiate each logit, multiply by the corresponding stationary frequency and normalize the two weights. This converts a score $z$ to $z/(2-z)$. The fitted predictions converge to $6/11$ and $3/14$, both below the true probabilities. For the first room the probability difference is only $1/99$. The $\ell_1$ error counts both the missing mass in room zero and the excess in room one, giving $2/99$. That is the larger of the two row errors.

## Two ways to spend more data

A learner could average more independent pairs, or it could use more candidates **inside each comparison**. The first choice can make an estimate of the two-candidate objective more precise. It leaves the population objective unchanged. The second changes the objective itself.

For this chain the [written calculation](manuscript.md) gives strictly positive error for every finite candidate count $N\geq2$. After convergence, the maximum row error is
$$
 \frac{2}{81N}+O(N^{-2}).
$$
This makes a checkable prediction. In this exact model the ratio of limiting errors at $2N$ and $N$ tends to one half. The coefficient is specific to the dynamics, candidate law and discount. It gives no general rule for doubling an optimizer's minibatch or a replay buffer.

The [certificate](lean/Solution.lean) proves the two-candidate result in this example, including convergence from all initial tables. The [scope review](review/scope.md) separates those checks from the general expansion. There are no neural networks, data shortages or control choices in the example. It isolates a source of prediction error that can precede all three.
