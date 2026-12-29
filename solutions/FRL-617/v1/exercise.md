# Four actions, two identical values

At a random root the four roles $+,-,e,h$ are assigned to the actions by a uniform permutation. The behavior chooses the roles with probabilities $1/4,1/4,1/2,0$. You see the action index $a$ and a successor state. The successor has a hidden bit $B$ equal to one for $+$, zero for $-$ and a fair bit for $e$. Its index gives no extra information in this exercise.

A distinguished policy selects $+$ at the root and the bit $B$ at the successor. The unscaled continuation values in role order are $(1,0,1/2,1/2)$.

1. Conditional on $a$, what is the probability that the distinguished policy selects $a$? What is the conditional probability that $B=1$? Are the two events independent?
2. Conditional on $a$, determine the distribution of the entire four-entry continuation vector in action order. Explain the role of the two equal entries.
3. Now compare scores $u(X)+v(Y)$ of a special row with those of $d$ independent ordinary rows. In the special row each coordinate has its usual marginal but they may be dependent. In an ordinary row the two coordinates are independent. Suppose each component has a threshold with upper weak tail at least $p$ and upper strict tail at most $p$. Bound the chance that the special row beats every ordinary row strictly. Assume the score functions were fixed independently of the rows.
4. Why does this calculation alone fail to justify a guarantee for an adaptive sequence of scores?

## Answer key

1. The conditional probabilities of the roles of $a$ are the four behavior probabilities, by uniform permutation. Hence the two answers are $1/4$ and $1/2$. Their intersection has probability $1/4$, since the first event implies the second.
2. Every one of the twelve distinct vectors has conditional probability $1/12$. If the observed entry is one or zero, the remaining three entries have three possible orders, each equally likely. If it is one half, they have six. The observed index cannot be the hole. Once the two equal values are identified in the vector, swapping their roles accounts for exactly that restriction.
3. The special score exceeds the sum of thresholds with probability at most $2p$ by a union bound. An ordinary row meets both thresholds with probability at least $p^2$. Thus the answer is at most $2p+(1-p^2)^d$.
4. The same ordinary rows are used again. The next score may favor rows that have already won, or suppress them. Section 6 controls all short objectives simultaneously. Section 7 tracks what previous answers have revealed about the other rows.
