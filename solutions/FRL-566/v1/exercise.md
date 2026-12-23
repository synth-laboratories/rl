# Where the power seven quarters comes from

Let the five batches have lengths $a,a^2,a^3,a^4,a^5$. For this exercise assume the sum of inverse gaps satisfies $D\le2a^2$, and with probability at least $3/4$ at least half of the final batch is played on suboptimal arms. Suppose every positive gap is at least $c a^{-x_2}$, where $x_0=0$ and $2x_i=i+x_{i-1}$.

## Questions

1. Compute $x_1$ and $x_2$.
2. Bound the expected sum of gaps using just the final batch. Divide by $D$.
3. To compare the event that the best arm receives too few pulls in batch five under two possible means, why can one ignore rewards from batch five? What changes if rewards arrive during it?

## Answer key

The exponents are $1/2$ and $5/4$. The expected sum is at least
$$
(3/4)(a^5/2)c a^{-5/4}=(3c/8)a^{15/4}.
$$
Dividing by at most $2a^2$ gives $(3c/16)a^{7/4}$.

With batch-end feedback the complete allocation is determined by the history through batch four and the learner's randomness. Under immediate feedback, later pulls in batch five can depend on earlier rewards in that same batch. The count of earlier observations alone would then omit evidence relevant to the decision.
