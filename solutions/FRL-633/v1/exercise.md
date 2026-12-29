# Can a fit detect a large maximum?

At a state with three actions, write $u=(1/2,1/2,1/2)$. Let $d_1,d_2,d_3$ be the three different permutations of $(1/6,-1/12,-1/12)$. For a finite convex loss $L$ on the action cube, define
$$
 b_a=L(u)-L(u+d_a).
$$

1. Show that the average of the $b_a$ is nonpositive.
2. Bound the gain of $u+2d_a$ relative to $b_a$. If $a$ minimizes $b_a$, how much can one gain by replacing this longer displacement with the best short one?
3. Is the loss $L(x)=(1-\max_i x_i)^2$ convex? Compare its gains on the short and long displacements. Explain the effect on the first question.

## Answer key

1. The displacements sum to zero. Apply Jensen's inequality to the three short rows, whose mean is $u$.
2. The short row is the midpoint of $u$ and the long row. Consequently $L(u)-L(u+2d_a)\le 2b_a$. For a minimizing letter $a$, one has $b_a\le0$, so the gain of the long row is at most $\min_i b_i$. The best short row improves on it by at least $\max_i b_i-\min_i b_i$.
3. On the first two unit vectors the loss is zero. At their midpoint it is $1/4$, contradicting convexity. In the example the short maximum is $2/3$ and the long maximum is $5/6$. Relative to $L(u)=1/4$ the gains are $5/36$ and $2/9$ respectively. In particular every short row has strictly positive gain, so the conclusion of part 1 fails. The longer row beats every short row, even though they all have the same action average.
