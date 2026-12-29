# How many copies of a signal survive?

Fix a coordinate $i$. Its entries in the data rows give the labels. Each row has $d$ independent uniform signs.

1. After just one row $x$, compute the minimum-norm coefficient vector, the primed row, and the effective coefficient after an unpenalized minimum-norm refit. What is the expected raw square loss on the next row?
2. Suppose all rows so far are fixed and a predictor uses a coefficient vector $\beta$ with $0\le\beta_i\le1$. Pair new sign vectors that differ only in coordinate $i$. Bound the raw and clipped expected loss below in terms of $\beta_i$.
3. If the expected loss after clipping to $[-1,1]$ totals at least $T/4$ in $T>0$ rounds, show that a uniformly random path incurs at least $T/8$ with probability at least $1/31$.
4. Now suppose every observed column is a signed copy of the target column, and at least one row has been observed. All preliminary absolute scores tie. Can an order-preserving change of scale lower the raw risk below that in part 1?

## Answer key

1. The first vector is $w=x_i x/d$. Every entry of the primed row is $x_i/d$, so the second fit gives the all-ones vector. The effective vector is again $w$. On an independent sign row the risk is $\|w-e_i\|^2=1-1/d$.
2. Multiply each prediction by its label. The two products are $\beta_i+u$ and $\beta_i-u$ for a common real $u$. The average raw loss is $(1-\beta_i)^2+u^2$. Clipping commutes with multiplication by a sign. If either product falls below $-1$, the average clipped loss is at least two. Otherwise clipping can only decrease the mean of the two products, so Jensen's inequality gives at least $(1-\beta_i)^2$.
3. Write $p$ for the fraction of paths with loss at least $T/8$. Each loss is at most $4T$. Thus $T/4\le (1-p)T/8+4Tp$, so $31p\ge1$.
4. Write $b_j\in\{-1,1\}$ for the sign relating column $j$ to column $i$, so $b_i=1$. Equal scores force equal squared scales. Every coefficient of the form $\beta_j=s_j^2 x_j'\alpha$ is therefore $c b_j$ for some $c$. The risk $1-2c+dc^2$ is minimized at $c=1/d$. Keeping the tied set and fitting by minimum norm attains it.
