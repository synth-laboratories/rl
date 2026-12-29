# When can a learner forget its coin?

There are two steps. From the initial state, action $L$ leads to state $\ell$ and action $R$ to state $r$. The first step is free. At the second step the cost is one for $R$ in state $\ell$ or $L$ in state $r$, and zero otherwise. The budget is $1/4$. Policy zero always takes $L$. Policy one always takes $R$.

1. Pick a policy uniformly and follow it for both steps. What is the expected cost? What if you draw a fresh fair label at each step?
2. Give a randomized Markov policy with the same state and action frequencies as the first procedure.
3. In an approximate reconstruction, the table at step two has rows indexed by state and columns by policy. It is
$$
 Y=\begin{pmatrix} 2/5&1/10\\ 1/10&2/5\end{pmatrix}.
$$
Choose a label in proportion to the entries of the current row. Compute the cost for an arbitrary probability $p$ of reaching $\ell$. When $p=3/4$, compute the sum of absolute differences between the actual state-label probabilities and $Y$.
4. Prove the corresponding identity for a row with total mass $s$ and true arrival probability $m$. Include the case $s=0$.

## Answer key

1. A persistent label never incurs a mismatch. With independent fair labels the second disagrees with the first half the time. Its expected cost $1/2$ violates the budget.
2. Randomize fairly at the first step, then choose $L$ at $\ell$ and $R$ at $r$. The current state carries all the information needed to match the persistent-label occupancies here.
3. Both rows assign conditional mismatch probability $1/5$. Thus the expected cost is $1/5$ for every $p$. With $p=3/4$, the actual table is
$$
 Z=\begin{pmatrix} 3/5&3/20\\ 1/20&1/5\end{pmatrix}.
$$
The absolute differences sum to $1/2$, the sum of the absolute errors of the two row totals.
4. For $s>0$ set $B_i=Y_i/s$. Since $B_i\ge0$ and $\sum_iB_i=1$, the sum of $|mB_i-Y_i|$ equals $|m-s|$. For $s=0$ the row is all zero and any default probability vector gives sum $m$. Thus errors in rare states need no division by a lower bound on their visitation probabilities. The construction in §§12–15 uses this fact when estimating a new table one time step at a time.
