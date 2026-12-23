# Paying for one bad block

A block has $n$ rounds. A task completes with a probability $p$ chosen before the block. Each round brings an independent reward $G$ in $[0,1]$ with mean $\mu$ and an independent completion flag $B$ of mean $p$. Draws are independent across rounds given the incoming history. Use the sample average of $BG/p$, clipped above at one. Conditional on the past, $p\ge 1/(K\sqrt n)$. Except on a set of histories of probability at most $D/\sqrt n$, we also have $p\ge b>0$.

## Questions

1. Bound the conditional mean squared error of the clipped estimate.
2. Give an unconditional bound of order $1/n$.
3. Why does this give constant expected cost for the following block of length at most $2n$ if the per-round loss is bounded by $L$ times squared estimation error? What would the floor alone give?

## Answer key

The untruncated summand has mean $\mu$ and second moment at most $1/p$. The conditional mean squared error is at most $1/(np)$ because clipping toward the parameter interval cannot increase squared error.

The good histories contribute at most $1/(nb)$. On the remaining histories the conditional bound is at most $K/\sqrt n$, so their contribution is at most $DK/n$. No independence between the choice of $p$ and past estimation errors is used.

Multiplying by $2nL$ gives $2L(1/b+DK)$. The floor alone would give $2LK\sqrt n$. For several tasks the coordinate bounds add.
