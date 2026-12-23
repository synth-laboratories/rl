# A batch that ends mid-plan

Take $K=4$, $T=1024$ and $B=3$. Use natural logarithms. Set $L=\log T$, $q=(T/L)^{1/3}$, $n_j=\lceil Lq^j\rceil$ for $j=1,2,3$ and $n_0=0$. A stage brings each surviving arm up to the new cumulative target, subject to the remaining total pull budget. Eliminate arms more than $2\sqrt{2L/n_j}$ below the highest sample mean after a completed stage.

## Questions

1. Compute the three targets. Can any arm be eliminated after the first stage with rewards in $[0,1]$?
2. If the second-stage empirical means are $0.95,0.72,0.28,0.26$, which arms survive? How many pulls remain?
3. Suppose the final list puts all new pulls of arm one first. What are the four final pull counts? Why does the analysis still apply?

## Answer key

The targets are $37,194,1024$. The last target equals $T$ by the exact definition of $q$. At $37$ the elimination margin exceeds one.

After $194$ samples per arm the margin is about $0.535$. Arms one and two survive. There have been $4\cdot194=776$ pulls, leaving $248$.

The final counts are $(442,194,194,194)$. They sum to $1024$ and are bounded coordinate by coordinate by the full plan $(1024,1024,194,194)$. The proof can charge each arm using this larger plan because all gaps are nonnegative. The order and truncation were fixed before seeing any reward from stage three.
