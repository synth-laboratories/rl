# How much data reveals the long-run variance of rewards?

At Poisson norm bound $B=1$ and $aS\le1/8$, reaching small mean absolute error $\varepsilon$ requires order $1/\varepsilon^2$ transitions on two states. From three states on, it requires order $1/(a\varepsilon^2)$. The proof gives matching upper bounds in that range.

Why the jump? With two states the signal itself has to shrink if the chain mixes very slowly. With a third state the chain can spend long periods away from two states with opposite rewards. You may know exactly what happens on those two states and still need a long record to learn how much time the chain spends there.

For general $B$, put $b=\min(B,1/a)$ and $r=b\min(1,b)$. In the same range and at sufficiently fine precision, the required count has order
$$
\frac{r^2}{\varepsilon^2}
\begin{cases}
\max(1,b)&S=2,\\
1/a&S\ge3.
\end{cases}
$$
There are explicit lower bounds for every feasible parameter choice. When $S$ grows while $a$ approaches its largest feasible value, the upper and lower bounds for three or more states can still differ.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
