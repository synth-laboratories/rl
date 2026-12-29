# FRL-601 · One game and a whole family of chance laws

Yes. [Ibsen-Jensen and Miltersen](https://arxiv.org/pdf/1112.5255#page=2) already give a deterministic single-exponential algorithm for the fair-coin model. They discuss the distinction between fair coins and arbitrary probability encodings. [OpenAI, Theorem 11 and pp. 42–43](https://mathcommunity.github.io/oai-math-revised/papers/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf#page=42) give a polynomial bit bound for binary rational transitions.

What if the graph is fixed but the probabilities are unknown? The [manuscript](manuscript.md) proposes a way to list every attainable order of the values, including ties. With three independent coins and a Max decision comparing each pair, there are thirteen possible orders. A bank of six strategy pairs is necessary and sufficient. In general a shortest list has one entry for each distinct partition of all positions into tied classes occurring on an open set of laws. A selector sees the law before choosing an entry.

If both outcomes of each of $k$ binary rows must have probability at least $\eta$, let $q=1-\eta$. All orders survive in every game precisely when
\[
 q^{\lfloor k/2\rfloor}+q^{\lceil k/2\rceil}>1.
\]
With three rows the critical floor is about $0.382$. At the boundary even one strict comparison can disappear. There is a version with unequal floors and arbitrary branching.

See the [formal scope](review/scope.md), [exercise](exercise.md) and [prior work](review/literature.md). The game-theoretic claims are proposals pending human review. Priority remains unestablished.
