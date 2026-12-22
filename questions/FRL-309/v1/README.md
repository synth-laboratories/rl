# What is the best randomized guarantee for exploring a weighted cycle?

FRL-309 · Revision 1 · Open question · Posed 13 Jul 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-309.html)

Exploration › Online graph exploration · Unknown weighted cycle · Competitive ratio

The walker can learn whether an expensive edge is worth crossing only by discovering more of the cycle. Randomization improves the best deterministic guarantee, and the optimal randomized guarantee remains the target.

## Formulation

A single walker starts at a vertex s of an unknown finite undirected cycle G with nonnegative real edge weights. The walker knows only that the graph is a cycle. A first visit to a vertex reveals the identifiers of all adjacent vertices and the weights of its incident edges. The walker can follow any known edge and pays its weight for each traversal. It must visit every vertex and return to s with probability one. An oblivious adversary fixes G and s before any random draws. Let C_A(G,s) be the tour cost of randomized algorithm A and OPT(G) the minimum cost of a closed walk visiting every vertex when G is known in full.

$$
\rho^\star=\inf\{\rho:\exists A\ \forall (G,s),\ \mathbb E[C_A(G,s)]\le \rho\,\mathrm{OPT}(G)\}
$$

Determine the exact worst-case expected cost factor. The authors suggest (1+√2)/2. Their lower bound at that value applies only to forward-greedy algorithms. From the second move until all vertices have been seen, such an algorithm advances directly whenever crossing the direct boundary edge costs at most following the explored path and crossing the other boundary edge.

## What the evidence establishes

- **Baligács et al. · 13 Jul 2026** · [Section 1.1, Theorems 2–4, p. 3](<https://arxiv.org/pdf/2607.11203v1#page=3>) — An explicit randomized strategy has competitive ratio at most 1+(3−√2)²/8, approximately 1.314. The general lower bound is 1+√2/(8+3√2), approximately 1.116. Forward-greedy strategies have a stronger lower bound of (1+√2)/2, approximately 1.207.
- **Miyazaki et al. · 1 Sept 2009** · [Theorem 2 and matching lower bound in Theorem 1, p. 4](<https://www.jstage.jst.go.jp/article/transinf/E92.D/9/E92.D_9_1620/_pdf#page=4>) — The exact deterministic competitive ratio on the same cycle class is (1+√3)/2, about 1.366.

The benchmark for a walker that may stop after seeing every vertex, without returning to the start, is a different tour problem.

## Source

Júlia Baligács, Jan Hązła, Lena Volk · [Randomization Helps in Online Graph Exploration: Breaking the Deterministic Lower Bound on Cycles](<https://arxiv.org/pdf/2607.11203v1#page=17>) · arXiv 2607.11203v1 · Section 6, Concluding remarks, p. 17.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-309) · [All questions](../../../README.md)
