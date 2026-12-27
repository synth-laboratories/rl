# FRL-608 · When a revealing action changes the logarithm

## The worst graph and a specified graph

For a fixed, known undirected feedback graph with \(K\) actions and a self-loop on every action, let \(R(G,T)\) be the minimax expected regret against oblivious \([0,1]\) losses. Among graphs with independence number \(2\le\alpha\le K\), the worst rate is
\[
\max_{G:\,|V|=K,\ \alpha(G)=\alpha}R(G,T)
\asymp \min\{T,\sqrt{T\alpha(1+\log(K/\alpha))}\}.
\]
Balanced disjoint cliques realize the lower bound. Eldowa and coauthors' Appendix E already identifies the worst-graph conclusion using Chen, He and Zhang. The manuscript gives a separate proof that includes the linear cap, every positive integer horizon and unequal rounded clique sizes. Unbalanced cliques can have a smaller rate at the same \(K,\alpha,T\). [Manuscript §1](manuscript.md#1-two-quantifiers-and-a-fixed-graph-answer) · [Eldowa et al., Appendix E](https://arxiv.org/pdf/2305.15383v2#page=23) · [Chen et al., Theorem 1.4](https://proceedings.mlr.press/v235/chen24p.html)

## Pricing observations

Partition the actions so that each class induces a disjoint union of cliques. The manuscript assigns a budget of one to the information available within a clique and a horizon-dependent budget \(L\) to observations delivered by actions outside the class. A concave program measures the value of those constraints. The resulting upper and lower bounds match up to constant factors for every forest and every disjoint union of stars of cliques, at every horizon. The same holds on graphs of bounded degeneracy, with constants depending only on the degeneracy bound. The bounds also match on bipartite graphs once the dyadic scale \(L\) reaches \(\log K\). The general bounds can depend on the number of classes and on how their external observation sets overlap. [Manuscript §§2–5](manuscript.md#2-the-program)

For one star with \(s\ge2\) leaves, the rate up to universal constants is
\[
\min\left\{T,\sqrt{sT},
T^{2/3}\left[1+\log_+(s/T^{1/3})\right]^{1/3}\right\},
\qquad \log_+ x=\max\{0,\log x\}.
\]
Kocák and Carpentier already obtain the \(T^{2/3}\) regime below the \(s^3\) scale up to logarithmic factors. The expression above specifies the logarithm within that regime and the transition to the long-horizon rate. [Manuscript Eq. (18)](manuscript.md#a-collection-of-stars-of-cliques) · [Kocák and Carpentier, §5.2](https://proceedings.mlr.press/v202/kocak23a/kocak23a.pdf#page=8)

The [verification scope](review/scope.md) describes the 146 Lean declarations, including the star learner and the lower comparisons to fixed actions. The manuscript connects those comparisons to oblivious product loss sequences and derives the wider graph families. The [exercise](exercise.md) works through the star program and the observation counts. Human technical review is pending. Priority remains unestablished.
