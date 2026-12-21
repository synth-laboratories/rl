# Can randomized search attain the priced-leaf certificate bound at every depth?

FRL-254 · Revision 1 · Open question · Posed 23 Jul 2008 · [FrontierRL](https://frontierrltheory.com/questions/frl-254.html)

Planning › Competitive game-tree search · Nonuniform leaf query prices · Cost relative to certificate

A searcher knows the price of checking each leaf in a game tree. Can it learn the root value at a worst-case cost close to the cheapest set of checks that certifies that value?

## Formulation

The searcher knows a finite alternating AND/OR tree T and the nonnegative price of each leaf. Each leaf is a distinct bit. Every internal node has at least two children. An adversary fixes all leaf bits before play. A probe reveals one bit and charges its price, and the searcher must return the correct root bit with probability one. For an assignment σ let b_c(σ) be the cheapest cost of a set of queried bits that forces the root value on that assignment. Let δ(T) be the least r such that for every price vector some randomized searcher pays at most r b_c(σ) in expectation on every σ. Let k(T) and l(T) be the largest cardinalities of inclusion-minimal certificates forcing one and zero, respectively.

$$
\delta(T)=\frac{1+\max\{k(T),l(T)\}}{2}\quad\text{for every alternating AND/OR tree }T
$$

Is the lower bound exact for every tree? The same search rule must meet the guarantee for every assignment at a given price vector. The cost inequality handles zero-price certificates without division by zero.

## What the evidence establishes

- **Laber · 23 Jul 2008** · [Theorem 1, p. 2](<https://www-di.inf.puc-rio.br/~laber/public/tcs-andor.pdf#page=2>) — Building on Charikar et al.’s largest-gate lower-bound method, Laber gives the displayed lower bound by reducing to a hidden decisive bit in one gate.
- **Laber · 23 Jul 2008** · [Theorem 2, p. 3](<https://www-di.inf.puc-rio.br/~laber/public/tcs-andor.pdf#page=3>) — For trees of depth at most two, a randomized evaluator matches the lower bound.
- **Laber · 23 Jul 2008** · [Theorem 8, p. 10](<https://www-di.inf.puc-rio.br/~laber/public/tcs-andor.pdf#page=10>) — The paper proves an upper bound of five sixths of the larger certificate size for every nontrivial tree. The conference abstract reports a smaller coefficient without settling equality.
- **Charikar et al. · Jun 2002** · [Theorem 2.4, p. 10](<https://web.cs.ucla.edu/~sahai/work/web/2002%20Publications/J.CompSysSci2002.pdf#page=10>) — The optimal deterministic worst-price ratio is exactly the larger certificate size.

The comparison is with the cheapest certificate for each fixed assignment. Average-case cost under a known distribution is a different criterion.

## Source

Eduardo Sany Laber · [A randomized competitive algorithm for evaluating priced AND/OR trees](<https://www-di.inf.puc-rio.br/~laber/public/tcs-andor.pdf#page=3>) · Theoretical Computer Science 401, article in press PDF · End of Section 1.1, immediately before Related work, p. 3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-254) · [All questions](../../../README.md)
