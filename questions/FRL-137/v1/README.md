# Does avoiding immediate reversals make random goals quicker to reach?

FRL-137 · Revision 1 · Conjecture · Posed 8 Oct 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-137.html)

Markov chains › Random goal hitting · Undirected graphs · Mean hitting time

A random explorer can remember its last vertex and avoid returning there on the next step. Does that memory always shorten the expected walk to a random goal?

## Formulation

Take any finite connected simple undirected graph with at least two neighbors per vertex and an irreducible non-backtracking chain on directed edges. Draw the start and target vertices independently from the distribution π(v) = deg(v)/(2|E|). The simple walk chooses uniformly among the current vertex's neighbors. The non-backtracking walk chooses uniformly on its first step and then chooses uniformly among the neighbors other than the immediately previous vertex. Let M and M_nb be the matrices of expected vertex hitting times under the two rules, with rows indexed by start and columns by target. A walk starting at its target takes zero steps.

$$
\pi^\top M_{\mathrm{nb}}\pi < \pi^\top M\pi
$$

Does this strict inequality hold on every graph in the stated class? This formulation specifies the irreducible directed-edge case of the authors' question. The two walks use the same distribution for the start and target.

## What the evidence establishes

- **Breen et al. · 8 Oct 2025** · [Section 4.1, Lemma 4.2 and discussion, p. 18](<https://arxiv.org/pdf/2510.06650v1#page=18>) — For complete graphs with at least four vertices, the authors calculate both means and obtain a strict advantage for the non-backtracking walk.
- **Fasino et al. · 23 Dec 2021** · [Section 5.1, Theorem 5.4, p. 14](<https://arxiv.org/pdf/2105.14438v2#page=14>) — Mean vertex hitting times of a second-order walk can be recovered from hitting times on its directed-edge chain. The formula evaluates a given rule on a known graph.
- **Lee et al. · 18 Apr 2012** · [Section 4.2, Equations 18–19 and variance comparison, p. 13](<https://arxiv.org/pdf/1204.4140v1#page=13>) — For the same two walks on undirected graphs, avoiding backtracks gives a weak inequality for the asymptotic variance of empirical vertex averages. The variance comparison concerns samples collected over a fixed length of time.
- **Li et al. · 8 Dec 2026** · [Section 3, Theorem 3.7, p. 10](<https://arxiv.org/pdf/2612.12817v1#page=10>) — On some graphs made of two cliques joined by a chain of squares, the non-backtracking mean under the same start and target law grows cubically in graph order. The question here compares the two means on each individual graph.

A directed-edge target defines a different first hitting time.

## Source

Jane Breen, Mark Kempton, Adam Knudson, Matthew Shumway · [On defining Kemeny's constant for non-backtracking random walks](<https://arxiv.org/pdf/2510.06650v1#page=25>) · arXiv 2510.06650v1 · Section 5, Question 4, p. 25.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-137) · [All questions](../../../README.md)
