# Can a fixed sequence cover every edge of a dense port-symmetric graph in quartic time?

FRL-310 · Revision 1 · Open question · Posed 27 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-310.html)

Exploration › Universal graph traversal · Anonymous dense graphs · Word length

On these anonymous graphs, a walker’s arrival port is determined by the port it just chose. The author identifies short predetermined sequences that guarantee traversal of every edge as a prerequisite for faster rendezvous.

## Formulation

Fix positive integers n and d and an involution π of the labels 1 through d. Consider connected, bridgeless, simple undirected d-regular graphs with n anonymous vertices. Each vertex labels its incident edges with the d distinct port labels. If an edge has port p at one end, it has port π(p) at the other. A predetermined word of absolute outgoing port labels specifies one action at each step, independent of observations. Let E_π(n) be the shortest length of a word whose walk traverses every undirected edge from every starting vertex in every graph of this class. The word may depend on n, d and π. Its construction time is unrestricted.

$$
E_\pi(n)=O(n^4)\qquad(d=\Theta(n))
$$

For each fixed c in (0,1), does a constant C(c) bound E_π(n) by C(c)n⁴ for every n, every degree d at least cn and every involution with a nonempty graph class? Such words are a necessary ingredient for a quartic worst-case rendezvous guarantee in the author’s model.

## What the evidence establishes

- **Pattanayak · 27 Nov 2026** · [Section 6.2, bounds after Proposition 6.2 and Lemma 3.1, p. 33](<https://arxiv.org/pdf/2611.37095v1#page=33>) — The known upper bound is O(d n³ log n). In the special family with n=2q, d=q−1 and π(p)=q−p for integers q≥3, the paper proves a lower bound of order n⁴.
- **Borodin et al. · May 1989** · [Section 2, Theorem 2 and edge-universal definition, p. 3](<https://www.cs.toronto.edu/~bor/Papers/lower-bounds-on-length-of-universal-traversal-sequences.pdf#page=3>) — For ordinary vertex-universal words with arbitrary port labels, the lower bound has order d²n² when 3 ≤ d ≤ n/3−2, including degrees proportional to n. The present question restricts the port assignments and requires traversing every edge.
- **Pattanayak · 27 Nov 2026** · [Section 6.1, Proposition 6.1, p. 32](<https://arxiv.org/pdf/2611.37095v1#page=32>) — When both agents know the base graph and the number of sheets in its connected cover, they can rendezvous within O(n⁴+n²b) rounds after the later agent starts. Here b is the bit length of the shorter agent label. The universal coverage problem ranges over an unknown graph family.

Recognizable vertices or visit marks give the walker additional information and can support a strategy that adapts its choices to observations.

## Source

Debasish Pattanayak · [Almost Optimal Deterministic Rendezvous in Anonymous Graphs](<https://arxiv.org/pdf/2611.37095v1#page=34>) · arXiv 2611.37095v1 · Section 7, open problem 1 and Section 6.2, p. 34.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-310) · [All questions](../../../README.md)
