# Is there a sharp constant for transductive mistakes?

FRL-013 · Revision 2 · Open question · Posed 3 Dec 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-013.html)

Learning theory › Transductive prediction · Littlestone dimension · Mistakes

How precisely can we describe the smallest worst-case number of mistakes for a given Littlestone dimension?

## Formulation

For a class of total binary functions on X, the learner sees the ordered sequence of n inputs before play. It predicts each label deterministically. Labels can be chosen adaptively, provided a single function in the class fits them all. For each n minimize worst-case mistakes over learners, then take the supremum over all finite n. Call this number M_tr. Define F(d) as the infimum of M_tr over all domains and all such classes of Littlestone dimension d.

$$
F(d)=(\alpha+o(1))\sqrt d,\qquad \alpha>0
$$

Does F(d)/√d converge to a positive constant as d grows? If it does, what is its value?

## What the evidence establishes

- **Chase et al. · 14 Dec 2025** · [Theorem 6.1, p. 19](<https://arxiv.org/pdf/2512.12567v1#page=19>) — Every class of sufficiently large Littlestone dimension d forces at least √d/10 mistakes in this game.
- **Chase et al. · 14 Dec 2025** · [Theorem 8.1, p. 30](<https://arxiv.org/pdf/2512.12567v1#page=30>) — For each d ≥ 43 the authors construct a class on 2ᵈ − 1 inputs with at most 48√d mistakes, uniformly in n.
- **Chase et al. · 3 Dec 2025** · [Open questions · item 3, p. 10](<https://proceedings.neurips.cc/paper_files/paper/2025/file/df59090e951681e0f98d40f131c4b628-Paper-Conference.pdf#page=10>) — The conference version asks for the precise asymptotic constant.

The domain size is unrestricted here. Upper and lower bounds of the same order allow a range of constants and even a ratio that oscillates.

## Source

Zachary Chase, Steve Hanneke, Shay Moran, Jonathan Shafer · [Optimal Mistake Bounds for Transductive Online Learning](<https://arxiv.org/pdf/2512.12567v1#page=15>) · arXiv 2512.12567v1 · §3 · question 3, p. 15.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-013) · [All questions](../../../README.md)
