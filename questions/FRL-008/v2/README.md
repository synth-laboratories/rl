# Can a small domain preserve the transductive advantage?

FRL-008 · Revision 2 · Open question · Posed 3 Dec 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-008.html)

Learning theory › Transductive prediction · Finite domains · Mistakes

A learner sees every input before predicting the first label. How small can the input domain be while retaining the best separation from ordinary online learning?

## Formulation

For a class of total binary functions on X, the learner sees the ordered sequence of n inputs before play. It predicts each label deterministically. Labels can be chosen adaptively, provided a single function in the class fits them all. For each n minimize worst-case mistakes over learners, then take the supremum over all finite n. Call this number M_tr.

$$
|X_d|\leq\operatorname{poly}(d),\qquad M_{\rm tr}(\mathcal H_d)=O(\sqrt d)
$$

For every sufficiently large Littlestone dimension d, is there a class of dimension d on a domain polynomial in d that achieves at most a universal constant times √d mistakes? The guarantee must hold uniformly over the sequence length.

## What the evidence establishes

- **Chase et al. · 14 Dec 2025** · [Theorem 6.1, p. 19](<https://arxiv.org/pdf/2512.12567v1#page=19>) — Every class of sufficiently large Littlestone dimension d forces at least √d/10 mistakes in this game.
- **Chase et al. · 14 Dec 2025** · [Theorem 8.1, p. 30](<https://arxiv.org/pdf/2512.12567v1#page=30>) — For each d ≥ 43 the authors construct a class on 2ᵈ − 1 inputs with at most 48√d mistakes, uniformly in n.
- **Chase et al. · 3 Dec 2025** · [Open questions · item 2, p. 10](<https://proceedings.neurips.cc/paper_files/paper/2025/file/df59090e951681e0f98d40f131c4b628-Paper-Conference.pdf#page=10>) — The conference version asks whether a polynomial-size domain can attain the same order of mistakes.

The learner has no computational restriction. A small domain, an efficient algorithm and a sharp leading constant are three separate requirements.

## Source

Zachary Chase, Steve Hanneke, Shay Moran, Jonathan Shafer · [Optimal Mistake Bounds for Transductive Online Learning](<https://arxiv.org/pdf/2512.12567v1#page=15>) · arXiv 2512.12567v1 · §3 · question 2, p. 15.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-008) · [All questions](../../../README.md)
