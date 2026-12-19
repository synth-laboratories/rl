# Can a small domain preserve the transductive advantage?

FRL-008 · Revision 1 · Open question · [FrontierRL](https://frontierrl.vercel.app/questions/frl-008.html)

Learning theory › Transductive prediction · Finite domains · Mistakes

A learner sees every input before predicting the first label. How small can the input domain be while retaining the best separation from ordinary online learning?

## Formulation

For each positive integer d, seek a binary hypothesis class of Littlestone dimension d. The learner knows the unlabeled sequence in advance. An adversary assigns labels after each prediction, always preserving realizability by one hypothesis. Consider the deterministic worst-case mistake bound over all sequence lengths.

$$
|X_d|\leq\operatorname{poly}(d),\qquad M_{\rm tr}(\mathcal H_d)=O(\sqrt d)
$$

Construct such a family or rule out any single polynomial domain-size bound for a family attaining O(√d) mistakes. The question concerns existence, without a computational-efficiency requirement.

## What the evidence establishes

- **Chase et al. · 14 Dec 2025** · [Theorem 6.1, p. 19](<https://arxiv.org/pdf/2512.12567v1#page=19>) — Every class of sufficiently large dimension d incurs at least a constant times √d mistakes in the worst case.
- **Chase et al. · 14 Dec 2025** · [Theorem 8.1, p. 30](<https://arxiv.org/pdf/2512.12567v1#page=30>) — A family attains the same order on a domain of size 2ᵈ − 1.

Small input domain, small hypothesis class and fast computation are distinct constraints. A solution must control domain size.

## Source

Zachary Chase, Steve Hanneke, Shay Moran, Jonathan Shafer · [Optimal Mistake Bounds for Transductive Online Learning](<https://arxiv.org/pdf/2512.12567v1#page=15>) · arXiv 2512.12567v1 · §3 · question 2, p. 15.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrl.vercel.app/results#frl-008) · [All questions](../../../README.md)
