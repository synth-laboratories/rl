# Is there a sharp constant for transductive mistakes?

FRL-013 · Revision 1 · Open question · [FrontierRL](https://frontierrl.vercel.app/questions/frl-013.html)

Learning theory › Transductive prediction · Littlestone dimension · Mistakes

How precisely can we describe the smallest worst-case number of mistakes for a given Littlestone dimension?

## Formulation

For each binary class, the learner sees the entire unlabeled sequence before making predictions. Labels may adapt to guesses as long as they stay realizable. Take the optimal deterministic worst-case mistake count over all finite lengths. Let F(d) be the infimum of that count over classes of dimension d and all domains.

$$
F(d)=(\alpha+o(1))\sqrt d,\qquad \alpha>0
$$

Determine whether the normalized optimum converges as d grows and, if so, identify the leading constant. A fixed finite horizon would give a different optimization.

## What the evidence establishes

- **Chase et al. · 14 Dec 2025** · [Theorem 6.1, p. 19](<https://arxiv.org/pdf/2512.12567v1#page=19>) — For sufficiently large d, the lower bound is √d divided by 10.
- **Chase et al. · 14 Dec 2025** · [Theorem 8.1, p. 30](<https://arxiv.org/pdf/2512.12567v1#page=30>) — For d ≥ 43, the construction gives an upper bound of 48√d and settles the order of growth.

Bounding the ratio between two positive constants does not imply it converges. This question allows domains of unrestricted size.

## Source

Zachary Chase, Steve Hanneke, Shay Moran, Jonathan Shafer · [Optimal Mistake Bounds for Transductive Online Learning](<https://arxiv.org/pdf/2512.12567v1#page=15>) · arXiv 2512.12567v1 · §3 · question 3, p. 15.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrl.vercel.app/results#frl-013) · [All questions](../../../README.md)
