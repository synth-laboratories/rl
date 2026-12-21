# How much can extra responses reduce the data needed to match several rewards at once?

FRL-203 · Revision 1 · Open question · Posed 27 Sept 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-203.html)

Imitation learning › Learning from demonstrations · Multiple responses · Simultaneous reward gap

A learner can submit several responses and receive credit for the best one. How many demonstrations does it need when a single learned policy must match a demonstrator under every candidate scoring rule?

## Formulation

The learner knows a class of N reward functions from context–response pairs to [0,1]. It receives independent pairs from an unknown context law and an arbitrary unknown demonstrator, with no reward feedback. On a fresh context, its learned policy generates a joint list of k possibly dependent responses. For each reward r, let Vᵣ be the demonstrator’s expected reward from one response and Wᵣ the learner’s expected best reward in its list. Let m* be the worst-case sample threshold over all such classes for guaranteeing sup over r of Vᵣ−Wᵣ at most ε for every context law and demonstrator, with probability at least 31/32 over demonstrations and training randomness. Take k≥128, N≥2k² and 1/k≤ε≤1/128.

$$
\frac{\log N}{\epsilon\log k}\;\lesssim\; m^*(N,k,\epsilon)\;\lesssim\;\frac{\log N}{\epsilon}
$$

Determine the sharp dependence on k between these bounds. The authors ask about tolerances beyond the range of their matching robust lower bound. The displayed specialization fixes the confidence and accuracy range and allows any demonstrator.

## What the evidence establishes

- **Chakraborty & Ma · 13 Oct 2026** · [Theorems 2.4 and 2.5, Equations (1) and (2), p. 7](<https://arxiv.org/pdf/2609.33291v2#page=7>) — At constant confidence, order log N over ε demonstrations suffice for the simultaneous criterion. A matching worst-case lower bound holds when ε is at most 1/(384k).
- **Chakraborty & Ma · 13 Oct 2026** · [Theorem 2.2 and comparison with Theorem 2.1 on p. 5, with exact accuracy range on p. 24, p. 6](<https://arxiv.org/pdf/2609.33291v2#page=6>) — At constant confidence, the sharp dependence for a single fixed evaluation reward is log N over ε log k. Its lower bound also applies to the simultaneous criterion.
- **Joshi et al. · Apr 2026** · [Appendix F, Theorem 7 and the statistical lower bound in Theorem 10 on p. 33, p. 29](<https://proceedings.iclr.cc/paper_files/paper/2026/file/4975dfc24b3fd21d069842c90dd07c91-Paper-Conference.pdf#page=29>) — With demonstrations optimal for a single fixed evaluation reward, a joint list of k responses gives a logarithmic improvement in the demonstration bound.

The same learned policy must satisfy all reward guarantees on one high-probability event. Each reward may credit a different response from the list.

## Source

Chandramauli Chakraborty, Cong Ma · [The Statistical Benefits of Multiple Responses for Learning from Demonstrations](<https://arxiv.org/pdf/2609.33291v2#page=14>) · arXiv 2609.33291v2 · Section 4, Discussion, sharp robust dependence on the number of responses, p. 14.

[Original formulation · September 2026 preprint, p. 11](<https://arxiv.org/pdf/2609.33291v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-203) · [All questions](../../../README.md)
