# Can ordinary mixing time bound visits to a rare set under steering?

FRL-066 · Revision 1 · Conjecture · Posed Jan 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-066.html)

Markov chains › Stationary occupancy robustness · Occasional adaptive control · Rare-set visit frequency

A walk normally chooses each next neighbor uniformly, but a controller can occasionally take over a move. Does the ordinary walk's mixing time limit how much that controller can raise the long-run frequency of a rare set?

## Formulation

Take a finite connected simple undirected nonbipartite graph of maximum degree d. Its unbiased simple walk has stationary law π. At each step, independently with probability ε in (0,1), a controller can choose a neighbor using the full history. The other moves choose a neighbor uniformly. For a given starting law, write π⁺(S) for the supremum over controllers of the essential supremum of the limiting upper fraction of visits to S. Fix the tolerance α at 1/4. Let t_mix be the first nonnegative integer time at which the unbiased walk is within total variation distance α of π from every starting vertex.

$$
\pi^+(S)<(1+\alpha)\exp\!\left(2\varepsilon\sqrt{2d\,t_{\rm mix}\log(1/\pi(S))}\right)\pi(S)
$$

Does this upper bound hold for every starting law and every set S with positive stationary mass at most 1 − α? The proposed change uses total variation mixing time in place of upper separation time. This formulation specializes the source to nonbipartite graphs at tolerance 1/4 and makes the almost-sure occupancy convention explicit.

## What the evidence establishes

- **Zuckerman · 23 Jan 2026** · [Theorem 1.2 and Definition 2.7 on p. 11, p. 4](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/LIPIcs.ITCS.2026.118/LIPIcs.ITCS.2026.118.pdf#page=4>) — The theorem states the same expression with upper separation time. That time controls the largest relative excess above stationary mass at any state.
- **Zuckerman · 23 Jan 2026** · [Theorem 1.6, p. 5](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/LIPIcs.ITCS.2026.118/LIPIcs.ITCS.2026.118.pdf#page=5>) — At intervention probability on the order of the reciprocal of √(d t_mix) or smaller, the same occasional control allows approximate total variation mixing. The bound concerns additive probability error.
- **Haslegrave et al. · 4 Aug 2021** · [Theorem 4.3, p. 11](<https://arxiv.org/pdf/2006.02475v2#page=11>) — For a target vertex of stationary mass p, a suitable fixed controller achieves mass at least p to the power 1 − ε divided by the product of 16 and the ordinary mixing time.

Bipartite graphs require a separate mixing-time convention because the unbiased walk has period two.

## Source

David Zuckerman · [Markov Chain Robustness](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/LIPIcs.ITCS.2026.118/LIPIcs.ITCS.2026.118.pdf#page=10>) · ITCS 2026 · LIPIcs 362 · Section 1.10, nonbipartite case of Conjecture 1.18, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-066) · [All questions](../../../README.md)
