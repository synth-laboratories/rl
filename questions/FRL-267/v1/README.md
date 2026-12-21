# Can sequential bandits learn a shared subspace at the square-root transfer rate?

FRL-267 · Revision 1 · Open question · Posed 1 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-267.html)

Representation learning › Lifelong representation learning · Sequential linear bandits · Expected cumulative regret

If early bandit tasks all reward the same direction, they reveal little about the other directions later tasks may need. Duong, Wang and Zhang ask whether a learner can still attain the regret scale suggested by the lower bound.

## Formulation

A learner plays N tasks sequentially for τ rounds each and knows N, m and τ, with τ at least max(d,m²) and 1 ≤ m ≤ d/2. An unknown sequence of task vectors in ℝᵈ is fixed in advance. The vectors lie in a common unknown subspace of dimension at most m, with norms between fixed positive constants and at most one. The norms of individual tasks are unknown. Actions come from one known centered ellipsoid defined by a fixed positive definite matrix. The only feedback is the chosen action’s inner product with the current task vector plus independent centered 1-sub-Gaussian noise. Early tasks need not span the subspace.

$$
R_\tau\le\widetilde O\big(Nm\sqrt{\tau}+d\sqrt{m\tau N}\big)
$$

Can an algorithm attain this expected cumulative regret for every fixed task sequence, against the best action separately in each task? This takes up the authors’ requested upper rate in their ellipsoid model. Their lower-bound construction allows task norms that shrink with the horizon, so the target is an upper-bound benchmark for the positive-norm-floor class.

## What the evidence establishes

- **Duong et al. · 1 Dec 2026** · [Corollary 4.2, p. 7](<https://arxiv.org/pdf/2612.02637v1#page=7>) — BRESS uses online principal component analysis without assuming diverse tasks. Its regret bound is the known-subspace term plus an exploration term of order d(Nτ)^(2/3), an Nd² term and a τm term, up to logarithms.
- **Duong et al. · 1 Dec 2026** · [Theorem C.1, p. 15](<https://arxiv.org/pdf/2612.02637v1#page=15>) — The construction gives the target regret scale for a related class with unrestricted task norms. It leaves the positive norm floor in the upper-bound model unaccounted for.
- **Yang et al. · 29 Mar 2022** · [Section 5, Theorem 5.2, and Section 3.2 on p. 4, p. 8](<https://arxiv.org/pdf/2203.15664v1#page=8>) — The paper claims the target sequential rate for the unit ball when every task norm is known to equal one. The algorithm’s test for missing directions uses that common known norm.
- **Duong et al. · Dec 2024** · [Section 2, footnote 3, p. 3](<https://proceedings.neurips.cc/paper_files/paper/2024/file/42a24a7a3e7cf7dd127a76daf487cffd-Paper-Conference.pdf#page=3>) — The authors identify a projection-error inequality in the proof of the earlier unit-norm result that does not hold in general. Their objection concerns the proof of that special-case guarantee.

All tasks are played in sequence with a shared action set, so the learner cannot gather data from tasks that have yet to arrive.

## Source

Thang Duong, Zhi Wang, Chicheng Zhang · [Efficient Algorithms for Lifelong Representation Learning in Linear Bandits Beyond Task Diversity](<https://arxiv.org/pdf/2612.02637v1#page=9>) · arXiv 2612.02637v1 · Section 6, closing paragraph, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-267) · [All questions](../../../README.md)
