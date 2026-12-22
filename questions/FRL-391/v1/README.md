# Can discounted reinforcement learning attain its optimal sample rate with linear memory?

FRL-391 · Revision 1 · Open question · Posed 12 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-391.html)

Learning theory › Space-efficient discounted control · Discounted simulator RL · Sample count and scalar storage

Learning a near-optimal discounted policy can require storing several value estimates at different scales. Can a learner retain the sample efficiency while using only a constant number of value tables, even for a coarse target accuracy?

## Formulation

Consider a finite time-homogeneous MDP with S states, A actions, known deterministic rewards r(s,a) in [0,1], unknown transitions and discount factor γ in (0,1). Let H=1/(1−γ). A generative oracle returns a fresh independent successor sample at any adaptively chosen state-action pair. For every ε in (0,H) and δ in (0,1), the learner must return a deterministic stationary policy whose expected discounted return is within ε of optimal simultaneously from every initial state, with probability at least 1−δ. Use the paper’s stored-scalar workspace convention throughout learning.

$$
\|V^*-V^{\widehat\pi}\|_\infty\le\varepsilon,\qquad N=\widetilde O(SAH^3/\varepsilon^2),\qquad M=O(SA)
$$

Can a single model-free algorithm achieve the displayed policy accuracy and query count N with peak storage M? The sample bound may hide logarithms of the problem and confidence parameters. Count ordinary stored values and working scalars throughout learning, including counts, indices and policy data. The universal storage constant must be independent of S, A, ε, δ and H. Encoding an arbitrarily long history in one scalar is outside this storage convention. The unresolved regime includes coarse errors above order √H.

## What the evidence establishes

- **Lu et al. · 12 Dec 2026** · [Theorem 1, p. 2](<https://arxiv.org/pdf/2612.20059v1#page=2>) — Theorem 1 reports a dyadic value-iteration schedule attaining the desired sample bound throughout the accuracy range with O(SA log(2H)) stored values.
- **Jin et al. · Dec 2024** · [Theorem 1.1, with the remaining gap discussed in Section 4 on p. 10, p. 3](<https://papers.neurips.cc/paper_files/paper/2024/file/d529b943af3dba734f8a7d49efcb6d09-Paper-Conference.pdf#page=3>) — Truncated variance-reduced value iteration uses O(SA) storage and Õ(SA(H³/ε² + H²)) samples and time. It attains the desired sample order when ε is at most of order √H. Its conclusion asks whether the additive H² term in both sample count and runtime can be reduced to H.
- **Zurek & Chen · 14 Nov 2026** · [Theorem 4.1, p. 6](<https://arxiv.org/pdf/2611.19566v1#page=6>) — Empirical-model planning attains O(SAH³ log(SA/δ)/ε²) samples throughout the accuracy range using estimated transition probabilities.

The storage measure counts scalar numerical values in the source’s convention, with finite-precision implementation discussed in Remark 4. Learning through ordinary online trajectories adds an exploration requirement.

## Source

Chenyu Lu, Zijun Chen, Zihan Zhang · [Optimal Model-Free Sample Complexity for Time-Homogeneous MDPs](<https://arxiv.org/pdf/2612.20059v1#page=17>) · arXiv 2612.20059v1 · Section 6, first open question, discounted case, with Theorem 1 on p. 2 and Section 2 on pp. 4–5, p. 17.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-391) · [All questions](../../../README.md)
