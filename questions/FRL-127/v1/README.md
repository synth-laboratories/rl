# Can occasional glimpses of the state make an exact reward threshold decidable?

FRL-127 · Revision 1 · Open question · Posed 21 Jul 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-127.html)

Partial observability › Planning decidability · Strongly revealing POMDPs · Exact threshold decision

A controller sometimes sees the true state and otherwise gets only a signal. Can an algorithm decide whether some policy reaches a specified long-run reward, including when its reward equals the threshold?

## Formulation

The input is a finite POMDP with a rational initial belief b, a rational joint transition and signal kernel P(s′,o | s,a), a rational reward r(s,a) in [0,1], and a rational threshold t. For every feasible transition from s to s′ under action a, some signal o occurs with positive probability on that transition. Under the same action, that signal can occur only when the destination is s′, from any starting state. A randomized policy uses the full action and signal history with no memory bound and receives no separate state or reward observation. Its payoff is the expected limit inferior of its running average of actual rewards.

$$
\exists\pi\quad\mathbb E_b^\pi\!\left[\liminf_{n\to\infty}\frac{1}{n}\sum_{m=1}^n r(S_m,A_m)\right]\ge t.
$$

Can an algorithm decide whether any policy achieves this threshold, including equality? The slide poses the question for revealing POMDPs. This formulation takes the strongly revealing class and uses the expected pathwise limit inferior for long-run average reward.

## What the evidence establishes

- **Asadi et al. · 7 Sept 2026** · [Theorem 3.3, with Definition 3.1 and Remark 2.2 on p. 7, p. 8](<https://arxiv.org/pdf/2609.01099v2#page=8>) — Approximating the supremum to positive additive accuracy is EXPTIME-complete. The equality in Remark 2.2 identifies supremum values for two long-run formulations.
- **Madani et al. · Jul 1999** · [Theorem 4.2, p. 6](<https://cdn.aaai.org/AAAI/1999/AAAI99-077.pdf#page=6>) — The strict policy-existence threshold for infinite-horizon average reward is undecidable in general, already when observations convey no state information.
- **Chatterjee et al. · 6 Apr 2021** · [Theorem 2.9, printed p. 102, p. 4](<https://raw.githubusercontent.com/saona-raimundo/saona-raimundo.github.io/7310ef5cabdf7324d9d3d6c418916c77d6562763/publications/chatterjee2021FiniteMemoryStrategiesPOMDPs.pdf#page=4>) — Finite-memory policies can approach the optimal expected limit-inferior average reward in every finite POMDP to arbitrary positive accuracy.
- **Belly et al. · 16 Dec 2024** · [Theorem 4, p. 7](<https://arxiv.org/pdf/2412.12063v1#page=7>) — For strongly revealing POMDPs, deciding whether a policy satisfies a parity objective with probability one is EXPTIME-complete.

Positive-error approximation determines the answer when the supremum lies away from the threshold. At equality, the question asks whether a policy actually attains that value.

## Source

Guillermo A. Pérez · [Partially Observable MDPs: Revealing ones, and other decidable classes thereof](<https://aiverification.org/2025/documents/slides/slidesGuillermoPerez.pdf#page=25>) · SAIV 2025 invited talk slides · Open problems, expected limit average, printed slide 11, p. 25.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-127) · [All questions](../../../README.md)
