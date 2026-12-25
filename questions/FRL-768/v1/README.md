# Can an Exogenous MDP learner identify k endogenous factors among d variables in O(d^c) time independent of k, and is polynomial dependence on minimum reachability η^(−1) unavoidable?

FRL-768 · Revision 1 · Open question · Adapted from the formulation of 9 Jun 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-768.html)

Exploration › Fixed-parameter tractable computation and reachability in Exogenous MDPs · Episodic and reset-free Exogenous MDPs with k endogenous factors among d variables · O(d^c) FPT runtime independent of k and reachability-free sample complexity

In stochastic Exogenous MDPs with k controllable endogenous factors hidden among d observed variables, ExoRL attains log d sample complexity under η-reachability but requires Ω(d^k) runtime to enumerate candidate subsets and pays η^(−2) episodes. Whether fixed-parameter tractable O(d^c) computation or reachability-free learning is achievable—and whether single-trajectory reset-free learning extends to stochastic endogenous transitions—remains open.

## Formulation

Consider an episodic horizon-H Exogenous MDP with factored observation s = (s_1, …, s_d) in S_1 × … × S_d (|S_i| ≤ S). An unknown endogenous subset I* ⊆ [d] of size |I*| ≤ k evolves stochastically as P_end(s'[I*] | s[I*], a), while the remaining d − k exogenous variables follow an arbitrary temporally correlated action-independent Markov chain P_exo(s'[Ī*] | s[Ī*]). Under η-reachability of every endogenous state, ExoRL learns an ε-optimal policy in Õ(A S^(3k) H^2 (S^k + H^2) k^3 log(d S A H / δ) (ε^(−2) + η^(−2))) episodes but runs in Ω(d^k) time by enumerating all subsets of size at most k.

$$
\mathrm{Samples}=\mathrm{poly}(S^k,A,H,\log d,\varepsilon^{-1})\ \text{free of }\eta^{-1},\qquad \mathrm{Time}=O\bigl(d^c\cdot\mathrm{poly}(S^k,A,H,\varepsilon^{-1})\bigr)\ \text{with }c\perp k.
$$

First, does there exist a fixed-parameter tractable algorithm achieving poly(S^k, A, H, log d, ε^(−1)) sample complexity in O(d^c · poly(S^k, A, H, ε^(−1))) time for a universal constant c independent of k, or does a computational-statistical barrier force d^(Ω(k)) runtime? Second, can polynomial dependence on minimum endogenous reachability η^(−1) be eliminated, and can single-trajectory reset-free Ex-BMDP learning relax deterministic endogenous dynamics to stochastic transitions?

## What the evidence establishes

- **Efroni et al. · Jul 2022** · [Theorem 4.1 and Remark 4.1, p. 12, and Section 6, p. 14, p. 14](<https://proceedings.mlr.press/v178/efroni22a/efroni22a.pdf#page=14>) — Proves the first poly(S^k, A, H, log d, η^(−1), ε^(−1)) sample complexity for stochastic ExoMDPs via ExoRL in Ω(d^k) time, explicitly posing O(d^c) computation and eliminating reachability η as open problems.
- **Efroni et al. · 6 Mar 2022** · [Theorem 1, p. 8, p. 8](<https://arxiv.org/pdf/2110.08847v2#page=8>) — Filters persistent exogenous distractors via multistep inverse dynamics (PPE) under deterministic endogenous dynamics and reachability.
- **Levine et al. · 15 Mar 2025** · [Section 6, p. 10, p. 10](<https://arxiv.org/pdf/2410.03016v2#page=10>) — Learns a fast-mixing Exogenous Block MDP from a single reset-free trajectory (STEEL) under deterministic endogenous transitions, explicitly leaving stochastic endogenous dynamics open.
- **Misra et al. · 13 Nov 2019** · [Section 4, Theorem 1, p. 11, p. 11](<https://arxiv.org/pdf/1911.05815v1#page=11>) — Achieves oracle-based kinematic state abstraction in Block MDPs under reachability without temporally correlated exogenous processes.

The separate √T cumulative-regret question in ExoMDPs and general statistical feasibility of ignoring persistent distractors are distinct from the O(d^c) computational barrier and η-reachability necessity targeted here. Algorithms requiring deterministic endogenous transitions, Ω(d^k) subset enumeration, or polynomial η^(−1) reachability do not settle these questions.

## Source

Yonathan Efroni, Dylan J. Foster, Dipendra Misra, Akshay Krishnamurthy, John Langford · [Sample-Efficient Reinforcement Learning in the Presence of Exogenous Information](<https://proceedings.mlr.press/v178/efroni22a/efroni22a.pdf#page=14>) · COLT 2022 · Theorem 4.1 and Remark 4.1, p. 12, and Section 6, p. 14.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-768) · [All questions](../../../README.md)
