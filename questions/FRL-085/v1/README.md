# How many recordings suffice when two players act almost alike?

FRL-085 · Revision 1 · Open question · Posed 26 Mar 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-085.html)

Representation learning › Control state recovery · Offline grouped recordings · Samples per latent edge

Two players record the same game without logging their actions. Differences between the players can help a learner distinguish controllable game state from background motion. How quickly does that advantage disappear as their behavior becomes similar?

## Formulation

Observe two groups of H-step observation-only episodes. The finite controllable state starts at a common state and changes deterministically given an action. Condition on the full collection of controllable paths, which may be dependent. In Equation 1, independent exogenous Markov paths with a common law combine with these paths through stagewise emissions. Each observation determines both latent components. Each feasible stage-specific edge meets a fixed pooled frequency floor, and each group provides a fixed positive share of its count. For each pair of feasible successors of one state, the ratio of their counts in one group differs from the ratio in the other by a factor of at least exp(α) in one direction. The learner receives α and the pooled edge and group share floors.

$$
m_*(\alpha)=\widetilde{\Theta}(\alpha^{-4})\qquad(\alpha\downarrow{}0)
$$

The authors ask about sharpness of Equation 16. This version isolates α and fixes the horizon, finite action and state count bounds, coverage floors including pooled state frequency, and bounds on the sizes of the realizable encoder and separator classes in Appendix A. The auxiliary log-odds grid in Algorithm 2 may grow as α decreases. Among all estimators with the same observations and supplied inputs, m_* is the least pooled count on every feasible edge sufficient to guarantee Equation 17 uniformly, conditional on the controllable paths. With probability at least 9/10, one relabeling bijection per stage must give error at most 1/10 on a fresh observation from every controllable state. Does some fixed nontrivial choice of the other parameters require the fourth power up to logarithms?

## What the evidence establishes

- **Levine et al. · Aug 2025** · [Theorem 3.1, Equations 16–17, p. 12](<https://rlj.cs.umass.edu/2025/papers/RLJ_RLC_2025_297.pdf#page=12>) — CRAFT achieves the required per-state accuracy using a per-edge count proportional to the fourth power of the inverse behavior gap, up to logarithms and fixed factors.
- **Rudolph et al. · 6 Dec 2026** · [Theorem 1 and the discussion in Section 3, p. 4](<https://arxiv.org/pdf/2612.09957v1#page=4>) — Under its own policy diversity conditions, CARDPol has enough information to recover the controllable state at a population optimum. The encoder may keep additional information, and the result gives no sample count.
- **Misra et al. · May 2024** · [Theorem 2, Lower Bound for Video, p. 7](<https://proceedings.iclr.cc/paper_files/paper/2024/file/eb60f103645fd14c94826665f8505a6d-Paper-Conference.pdf#page=7>) — With exogenous noise, ungrouped video can fail to identify a compact representation suitable for downstream control even with unlimited footage. The lower bound allows video without a group diversity guarantee.
- **Katz-Samuels et al. · Jan 2019** · [Theorem 5, p. 22](<https://www.jmlr.org/papers/volume20/17-576/17-576.pdf#page=22>) — Demixing can recover base distributions in probability when the mixture weights have full rank and the base distributions satisfy a support condition. It estimates distributions from mixtures, with no count for recovering a stage-wise encoder on these trajectories.

The cost counts occurrences of feasible latent edges in fixed observation groups, with neither logged actions nor extra interaction.

## Source

Alexander Levine, Peter Stone, Amy Zhang · [Offline Action-Free Learning of Ex-BMDPs by Comparing Diverse Datasets](<https://rlj.cs.umass.edu/2025/papers/RLJ_RLC_2025_297.pdf#page=13>) · RLJ 2025 · Section 6, final paragraph on Equation 16, p. 13.

[Original formulation · 26 March 2025 preprint, p. 12](<https://arxiv.org/pdf/2503.21018v1#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-085) · [All questions](../../../README.md)
