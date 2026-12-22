# Can rewardless exploration adapt to an unknown decision gap?

FRL-434 · Revision 1 · Open question · Posed 14 Mar 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-434.html)

Exploration › Task-agnostic exploration · Unknown transition MDP · Planning error after K episodes

A future task can have clear winners even when an agent does not know what that task will reward. Can this make rewardless exploration faster without giving the agent the size of the future decision gap?

## Formulation

Use an episodic tabular MDP with S states, A actions, horizon H at least two, unknown time-homogeneous transitions and fixed start x₁. The learner collects K episodes while observing transitions only. One deterministic reward table r with stage-dependent values in [0,1] is fixed independently of exploration and revealed in full afterward. Further interaction is forbidden. For each r define ρ as the minimum strictly positive difference V*ₕ(s)−Q*ₕ(s,a) over all state-action-stage triples, using the Bellman-optimal values for r. Assume such a positive gap exists. The learner receives K and failure probability δ but receives neither r nor any positive lower bound on ρ before exploration. Let π be its output policy, and Eᵣ=V*₁(x₁)−Vπ₁(x₁) its loss in expected total reward.

$$
E_r\leq\widetilde O\!\left(\frac{H^3SA}{\rho K}+\frac{H^4S^2A}{K}\right)
$$

Can one exploration-and-planning algorithm achieve this bound with probability at least 1−δ for every integer K≥1, δ∈(0,1), every unknown transition law and each independently fixed reward with positive gap ρ? Allow logarithmic factors in the displayed parameters, K, 1/ρ and 1/δ. Using the fixed-budget planning-error benchmark of Theorem 1 is an editorial convention for the unknown-gap question.

## What the evidence establishes

- **Wu et al. · 28 Mar 2022** · [Theorem 1, p. 5](<https://proceedings.mlr.press/v151/wu22b/wu22b.pdf#page=5>) — With a supplied valid gap lower bound, UCB-Clip achieves the displayed inverse-episode planning-error rate.
- **Wu et al. · 28 Mar 2022** · [Theorem 2, p. 5](<https://proceedings.mlr.press/v151/wu22b/wu22b.pdf#page=5>) — When S≥5, A≥2, H≥2+log_A S and the accuracy lies below a sufficiently small gap, some instances require order H²SA/(ρε) episodes, up to confidence dependence, even with the gap parameter supplied.
- **Wu et al. · 28 Mar 2022** · [Discussion following equation (5.2) on p. 7, p. 8](<https://proceedings.mlr.press/v151/wu22b/wu22b.pdf#page=8>) — An incorrectly chosen clipping parameter leaves an additive planning-error term proportional to that parameter. The resulting conservative prescription recovers an inverse-square accuracy rate.
- **Zhang et al. · Dec 2020** · [Theorem 1, p. 5](<https://proceedings.neurips.cc/paper_files/paper/2020/file/8763d72bba4a7ade23f9ae1f09f4efc7-Paper.pdf#page=5>) — A general-purpose algorithm without a gap input explores for several independent future tasks at an inverse-square accuracy cost, with only logarithmic dependence on the number of tasks.

An adversarial reward chosen after examining the exploration dataset would require a stronger guarantee across rewards.

## Source

Jingfeng Wu, Vladimir Braverman, Lin F. Yang · [Gap-Dependent Unsupervised Exploration for Reinforcement Learning](<https://proceedings.mlr.press/v151/wu22b/wu22b.pdf#page=8>) · AISTATS 2022 · PMLR 151 · Section 5, The Gap Parameter, following (5.2), p. 8.

[First explicit unknown-gap question · March 2022 preprint, p. 8](<https://arxiv.org/pdf/2108.05439v2#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-434) · [All questions](../../../README.md)
