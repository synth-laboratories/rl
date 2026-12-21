# Does choosing clips after an episode improve reward learning?

FRL-121 · Revision 1 · Open question · Posed 6 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-121.html)

Learning theory › Segment reward feedback · Known linear dynamics · Minimax regret

A trainer can rate several clips from one playthrough. Can the learner train faster by seeing what happened before choosing where to cut?

## Formulation

Use an H-step linear MDP with known transitions Pₕ(·|s,a)=ψ(s,a)ᵀμₕ(·), a fixed start law, finite actions and known ψ in ℝᵈ. Impose ∥ψ∥₂≤1, ∥μₕ(S)∥₂≤√d, and unknown rewards r=ψᵀθ with ∥θ∥₂≤rₘₐₓ√d and |r|≤rₘₐₓ. After observing the start, the learner commits to a policy and records every state and action. It chooses exactly m contiguous nonempty segments covering the H steps, either before the first action or after seeing the full trajectory. In both protocols all cuts precede all labels. Given the trajectory and cuts, each segment independently gets a binary label whose success probability is the logistic sigmoid of its total reward. Regret over K episodes compares expected cumulative reward to the optimal policy.

$$
\frac{\mathfrak R_{\rm before}(K)}{\mathfrak R_{\rm after}(K)}
$$

For fixed transitions, start law and features, each risk is the infimum over the corresponding learners of their worst expected regret over feasible θ. How large can the ratio be across known models where both risks are positive? Both protocols allow uneven cuts and use the same label budget. Independent label draws and the pre-action comparator specify the editorial benchmark.

## What the evidence establishes

- **Liu et al. · 6 Oct 2026** · [Theorem 7 and discussion through p. 23, p. 22](<https://arxiv.org/pdf/2610.08271v1#page=22>) — The paper bounds regret for arbitrary cuts. At fixed label count, balanced lengths minimize the dominant segment terms when sigmoid curvature is the main cost.
- **Liu et al. · 6 Oct 2026** · [Theorem 2, p. 12](<https://arxiv.org/pdf/2610.08271v1#page=12>) — For equal lengths and known linear dynamics, a lower bound has an exponential dependence on segment length once the episode count is sufficiently large.
- **Du et al. · Jul 2025** · [Theorem 3.2, p. 5](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/du25e/du25e.pdf#page=5>) — The tabular lower bound exhibits an exponential penalty for long binary-rated segments. The conclusion asks whether unequal cut placement can improve regret.

A numerical sum for each segment changes the feedback channel.

## Source

Fengxu Liu, Siwei Wang, Gal Dalal, Shie Mannor, Yihan Du · [Reinforcement Learning with Segment Reward Feedback under Linear Function Approximation](<https://arxiv.org/pdf/2610.08271v1#page=23>) · arXiv 2610.08271v1 · Section 6, discussion after Theorem 7, p. 23.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-121) · [All questions](../../../README.md)
