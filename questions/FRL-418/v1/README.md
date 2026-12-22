# Can a robust POMDP planner decide whether discounted entropic value exceeds a threshold?

FRL-418 · Revision 1 · Open question · Posed 19 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-418.html)

Planning › Risk-sensitive partial observability · Robust infinite-horizon planning · Decidability

A planner can optimize behavior against an adversary using an entropic function of the entire future reward. Approximation is possible, but can the planner decide every exact threshold comparison?

## Formulation

The input is a finite robust POMDP with initial state s₀, rational transition-reward function r(s,a,s′), deterministic observation maps for the agent and environment, and dynamic state-action rectangular transition uncertainty sets given by explicit rational vertex lists. The agent samples actions using its observation history. After seeing the current action, the adversary selects a complete transition assignment from the product of all uncertainty sets using its observation history and the action. The actual transition is sampled from its corresponding component. Both strategies may use unrestricted observation histories. Given rational γ∈(0,1), rational entropic parameter θ≠0 and rational threshold c, let X=Σₜ≥₀ γᵗr(sₜ,aₜ,sₜ₊₁).

$$
\sup_{\sigma}\inf_{\pi}\frac{1}{\theta}\log\mathbb E^{\sigma,\pi}\!\left[e^{\theta X}\right]>c
$$

Does an algorithm always halt and correctly decide the displayed strict comparison of the robust value to the rational input threshold? Since rewards are bounded and γ is below one, this discounted return and its entropic functional are finite. This selects the strict variant of the two threshold questions cited by the authors, with the sign of the nonzero entropic parameter unrestricted. The entropic functional applies once to the law of the entire discounted sum.

## What the evidence establishes

- **Latha et al. · 19 Oct 2026** · [Proposition 1, p. 13](<https://arxiv.org/pdf/2610.26568v1#page=13>) — For rational inputs, finite-horizon thresholds are decidable and infinite discounted entropic values admit arbitrary-precision approximation. The strict comparison is therefore recursively enumerable.
- **Latha et al. · 19 Oct 2026** · [Theorem 3 and monotone Bernoulli profiles, p. 12](<https://arxiv.org/pdf/2610.26568v1#page=12>) — For undiscounted total reward and long-run average reward, entropic thresholds in the admissible parameter regimes are already undecidable on single-observation POMDPs. The reduction’s Bernoulli-return argument depends on the return being independent of the time when success occurs.
- **Latha et al. · 19 Oct 2026** · [Theorem 4, p. 13](<https://arxiv.org/pdf/2610.26568v1#page=13>) — With discounted cumulative reward and conditional value-at-risk, strict thresholds are undecidable for all rational discount factors and confidence levels even on single-observation POMDPs.
- **Bäuerle & Rieder · 29 Nov 2016** · [Corollary 6.3, p. 19](<https://arxiv.org/pdf/1504.03530v3#page=19>) — For known nonadversarial POMDP dynamics, discounted exponential-utility planning admits an extended information-state fixed point and an optimal policy under regularity conditions.

The approximation guarantee already decides the promised-gap variant, in which the true value has positive distance from the rational threshold.

## Source

Durgam Latha, Dion Reji, Đorđe Žikelić, Shankaranarayanan Krishna · [Reward Objectives for Robust (PO)MDPs: A Law-Preserving Equivalence with (Partially Observable) Games](<https://arxiv.org/pdf/2610.26568v1#page=11>) · arXiv 2610.26568v1 · Table 1, p. 11, and conclusion, Section 7, pp. 14–15, partial observation, discounted entropic risk, p. 11.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-418) · [All questions](../../../README.md)
