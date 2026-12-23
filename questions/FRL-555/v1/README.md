# Can one dataset serve all reward weights at quadratic horizon cost?

FRL-555 · Revision 1 · Open question · Adapted from the formulation of 8 Jun 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-555.html)

Exploration › Multi-objective reinforcement learning · Preference-free exploration with weights in the simplex · Episodes for simultaneous planning

One dataset can support decisions for many trade-offs between known objectives. Can an agent gather it in a number of episodes that scales quadratically with the horizon while retaining the gain from having few objectives?

## Formulation

Consider an episodic MDP with S states, A actions, horizon H and a fixed reset state x₁. An unknown transition kernel is shared across stages. The learner knows d deterministic reward components rₕ(s,a)∈[0,1]ᵈ that can vary by stage. It collects K complete episodes without knowing how the objectives will be weighted. From those data it must construct a rule returning a policy π(w) for each nonnegative vector w with unit ℓ₁ norm. No further interaction is allowed. The policy can be randomized and stage-dependent. Its value at x₁ is the expected sum of the scalar rewards w·rₕ(sₕ,aₕ), including any deployment randomness in the expectation. Rewards are bounded by one per step, so a return may reach H.

$$
K\le\widetilde O\!\left(\frac{\min\{d,S\}H^2SA}{\varepsilon^2}+\frac{H^2S^2 A}{\varepsilon}\right)
$$

Can one algorithm use at most this many episodes and, with probability at least 1−δ over data collection and rule construction, return a policy within ε of optimal value at x₁ simultaneously for every w? Require this for every admitted MDP, every reward table and all ε,δ in (0,1). Hide only logarithms in S, A, d, H, 1/ε and 1/δ.

## What the evidence establishes

- **Wu et al. · 27 Oct 2021** · [Theorem 3, with the full bound in Appendix C, Theorem 8 on p. 26, p. 8](<https://arxiv.org/pdf/2011.13034v3#page=8>) — PF-UCB achieves the simultaneous guarantee with leading term Õ(min{d,S}H³SA/ε²) and an additional Õ(H²S²A/ε) term. The latter is unchanged in the proposed target.
- **Zhang et al. · Jul 2021** · [Theorem 1 and Assumption 2 (p. 4), p. 2](<https://proceedings.mlr.press/v139/zhang21e/zhang21e.pdf#page=2>) — With stationary transitions and total reward at most one, a reward-free algorithm supports arbitrary reward tables. Rescaling to per-step units gives Õ(S²AH²/ε²) episodes, meeting the target when d≥S.
- **Chen & Zhang · 29 Sept 2026** · [Theorem 1 and Corollary 1 (p. 41), p. 6](<https://arxiv.org/pdf/2609.36486v1#page=6>) — With a known list of M scalar rewards, one dataset suffices in Õ(SAH³ log(M)/ε²) episodes with no extra startup term. The model permits a general initial law and stage-dependent transitions.
- **Wang · 3 Nov 2026** · [Table 1 and its dagger footnote, with Theorems 4.1 and 5.1 (pp. 7 and 12) and 6.4 (p. 14), p. 4](<https://arxiv.org/pdf/2611.05562v1#page=4>) — Wang reports that the actions in Lemma 12 of Wu et al. differ by at most 2ε/d under its unit ℓ₁ normalization, challenging the claimed lower bound. Wang’s own rates apply to a discounted problem with direct state-action queries.
- **Wu et al. · 27 Oct 2021** · [Theorem 1, p. 6](<https://arxiv.org/pdf/2011.13034v3#page=6>) — An online algorithm uses a preference vector announced before each episode. Its regret bound applies to those announced weights. A learner in the exploration problem must build a rule for all weights before seeing any one of them.

The authors ask to remove one factor of H in the leading term. This version retains the lower-order term in their full upper bound. The remaining issue is the joint dependence on d and S when d is smaller than S. A challenge to the proof of the published lower bound leaves open how strong a dependence on d is necessary.

## Source

Jingfeng Wu, Vladimir Braverman, Lin F. Yang · [Accommodating Picky Customers: Regret Bound and Exploration Complexity for Multi-Objective Reinforcement Learning](<https://arxiv.org/pdf/2011.13034v3#page=8>) · arXiv 2011.13034v3 · Section 4.2, Remark 3, with Sections 2 and 4 on pp. 3 and 7, p. 8.

[First explicit horizon question · June 2021 revision, p. 8](<https://arxiv.org/pdf/2011.13034v2#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-555) · [All questions](../../../README.md)
