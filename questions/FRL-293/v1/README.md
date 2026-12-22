# Can block policy updates learn from one loss per episode with high probability?

FRL-293 · Revision 1 · Open question · Posed 17 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-293.html)

Learning theory › Aggregate feedback · Adversarial linear MDP · High-probability regret

An efficient linear-bandit method learns from episode totals with a square-root regret rate in expectation. Can a method that accumulates observations in local blocks and directly updates the policy obtain a high-probability guarantee at the same episode rate?

## Formulation

An episodic linear Markov decision process has H disjoint standard Borel state layers, a fixed start and A finite actions. Known measurable features φ(s,a) in ℝᵈ have Euclidean norm at most one. At each layer h before H, the unknown transition kernel is φ(s,a)ᵀψₕ(ds′), where the vector of coordinatewise total variations has Euclidean norm at most √d. Episode k has losses φ(s,a)ᵀζₖ,ₕ in [0,1] with ‖ζₖ,ₕ‖₂≤√d. Transition measures are fixed and an oblivious adversary fixes all loss coefficients before play. The learner observes each state-action trajectory and its total loss. At any observed state it can evaluate the features for all actions. Regret R_K sums the expected losses of deployed Markov policies minus those of the best fixed Markov policy over K episodes.

$$
\Pr\!\left[R_K\le\widetilde O(\operatorname{poly}(d,H)\sqrt K)\right]\ge1-\delta
$$

For every δ in (0,1), can block policy optimization give the displayed high-probability regret bound with a polynomial independent of state count? As an operational interpretation of Algorithm 2, feature regions at each layer are chosen from past data. For each region, episodes are processed in disjoint blocks. A region estimate contributes to policy scores only after its block ends. The estimator and block lengths may be chosen, and policies are evaluated at observed states using the scores. The explicit computational conventions are unit-cost feature evaluation and real arithmetic, with time polynomial in d,H,A,K and log(1/δ). The regret bound permits logarithmic confidence dependence.

## What the evidence establishes

- **Liu et al. · 22 Oct 2026** · [Theorem 2.1, p. 3](<https://arxiv.org/pdf/2610.30801v1#page=3>) — A polynomial-time reduction to linear bandits gets expected regret of order d⁵H^(9/2)√K up to logarithms using only the trajectory and aggregate loss.
- **Levy et al. · 17 Dec 2026** · [Theorems 6.1–6.2, p. 8](<https://arxiv.org/pdf/2611.36067v2#page=8>) — Block policy optimization attains a high-probability square-root episode bound for tabular aggregate feedback. It also attains a high-probability square-root episode bound for linear models with individual losses observed at each visited state-action pair.
- **Levy et al. · 17 Dec 2026** · [Proposition I.13, p. 63](<https://arxiv.org/pdf/2611.36067v2#page=63>) — In a small linear model, the expected loss incurred before a state is reached can fall outside the feature span. Layerwise least squares on episode totals then reverses an action gap even in the population limit with well-conditioned features.

Observing each visited loss separately permits the linear block estimator analyzed in Theorem 6.2. The target uses episode totals and allows changes to the estimator and the blocks.

## Source

Orin Levy, Aviv Rosenberg, Alon Cohen, Yishay Mansour · [Improved Regret in Adversarial MDPs via Model-Free Self-Normalized Policy Optimization](<https://arxiv.org/pdf/2611.36067v2#page=8>) · arXiv 2611.36067v2 · Section 7, Open problems, with Definition I.1 and Algorithm 2 on pp. 52–53, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-293) · [All questions](../../../README.md)
