# Can sampled Retrace converge without commuting transition operators?

FRL-442 · Revision 1 · Open question · Posed 8 Jun 2016 · [FrontierRL](https://frontierrltheory.com/questions/frl-442.html)

Optimization › Stable off-policy control · Sampled finite MDPs · Almost-sure convergence

In off-policy multistep control, the original sampled Retrace proof requires two transition operators to asymptotically commute. Is the condition really needed for convergence?

## Formulation

In a finite episodic MDP with bounded rewards, discount γ in (0,1) and λ in [0,1], sample episode k under behavior μₖ. The target πₖ is increasingly greedy and tends to greediness relative to Qₖ, as in Theorem 3. Freeze Qₖ, μₖ and πₖ before the episode. Use the recursion cₜ=λ min(1,πₖ(Aₜ|Sₜ)/μₖ(Aₜ|Sₜ)) on sampled actions and eₜ(x)=γcₜeₜ₋₁(x)+1{(Sₜ,Aₜ)=x}, initially e₋₁=0. For a state-action pair x update Qₖ₊₁(x)=Qₖ(x)+αₖ(x)∑ₜ eₜ(x)δₜ^πₖ(Qₖ), with δ the expected-target-policy TD error and zero terminal bootstrap. Assume a uniform positive conditional lower bound on expected visits to each pair per episode, uniformly bounded conditional second moments of episode lengths, and predictable per-pair Robbins–Monro gains as detailed below.

$$
Q_k\overset{\mathrm{a.s.}}{\to} Q^*\quad(k\to\infty)
$$

Is almost-sure convergence guaranteed for every initial table if the asymptotic commutation hypothesis of Theorem 3 is removed? Increasing greediness means T^{πₖ₊₁}Qₖ₊₁≥T^{πₖ}Qₖ₊₁ componentwise. Greediness in the limit means max_s ||πₖ(·|s)−πₖ^g(·|s)||₁→0 for some greedy πₖ^g. Here P^{π∧μ} uses the coordinatewise minimum of the action probabilities. Gains are chosen before each episode, nonnegative, and for every pair x satisfy ∑ₖ αₖ(x)1{x visited in k}=∞ and ∑ₖ αₖ(x)^2 1{x visited in k} is finite almost surely. Conditional coverage, moments and predictable local gains make the standard regularity premises of the source explicit.

## What the evidence establishes

- **Munos et al. · Dec 2016** · [Theorem 3, p. 6](<https://papers.nips.cc/paper_files/paper/2016/file/c3992e9a68c5ae12bd18488bc579b30d-Paper.pdf#page=6>) — The original proof covers the every-visit trajectory update with asymptotic commutativity, which is guaranteed for some behavior policies assigning a state-independent mass to greedy actions.
- **Daley et al. · Jul 2023** · [Theorem 5.3 (discussion on p. 7), p. 5](<https://proceedings.mlr.press/v202/daley23a/daley23a.pdf#page=5>) — Later work removes pessimistic initialization and the increasingly greedy restriction for the exact expected-operator iteration. This result does not cover the stochastic iteration from sampled episodes.
- **Munos et al. · Dec 2016** · [Theorem 2, p. 5](<https://papers.nips.cc/paper_files/paper/2016/file/c3992e9a68c5ae12bd18488bc579b30d-Paper.pdf#page=5>) — The earlier expected-operator control result does not need commutativity but requires the stated initial inequality and target-policy conditions.

Convergence of the exact expected return operator or a method with new trace corrections does not settle convergence of the sampled episode update specified here.

## Source

Rémi Munos, Thomas Stepleton, Anna Harutyunyan, Marc G. Bellemare · [Safe and Efficient Off-Policy Reinforcement Learning](<https://papers.nips.cc/paper_files/paper/2016/file/c3992e9a68c5ae12bd18488bc579b30d-Paper.pdf#page=8>) · NeurIPS 2016 · Section 4.2, open questions (1), p. 8.

[Original formulation · June 2016 preprint, p. 8](<https://arxiv.org/pdf/1606.02647v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-442) · [All questions](../../../README.md)
