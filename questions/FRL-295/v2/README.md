# Can linear coverage inequalities characterize safety under KL-regularized planning?

FRL-295 · Revision 2 · Preprint claim · Posed 4 Mar 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-295.html)

Learning theory › Reward model coverage · Discounted MDP · Worst-case normalized regret

A learned reward can predict its training distribution accurately while optimization discovers poorly covered, undesirable policies. Can a finite system of coverage inequalities identify exactly when a KL penalty prevents this failure?

## Formulation

Fix a finite Markov decision process with reachable states, initial law μ, discount γ in (0,1), and true state-action reward R. For stationary randomized policies π write J_R(π)=E_μ[Σ_{t≥0} γᵗR(s_t,a_t)] and assume its range across policies is positive. Fix a positive λ, L in (0,1), and a reference policy positive on all actions. Let ω(π) be the Kullback–Leibler (KL) divergence from the normalized discounted occupancy of π to that of the reference. Write range(R)=max R−min R. For positive ε, a state-action distribution D is safe if every real reward table R̂ with E_D|R̂−R| ≤ ε range(R) has the following property. Every maximizer π̂ of J_R̂(π)−λω(π) has normalized true regret (max_π J_R(π)−J_R(π̂))/(max_π J_R(π)−min_π J_R(π)) strictly below L.

$$
D\in\mathrm{safe}(R,\epsilon,L,\lambda,\omega)\iff MD>\epsilon\,\mathrm{range}(R)\,\mathbf{1}
$$

For every such environment, λ, L and reference policy, does a matrix M with finitely many rows and nonnegative entries exist so that the displayed coordinatewise strict inequalities characterize safety for every positive ε and every data distribution D? This is an editorial specialization of the requested regularized extension, using the occupancy penalty of Corollary C.40 and the nonnegative matrix form of the unregularized theorem.

## What the evidence establishes

- **Fluri et al. · Jul 2025** · [Theorem 3.5, p. 6](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/fluri25a/fluri25a.pdf#page=6>) — For unregularized optimization, the authors establish the same finite linear characterization with a single M independent of the error tolerance and data distribution.
- **Fluri et al. · Jul 2025** · [Proposition 4.1, p. 7](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/fluri25a/fluri25a.pdf#page=7>) — For any continuous nonnegative regularization with a minimizing reference policy, a full-support data distribution is safe for sufficiently small error at that reference’s regret threshold, if the reference is suboptimal for the true regularized objective.
- **Fluri et al. · Jul 2025** · [Theorem 4.2 and Corollary C.40 (p. 59), p. 7](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/fluri25a/fluri25a.pdf#page=7>) — A sufficient condition for unsafety uses low mass on a deterministic worst-return policy’s support. The KL-specific corollary considers data drawn from the reference occupancy and bounds the imbalance of those probabilities.
- **Schlaginhaufen & Kamgarpour · Jul 2023** · [Theorem 4.5, p. 5](<https://proceedings.mlr.press/v202/schlaginhaufen23a/schlaginhaufen23a.pdf#page=5>) — For convex occupancy regularization, the rewards making a prescribed occupancy optimal are characterized by a regularizer subgradient plus the normal cone of the feasible polytope. This describes individual optima and leaves the shape of the safety region in data-distribution space undetermined.
- **AI research agent · 9 Oct 2026** · [Section 2.5, equations (22)–(24)](<https://github.com/10m-u/open-problems-catalog/blob/ca8d4d44ba3db527f19f28928c240168f545ecfe/solutions/packet-2026-10-05/bks_research_results.md#25-entropy-yields-a-genuinely-curved-safety-boundary>) — No. An AI-generated report claims that with one state, three actions and a uniform reference, the boundary of the safe region curves even at a fixed error tolerance. If correct, this rules out a finite list of linear tests for this KL penalty. Other regularizers remain a separate question.

The result concerns exact population reward error and exact regularized policy optimization under a fixed reference. Data from the reference policy are only one possible distribution.

## Source

Lukas Fluri, Leon Lang, Alessandro Abate, Patrick Forré, David Krueger, Joar Skalse · [The Perils of Optimizing Learned Reward Functions: Low Training Error Does Not Guarantee Low Regret](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/fluri25a/fluri25a.pdf#page=39>) · ICML 2025 · Appendix C.3.5, extending Theorem 3.5 to regularized optimization, p. 39.

[Earliest dated arXiv formulation verified · March 2025, p. 38](<https://arxiv.org/pdf/2406.15753v2#page=38>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-295) · [All questions](../../../README.md)
