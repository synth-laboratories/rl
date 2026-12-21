# How does mixing time limit linear TD learning?

FRL-172 · Revision 1 · Open question · Posed 23 Jun 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-172.html)

Learning theory › Temporal difference learning · Linear Markov prediction · Finite-time value error

A single stepsize schedule gives high-probability fast and robust rates for linear TD on one trajectory. The remaining question is how much those finite-time rates must deteriorate as the data mix more slowly or rewards are discounted less.

## Formulation

Evaluate a fixed policy in a finite Markov reward process with an irreducible, aperiodic state chain, bounded features and bounded transition rewards, discount γ in (0,1) and full-column-rank feature matrix Φ. Let D be the stationary-distribution matrix, λ_min the smallest eigenvalue of ΦᵀDΦ, and τ_mix the total-variation mixing time. From a single trajectory with any initial state law, plain TD(0) uses every transition without projection. Its stepsizes may use a mixing-time bound and the confidence level without knowing λ_min. Let θ̄_T be the stepsize-weighted average of the first T preupdate iterates and Φθ* the projected Bellman solution. Measure their squared stationary value error.

$$
\Pr\!\left(\forall T\ge1:\|\Phi(\bar\theta_T-\theta^*)\|_D^2\le R(T,\delta,\tau_{\rm mix},1-\gamma,\lambda_{\min})\right)\ge1-\delta
$$

What is the sharp joint dependence on mixing time and the discount gap? The display keeps the simultaneous confidence guarantee of the authors’ benchmark. Feature, reward and initialization scales are suppressed, including the scale of the TD solution itself, which can vary with γ.

## What the evidence establishes

- **Lee & Orabona · 29 Jun 2026** · [Theorem 7 and stepsize (15), with discussion on pp. 12–14, p. 10](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/lee26d/lee26d.pdf#page=10>) — With every transition and no curvature input, one schedule gives both robust and fast high-probability bounds. The squared value-error fast term scales as τ_mix² divided by (1−γ)² λ_min T, up to logs and scale factors.
- **Samsonov et al. · Jun 2024** · [Algorithm 2 and Theorem 6, p. 13](<https://proceedings.mlr.press/v247/samsonov24a/samsonov24a.pdf#page=13>) — The leading squared value-error term depends linearly on the mixing time. This TD algorithm achieves that by using only one transition from each block.
- **Peng · 9 Oct 2026** · [Theorem 3.1 and Corollary 3.2, p. 8](<https://arxiv.org/pdf/2609.38880v2#page=8>) — For tabular TD, the last-iterate sup-norm bound has an additive mixing term in its sample requirement. The tabular argument does not cover arbitrary linear features.
- **Li et al. · 2 May 2024** · [Theorem 2, p. 7](<https://arxiv.org/pdf/2305.19001v2#page=7>) — A minimax lower bound gives a necessary dependence on discount, feature leverage and value scale for independent stationary transitions. It supplies no mixing-time lower bound for trajectory observations.

Data thinning, external curvature estimates and tabular-only proofs change the update or problem class.

## Source

Wei-Cheng Lee, Francesco Orabona · [A Single Stepsize Suffices for Unprojected Linear TD(0): Simultaneous Robust and Fast Rates via Polyak–Ruppert Averaging](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/lee26d/lee26d.pdf#page=14>) · COLT 2026 · Section 5, final paragraph, p. 14.

[Original mixing and discount question · June 2026 preprint, p. 14](<https://arxiv.org/pdf/2606.24981v1#page=14>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-172) · [All questions](../../../README.md)
