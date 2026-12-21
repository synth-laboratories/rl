# When does signed trajectory regret preserve the free-energy law?

FRL-116 · Revision 1 · Open question · Posed 12 Jan 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-116.html)

Learning theory › Geometry of policy regret · Stochastic trajectories · Local Gibbs free energy

A Gibbs distribution over policies uses both observed returns and the geometry of nearly optimal policies. Some trajectories can beat the optimal expected return. When does the logarithmic complexity term still describe this distribution?

## Formulation

Take a finite-horizon finite MDP with a fixed start law and stochastic transitions. For a trajectory τ, let R(τ) sum the discounted expected reward at each visited state-action pair. The compact analytic policy family with trajectory laws q_w contains an optimal policy. Define g(τ)=V*(s₀)−R(τ) and G(w)=E_qw[g]. Assume g is negative on some reachable trajectory. For each i draw τᵢ independently under a fixed sequence of behavior laws bᵢ that converge to a full-support law and are uniformly positive on reachable trajectories. Let Gₙ(w) average the exact ratios q_w(τᵢ)/bᵢ(τᵢ) times g(τᵢ). At a global minimizer w₀ take a small neighborhood U and a positive analytic prior ϕ. Set Fₙ(U)=−log∫_U exp(−nGₙ(w))ϕ(w)dw.

$$
F_n(U)-nG_n(w_0)=\lambda_U\log n+o_{\mathbb P}(\log n)
$$

Which conditions on the MDP and policy family preserve this expansion, and under which conditions does it fail? Here λ_U is the leading power in the small sublevel-set volume of G−G(w₀) within U. The benchmark uses inverse temperature one and full observability. The population loss is assumed to vary on U so its local volume exponent describes a genuine concentration problem.

## What the evidence establishes

- **Elliott et al. · 6 Nov 2026** · [Equation (7), following Theorem 4.3 on p. 8, p. 9](<https://arxiv.org/pdf/2601.07524v3#page=9>) — The expansion holds when reachable trajectories have nonnegative regret and the local relative second moment condition holds.
- **Elliott et al. · 6 Nov 2026** · [Proposition D.46 and Theorem D.47, p. 41](<https://arxiv.org/pdf/2601.07524v3#page=41>) — The local second moment condition yields a normal form for fluctuations of the importance-weighted regret. The same paper’s full free-energy theorem assumes the trajectory-sign condition.
- **Elliott et al. · 6 Nov 2026** · [Section 5.1, item 2, p. 23](<https://arxiv.org/pdf/2605.08007v2#page=23>) — The follow-up applies the geometry to policy interpretability and explicitly leaves environments that violate the trajectory-sign condition outside its theoretical coverage.
- **Nagayasu & Watanabe · 15 Dec 2020** · [Section 4, Equation (20), p. 5](<https://arxiv.org/pdf/2012.08338v1#page=5>) — Distinct optimal distributions can yield a square-root sample-size correction to expected free energy for ordinary independent likelihood observations.

The regret uses expected stage rewards along each realized state-action path, and the likelihood ratios refer to the logging laws used to generate those paths.

## Source

Chris Elliott, Einar Urdshals, David Quarel, Matthew Farrugia-Roberts, Daniel Murfet · [Stagewise Reinforcement Learning and the Geometry of the Regret Landscape](<https://arxiv.org/pdf/2601.07524v3#page=19>) · arXiv 2601.07524v3 · Section 7.3.2, Fundamental Conditions and Stochastic Transitions, p. 19.

[Original formulation · January 2026 preprint, p. 24](<https://arxiv.org/pdf/2601.07524v1#page=24>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-116) · [All questions](../../../README.md)
