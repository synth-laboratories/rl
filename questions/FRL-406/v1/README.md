# Does a diagonally dominant network have a unique equilibrium of local feedback gains?

FRL-406 · Revision 1 · Conjecture · Posed 15 May 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-406.html)

Optimization › Decentralized feedback learning · Continuous-time network · Equilibrium uniqueness

Each controller independently adjusts a gain using its own trajectory costs, but its cost changes with the other controllers’ gains. Does strong enough self-damping in the network guarantee a single equilibrium?

## Formulation

Consider a continuous-time network of n scalar state coordinates with x′=Ax+u. The real matrix A is symmetric and has −Aᵢᵢ strictly greater than ∑ⱼ≠ᵢ |Aᵢⱼ| for every row. Player i observes only x_i and chooses a fixed gain k_i ∈ [0,b_i], b_i strictly positive, with u_i=−k_i x_i. The initial state has i.i.d. coordinates and E[x(0)x(0)^T]=I. There is no ongoing process noise. Player i minimizes its expected integral from zero to infinity of x_i²+ρ_i u_i², with ρ_i≥0. This cost J_i equals (1+ρ_i k_i²)([diag(k)−A]⁻¹)ᵢᵢ/2.

$$
\left|\{k\in\prod_i[0,b_i]:\forall i,\ k_i\in\arg\min_{z\in[0,b_i]}J_i(z,k_{-i})\}\right|=1
$$

Does the displayed set of pure-strategy Nash equilibria always contain exactly one gain vector, for every positive integer n, admitted A, positive gain caps and nonnegative control penalties? The paper discusses positive definiteness of the symmetrized Jacobian of the cost gradients as a sufficient test. The conjecture asks for uniqueness of the equilibrium itself.

## What the evidence establishes

- **Jiang et al. · Jun 2023** · [Theorem 1, Lemma 1 and Lemma 2 (p. 5), p. 4](<https://proceedings.mlr.press/v211/jiang23a/jiang23a.pdf#page=4>) — A pure equilibrium exists for every symmetric negative-definite A. The cost formula and strict convexity in each player’s own gain are the ingredients of the existence proof.
- **Jiang et al. · Jun 2023** · [Proof following Conjecture 1, p. 7](<https://proceedings.mlr.press/v211/jiang23a/jiang23a.pdf#page=7>) — The authors verify the sufficient test based on the pseudogradient Jacobian for two players with both control-effort penalties zero. General n and nonzero penalties remain within the conjecture.
- **Dong & Cui · 13 Nov 2026** · [Theorem 1, p. 3](<https://arxiv.org/pdf/2609.30602v2#page=3>) — For a different discrete-time voltage regulator, a local trajectory of length 2T gives each gain derivative of a shared T-step objective exactly by self-convolution. That model has a single system-wide objective.
- **Jiang et al. · Jun 2023** · [Proposition 1, p. 8](<https://proceedings.mlr.press/v211/jiang23a/jiang23a.pdf#page=8>) — Each local expected cost determines its own gain derivative through an explicit identity. Section 4.1 proposes estimating that expected cost from batches of local trajectory measurements.

The equilibrium is among independent scalar gains on each player's own state coordinate. Removing the information restriction or allowing a controller to choose a time-varying gain changes the strategy space.

## Source

Yan Jiang, Wenqi Cui, Baosen Zhang, Jorge Cortés · [Equilibria of Fully Decentralized Learning in Networked Systems](<https://proceedings.mlr.press/v211/jiang23a/jiang23a.pdf#page=7>) · L4DC 2023 · Section 3.2, Conjecture 1, p. 7.

[Original formulation · May 2023 preprint, p. 7](<https://arxiv.org/pdf/2305.09002v1#page=7>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-406) · [All questions](../../../README.md)
