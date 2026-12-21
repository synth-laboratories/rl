# Can adaptive level sampling make the final policy nearly stationary?

FRL-220 · Revision 1 · Open question · Posed 27 May 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-220.html)

Optimization › Environment design · Adaptive level sampling · Last-iterate stationarity

A teacher adjusts how often the learner trains on each level, using low returns to identify where the learner struggles. Can the policy at a predetermined final update be approximately stationary for the resulting training objective?

## Formulation

Use a fixed buffer of N levels with bounded discounted returns and episode lengths. The stochastic policy πₓ has a smooth, Lipschitz probability map with every action probability bounded below. Start the teacher uniformly on the probability simplex with masses at least ξ, where ξ lies in (0,1/N]. Let Φ(x) be the maximum over these distributions of the weighted negative expected level return plus α times the teacher entropy, for fixed positive α. Run the simultaneous updates in Algorithm 1. The student estimates its gradient from independently sampled levels and fresh policy rollouts. The teacher estimates each level’s negative return from fresh rollout batches and uses projected ascent.

$$
\mathbb E\,\|\nabla\Phi(x_K)\|\le \varepsilon
$$

For every accuracy ε, can one choose the two fixed step sizes, batch sizes and a deterministic update budget K in advance to ensure this bound? This finite-budget expectation is an editorial reading of the authors’ last-iterate question, using their negative-return score and student stationarity metric.

## What the evidence establishes

- **Monette et al. · Aug 2025** · [Theorem 5.1, p. 8](<https://rlj.cs.umass.edu/2025/papers/RLJ_RLC_2025_238.pdf#page=8>) — For the entropy-regularized game with unbiased gradient estimates, the theorem bounds how long it takes to visit a policy with a small gradient of Φ.
- **Lin et al. · Jan 2025** · [Theorem 17 and Remark 18, p. 11](<https://jmlr.org/papers/volume26/22-0863/22-0863.pdf#page=11>) — Two-timescale stochastic gradient descent–ascent visits an approximately stationary student iterate in general smooth nonconvex–strongly concave games. Its guarantee selects an iterate from the run.
- **Zhang et al. · 12 Oct 2026** · [Section 5.1, Theorem 6, p. 24](<https://arxiv.org/pdf/2609.21747v2#page=24>) — A single-loop stochastic extragradient method achieves optimization stationarity for smooth nonconvex–strongly concave games. It evaluates the Moreau gradient at a randomly selected iterate.
- **Zheng et al. · 13 Jul 2026** · [Theorem 4.1, p. 9](<https://arxiv.org/pdf/2607.11056v1#page=9>) — Perturbed stochastic extragradient and optimistic updates yield a prescribed-final-iterate bound for smooth convex–concave games. The policy parameters here can enter nonconvexly.

A teacher that optimizes an estimated learning-progress score or replaces levels in the buffer changes the game.

## Source

Nathan Monette, Alistair Letcher, Michael Beukman, Matthew T. Jackson, Alexander Rutherford, Alexander D. Goldie, Jakob N. Foerster · [An Optimisation Framework for Unsupervised Environment Design](<https://rlj.cs.umass.edu/2025/papers/RLJ_RLC_2025_238.pdf#page=11>) · Reinforcement Learning Journal 2025 · Section 8, first paragraph, p. 11.

[Original formulation · May 2025 preprint, p. 11](<https://arxiv.org/pdf/2505.20659v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-220) · [All questions](../../../README.md)
