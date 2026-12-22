# Can adaptive level sampling make the final policy nearly stationary?

FRL-220 · Revision 2 · Open question · Posed 27 May 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-220.html)

Optimization › Environment design · Adaptive level sampling · Last-iterate stationarity

A teacher adjusts how often the learner trains on each level, using low returns to identify where the learner struggles. Can the policy at a predetermined final update be approximately stationary for the resulting training objective?

## Formulation

Fix N training levels and a horizon H. Each level has finite states, observations and actions, one initial law and bounded rewards. The student starts at x₀ in ℝᵈ. Its differentiable policy gives every action probability at least a fixed positive ζ for every observation and x. For each observation and action the probability and its gradient have uniform Euclidean Lipschitz bounds. The teacher starts uniform on the N levels and stays on the simplex with all masses at least ξ, where ξ lies in (0,1/N]. Let Jᵢ(x) be the expected discounted return on level i. Let Φ(x) be the maximum over allowed y of −∑ᵢ yᵢJᵢ(x) plus α times the Shannon entropy of y, for fixed positive α. Use the simultaneous Algorithm 1 updates. From the old pair (x,y), draw N bₓ independent level and trajectory pairs with level law y and policy πₓ. Ascend in x by the mean of the trajectory score estimates. Each estimate sums over times t the product of ∇ₓ log πₓ(aₜ|oₜ) and the reward-to-go from t, with discount powers measured from the start of the rollout. Independently, take bᵧ fresh rollouts of the same policy on each level. Ascend in y by the negative sample means of returns plus α times the entropy gradient, then project in Euclidean distance onto the truncated simplex. Use fresh randomness each update.

$$
\mathbb E\,\|\nabla\Phi(x_K)\|\le \varepsilon
$$

For every choice of public bounds and ε in (0,1), do there exist positive constant student and teacher step sizes, positive integers bₓ and bᵧ and a positive deterministic K, chosen using only those bounds and ε, such that the displayed guarantee holds for every compatible instance and initialization? The public inputs are N, H, d, the discount in (0,1), α, ξ, ζ, the space sizes, a bound on absolute rewards, the two Lipschitz bounds and an upper bound on Φ(x₀) minus its infimum. The expectation is over the training draws. The policy after exactly K updates must qualify. Monette and coauthors pose last-iterate convergence. Finite spaces, uniform finite budgets, the reward-to-go estimator and independent repetitions of their single-rollout batches specify this editorial version.

## What the evidence establishes

- **Monette et al. · Aug 2025** · [Theorem 5.1, p. 8](<https://rlj.cs.umass.edu/2025/papers/RLJ_RLC_2025_238.pdf#page=8>) — For the entropy-regularized game the authors give a best-iterate bound under their stochastic-gradient assumptions. Their Eq. (9) on p. 7 allows repeated rollouts within a sampled level. The present benchmark specifies independent level draws for each trajectory.
- **Lin et al. · Jan 2025** · [Theorem 17 and Remark 18, p. 11](<https://jmlr.org/papers/volume26/22-0863/22-0863.pdf#page=11>) — The proof on p. 33 bounds the time average of expected squared gradient norms for simultaneous stochastic descent and ascent with independent oracle samples. This supports a good deterministic index for each fixed instance. The bound alone does not select a common terminal index for the entire class.
- **Zhang et al. · 12 Oct 2026** · [Section 5.1, Theorem 6, p. 24](<https://arxiv.org/pdf/2609.21747v2#page=24>) — A single-loop stochastic extragradient method achieves optimization stationarity for smooth nonconvex–strongly concave games. It evaluates the Moreau gradient at a randomly selected iterate.
- **Zheng et al. · 13 Jul 2026** · [Theorem 4.1, p. 9](<https://arxiv.org/pdf/2607.11056v1#page=9>) — Perturbed stochastic extragradient and optimistic updates yield a prescribed-final-iterate bound for smooth convex–concave games. The policy parameters here can enter nonconvexly.
- **Drori & Shamir · 13 Jul 2020** · [Theorem 1, pp. 3–4, p. 3](<https://proceedings.mlr.press/v119/drori20a/drori20a.pdf#page=3>) — At each fixed finite budget Drori and Shamir rule out a uniformly good output for a broad class of continuous deterministic first-order methods on smooth nonconvex objectives, even in one noiseless dimension. Their oracle construction does not supply the bounded-reward, on-policy trajectory estimator specified here.

An average bound can certify a good index that depends on the unknown instance. A random stopping time, hindsight selection or a budget fitted to that instance would change the question. Repeating full level and trajectory draws differs from increasing the number of rollouts conditional on each sampled level. A moving level buffer or an estimated learning-progress score also changes the game.

## Source

Nathan Monette, Alistair Letcher, Michael Beukman, Matthew T. Jackson, Alexander Rutherford, Alexander D. Goldie, Jakob N. Foerster · [An Optimisation Framework for Unsupervised Environment Design](<https://rlj.cs.umass.edu/2025/papers/RLJ_RLC_2025_238.pdf#page=11>) · Reinforcement Learning Journal 2025 · Section 8, first paragraph, p. 11.

[Original formulation · May 2025 preprint, p. 11](<https://arxiv.org/pdf/2505.20659v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-220) · [All questions](../../../README.md)
