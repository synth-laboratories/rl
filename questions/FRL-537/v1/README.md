# Can a few tracking slots preserve the regret bound for delayed gradients?

FRL-537 · Revision 1 · Open question · Adapted from the formulation of 9 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-537.html)

Optimization › Online learning · Delayed first-order convex optimization · Expected static regret

Delayed gradient descent can tolerate long delays when their total is small. How many pending gradients must a learner keep eligible for delivery to retain that guarantee?

## Formulation

Let K be a supplied nonempty compact convex domain in Euclidean space with diameter at most D. An oblivious adversary fixes T differentiable convex losses fₜ with gradient norms at most G and integer delays 0 ≤ dₜ ≤ T−t. The learner is given T, D, G and the sum d_tot of all delays. In round t it plays xₜ in K, may permanently discard any tracked indices, and may add t if a tracking slot is available. At most C indices may be tracked at any moment. Admissions precede all arrivals at the end of the round. For each s with s+dₛ=t the environment sends the index s and sends the gradient ∇fₛ(xₛ) only if s is still tracked. An arriving tracked index then leaves the tracking set. The learner sees the empty acknowledgment for every other arrival. Its only information about individual delays comes from arrivals.

$$
\mathbb E\!\left[\sum_{t=1}^T f_t(x_t)-\min_{x\in K}\sum_{t=1}^T f_t(x)\right]\le A GD\sqrt{T+d_{\rm tot}}.
$$

Do universal constants C and A and a learner obeying the hard capacity C yield the displayed expected regret for all dimensions, domains, horizons, convex loss sequences and delay arrays? The expectation is over the learner’s randomness. The target allows advance knowledge of the total delay and uses the paper’s semi-clairvoyant, preemptive gradient protocol.

## What the evidence establishes

- **Ryabchenko et al. · 9 Nov 2026** · [Theorem 5.1 and Small capacities, p. 9](<https://arxiv.org/pdf/2606.11711v2#page=9>) — The expected bound is available at C ≥ ln T+1. Two slots suffice when a common delay is known.
- **Qiu et al. · 20 Oct 2026** · [Theorem 4.2 and Assumption 1 on p. 3, p. 8](<https://arxiv.org/pdf/2610.28058v1#page=8>) — Without a capacity limit, the curvature-adaptive bound for convex losses includes GD√((T+d_tot) log log T) and an additive GD σ_max log log T. Here σ_max counts peak outstanding feedback.
- **Ryabchenko et al. · 26 Jun 2025** · [Theorem 3.2 and Section 6, p. 15, p. 9](<https://arxiv.org/pdf/2503.19856v2#page=9>) — For a known common delay, constant capacity is sufficient for the finite expert problem with a full loss vector for each tracked round. The information and action spaces differ from the gradient problem.
- **Xiang et al. · 17 Aug 2026** · [Theorem 10 and Theorem 6 on p. 6, p. 8](<https://arxiv.org/pdf/2608.16216v1#page=8>) — Hard capacity can worsen a continuous one-point lower bound. A separate one-point algorithm improves delay dependence at logarithmic capacity. Both use scalar function values.

Capacity applies pathwise to pending indices. The learner can track the current round and abandon prior indices, and an abandoned index can supply only its acknowledgment.

## Source

Alexander Ryabchenko, Idan Attias, Daniel M. Roy · [Capacity-Constrained Online Convex Optimization with Delayed Feedback](<https://arxiv.org/pdf/2606.11711v2#page=9>) · arXiv 2606.11711v2 · Section 5, Small capacities, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-537) · [All questions](../../../README.md)
