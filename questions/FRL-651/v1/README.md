# Does an input-queued switch admit O(n/(1−ρ)) total queue-size scaling uniformly across all large-system heavy-traffic regimes?

FRL-651 · Revision 1 · Conjecture · Adapted from the formulation of 21 Oct 2011 · [FrontierRL](https://frontierrltheory.com/questions/frl-651.html)

Markov chains › Switched queueing networks · Large-system heavy-traffic switch · Steady-state queue scaling

The Shah–Tsitsiklis–Zhong conjecture posits that optimal total queue length in an n×n input-queued switch scales as Θ(n/(1−ρ)) up to logarithms across all system sizes n and loads ρ. October 2026 recursive k-batching drove the exponent of 1/(1−ρ) arbitrarily close to 1, yet exact exponent 1 uniformly over (n, ρ), general traffic, and MaxWeight remains open.

## Formulation

Consider a discrete-time n×n input-queued crossbar switch with n² queues Q_{ij}(t) in Z_{≥ 0}. Independent arrivals A_{ij}(t) have rate matrix Λ = (λ_{ij}) with bounded variances O(λ_{ij}) satisfying doubly substochastic load constraints max_i ∑_j λ_{ij} ≤ ρ and max_j ∑_i λ_{ij} ≤ ρ for ρ in (0, 1). Each slot, a policy selects a permutation matrix S(t) in P_n and updates Q_{ij}(t+1) = max(Q_{ij}(t) − S_{ij}(t), 0) + A_{ij}(t).

$$
\mathbb{E}\!\left[\sum_{i,j=1}^{n} Q_{ij}(\infty)\right] = \widetilde{\Theta}\!\left(\frac{n}{1 - \rho}\right)\qquad \text{uniformly over all } n \ge 1,\ \rho \in (0, 1).
$$

Does there exist a scheduling policy (and in particular does the canonical MaxWeight matching policy) achieve Õ(n/(1−ρ)) expected total steady-state queue length uniformly across all pairs (n, ρ) in N × (0, 1) and all doubly substochastic arrival matrices Λ, hitting exact exponent 1 on 1/(1−ρ)?

## What the evidence establishes

- **Shah et al. · 21 Oct 2011** · [Section 1, pp. 1–2, and Section 5, p. 26, p. 2](<https://arxiv.org/pdf/1110.4697v1#page=2>) — Recalls the Shah–Tsitsiklis–Zhong conjecture of O(n/(1−ρ)) queue scaling and proves optimal scaling in restricted switched-network regimes.
- **Maguluri & Srikant · 19 Mar 2015** · [Sections 1–3, pp. 1–2 and 9, and Conclusion, p. 20, p. 9](<https://arxiv.org/pdf/1503.05872v1#page=9>) — Proves MaxWeight achieves Θ(n/(1−ρ)) queue scaling in the traditional fixed-n heavy-traffic limit under uniform traffic, leaving uniform large-n scaling and general traffic open.
- **Ameen & Wang · 27 Oct 2026** · [Section 1, pp. 1–4, and Section 3.1, p. 7, p. 4](<https://arxiv.org/pdf/2610.37521v1#page=4>) — Designs recursive k-level batching achieving O(n log(max(n, 1/(1−ρ))) / (1−ρ)^(2^k/(2^k−1))) under uniform traffic, approaching but not yet reaching exact exponent 1.

Fixed-n heavy-traffic limits (ρ → 1 with n fixed) are settled for MaxWeight by Maguluri and Srikant but carry O(n²) pre-limit additive error. Recursive k-batching hits exponent 2^k/(2^k − 1) strictly above 1 for every finite k.

## Source

Devavrat Shah, Neil S. Walton, Yuan Zhong · [Optimal queue-size scaling in switched networks](<https://arxiv.org/pdf/1110.4697v1#page=2>) · arXiv 1110.4697v1 · Section 1, p. 2, and Section 5, p. 26.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-651) · [All questions](../../../README.md)
