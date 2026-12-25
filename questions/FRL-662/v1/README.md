# What is the exact scale-adaptive regret frontier for multi-scale adversarial bandits and countably infinite multi-scale experts?

FRL-662 · Revision 1 · Open question · Adapted from the formulation of 26 May 2017 · [FrontierRL](https://frontierrltheory.com/questions/frl-662.html)

Exploration › Multi-scale online learning · Heterogeneous-range bandits · Scale-adaptive regret frontier

In full-information multi-scale experts with action-specific loss ranges [−c_i, c_i], multi-scale mirror descent achieves regret O(c_i √(T log(1/π_i))) scaling only with comparator i's own range. Under bandit feedback or countably infinite unbounded scales, current bounds leak penalties from much larger arms. What is the exact scale-adaptive frontier?

## Formulation

Consider multi-scale online learning over T rounds with K arms (or countably many arms i in N with prior π in Δ(N)), where arm i has known loss scale c_i greater than 0 (possibly spanning orders of magnitude). At round t, an oblivious adversary chooses losses ℓ_t(i) in [−c_i, c_i] (or nonnegative [0, c_i]). The learner picks arm I_t and seeks regret R_T(i) = E[∑_{t=1}^T (ℓ_t(I_t) − ℓ_t(i))] scaling with comparator i's own scale c_i rather than max_j c_j.

$$
R_T(i) \le \widetilde{O}\bigl(c_i \sqrt{K T}\bigr)\ \text{(bandit)}\quad \text{vs.}\quad \Omega\!\left(\sqrt{c_i\, T \sum_{j=1}^{K} c_j}\right),\qquad R_T(k) \le O\!\left(c_k\sqrt{T\log(1/\pi_k)}\right)\ (k\in\mathbb{N}).
$$

Under bandit feedback with nonnegative (or signed) multi-scale losses, characterize the exact simultaneous minimax regret frontier R_T(i) across all arms i in [K]—deciding whether an anytime bandit algorithm can avoid coupling R_T(i) to larger scales c_j—and determine whether full-information countably infinite experts with sup_k c_k = ∞ admit O(c_k √(T log(1/π_k))) regret.

## What the evidence establishes

- **Bubeck et al. · 26 May 2017** · [Section 1, p. 3, p. 3](<https://arxiv.org/pdf/1705.09700v1#page=3>) — Establishes optimal O(c_i √(T log(1/π_i))) regret for finite full-information multi-scale experts and highlights gaps in posted-pricing bandit regret scaling.
- **Bubeck et al. · 26 May 2017** · [Section 2.2, pp. 8–9, p. 8](<https://arxiv.org/pdf/1705.09700v1#page=8>) — Derives multi-scale bandit bounds that couple small-scale comparator regret to larger arm scales and leaves tight bandit posted-pricing and infinite-scale rates open.

Finite full-information multi-scale experts with known horizon T are already solved at O(c_i √(T log(1/π_i))). Uniform-scale adversarial bandits (c_1 = … = c_K) reduce to standard EXP3 and Tsallis-INF.

## Source

Sébastien Bubeck, Nikhil R. Devanur, Zhiyi Huang, Rad Niazadeh · [Multi-scale Online Learning and its Applications to Online Auctions](<https://arxiv.org/pdf/1705.09700v1#page=8>) · arXiv 1705.09700v1 · Section 1, p. 3, and Section 2.2, pp. 8–9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-662) · [All questions](../../../README.md)
