# What are the exact breakdown point and tight finite-sample minimax error for Byzantine-robust distributed RL under heterogeneous MDPs?

FRL-688 · Revision 1 · Open question · Adapted from the formulation of 1 Jun 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-688.html)

Optimization › Byzantine-robust RL · Heterogeneous distributed MDPs · Breakdown point and minimax error

In static heterogeneous distributed optimization, the exact Byzantine breakdown point is 1/(2 + B^2), and in homogeneous distributed RL asymptotic resilience and polynomial-gap finite-sample bounds are known. When omniscient Byzantine agents coexist with heterogeneous MDPs and sequential state visitation, the exact breakdown point and finite-sample minimax rate remain open.

## Formulation

In a distributed RL system of M agents, an unknown subset B of size f = α M are omniscient colluding Byzantine adversaries sending arbitrary corrupted trajectories, Bellman residuals, or value estimates. The remaining M − f honest agents interact with H-horizon tabular (or linear) MDPs M_m = (S, A, P^{(m)}, r^{(m)}, H) satisfying bounded inter-agent transition heterogeneity ε_P (or Bellman (G, B)-dissimilarity) over K episodes per agent. Let α^* be the supremum corruption fraction permitting suboptimality O(poly(H) ε_P) as K → ∞, and let E^*(M, f, K, S, A, H, ε_P) be the finite-sample minimax suboptimality.

$$
\alpha^*(\varepsilon_P,H,S,A)\ \text{vs.}\ \frac{1}{2+B^2},\qquad \mathcal{E}^*(M,\alpha M,K,S,A,H,\varepsilon_P)=\Theta(\alpha H)\ \text{vs.}\ \Theta(\sqrt{\alpha}H).
$$

First, determine the exact Byzantine breakdown point α^* as a function of MDP transition and Bellman heterogeneity parameters, and establish whether adaptive state-visitation shift strictly lowers α^* below the static optimization breakdown point 1/(2 + B^2). Second, for α strictly below α^*, determine the tight finite-sample minimax suboptimality and regret in (α, H, S, A, M, K, ε_P), including whether the irreducible corruption term scales linearly as Θ(α H) or as Θ(√α H).

## What the evidence establishes

- **Chen et al. · 1 Jun 2022** · [Section 3, Theorem 3.2, p. 4, Section 5, Theorem 5.2, p. 6, and Section 6, p. 10, p. 10](<https://arxiv.org/pdf/2206.00165v1#page=10>) — Proposes Byzantine-robust online and offline distributed RL algorithms in homogeneous tabular MDPs via WEIGHTED-CLIQUE and explicitly leaves tight information-theoretic lower bounds open.
- **Allouah et al. · 24 Sept 2023** · [Section 4, Theorem 1, p. 5, and Section 5, Theorem 2, pp. 8–9, p. 8](<https://arxiv.org/pdf/2309.13591v1#page=8>) — Establishes the exact breakdown point f/n strictly below 1/(2 + B^2) and matching error bounds for Byzantine-robust static distributed optimization under (G, B)-gradient dissimilarity.
- **Zhu et al. · 11 Oct 2023** · [Section IV, Theorems 1–5, pp. 8–9, p. 9](<https://arxiv.org/pdf/2310.07320v1#page=9>) — Analyzes Byzantine-resilient decentralized multi-armed bandits over graphs, showing network outperformance under local neighborhood corruption redundancy.
- **Lee & Panagou · 3 Apr 2026** · [Section IV, Theorem 1, p. 6, and Section VI, Conclusion, p. 8, p. 6](<https://arxiv.org/pdf/2604.02791v1#page=6>) — Proves almost-sure asymptotic convergence to optimal Q-values in homogeneous decentralized MARL using two-hop graph redundancy, without finite-sample minimax rates or MDP heterogeneity.

Static i.i.d. optimization breakdown points, homogeneous-MDP Byzantine RL bounds (ε_P = 0), and asymptotic convergence guarantees without finite-sample minimax rates do not resolve heterogeneous Byzantine RL.

## Source

Yiding Chen, Xuezhou Zhang, Kaiqing Zhang, Mengdi Wang, Xiaojin Zhu · [Byzantine-Robust Online and Offline Distributed Reinforcement Learning](<https://arxiv.org/pdf/2206.00165v1#page=10>) · arXiv 2206.00165v1 · Section 3, Theorem 3.2, p. 4, and Section 6, Conclusion, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-688) · [All questions](../../../README.md)
