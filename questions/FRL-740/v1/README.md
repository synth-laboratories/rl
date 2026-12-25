# What is the tight polynomial-time approximability and sample complexity of the minimax Value-Polytope Representation Learning Problem (Adversarial Value Functions)?

FRL-740 · Revision 1 · Open question · Adapted from the formulation of 31 Jan 2019 · [FrontierRL](https://frontierrltheory.com/questions/frl-740.html)

Representation learning › Value-polytope minimax representation learning · Finite discounted MDPs under worst-case policy-value projection · Approximation ratio and auxiliary-task relaxation gap

Minimizing worst-case linear value projection error over all stationary policies reduces to extremal vertices called Adversarial Value Functions (AVFs), where computing even one AVF is NP-hard via set cover. Yet the polynomial-time approximability of the minimax subspace problem itself—and the worst-case approximation ratio of auxiliary-task relaxations—remain open.

## Formulation

For a finite discounted MDP M = (X, A, r, P, γ) with n = |X| states and value polytope V(M) = {V^π = (I − γ P^π)^(−1) r : π in P} ⊂ ℝ^n, define the d-dimensional minimax Representation Learning Problem OPT_RLP(d; M) = min_{Φ in ℝ^{n × d}} max_{V in V(M)} ‖(I − Π_Φ) V‖_2^2. Computing a single extremal vertex (AVF) maximizing δ^T V^π for a signed interest vector δ is NP-hard even for deterministic binary-reward MDPs with γ = 1/2.

$$
\mathrm{OPT}_{\mathrm{RLP}}(d;\mathcal{M}):=\min_{\mathrm{rank}(\Pi_{\Phi})=d}\max_{V\in\mathcal{V}(\mathcal{M})}\bigl\|(I-\Pi_{\Phi})V\bigr\|_2^2,\qquad \sup_{\mathcal{M}}\frac{L(\Phi_{\xi})}{\mathrm{OPT}_{\mathrm{RLP}}(d;\mathcal{M})}.
$$

Does OPT_RLP(d; M) admit a polynomial-time α-approximation algorithm with constant α = O(1) or O(log n) independent of (1 − γ)^(−1), or is it NP-hard to approximate within Ω(log n) or n^{Ω(1)}? Moreover, what is the tight worst-case minimax-to-expected approximation ratio of auxiliary-task PCA relaxations Φ_ξ (such as random cumulants or distributional value-improvement paths), and what is the unknown-MDP sample complexity?

## What the evidence establishes

- **Dadashi et al. · 31 Jan 2019** · [Section 3, Theorems 1–2, pp. 4–5, p. 4](<https://arxiv.org/pdf/1901.11524v1#page=4>) — Establishes the polytope and line-segment geometry of V(M), providing the structural foundation for extremal value functions without addressing subspace approximation complexity.
- **Bellemare et al. · 26 Jun 2019** · [Section 3, Equation (1), p. 3, Theorems 1–2, p. 4, and Appendix G, Proposition 2, p. 17, p. 4](<https://arxiv.org/pdf/1901.11530v2#page=4>) — Formulates the minimax Value-Polytope RLP, reduces it to Adversarial Value Functions, and proves single-AVF NP-hardness via set cover, leaving approximability of the minimax subspace open.
- **Dabney et al. · 4 Jan 2021** · [Section 5, pp. 6–7, p. 6](<https://arxiv.org/pdf/2006.02243v2#page=6>) — Connects RLP to the value-improvement path and observes that formally explaining the worst-case approximation quality of cumulant and distributional auxiliary tasks remains open.

NP-hardness of exact single-AVF maximization without inapproximability bounds for the minimax subspace, or empirical auxiliary-task comparisons without worst-case approximation ratios, do not resolve the problem.

## Source

Marc G. Bellemare, Will Dabney, Robert Dadashi, Adrien Ali Taiga, Pablo Samuel Castro, Nicolas Le Roux, Dale Schuurmans, Tor Lattimore, Clare Lyle · [A Geometric Perspective on Optimal Representations for Reinforcement Learning](<https://arxiv.org/pdf/1901.11530v2#page=4>) · arXiv 1901.11530v2 · Section 3, Equation (1), p. 3, Theorems 1–2, p. 4, and Appendix G, Proposition 2, p. 17.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-740) · [All questions](../../../README.md)
