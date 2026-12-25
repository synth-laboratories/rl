# How does approximate (G, ε_R, ε_P)-symmetry breaking bound optimal-policy equivariance error and the minimax sample-complexity trade-off in structured MDPs?

FRL-770 · Revision 1 · Open question · Adapted from the formulation of 6 Nov 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-770.html)

Representation learning › Policy equivariance and sample complexity under approximate MDP symmetry breaking · Discounted (G, ε_R, ε_P)-invariant MDPs with weakly broken group symmetries · Optimal-policy equivariance error TV(π*(g s), g · π*(s)) and quotient-to-full minimax rate

In approximately (G, ε_R, ε_P)-invariant MDPs, optimal action values are approximately invariant up to (ε_R + γ ρ_F(V*) ε_P)/(1 − γ), while exact group equivariance reduces sample complexity by the quotient factor |S/G| at the cost of irreducible bias when symmetries are broken. Tight bounds on optimal-policy equivariance deviation and the minimax sample-complexity frontier interpolating between exact and broken symmetry remain open.

## Formulation

Let a symmetry group G act on state and action spaces S, A of a discounted MDP M = (S, A, P, R, γ). M is (G, ε_R, ε_P)-invariant if |R(g s, g a) − R(s, a)| ≤ ε_R and d_F(P(g s' | g s, g a), P(s' | s, a)) ≤ ε_P for all g in G, s in S, a in A, where d_F is an integral probability metric with Minkowski functional ρ_F. Approximate invariance yields |Q*(s, a) − Q*(g s, g a)| ≤ (ε_R + γ ρ_F(V*) ε_P)/(1 − γ), which does not directly control TV(π*(g s), g · π*(s)) near action ties or quantify the statistical trade-off between quotient complexity |S/G| and full-space complexity |S|.

$$
|Q^*(s,a)-Q^*(gs,ga)|\le\frac{\varepsilon_R+\gamma\rho_{\mathcal{F}}(V^*)\varepsilon_P}{1-\gamma}\;\not\!\implies\;\mathrm{TV}(\pi^*(gs),g\cdot\pi^*(s))\le f(\varepsilon_R,\varepsilon_P,\Delta,\gamma).
$$

First, derive tight upper and lower bounds on optimal-policy equivariance error between π*(s) and π*(g s) under (G, ε_R, ε_P)-symmetry breaking and characterize when approximately equivariant policies strictly dominate both exact equivariance and unstructured learners. Second, determine the minimax sample-complexity trade-off interpolating between O(|S/G|) and O(|S|) as a function of (ε_R, ε_P), including when the approximate symmetry group or homomorphism must be discovered from data.

## What the evidence establishes

- **Park et al. · 22 Apr 2025** · [Definition 4 and Theorem 1, p. 4, and Section 6, p. 9, p. 9](<https://arxiv.org/pdf/2411.04225v2#page=9>) — Formalizes (G, ε_R, ε_P)-invariant MDPs, proves approximate Q*-invariance, and explicitly leaves optimal-policy equivariance bounds, symmetry-breaking characterization, and unknown-group discovery open.
- **Mazouz et al. · 29 Sept 2026** · [Theorems 1–3 and Section 6, pp. 8–9, p. 9](<https://arxiv.org/pdf/2609.36421v1#page=9>) — Establishes tight discrete and continuous quotient covering-number sample complexity bounds for exact equivariant RL while leaving broken symmetries and equivariant world models open.
- **Rezaei-Shoshtari et al. · 15 Sept 2022** · [Section 4, p. 4, p. 4](<https://arxiv.org/pdf/2209.07364v1#page=4>) — Proves a continuous homomorphic policy gradient theorem while leaving automated data-driven discovery of approximate MDP homomorphisms open.

Exact-symmetry results (ε_R = ε_P = 0), Q*-invariance bounds that do not control argmax policy flips near action ties, or empirical evaluations of relaxed equivariant architectures without minimax sample-complexity curves do not settle these questions.

## Source

Jung Yeon Park, Sujay Bhatt, Sihan Zeng, Lawson L. S. Wong, Alec Koppel, Sumitra Ganesh, Robin Walters · [Approximate Equivariance in Reinforcement Learning](<https://arxiv.org/pdf/2411.04225v2#page=9>) · AISTATS 2025 · arXiv 2411.04225v2 · Section 4.1, Definition 4 and Theorem 1, p. 4, and Section 6, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-770) · [All questions](../../../README.md)
