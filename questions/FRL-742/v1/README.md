# Given a valid finite-rank Observable Operator Model or linear PSR, what is the sharp finite-state HMM/POMDP approximation error and complexity of finding an ε-close stochastic realization?

FRL-742 · Revision 1 · Open question · Adapted from the formulation of Jan 2015 · [FrontierRL](https://frontierrltheory.com/questions/frl-742.html)

Partial observability › Approximate HMM/POMDP realization of OOMs and PSRs · Valid rank-d Observable Operator Models and linear PSRs · State-count blow-up N*(ε) and approximation complexity

Finite-rank Observable Operator Models (OOMs) and linear PSRs strictly generalize finite-state HMMs and POMDPs, with nonnegative rank sometimes infinite or exponentially larger than linear rank. Both the sharp state-complexity blow-up N*(ε; M, H) for ε-approximating a rank-d OOM/PSR by an N-state HMM/POMDP and the computational complexity of finding a closest HMM remain open.

## Formulation

Let M = (σ, {τ_z}_{z in Σ}, ω_ε) be a valid minimal d-dimensional Observable Operator Model (or controlled rank-d linear PSR) over finite alphabet Σ, where linear operators may contain negative entries while maintaining f_M(x) = σ τ_x ω_ε ≥ 0 for all x in Σ*. Let H_N denote all N-state HMMs (or N-state POMDPs in the controlled case) and let D_H(P, Q) be a horizon-H distributional divergence (TV, KL, or ℓ_1 test distance). Define ε*(N; M, H) = inf_{H in H_N} D_H(f_M, f_H) and N*(ε; M, H) = min{N : ε*(N; M, H) ≤ ε}.

$$
\varepsilon^*(N;\mathcal{M},H):=\inf_{\mathcal{H}\in\mathcal{H}_N}D_H(f_{\mathcal{M}},f_{\mathcal{H}}),\qquad N^*(\varepsilon;\mathcal{M},H):=\min\bigl\{N\in\mathbb{N}:\varepsilon^*(N;\mathcal{M},H)\le \varepsilon\bigr\}.
$$

First, what is the tight quantitative scaling of N*(ε; M, H) as a function of (d, H, ε) and the geometry of the OOM's positive cone—characterizing when finite-state HMM/POMDP approximation requires polynomial versus exponential states in d or 1/ε? Second, does a provably convergent, tractable approximation algorithm exist to compute a near-closest N-state HMM/POMDP, or is even constant-factor approximation NP-hard or undecidable?

## What the evidence establishes

- **Hsu et al. · 26 Nov 2008** · [Section 3, Theorem 6, p. 8, p. 8](<https://arxiv.org/pdf/0811.4413v1#page=8>) — Develops spectral observable-operator learning for HMMs under exact full-rank HMM realizability, without addressing projection of non-HMM OOMs onto finite-state HMMs.
- **Thon & Jaeger · Jan 2015** · [Section 3.2.1, Proposition 21, p. 13, and open-question remark, p. 14, p. 14](<https://www.jmlr.org/papers/volume16/thon15a/thon15a.pdf#page=14>) — Unifies multiplicity automata, OOMs, and PSRs, embeds N-state HMMs into rank-at-most-N OOMs, notes undecidability of OOM validity, and explicitly poses finding a close HMM for a given OOM as open.
- **Zhan et al. · 13 Aug 2022** · [Section 2.1.1, pp. 8–9, and Appendix A, p. 8](<https://arxiv.org/pdf/2207.05738v3#page=8>) — Exhibits finite-horizon controlled PSRs whose exact POMDP realization requires exponentially more latent states than PSR rank, highlighting the linear-versus-nonnegative realization gap.

Exact HMM identifiability tests, spectral parameter-recovery guarantees assuming the process is already an exact full-rank HMM, or NP-hardness of exact nonnegative matrix factorization without distributional approximation bounds do not settle approximate HMM/POMDP realization of OOMs/PSRs.

## Source

Michael Thon, Herbert Jaeger · [Links Between Multiplicity Automata, Observable Operator Models and Predictive State Representations — a Unified Learning Framework](<https://www.jmlr.org/papers/volume16/thon15a/thon15a.pdf#page=14>) · JMLR 16 (2015), pp. 103–147 · Section 3.2.1, Proposition 21 and open-question remark, p. 14.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-742) · [All questions](../../../README.md)
