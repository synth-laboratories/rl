# Can restless bandit planning use a horizon independent of the number of different arms?

FRL-378 · Revision 1 · Conjecture · Posed 11 Nov 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-378.html)

Planning › Multicomponent planning · Heterogeneous restless arms · Fixed rolling horizon

Repeatedly solving a short planning problem can allocate effort among many heterogeneous processes. How long must the planner look ahead as the system grows?

## Formulation

There are N arms with independent controlled transitions, each of at most d states, known kernels P^n_0,P^n_1 and rewards in [0,1]. At most ⌊αN⌋ arms may be active per round, α∈(0,1). For fixed k≥1 and ρ strictly positive, every row of each k-step action product overlaps every row of the same arm’s all-passive product by at least ρ (sum of entrywise minima). For marginal distributions x and active masses 0≤u≤x with Σ_n||u_n||₁≤αN, set Φ_n(x,u)=(x_n−u_n)P^n_0+u_nP^n_1. Let R be mean stage reward, g* its maximum under Φ(x,u)=x, and ψ(x)=N⁻¹Σ_n μ_n·x_n, using a flow multiplier μ with min μ=0 and ||μ||∞≤(k/ρ)(1+αk/ρ). The multiplier obeys the stationary LP dual inequality g*−R(x,u)+ψ(x)−ψ(Φ(x,u))≥0 for all feasible x,u. Let C_t(x) be the minimum t-step sum of this nonnegative stage cost.

$$
\exists\ \tau(\epsilon,d,\alpha,k,\rho)\ge1:\quad\sup_x\,|C_{\tau+1}(x)-C_\tau(x)|\le\epsilon
$$

For every ε greater than zero, can the same integer τ be chosen uniformly over all arm counts and models with these parameter bounds? For each model allow any fixed normalized flow multiplier satisfying the bound and dual inequality in the setup. This uniformity over multiplier choices is an editorial convention. The increment is the sufficient horizon criterion of Lemma 15 used to prove the fixed-horizon LP-update guarantee, with the planning horizon taken one step later. The authors conjecture that the required planning horizon depends only on the displayed parameters.

## What the evidence establishes

- **Narasimha & Gast · 1 Sept 2026** · [Theorem 5, p. 13](<https://arxiv.org/pdf/2511.08097v2#page=13>) — For each system and tolerance ε, a fixed horizon τ yields a per-arm loss of at most ε plus O(τ/√N) and rounding error. The proof uses Dini’s theorem for uniform convergence over starting distributions within that system.
- **Narasimha & Gast · 1 Sept 2026** · [Theorem 9, p. 18](<https://arxiv.org/pdf/2511.08097v2#page=18>) — Restarting a finite planning block of length B/ε and reducing the horizon within that block gives an explicit ε plus O(1/(ε√N)) guarantee, up to rounding. This is a time-varying horizon.
- **Gast & Narasimha · 2 Jul 2025** · [Theorem 1, p. 7](<https://raw.githubusercontent.com/mlresearch/v291/main/assets/gast25a/gast25a.pdf#page=7>) — For statistically identical arms, the rolling LP-update policy has a per-arm gap of order ε plus N^{-1/2}, up to rounding, after selecting a sufficiently long planner in the fixed-dimensional mean-field system.
- **Zhang et al. · Dec 2025** · [Theorem 1, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2025/file/832c9b595f2db0b6c1f4def491a877f8-Paper-Conference.pdf#page=8>) — A policy based on arm-ID reassignment attains O(N^{-1/2}) average-reward loss in fully heterogeneous weakly coupled MDPs with uniformly bounded mixing times for relaxed optimal single-arm policies. This gives a separate algorithmic benchmark.

The fixed rolling horizon and the stationary LP terminal potential define the policy studied here. The proven block schedule permits the horizon to decrease within each block.

## Source

Dheeraj Narasimha, Nicolas Gast · [Model Predictive Control is almost Optimal for Heterogeneous Restless Multi-armed Bandits](<https://arxiv.org/pdf/2511.08097v2#page=14>) · arXiv 2511.08097v2 · Section 4.1, Conjecture 1, p. 14.

[Original formulation · November 2025 preprint, p. 9](<https://arxiv.org/pdf/2511.08097v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-378) · [All questions](../../../README.md)
