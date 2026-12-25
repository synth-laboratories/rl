# Can reachability-free stochastic Contextual MDPs be reduced to offline least-squares regression with √T regret, and can oracle-efficient CMDP learning extend to low-rank CMDPs?

FRL-765 · Revision 1 · Open question · Adapted from the formulation of 28 May 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-765.html)

Learning theory › Offline least-squares reductions and low-rank Contextual MDPs · Reachability-free stochastic episodic Contextual MDPs with offline regression oracles · Õ(√T) regret via offline ℓ_2 regression and dimension-d low-rank CMDP extensions

Layerwise exploration-exploitation achieves reachability-free Õ(√T) regret for tabular stochastic Contextual MDPs using O(H log log T) calls to an offline density-estimation oracle, whereas offline least-squares reductions still pay p_min^(−1) or T^(3/4) regret. Whether offline ℓ_2 regression suffices without reachability—and whether trusted-transition constructions extend to linear or low-rank CMDPs—remains open.

## Formulation

Consider a stochastic episodic Contextual MDP (C, S, A, H, D, M*) where each episode t in [T] draws context c_t ~ D governing horizon-H transitions P_h^{M*}(· | s, a, c_t) and rewards R_h^{M*}(s, a, c_t). Given a realizable model class M containing M* (or regression class F) and no minimum state-reachability lower bound p_min, LOLIPOP attains tabular regret Õ(√(H^7 S^4 A^3 T log(|M|/δ))) with O(H log log T) calls to an offline maximum-likelihood density oracle (OffDEM) supplying Hellinger error control.

$$
\mathrm{Reg}(T)=\widetilde{O}\bigl(\mathrm{poly}(H,d,A)\sqrt{T\log|\mathcal{M}|}\bigr)\quad\text{via }\mathrm{poly}(H,d,A,\log T)\ \mathrm{OffLSR}\text{ calls, free of }p_{\min}^{-1},|S|.
$$

First, can the Hellinger offline density-estimation oracle in reachability-free stochastic CMDPs be replaced by a weaker offline least-squares (ℓ_2) regression oracle while retaining Õ(√T) regret independent of p_min^(−1)? Second, can layerwise trusted-occupancy reductions extend from tabular state spaces |S| to d-dimensional linear or low-rank CMDPs whose transition factors vary with context c?

## What the evidence establishes

- **Qian et al. · Dec 2024** · [Theorems 4.1–4.2 and Section 7, p. 10, p. 10](<https://proceedings.neurips.cc/paper_files/paper/2024/file/f18222190deda602622b3ed90d28bd98-Paper-Conference.pdf#page=10>) — Gives the first reachability-free offline-oracle-efficient Õ(√T) regret bound for tabular stochastic CMDPs via LOLIPOP using offline density estimation, explicitly posing offline ℓ_2 regression and low-rank CMDPs as open.
- **Levy & Mansour · 22 Jul 2022** · [Theorem 5.1, Theorem 6.2, p. 9, and Sections 7–8, p. 9](<https://arxiv.org/pdf/2207.11126v1#page=9>) — Proves the Ω(√(T H S A ln|G| / ln A)) CMDP lower bound and provides offline least-squares reductions that either depend on p_min^(−1) or degrade to O(T^(3/4)) regret.
- **Modi & Tewari · Aug 2020** · [Theorem 4.1 and Theorem 5.1, pp. 4–7, p. 7](<https://proceedings.mlr.press/v124/modi20a/modi20a.pdf#page=7>) — Establishes Ω(H√(d S A K)) lower and Õ(d S H^2 √(A K)) upper regret bounds for GLM-parameterized CMDPs without extending beyond tabular state spaces.
- **Mhammedi et al. · 29 Feb 2024** · [Section 3, Theorem 3.2, p. 12, p. 12](<https://arxiv.org/pdf/2307.03997v2#page=12>) — Achieves model-free exploration in single-context low-rank MDPs without resolving layerwise trusted-transition certification when dynamics depend on an arbitrary exogenous context.

Contextual-bandit (H = 1) offline ℓ_2 reductions, tabular CMDP bounds scaling with p_min^(−1) or T^(3/4), Hellinger/MLE density-oracle algorithms, and low-rank CMDP analyses restricting the next-state measure μ_h(s') to be context-independent do not settle these questions.

## Source

Jian Qian, Haichen Hu, David Simchi-Levi · [Offline Oracle-Efficient Learning for Contextual MDPs via Layerwise Exploration-Exploitation Tradeoff](<https://proceedings.neurips.cc/paper_files/paper/2024/file/f18222190deda602622b3ed90d28bd98-Paper-Conference.pdf#page=10>) · NeurIPS 2024 · Section 4, Theorems 4.1–4.2, and Section 7, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-765) · [All questions](../../../README.md)
