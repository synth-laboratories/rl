# What is the complexity of the State-Marginal Vertex Discovery Problem, and what unsupervised skill-pretraining objective is minimax-optimal for policy-parameter-space adaptation?

FRL-784 · Revision 1 · Open question · Adapted from the formulation of 6 Oct 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-784.html)

Representation learning › State-marginal vertex discovery and policy-space unsupervised skill pretraining · Reward-free controlled Markov processes with state marginal polytope C · Output-sensitive vertex discovery complexity and minimax policy-parameter adaptation regret

The vertices Vert(C) of the state marginal polytope correspond to all optimal deterministic policies, yet mutual-information skill learning recovers at most |S| skills against up to |A|^(|S|) vertices and is minimax-optimal only for idealized dynamics-oracle adaptation directly in state-marginal space. The complexity of exact or ε-approximate vertex discovery and the optimal unsupervised skill objective for practical policy-parameter-space adaptation remain open.

## Formulation

In a reward-free controlled Markov process M = (S, A, p_0, p, γ), let C = {ρ^π in Δ(S) : π in Π} be the state marginal polytope with vertex set Vert(C). Mutual-information skill learning (max_{p(z)} I(s; z)) recovers at most |S| non-concyclic skills (Lemma 6.3, Theorem 6.4), failing exponentially to span Vert(C), and its average marginal ρ*(s) is minimax-optimal (Theorem 4.1) only for idealized state-marginal KL adaptation requiring dynamics oracle steps in C rather than finite-sample policy-gradient updates in parameter space θ over potentially non-convex classes C_Θ ⊊ C.

$$
\forall v\in\mathrm{Vert}(\mathcal{C}),\ \exists\pi\in\Pi_{\mathrm{sk}}:\ \|\rho^{\pi}-v\|_1\le\varepsilon;\qquad \inf_{\theta_0,p(z)}\sup_{\|r\|_\infty\le 1}\bigl[J_r^*-\mathbb{E}[J_r(\mathcal{A}_N(\theta_0,p(z),r))]\bigr].
$$

First, characterize the output-sensitive computational and sample complexity of exact or ε-approximate Vertex Discovery (finding a minimal skill set Π_sk covering Vert(C)). Second, identify the minimax-optimal unsupervised skill-pretraining objective when downstream task adaptation is performed by finite-sample policy-gradient or NPG/PPO updates in policy parameter space θ (including non-convex parametric classes C_Θ) rather than an oracle in state-marginal space C.

## What the evidence establishes

- **Eysenbach et al. · 6 Oct 2021** · [Theorem 4.1, p. 3, Definition 5.1, p. 5, Theorem 6.4, p. 7, and Sections 6.4–6.5, pp. 8–9, p. 5](<https://arxiv.org/pdf/2110.02719v1#page=5>) — Proves the |S|-skill ceiling of mutual-information skill discovery, formalizes the Vertex Discovery Problem, and proves minimax optimality only under idealized state-marginal KL adaptation, explicitly leaving vertex discovery and policy-parameter-space pretraining open.
- **Park et al. · 13 Oct 2023** · [Section 4, Theorem 4.1, pp. 4–6, p. 4](<https://arxiv.org/pdf/2310.08887v1#page=4>) — Replaces KL mutual information with a temporal-distance Wasserstein dependency objective empirically without resolving Vertex Discovery complexity or policy-parameter-space minimax adaptation regret.
- **Zahavy et al. · 3 Feb 2023** · [Sections 3–4, pp. 3–6, p. 4](<https://arxiv.org/pdf/2205.13521v2#page=4>) — Maximizes state-action occupancy diversity subject to near-optimality for a fixed extrinsic reward rather than reward-free vertex discovery or worst-case adaptation regret.

Worst-case enumeration of all |A|^(|S|) vertices without output-sensitive or ε-approximate support-function guarantees, maximum state-visitation entropy bounds, fixed-reward diversity optimization, or idealized state-marginal dynamics-oracle adaptation do not settle these questions.

## Source

Benjamin Eysenbach, Ruslan Salakhutdinov, Sergey Levine · [The Information Geometry of Unsupervised Reinforcement Learning](<https://arxiv.org/pdf/2110.02719v1#page=5>) · ICLR 2022 · arXiv 2110.02719v1 · Theorem 4.1, p. 3, Definition 5.1, p. 5, Theorem 6.4, p. 7, and Sections 6.4–6.5, pp. 8–9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-784) · [All questions](../../../README.md)
