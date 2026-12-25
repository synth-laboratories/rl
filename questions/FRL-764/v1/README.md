# What structural proximity condition between Weak and Strong Proximity is necessary and sufficient for polynomial-query zero-shot RL generalization?

FRL-764 · Revision 1 · Open question · Adapted from the formulation of 1 Jan 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-764.html)

Learning theory › Structural proximity conditions for zero-shot RL generalization · Episodic MDP distributions under Weak and Strong Proximity with stochastic transitions · Necessary-and-sufficient structural condition C(D) for poly(d, |A|, H, ε^(−1)) queries

Under Weak Proximity—where tasks share an optimal policy from the initial state—zero-shot RL generalization requires Ω(|A|^H) queries even with exact linear individual optimization and a generative reset oracle, whereas Strong Proximity with shared deterministic transitions admits polynomial query complexity. Characterizing the exact intermediate proximity condition, including stochastic transitions and unknown invariant feature maps, remains open.

## Formulation

Let D be a distribution over episodic horizon-H MDPs M = (S, A, T^M, R^M, H) sharing state-action space S × A ⊂ ℝ^d and start state s_0. A learner samples training MDPs M_1, …, M_n i.i.d. from D, interacts via episodic rollouts (WQM) or a generative reset oracle (SQM), and seeks a policy π maximizing zero-shot return E_{M ~ D}[V_M^{s_0}(π)]. Under Weak Proximity, tasks satisfy |R^{M_i} − R^{M_j}| ≤ ξ_r, TV(T^{M_i}, T^{M_j}) ≤ ξ_tr, and share a policy π* that is α-optimal from s_0; under Strong Proximity, π* is α-optimal from every state s in S. Individual MDPs admit either an optimal linear policy (SIO) or a β-accurate value oracle (WIO).

$$
\mathrm{Strong\ Prox.}(\xi_{\mathrm{tr}}=0)\subsetneq\mathcal{C}(\mathcal{D})\subsetneq\mathrm{Weak\ Prox.}:\quad q(\mathcal{D},\varepsilon)=\mathrm{poly}(d,|A|,H,\varepsilon^{-1})\ \text{vs.}\ \Omega(|A|^H).
$$

Characterize the sharp structural condition C(D) lying strictly between Strong Proximity and Weak Proximity—accounting for stochastic transitions with ξ_tr strictly positive and unknown shared invariant feature maps φ—that is both necessary and sufficient for poly(d, |A|, H, ε^(−1)) query complexity in zero-shot RL generalization.

## What the evidence establishes

- **Malik et al. · Dec 2021** · [Theorems 1–2 and Section 5, pp. 7–10, p. 9](<https://proceedings.neurips.cc/paper_files/paper/2021/file/437d46a857214c997956eaf0e3b21a55-Supplemental.pdf#page=9>) — Proves an Ω(|A|^H) query lower bound under Weak Proximity with SIO and SQM (even at α = β = ξ_tr = 0) and a polynomial query upper bound under Strong Proximity with shared deterministic transitions, leaving the intermediate structural gap, stochastic dynamics, and learned invariant features open.
- **Ghosh et al. · 13 Jul 2021** · [Section 5, pp. 5–7, p. 6](<https://arxiv.org/pdf/2107.06277v1#page=6>) — Shows finite training contexts induce an epistemic POMDP whose Bayes-optimal zero-shot policies are history-dependent, explaining why Markovian policy proximity from s_0 alone fails.
- **Ye et al. · Jul 2023** · [Theorem 5.1, p. 8, p. 8](<https://proceedings.mlr.press/v202/ye23a/ye23a.pdf#page=8>) — Proves Õ(log N(Π, ε/(12H)) / ε^2) training MDPs suffice for ε-optimal zero-shot return via OMERM in tabular MDPs without resolving non-tabular structural proximity or invariant feature alignment.
- **Kirk et al. · 19 Jan 2023** · [Sections 2–3, pp. 6–15, p. 11](<https://arxiv.org/pdf/2111.09794v6#page=11>) — Formalizes contextual MDP zero-shot generalization regimes and highlights the absence of necessary-and-sufficient structural criteria for tractable stochastic zero-shot transfer.

Tightness of the O(β H) individual-oracle error term is known up to log H, and the separate question of whether policy-proximity slack α must scale linearly as Ω(α H) with horizon under Strong Proximity is excluded here. Results restricted to deterministic shared transitions (ξ_tr = 0), known state-alignment maps, or finite tabular policy covering numbers do not resolve the general necessary-and-sufficient condition C(D).

## Source

Dhruv Malik, Yuanzhi Li, Pradeep Ravikumar · [When Is Generalizable Reinforcement Learning Tractable?](<https://proceedings.neurips.cc/paper_files/paper/2021/file/437d46a857214c997956eaf0e3b21a55-Supplemental.pdf#page=9>) · NeurIPS 2021 (paper with supplement) · Section 4.2, Theorem 2, and Section 5, pp. 9–10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-764) · [All questions](../../../README.md)
