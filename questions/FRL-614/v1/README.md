# Can online RL under linear Bellman completeness run in polynomial time when the action count A grows?

FRL-614 · Revision 1 · Open question · Adapted from the formulation of 18 Jun 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-614.html)

Learning theory › Linear Bellman completeness · Online RL with growing actions · Computational runtime

Online RL under linear Bellman completeness is statistically tractable in poly(d,H,1/ε) episodes independent of A, and Golowich and Moitra proved polynomial runtime when A is constant. Does a poly(d,H,A,1/ε)-time algorithm exist when A grows with d and H?

## Formulation

Consider a finite-horizon episodic MDP with horizon H, state space X, finite action set A of size |A|=A, known feature map φ:X×A→B₂ᵈ, and rewards in [0,1]. Assume linear Bellman completeness: for every h in [H] and every θ_{h+1} in B₂ᵈ, the Bellman backup T_h(⟨φ, θ_{h+1}⟩) lies in {⟨φ, θ_h⟩ : θ_h ∈ B₂ᵈ}. The learner interacts online from a fixed initial state distribution without a simulator.

$$
\mathrm{Time}(d,H,A,1/\varepsilon)\le\mathrm{poly}(d,H,A,1/\varepsilon),\qquad V_1^\star(x_1)-V_1^{\widehat{\pi}}(x_1)\le \varepsilon.
$$

Does there exist an online RL algorithm (without an optimization oracle over non-convex policy classes) that learns an ε-optimal policy under linear Bellman completeness with both sample complexity and computational runtime bounded by poly(d, H, A, 1/ε) when A grows polynomially in d and H?

## What the evidence establishes

- **Zanette et al. · 28 Jun 2020** · [Theorem 1, pp. 4–6, p. 4](<https://arxiv.org/pdf/2003.00153v3#page=4>) — Proves poly(d,H,1/ε) statistical sample complexity under linear Bellman completeness via Eleanor, which requires solving a non-convex global optimistic program.
- **Kane et al. · 3 Jul 2022** · [Theorem 1.1, pp. 2–4, p. 3](<https://arxiv.org/pdf/2202.05444v2#page=3>) — Establishes computational-statistical gaps for weaker linear Q⋆-realizability settings without Bellman completeness.
- **Golowich & Moitra · 18 Jun 2024** · [Theorem 1.1 and Section 1, pp. 1–4, p. 3](<https://arxiv.org/pdf/2406.11640v2#page=3>) — Gives the first polynomial-time algorithm for online RL under linear Bellman completeness when A=O(1), while leaving poly(d,H,A,1/ε) runtime for growing action count A open.

Algorithms whose runtime is exponential in A (such as covering or enumerating over A-dependent optimistic policies) or that require deterministic transitions or a generative model do not resolve the question.

## Source

Noah Golowich, Ankur Moitra · [Linear Bellman Completeness Suffices for Efficient Online Reinforcement Learning with Few Actions](<https://arxiv.org/pdf/2406.11640v2#page=3>) · arXiv 2406.11640v2 · Section 1, p. 3, and Discussion.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-614) · [All questions](../../../README.md)
