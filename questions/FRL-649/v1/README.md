# Can two-player parity games be solved in polynomial time, breaking the universal-tree quasipolynomial barrier?

FRL-649 · Revision 1 · Open question · Adapted from the formulation of 27 Jul 2018 · [FrontierRL](https://frontierrltheory.com/questions/frl-649.html)

Planning › Parity games · Infinite-horizon graph games · Polynomial-time decidability

Parity games lie in UP intersect coUP and admit deterministic quasipolynomial-time algorithms, yet every known quasipolynomial method embeds a universal ordered tree of size n^(Ω(log d)). Does a polynomial-time algorithm exist outside the separating-automaton paradigm?

## Formulation

A parity game is a finite directed graph G = (V_0 ⊔ V_1, E, pri) with n vertices, every vertex having out-degree at least 1, partitioned between Player 0 (Even) and Player 1 (Odd), with priority map pri from V to {1, …, d}. Players alternate choosing outgoing edges from the current vertex's owner to form an infinite play v_0, v_1, …. Player 0 wins iff limsup_{t→∞} pri(v_t) is even. Positional determinacy partitions V into memoryless winning regions W_0 ⊔ W_1.

$$
\mathrm{Decide}\bigl(v_0 \in W_0\bigr) \in \mathsf{P},\qquad T_{\mathrm{compute}}(G) \le \operatorname{poly}(n, d)\quad \text{vs.}\quad n^{\Theta(\log d)}.
$$

Does there exist a polynomial-time algorithm running in poly(n, d) time that decides v_0 in W_0 for every finite parity game G = (V_0 ⊔ V_1, E, pri), breaking the n^(Ω(log d)) lower bound proved for all universal-tree and separating-safety-automaton algorithms?

## What the evidence establishes

- **Fearnley et al. · 3 Mar 2017** · [Section 1, p. 1, p. 1](<https://arxiv.org/pdf/1703.01296v1#page=1>) — Refines the quasipolynomial-time parity game breakthrough into an ordered progress-measure algorithm in quasilinear space while noting exact complexity in P remains a major open problem.
- **Czerwiński et al. · 27 Jul 2018** · [Section 1, pp. 2–3, p. 3](<https://arxiv.org/pdf/1807.10546v1#page=3>) — Unifies all known quasipolynomial parity-game solvers as separating safety automata and proves every separating automaton contains a universal ordered tree of quasipolynomial size.

Parity games reduce to mean-payoff and simple stochastic games via exponential weights (−n)^pri(v) and already lie in QP, making them strictly easier than general mean-payoff games; algorithms polynomial only for fixed priority count d do not resolve the general problem.

## Source

Wojciech Czerwiński, Laure Daviaud, Nathanaël Fijalkow, Marcin Jurdziński, Ranko Lazić, Paweł Parys · [Universal trees grow inside separating automata: Quasi-polynomial lower bounds for parity games](<https://arxiv.org/pdf/1807.10546v1#page=3>) · arXiv 1807.10546v1 · Section 1, p. 3, and Theorems 1–2.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-649) · [All questions](../../../README.md)
