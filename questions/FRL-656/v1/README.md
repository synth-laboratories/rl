# Is emptiness decidable for k-ambiguous probabilistic automata when k ≥ 3, and in polynomial time when k = 2?

FRL-656 · Revision 1 · Open question · Adapted from the formulation of 17 May 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-656.html)

Partial observability › Blind POMDPs and automata · Bounded-ambiguity probabilistic automata · Decidability and P vs. QP

The threshold emptiness problem for general probabilistic automata (blind POMDPs) is undecidable even at linear ambiguity, whereas 1-ambiguous automata lie in P and 2-ambiguous automata admit a quasipolynomial algorithm. Is emptiness decidable for fixed ambiguity k ≥ 3, and solvable in polynomial time for k = 2?

## Formulation

A probabilistic automaton (equivalently a finite-horizon blind POMDP with terminal goal set F) is A = (Q, Σ, δ, q_0, F) with finite states Q, finite action alphabet Σ, rational row-stochastic transition matrices δ(a), initial state q_0, and accepting set F ⊆ Q. For any finite word w = a_1 … a_m in Σ^*, acceptance probability is P_A(w) = e_{q_0}^T δ(a_1) … δ(a_m) 1_F. The automaton is k-ambiguous if every word w admits at most k distinct nonzero-probability accepting paths from q_0 to F.

$$
\mathrm{Emptiness}_k(\mathcal{A}, \lambda) := \bigl(\exists w \in \Sigma^*:\ \mathbb{P}_{\mathcal{A}}(w) > \lambda\bigr),\qquad k=2 \in \mathsf{QP},\quad k \ge 3\text{ open}.
$$

For fixed integer k ≥ 3 (starting at k = 3), is the exact threshold emptiness problem Emptiness_k(A, λ) decidable for all rational k-ambiguous probabilistic automata, and for k = 2 can it be decided in polynomial time rather than quasipolynomial time?

## What the evidence establishes

- **Fijalkow et al. · 17 May 2022** · [Section 1, pp. 1–6, p. 6](<https://arxiv.org/pdf/2205.08175v1#page=6>) — Proves emptiness is in quasipolynomial time for 2-ambiguous probabilistic automata and notes subsequent undecidability for linearly ambiguous automata.
- **Fijalkow et al. · 17 May 2022** · [Section 7, Open Problems, p. 22, p. 22](<https://arxiv.org/pdf/2205.08175v1#page=22>) — Highlights the exact complexity of emptiness for k-ambiguous probabilistic automata—polynomial time for k = 2 and decidability for fixed k ≥ 3—as the central open problem.

Unrestricted and linearly ambiguous probabilistic automata are already known to have undecidable emptiness, while isolated cut-point promise problems impose a spectral separation margin rather than bounded path ambiguity.

## Source

Nathanaël Fijalkow, Cristian Riveros, James Worrell · [Probabilistic Automata of Bounded Ambiguity](<https://arxiv.org/pdf/2205.08175v1#page=22>) · arXiv 2205.08175v1 · Section 7, Open Problems, p. 22.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-656) · [All questions](../../../README.md)
