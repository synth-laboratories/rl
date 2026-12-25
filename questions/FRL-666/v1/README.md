# Are the Skolem Problem at order 5 and the Positivity Problem at order 6 unconditionally decidable for linear dynamical systems?

FRL-666 · Revision 1 · Open question · Adapted from the formulation of 10 Jul 2013 · [FrontierRL](https://frontierrltheory.com/questions/frl-666.html)

Markov chains › Linear dynamical systems · Integer recurrence reachability · Unconditional decidability

Skolem reachability is decidable in coRP up to order 4 and conditionally decidable in general under a strengthened Cramér prime-gap conjecture, while Positivity is decidable up to order 5. Are Skolem at order 5 and Positivity at order 6 unconditionally decidable?

## Formulation

Given an integer matrix A in Z^(k×k), initial vector x_0 in Z^k, and linear functional c in Z^k (equivalently a rational Markov chain trajectory against a threshold), let u_n = c^T A^n x_0 for n ≥ 0 be the induced integer linear recurrence sequence of order k. The Skolem Problem asks whether there exists n in N with u_n = 0; the Positivity Problem asks whether u_n ≥ 0 for all n in N (and Ultimate Positivity asks whether u_n ≥ 0 for all sufficiently large n).

$$
\exists n\in\mathbb{N}:\ c^\top A^n x_0 = 0\quad (\text{Skolem, } k\ge 5),\qquad \forall n\in\mathbb{N}:\ c^\top A^n x_0 \ge 0\quad (\text{Positivity, } k\ge 6).
$$

Determine whether there exists an unconditional terminating decision procedure for the Skolem Problem on integer linear recurrence sequences of order k = 5 (and arbitrary order k ≥ 5), and whether the Positivity and Ultimate Positivity Problems are decidable for general integer linear recurrence sequences of order k = 6 (and arbitrary order k ≥ 6).

## What the evidence establishes

- **Ouaknine & Worrell · 10 Jul 2013** · [Theorems 5–6, p. 7, and Theorems 7–8, p. 13, p. 7](<https://arxiv.org/pdf/1307.2779v1#page=7>) — Proves decidability of Positivity and Ultimate Positivity for integer linear recurrence sequences up to order 5 while showing decidability at order 6 would resolve longstanding Diophantine approximation problems.
- **Ouaknine & Worrell · 6 Sept 2013** · [Section 1, p. 3, and Section 5, p. 27, p. 3](<https://arxiv.org/pdf/1309.1550v1#page=3>) — Establishes effective decidability of Positivity for simple (diagonalizable) linear recurrence sequences up to order 9 while leaving higher orders and non-simple order 6 open.
- **Bacik et al. · 15 Jul 2025** · [Abstract, p. 1, and Problem 1.1, p. 2, p. 2](<https://arxiv.org/pdf/2507.11234v1#page=2>) — Places the unrestricted Skolem Problem for order at most 4 in coRP while confirming decidability at order 5 and above remains open.
- **Luca et al. · 16 Jul 2026** · [Abstract, p. 2, Section 1, p. 3, and Conjecture 4.2, p. 11, p. 6](<https://arxiv.org/pdf/2607.15510v1#page=6>) — Proves Skolem decidability conditionally on a strengthened Cramér–Granville prime-gap conjecture and constructs an unconditional density-one Universal Skolem Set, leaving unconditional decidability at order 5 open.

Decision procedures restricted to order at most 4 for Skolem, order at most 5 (or simple order at most 9) for Positivity, bounded-index variants, density-one Universal Skolem Sets, or procedures conditional on unproven number-theoretic conjectures such as Cramér–Granville prime-gap bounds do not settle unconditional decidability.

## Source

Joël Ouaknine, James Worrell · [Positivity Problems for Low-Order Linear Recurrence Sequences](<https://arxiv.org/pdf/1307.2779v1#page=13>) · arXiv 1307.2779v1 · Section 1, pp. 2–3, and Section 5, Theorems 7–8, pp. 12–13, p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-666) · [All questions](../../../README.md)
