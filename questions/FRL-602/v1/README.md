# What is the sharpest worst-case Puiseux ramification index in finite zero-sum stochastic games?

FRL-602 · Revision 1 · Open question · Adapted from the formulation of 15 May 2019 · [FrontierRL](https://frontierrltheory.com/questions/frl-602.html)

Planning › Zero-sum stochastic games · Discounted value asymptotics · Puiseux ramification index

The discounted value v_λ of a finite zero-sum stochastic game admits a Puiseux expansion in powers of λ^(1/M) as λ→0, governing both the algebraic convergence rate |v_λ−v_0| and exact solvers. What is the tight worst-case scaling of the ramification index M(S,m)?

## Formulation

Consider a finite two-player zero-sum stochastic game with |S| states, at most m actions per player per state, and rational payoffs and transitions. By Bewley–Kohlberg theory, the discounted value v_λ(s) is an algebraic function of λ admitting a convergent Puiseux series v_λ(s)=v_0(s)+∑_{k≥1} c_k λ^(k/M) for small positive λ with minimal positive integer ramification index M=M(Γ).

$$
v_\lambda(s)=v_0(s)+\sum_{k\ge 1} c_k\lambda^{k/M},\qquad |v_\lambda(s)-v_0(s)|=O\!\left(\lambda^{1/M(S,m)}\right).
$$

Determine the sharp worst-case asymptotic growth of M(S,m)=max_Γ M(Γ) over finite zero-sum stochastic games with S states and m actions per player, closing the exponential gap between the known lower bounds and the current O(m^(O(S))) algebraic upper bounds.

## What the evidence establishes

- **Hansen et al. · 17 Feb 2012** · [Theorem 1 and Section 2, pp. 3–6, p. 4](<https://arxiv.org/pdf/1202.3898v1#page=4>) — Establishes single-exponential algebraic degree and Puiseux bounds in the number of states S and action count m via real-algebraic quantifier elimination.
- **Oliu-Barton · 15 May 2019** · [Section 1, p. 3, and Theorem 1.1, p. 3](<https://arxiv.org/pdf/1810.13019v2#page=3>) — Develops new algorithms for computing discounted and asymptotic values of zero-sum stochastic games whose complexity depends critically on the Puiseux order M(S,m).

The question concerns exact worst-case Puiseux ramification index (and equivalently the sharpest worst-case exponent in |v_λ−v_0|=O(λ^(1/M))) over finite rational stochastic games. Fixed-state or absorbing subclasses do not determine the joint (S,m) scaling.

## Source

Miquel Oliu-Barton · [New Algorithms for Solving Stochastic Games](<https://arxiv.org/pdf/1810.13019v2#page=3>) · arXiv 1810.13019v2 · Section 1, p. 3, and Section 3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-602) · [All questions](../../../README.md)
