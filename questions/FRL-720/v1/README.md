# What are the unconditional depth–width–chain-of-thought lower bounds for multi-layer Transformers, and what separates expressivity from gradient-descent learnability?

FRL-720 · Revision 1 · Open question · Adapted from the formulation of 14 Feb 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-720.html)

Representation learning › Transformer expressivity and learnability · Multi-layer log-precision softmax Transformers with chain of thought · Unconditional depth–CoT lower bounds and GD learnability

Log-precision Transformers are tightly linked to TC^0 without chain of thought and to O(L)-round Massively Parallel Computation at depth L, yet nearly all multi-layer (L ≥ 2) depth and chain-of-thought lower bounds remain conditional on unsolved circuit or MPC conjectures, and formal separations between expressivity and gradient-descent learnability remain open.

## Formulation

Let T_{L,d,H,p}(n, s) be the class of causal softmax-attention Transformers of depth L ≥ 2, embedding width d, H heads per layer, and bit-precision p = O(log n), acting on length-n inputs with s(n) intermediate chain-of-thought tokens. Consider canonical sequential and graph tasks including k-hop function composition, n-vertex graph connectivity, and S_5 finite-state tracking, evaluated both for worst-case expressivity and for polynomial-time gradient-descent learning from random initialization.

$$
L\cdot d\cdot H\ \text{and}\ s(n)\ \text{unconditionally for }L\ge 2,\qquad \mathcal{T}_{L,d,H,p}(n,s)\ \text{expressible vs.\ GD-learnable}.
$$

Without assuming TC^0 ≠ NC^1 or the one-versus-two cycle MPC conjecture, what unconditional lower bounds on L, d, H, and CoT length s(n) govern multi-layer (L ≥ 2) softmax Transformers on k-hop composition, connectivity, and S_5 state tracking? Furthermore, what structural property separates reasoning families expressible in poly(n)-size Transformers from those learnable by polynomial-time gradient descent with length generalization?

## What the evidence establishes

- **Sanford et al. · 5 Jun 2023** · [Section 1.3, p. 5, Theorem 7, p. 11, and Appendix C.5, Conjecture 19, p. 25, p. 11](<https://arxiv.org/pdf/2306.02896v1#page=11>) — Proves sharp single-layer attention capacity separations via communication complexity and conjectures multi-layer impossibility for Match3 without hints.
- **Merrill & Sabharwal · 11 Oct 2023** · [Section 1.1, p. 2, Theorems 1–4, pp. 6–9, and Section 5, p. 9, p. 9](<https://arxiv.org/pdf/2310.07923v1#page=9>) — Characterizes log-precision Transformers with zero, logarithmic, linear, and polynomial CoT steps relative to TC^0, regular languages, and P, with separations conditioned on circuit conjectures.
- **Peng et al. · 13 Feb 2024** · [Section 3, Theorem 1, p. 4, Theorem 2, p. 6, and Section 5, pp. 9–10, p. 10](<https://arxiv.org/pdf/2402.08164v1#page=10>) — Establishes unconditional communication-complexity lower bounds for single-layer function composition while posing restricted multi-layer communication lower bounds as an open problem.
- **Sanford et al. · 14 Feb 2024** · [Section 2, Conjecture 2.4, p. 5, Theorem 3.4, p. 6, and Section 5, p. 11, p. 5](<https://arxiv.org/pdf/2402.09268v1#page=5>) — Proves bidirectional simulation between L-layer Transformers and O(L)-round MPC and linear CoT tradeoffs, with multi-layer depth lower bounds conditioned on the one-versus-two cycle conjecture.
- **Li et al. · 20 Feb 2024** · [Section 3, Theorems 3.1–3.3, pp. 7–9, and Discussion, p. 8, p. 8](<https://arxiv.org/pdf/2402.12875v1#page=8>) — Shows constant-depth Transformers with CoT solve inherently serial circuit and automaton problems, leaving unconditional non-CoT lower bounds and gradient-descent learnability open.

Single-layer (L = 1) communication lower bounds, multi-layer lower bounds conditioned on TC^0 ≠ NC^1 or MPC conjectures, or hand-wired weight constructions without gradient-based training dynamics do not resolve these questions.

## Source

Clayton Sanford, Daniel Hsu, Matus Telgarsky · [Transformers, parallel computation, and logarithmic depth](<https://arxiv.org/pdf/2402.09268v1#page=5>) · arXiv 2402.09268v1 · Section 2, Conjecture 2.4, p. 5, Section 3, p. 6, and Section 5, p. 11.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-720) · [All questions](../../../README.md)
