# Do discounted (s, a)-rectangular L1/TV robust MDPs (at fixed γ) or variable-γ L∞/L1 robust MDPs admit a strongly polynomial-time algorithm?

FRL-711 · Revision 1 · Open question · Adapted from the formulation of 30 Jan 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-711.html)

Optimization › Robust Markov decision process planning · Discounted (s, a)-rectangular L1/TV and L∞ robust MDPs · Strongly polynomial runtime

Robust policy iteration was recently proved strongly polynomial for fixed-discount (s, a)-rectangular L∞ robust MDPs, yet its box-constraint proof does not extend to coupled L1/TV ambiguity balls or to variable discount factors γ. Whether either setting admits any strongly polynomial-time solver remains open.

## Formulation

Let M = (S, A, r, P̂, U, γ) be a finite discounted (s, a)-rectangular robust MDP with S states, A actions, rational rewards r, nominal kernel P̂, discount γ in (0, 1), and polyhedral ambiguity product U = ∏_{(s,a)} U_{s,a}, where U_{s,a} is either an L1/TV ball {p in Δ(S) : ‖p − P̂_{s,a}‖_1 ≤ κ_{s,a}} or an L∞ box {p in Δ(S) : ‖p − P̂_{s,a}‖_∞ ≤ κ_{s,a}}. The optimal robust value v* is the unique rational fixed point of (T v)(s) = max_a [r(s,a) + γ min_{p in U_{s,a}} p^T v].

$$
(Tv)(s)=\max_{a\in A}\Bigl[r(s,a)+\gamma\min_{p\in U_{s,a}} p^{\top}v\Bigr],\qquad \text{runtime }\mathrm{poly}(S,A,(1-\gamma)^{-1})\text{ or }\mathrm{poly}(S,A).
$$

For fixed γ in (0, 1), does robust policy iteration or any other algorithm compute exact optimal policies and values for every (s, a)-rectangular L1/TV robust MDP in strongly polynomial time poly(S, A, (1 − γ)^(-1)) independent of the bit-length of P̂, r, and κ? When γ is part of the input, does any poly(S, A) strongly polynomial algorithm exist for (s, a)-rectangular L∞ or L1 robust MDPs?

## What the evidence establishes

- **Goyal & Grand-Clément · 1 Nov 2018** · [Section 4, Theorem 4.2, p. 10, and Section 8, p. 20, p. 10](<https://arxiv.org/pdf/1811.00215v1#page=10>) — Analyzes polyhedral and r-rectangular robust MDPs via robust Bellman contractions and policy iteration, establishing structural properties while leaving strongly polynomial complexity open.
- **Ho et al. · 16 Jun 2020** · [Section 3, Theorem 1, p. 11, and Section 5, Theorem 4, p. 27, p. 27](<https://arxiv.org/pdf/2006.09484v1#page=27>) — Develops homotopy-based fast Bellman updates and partial policy iteration for L1-robust MDPs with polynomial per-update cost, without a strongly polynomial outer iteration bound.
- **Grand-Clément et al. · 6 Dec 2023** · [Section 1, p. 3, and Section 7, pp. 32–34, p. 3](<https://arxiv.org/pdf/2312.03618v1#page=3>) — Establishes structural and Blackwell-optimality links between (s, a)- and s-rectangular robust MDPs and turn-based stochastic games, emphasizing open algorithmic complexity boundaries.
- **Asadi et al. · 30 Jan 2026** · [Section 1, pp. 2–3, Corollary 18, p. 13, and Section 6, p. 13, p. 13](<https://arxiv.org/pdf/2601.23229v1#page=13>) — Proves robust policy iteration runs in strongly polynomial time for fixed-γ (s, a)-rectangular L∞ robust MDPs, leaving L1/TV ambiguity balls and variable-γ robust MDPs open.
- **Ho et al. · 5 Feb 2026** · [Section 3, Theorems 1–2, pp. 11–12, and Section 4, Theorem 3, p. 19, p. 19](<https://arxiv.org/pdf/2602.05591v1#page=19>) — Designs fast projection and Bellman algorithms for weighted L1 and L2 s-rectangular ambiguity sets whose worst-case outer convergence remains weakly polynomial.

Weakly polynomial algorithms whose iteration counts depend on input bit-length, fast Bellman-update subroutines without strongly polynomial outer iteration bounds, or fixed-γ L∞ results do not resolve L1/TV or variable-γ robust MDPs.

## Source

Ali Asadi, Krishnendu Chatterjee, Ehsan Goharshady, Mehrdad Karrabi, Alipasha Montaseri, Carlo Pagano · [Strongly Polynomial Time Complexity of Policy Iteration for L∞ Robust MDPs](<https://arxiv.org/pdf/2601.23229v1#page=13>) · arXiv 2601.23229v1 · Section 1, pp. 2–3, Corollary 18, p. 13, and Section 6, p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-711) · [All questions](../../../README.md)
