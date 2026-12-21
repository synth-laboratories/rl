# How fast does more memory help distinguish two coins?

FRL-048 · Revision 1 · Open question · Posed 15 May 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-048.html)

Partial observability › Finite memory · Two known coin biases · Error exponent per state

A hidden choice between two coins stays fixed. A learner sees an endless stream of tosses but can only carry one of S memory states forward. How fast can the error fall as S grows?

## Formulation

Fix two biases p and q strictly between zero and one, with p larger than q. Give the coins equal prior probabilities. Given the chosen bias, tosses are independent. Start from a common fixed memory state. Use a deterministic update from the current state and toss to the next state, then guess the coin from that state. Both rules are constant over time. Let e(S) be the least limiting time average of the error probabilities over all such machines.

$$
E_S(p,q)=-\frac{\log e(S)}{S},\qquad \liminf_{S\to\infty}E_S(p,q),\quad\limsup_{S\to\infty}E_S(p,q)
$$

Determine these two quantities for each fixed pair of biases, including whether they agree. Use natural logarithms. Take the long-run average for each machine before increasing its number of states.

## What the evidence establishes

- **Berg et al. · 15 May 2020** · [Theorems 1 and 2 and Corollary 1, p. 2](<https://arxiv.org/pdf/2005.07445v1#page=2>) — A converse and an explicit machine bound the exponent from opposite sides. The bounds coincide in certain limits as one bias approaches an endpoint.
- **Berg et al. · 23 Dec 2023** · [Equations 27 and 28, p. 21](<https://arxiv.org/pdf/2312.15225v1#page=21>) — The exact exponent is known when the update can be randomized. The survey asks for its deterministic counterpart.
- **Managoli & Prabhakaran · 12 Nov 2026** · [Section VII, equations 46–51, p. 14](<https://arxiv.org/pdf/2605.12063v2#page=14>) — The authors report a gap even for two fixed distributions. They collect the general bounds and a better construction for symmetric biases, then extend guarantees to intervals of possible biases.

The memory budget counts states, so a b-bit memory has up to 2ᵇ states. A time-dependent rule could use an external clock. A randomized rule could use fresh private randomness. Neither resource is available here.

## Source

Tomer Berg, Or Ordentlich, Ofer Shayevitz · [Binary Hypothesis Testing with Deterministic Finite-Memory Decision Rules](<https://arxiv.org/pdf/2005.07445v1#page=1>) · arXiv 2005.07445v1 · Section I, equations 1–8, p. 1.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-048) · [All questions](../../../README.md)
