# Does revealing a learner’s random draws make limited memory more costly?

FRL-091 · Revision 1 · Open question · Posed 12 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-091.html)

Learning theory › Finite-memory hypothesis testing · Public random draws · Error exponent in memory states

Private randomness can make a small detector more reliable. How quickly does its error shrink with more memory when the data source can see each random draw before choosing what the detector observes?

## Formulation

A fixed hidden hypothesis h in {0,1} selects one of two known nonempty closed convex sets of laws on a finite alphabet. Each law has full support. In round t, a fresh independent uniform draw Uₜ on [0,1] is revealed to the tester and to an adversary who knows h. Using that draw, past draws and symbols, and the tester’s state history through the end of round t−1, the adversary chooses the round-t law from the corresponding set. A symbol is then drawn conditionally from that law. Starting from a fixed state, the S-state tester uses a time-invariant update based on its current state, the symbol and Uₜ. Its guess depends on the updated state. Any information the tester keeps beyond the current round counts toward S.

$$
\liminf_{S\to\infty}-\frac{1}{S}\log e_{\mathrm{pub}}(S)
$$

Let e_pub(S) be the infimum over testers of the worst-case limsup time-average error probability over hypotheses and admissible adversaries. Characterize the displayed lower error exponent. Can it always match the private-randomness exponent, one half of log γ? Here γ is the minimum over one law from each set of the largest across-symbol likelihood ratio divided by the smallest. Revealing each draw before its round is the one-round version of the authors’ advance-information question.

## What the evidence establishes

- **Managoli & Prabhakaran · 12 Nov 2026** · [Theorem 1 and Corollary 1, with Theorem 7 on p. 14, p. 6](<https://arxiv.org/pdf/2605.12063v2#page=6>) — Private draws yield an exact memory exponent. For deterministic tests, the authors give achievable exponent bounds for separated Bernoulli intervals.
- **Berg et al. · 15 May 2020** · [Theorems 1–2, p. 2](<https://arxiv.org/pdf/2005.07445v1#page=2>) — For deterministic machines with independent draws from one of two fixed Bernoulli laws, upper and lower exponent bounds generally differ.
- **Modak et al. · 13 Nov 2025** · [Theorem 1, p. 4](<https://arxiv.org/pdf/2511.10181v1#page=4>) — A sequential test against adaptive sampling attains the optimal pair of error exponents measured in expected sample count, with no fixed budget on internal states.

A sampler that sees only past draws cannot choose the current observation law in response to the draw that enters the current update.

## Source

Malhar A. Managoli, Vinod M. Prabhakaran · [Memory Constrained Adversarial Hypothesis Testing](<https://arxiv.org/pdf/2605.12063v2#page=16>) · arXiv 2605.12063v2 · Section VIII, public random coins and advance information, p. 16.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-091) · [All questions](../../../README.md)
