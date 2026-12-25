# Are multi-dimensional stochastic energy-parity games decidable, and can exact single-dimensional quantitative values be decided?

FRL-673 · Revision 1 · Open question · Adapted from the formulation of 18 Jan 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-673.html)

Planning › Stochastic games · Energy-parity synthesis · Multi-dimensional and exact decidability

Single-dimensional almost-sure stochastic energy-parity games lie in NP intersect co-NP and their quantitative values can be ε-approximated, yet exact quantitative threshold checking hits Positivity-hardness barriers and decidability of multi-dimensional stochastic energy-parity games remains completely open.

## Formulation

Let G = (V_max ⊔ V_min ⊔ V_rand, E, P, w, pri) be a finite turn-based simple stochastic game with rational transition probabilities P, k-dimensional integer edge weights w : E → Z^k, and vertex priorities pri : V → {1, …, d}. From vertex v_0 and initial credit c_0 in N^k, a play satisfies the energy-parity objective EP(c_0) if its cumulative credit vector c_0 + ∑_{t=0}^{T−1} w(e_t) remains in N^k for every T ≥ 0 and the minimum (or maximum) priority visited infinitely often is even. Write Val(v_0, c_0) = sup_σ inf_τ Pr_{v_0}^{σ,τ}[EP(c_0)].

$$
\exists c_0\in\mathbb{N}^k:\ \mathrm{Val}(v_0,c_0)=1\quad (k\ge 2),\qquad \mathrm{Val}(v_0,c_0)\ge p\quad (k=1,\ p\in(0,1)).
$$

First, determine whether the almost-sure unknown-initial-credit problem (does there exist c_0 in N^k with Val(v_0, c_0) = 1) is decidable for k-dimensional stochastic energy-parity games (and even for k-dimensional energy-parity MDPs with k ≥ 2). Second, for k = 1, determine whether the exact quantitative threshold decision problem Val(v_0, c_0) ≥ p for rational p in (0, 1) is decidable.

## What the evidence establishes

- **Mayr et al. · 18 Jan 2021** · [Abstract, p. 1, and Section 7, pp. 18–19, p. 19](<https://arxiv.org/pdf/2101.06989v1#page=19>) — Proves that single-dimensional almost-sure stochastic energy-parity games lie in NP intersect co-NP while noting that decidability of multi-dimensional stochastic energy-parity games and MDPs remains open.
- **Dantam & Mayr · 11 Jul 2023** · [Section 1, pp. 1–2, and Section 7, p. 13, p. 2](<https://arxiv.org/pdf/2307.05762v1#page=2>) — Gives a 2-NEXPTIME algorithm to ε-approximate single-dimensional stochastic energy-parity values with finite-memory ε-optimal strategies, while noting exact value threshold decidability is open and linked to Positivity hardness.

Deterministic (non-stochastic) multi-dimensional energy-parity games, single-dimensional almost-sure winning, and additive ε-approximation schemes for k = 1 do not resolve either multi-dimensional decidability or exact quantitative threshold checking.

## Source

Richard Mayr, Sven Schewe, Patrick Totzke, Dominik Wojtczak · [Simple Stochastic Games with Almost-Sure Energy-Parity Objectives are in NP and coNP](<https://arxiv.org/pdf/2101.06989v1#page=19>) · arXiv 2101.06989v1 · Section 7, Conclusions and Open Problems, pp. 18–19, p. 19.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-673) · [All questions](../../../README.md)
