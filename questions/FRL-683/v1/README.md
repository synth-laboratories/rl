# What is the exact universal additive maximin share (MMS) approximation constant in [3/4 + 3/3836, 39/40] and its tight online competitive ratio?

FRL-683 · Revision 1 · Open question · Adapted from the formulation of 11 Apr 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-683.html)

Planning › Discrete fair division · Maximin share allocation · Universal constant and online ratio

Akrami and Garg broke the 3/4 barrier for universal maximin share (MMS) allocations under additive valuations to 3/4 + 3/3836, while negative instances anchor the upper bound at 39/40 and September 2026 constructions sharpened asymptotic shortfalls. Pinning down the exact universal MMS constant—and its online arrival counterpart—remains open.

## Formulation

For n agents with nonnegative additive valuations v_1, …, v_n over m indivisible goods M, the maximin share of agent i is MMS_i(n, M) = max_{(B_1,…,B_n)} min_{1 ≤ k ≤ n} v_i(B_k) over all n-partitions of M. Define the universal constant α_MMS^* as the supremum of α in [0, 1] such that every additive instance admits a complete partition (X_1, …, X_n) with v_i(X_i) ≥ α · MMS_i for all i. In online fair division, items arrive sequentially in adversarial or random order and are allocated irrevocably upon arrival.

$$
\frac{3}{4}+\frac{3}{3836}\ \le\ \alpha_{\mathrm{MMS}}^* := \sup\bigl\{\alpha : \forall\,(N,M,\{v_i\}),\ \exists\,X,\ v_i(X_i)\ge \alpha\,\mathrm{MMS}_i\bigr\}\ \le\ \frac{39}{40}.
$$

Determine the exact universal additive MMS approximation constant α_MMS^* in [3/4 + 3/3836, 39/40]: in particular, can universal existence strictly exceed 4/5, or do large-n adversarial constructions push the upper bound strictly below 39/40? In addition, determine the tight competitive ratio for approximate MMS and PROP1 in online fair division under random-order arrivals and unreliable predictions.

## What the evidence establishes

- **Feige et al. · 11 Apr 2021** · [Section 1, Theorem 1, p. 3, and Section 6, Discussion, p. 33, p. 3](<https://arxiv.org/pdf/2104.04977v1#page=3>) — Constructs a three-agent nine-item additive instance in which no allocation guarantees more than 39/40 of every agent's MMS, anchoring the universal upper bound.
- **Akrami & Garg · 14 Jul 2023** · [Section 1, p. 2, and Section 3, Theorems 1–2, pp. 10–11, p. 10](<https://arxiv.org/pdf/2307.07304v1#page=10>) — Breaks the five-year 3/4 barrier by proving universal existence of (3/4 + 3/3836)-MMS allocations for all additive instances.
- **Choo et al. · 5 Aug 2025** · [Section 1, p. 2, Theorem 9, p. 7, and Section 6, Conclusion, p. 10, p. 10](<https://arxiv.org/pdf/2508.03253v1#page=10>) — Establishes online fair-division approximation bounds and impossibility limits for proportionality notions under irrevocable sequential arrivals.
- **Qin · 31 Aug 2026** · [Abstract, p. 1, and Section 6, Theorem 6.1, p. 10, p. 10](<https://arxiv.org/pdf/2608.30267v1#page=10>) — Determines the exact worst-case MMS ratio implied by EFX and PMMS as 10/17, showing that local envy-freeness alone cannot bridge the gap above 3/4.
- **Ezra & Garbuz · 14 Sept 2026** · [Abstract, p. 1, and Section 2, Theorems 1–4, p. 5, p. 5](<https://arxiv.org/pdf/2609.15085v1#page=5>) — Establishes improved asymptotic 1 − Ω((log n)^{-2}) and constant impossibility bounds for MMS allocations of goods and chores.
- **Chen · 16 Dec 2026** · [Section 3, Theorem 3.1, p. 6, and Section 5, Conclusion, p. 38, p. 38](<https://arxiv.org/pdf/2612.26547v1#page=38>) — Characterizes smoothness–robustness trade-offs for online fair division with unreliable predictions while leaving optimal bounds under exact consistency and broader fairness benchmarks open.

Tight MMS guarantees implied by EFX or PMMS (settled at 10/17 in August 2026), fixed small-agent special cases alone, and fractional-allocation relaxations do not determine the universal integer additive constant α_MMS^*.

## Source

Uriel Feige, Ariel Sapir, Laliv Tauber · [A tight negative example for MMS fair allocations](<https://arxiv.org/pdf/2104.04977v1#page=3>) · arXiv 2104.04977v1 · Section 1, Theorem 1, p. 3, and Section 6, Discussion, p. 33.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-683) · [All questions](../../../README.md)
