# Does single-sourcing lost-sales inventory control with positive lead time admit a PTAS, and what is its optimal non-stationary censored-demand regret?

FRL-677 · Revision 1 · Open question · Adapted from the formulation of 16 Nov 2012 · [FrontierRL](https://frontierrltheory.com/questions/frl-677.html)

Planning › Inventory control MDPs · Lost sales with positive lead time · PTAS and non-stationary regret

Lost-sales inventory control with positive lead time L suffers an exponential pipeline state space: constant-order policies become exponentially near-optimal as L grows, while base-stock and capped base-stock policies remain stuck near constant factors 2 and 1.79 for finite L. Does a uniform-in-L PTAS exist, and what is the tight non-stationary censored-demand regret?

## Formulation

In periodic-review single-sourcing lost-sales inventory control with integer lead time L ≥ 1, holding cost h, lost-sales penalty p, and nonnegative demand D_t, the state is the (L+1)-dimensional pipeline vector (I_t, q_{t−L}, …, q_{t−1}). After order q_{t−L} arrives and demand D_t occurs, inventory updates via I_{t+1} = (I_t + q_{t−L} − D_t)^+ with per-period cost h I_{t+1} + p (D_t − I_t − q_{t−L})^+. Under known i.i.d. demand F, let OPT(L, F, h, p) be the minimum long-run average cost; under unknown non-stationary censored demand with variation budget V_T (or S switches), measure dynamic regret against time-varying base-stock policies.

$$
I_{t+1} = (I_t + q_{t-L} - D_t)^+,\qquad \mathrm{Cost}(\widehat{\pi}) \le (1+\varepsilon)\,\mathrm{OPT}(L,F,h,p)\ \text{in }\operatorname{poly}(L,\varepsilon^{-1})\text{ time}.
$$

First, determine whether single-sourcing lost-sales inventory control with arbitrary positive lead time L and general i.i.d. demand admits a polynomial-time (1+ε)-approximation scheme running in poly(L, 1/ε) time uniformly across all finite L (and find the exact worst-case approximation factor of capped base-stock policies). Second, determine the exact minimax dynamic regret in (L, V_T, T) under non-stationary censored demand with positive lead time.

## What the evidence establishes

- **Goldberg et al. · 16 Nov 2012** · [Section 1, p. 1, and Section 3, Open question, p. 5, p. 5](<https://arxiv.org/pdf/1211.4063v1#page=5>) — Proves constant-order policies are asymptotically optimal as lead time L → ∞ despite the exponential pipeline state space, leaving tight finite-L bounds open.
- **Xin & Goldberg · 4 Sept 2014** · [Abstract, p. 1, and Section 4, Open question, pp. 10–11, p. 10](<https://arxiv.org/pdf/1409.1499v1#page=10>) — Shows the optimality gap of constant-order policies decays exponentially in L while noting tight uniform bounds for small and moderate L remain open.
- **Agrawal & Jia · 25 Mar 2022** · [Section 3.4, Lemma 9 (journal p. 1658), p. 14](<https://par.nsf.gov/servlets/purl/10374181#page=14>) — Establishes convex-MDP learning bounds and linear-in-L bias-span control for stationary censored-demand lost-sales inventory control.
- **Amiri et al. · 5 Feb 2026** · [Theorem 4 and Open question, p. 26, p. 26](<https://arxiv.org/pdf/2602.05799v1#page=26>) — Proves non-stationary censored-demand regret scaling as Õ(U(L+1)^(2/3) S^(1/3) T^(2/3)) with positive lead times and explicitly leaves optimal dependence on lead time, switches, and horizon open.

Large-L asymptotic optimality of constant-order policies (which degrades at moderate L or heavy-tailed demands), backlogged-demand models, and zero-lead-time learning bounds do not resolve uniform finite-L PTAS existence or positive-L censored dynamic regret.

## Source

David A. Goldberg, Dmitriy A. Katz-Rogozhnikov, Yingdong Lu, Mayank Sharma, Mark S. Squillante · [Asymptotic Optimality of Constant-Order Policies for Lost Sales Inventory Models with Large Lead Times](<https://arxiv.org/pdf/1211.4063v1#page=5>) · arXiv 1211.4063v1 · Section 1, p. 1, and Section 3, Open question, p. 5.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-677) · [All questions](../../../README.md)
