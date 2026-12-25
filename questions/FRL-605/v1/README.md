# Can online portfolio selection achieve O(d log T) regret in poly(d, log T) time per round?

FRL-605 · Revision 1 · Open question · Adapted from the formulation of Jul 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-605.html)

Optimization › Online portfolio selection · Simplex log-loss · Regret and per-round runtime

Cover's Universal Portfolios achieves optimal O(d log T) regret at poly(d,T) time per round, while recent fast methods run in poly(d) time per round at the cost of extra d or log T regret factors. Can one algorithm achieve both simultaneously?

## Formulation

Over T rounds with d assets, at each round t the learner selects a portfolio wₜ in the probability simplex Δ_d and an adversary reveals a price-relative vector xₜ in ℝ^d_(≥0) (nonzero). The learner incurs logarithmic loss −log(⟨wₜ, xₜ⟩), and regret is Reg_T = max_{w∈Δ_d} ∑_{t=1}^T (log⟨w,xₜ⟩ − log⟨wₜ,xₜ⟩).

$$
\mathrm{Reg}_T\le C\,d\log(T+d)\qquad \text{with per-round runtime }\mathrm{poly}(d,\log T).
$$

Does there exist an online portfolio selection algorithm achieving worst-case regret O(d log(T+d)) against every sequence of nonnegative price-relative vectors while spending at most poly(d, log T) arithmetic operations per round?

## What the evidence establishes

- **Erven et al. · Jul 2020** · [Sections 1–3, pp. 1–5, p. 1](<https://proceedings.mlr.press/v125/van-erven20a/van-erven20a.pdf#page=1>) — Formulates achieving O(d log T) regret in poly(d, log T) per-round time as a COLT open problem and conjectures log-barrier FTRL achieves it.
- **Zimmert et al. · 6 Feb 2022** · [Theorem 1 and Section 1, pp. 1–4, p. 2](<https://arxiv.org/pdf/2202.02765v1#page=2>) — Advances the efficiency–regret frontier via FTRL with hybrid barriers, achieving O(d² log² T) regret in poly(d) time per round.
- **Jézéquel et al. · 9 Mar 2025** · [Theorem 1, p. 3, and Section 1.2, p. 6, p. 6](<https://arxiv.org/pdf/2209.13932v2#page=6>) — Achieves O(d log(T+d)) regret via log-determinant barrier methods in Õ(d²T) per-round time, leaving O(d log T) at poly(d, log T) per-round time open.

The bound must hold for arbitrary unclipped nonnegative price-relative vectors without lower bounds on asset ratios. Algorithms with Ω(d^2 log^2 T) regret or Ω(T) per-round runtime do not resolve the problem.

## Source

Tim van Erven, Dirk van der Hoeven, Wojciech Kotłowski, Wouter M. Koolen · [Open Problem: Fast and Optimal Online Portfolio Selection](<https://proceedings.mlr.press/v125/van-erven20a/van-erven20a.pdf#page=1>) · COLT 2020 · PMLR 125 · Section 1, p. 1, and Section 3, Open Problem, pp. 3–5.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-605) · [All questions](../../../README.md)
