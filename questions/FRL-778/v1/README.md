# Can a computationally efficient algorithm achieve horizon-free minimax regret Õ(d B_* √K) in linear and linear-mixture Stochastic Shortest Path under general costs (c_min = 0) and unknown B_*?

FRL-778 · Revision 1 · Open question · Adapted from the formulation of 25 Oct 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-778.html)

Exploration › Efficient horizon-free minimax regret in linear Stochastic Shortest Path · Variable-horizon linear and linear-mixture SSP with c_min = 0 and unknown B_*, T_* · Polynomial-time horizon-free minimax regret Õ(d B_* √K) independent of T_* and c_min^(−1)

For linear and linear-mixture Stochastic Shortest Path (SSP) problems, the minimax regret lower bound is Ω(d B_* √K). Existing polynomial-time algorithms either pay T_*^(1/2), blow up as c_min^(−1/2), or degrade to K^(2/3) when zero-cost transitions occur (c_min = 0), while the only horizon-free linear-MDP algorithm (VA-GOPO) is computationally intractable. Achieving efficient, parameter-free, horizon-free minimax regret remains open.

## Formulation

Consider a Stochastic Shortest Path MDP (S, A, g, c, P) with variable-horizon goal-reaching dynamics under d-dimensional linear-mixture transitions P(s' | s, a) = ⟨θ*, φ(s' | s, a)⟩ or linear-MDP transitions P(· | s, a) = ⟨φ(s, a), μ*(·)⟩, general non-negative costs c(s, a) in [c_min, 1] allowing c_min = 0, optimal cost-to-go bound B_* = max_s V*(s), and optimal expected hitting time T_* = max_s T^{π*}(s). LEVIS+ requires known B_* and pays √(d) B_*^(3/2) √(K/c_min) (or K^(2/3) at c_min = 0); in linear-MDP SSP, polynomial-time finite-horizon reductions pay Õ(d^(3/2) B_* √(T_* K)), whereas VA-GOPO achieves horizon-free Õ(d^(7/2) B_* √K) via intractable global confidence-set optimization.

$$
\exists\ \mathrm{poly}(d,K,A)\text{-time SSP alg. (}c_{\min}=0,\ \text{unknown }B_*,T_*\text{)}:\quad R_K=\widetilde{O}\bigl(dB_*\sqrt{K}+\mathrm{poly}(d,B_*)\bigr).
$$

Does there exist a polynomial-time algorithm for linear or linear-mixture SSP with general costs (c_min = 0) and unknown B_*, T_* that achieves horizon-free minimax regret Õ(d B_* √K + poly(d, B_*)) matching the Ω(d B_* √K) lower bound with no poly(T_*) or c_min^(−1) blowup in the leading term?

## What the evidence establishes

- **Min et al. · 5 Jul 2022** · [Theorems 5.4, 6.1 and 7.1, pp. 6–8, and Section 9, p. 9, p. 9](<https://arxiv.org/pdf/2110.12727v3#page=9>) — Initiates linear-mixture SSP, proves the Ω(d B_* √K) lower bound, obtains Õ(d B_* √K + √d B_*^(3/2) √(K/c_min)) for c_min strictly positive and Õ(K^(2/3)) for c_min = 0, and explicitly poses removing c_min^(−1), B_*^(1/2), and known B_*.
- **Chen et al. · 18 Dec 2021** · [Theorems 3–6, pp. 6–8, and Section 5, p. 9, p. 9](<https://arxiv.org/pdf/2112.09859v1#page=9>) — Derives polynomial-time Õ(d^(3/2) B_* √(T_* K)) regret via finite-horizon reduction and computationally intractable horizon-free Õ(d^(7/2) B_* √K) via VA-GOPO, leaving computationally efficient horizon-free minimax regret open.
- **Tarbouriech et al. · Dec 2021** · [Corollary 6, p. 9, and Theorem 9, p. 10, p. 9](<https://proceedings.neurips.cc/paper/2021/file/367147f1755502d9bc6189f8e2c3005d-Paper.pdf#page=9>) — Resolves parameter-free minimax Õ(B_* √(S A K)) regret in tabular SSP via EB-SSP using statewise doubling tricks that do not transfer to linear function approximation.
- **Chen et al. · 10 Oct 2022** · [Theorem 11 and Section 7, p. 13, p. 13](<https://arxiv.org/pdf/2210.04946v1#page=13>) — Shows some T_* dependence is unavoidable in lower-order terms without prior knowledge in tabular SSP, clarifying the achievable leading-term frontier.

Tabular SSP algorithms, fixed-horizon linear-MDP minimax algorithms (where episode length is fixed and termination is automatic), computationally intractable confidence-set optimizers, or bounds assuming c_min strictly positive or known (B_*, T_*) do not settle efficient horizon-free linear SSP.

## Source

Yifei Min, Jiafan He, Tianhao Wang, Quanquan Gu · [Learning Stochastic Shortest Path with Linear Function Approximation](<https://arxiv.org/pdf/2110.12727v3#page=9>) · ICML 2022 · arXiv 2110.12727v3 · Sections 5–7, Theorems 5.4, 6.1 and 7.1, pp. 6–8, and Section 9, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-778) · [All questions](../../../README.md)
