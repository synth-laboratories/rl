# What is the exact minimax log-loss regret of sequential probability assignment in the non-Donsker regime, and what is the non-asymptotic minimax redundancy for large-alphabet Markov sources?

FRL-714 · Revision 1 · Open question · Adapted from the formulation of 22 Mar 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-714.html)

Learning theory › Sequential probability assignment under log-loss · Non-Donsker conditional density classes and large-alphabet Markov sources · Minimax log-loss regret and redundancy

Sequential square-root entropy recently matched upper and lower bounds for minimax log-loss regret up to logarithmic factors in the Donsker regime (p ≤ 2), yet a polynomial gap persists in the non-Donsker regime (p strictly exceeding 2), and exact non-asymptotic minimax redundancy for large-alphabet or unknown-order Markov chains remains open.

## Formulation

Let Y be an outcome space, X a covariate space, and F ⊆ Δ(Y)^X a class of conditional probability models (or Q ⊆ Δ(Y^n) without side information). At rounds t = 1, ..., n, the learner observes x_t, outputs p̂_t in Δ(Y), observes y_t, and suffers log-loss −log p̂_t(y_t). Let V_n(F) denote the minimax sequential log-loss regret, and suppose the sequential square-root entropy satisfies H_sq(F, ε, n) ≍ ε^(−p) in the non-Donsker regime p strictly greater than 2. Separately, let M_{k,m} be the class of m-th order Markov sources over an alphabet of size k.

$$
V_n(\mathcal{F}):=\inf_{\hat{p}_{1:n}}\sup_{x_{1:n},y_{1:n}}\sum_{t=1}^n\log\frac{1}{\hat{p}_t(y_t)}-\inf_{f\in\mathcal{F}}\sum_{t=1}^n\log\frac{1}{f(y_t\mid x_t)},\quad p>2.
$$

For classes with sequential square-root entropy growth ε^(−p) in the non-Donsker regime p strictly above 2 (both with and without side information), what complexity measure pins down the exact minimax log-loss regret exponent of V_n(F), and can a polynomial-time predictor attain it? For M_{k,m} with growing alphabet k and unknown order m, what is the exact non-asymptotic minimax redundancy across all regimes of (k, m, n)?

## What the evidence establishes

- **Hao et al. · 28 Oct 2018** · [Section 2, Theorems 1–5, pp. 3–4, and Section 8, p. 8, p. 3](<https://arxiv.org/pdf/1810.11754v1#page=3>) — Characterizes minimax KL prediction risk for first-order Markov chains over large alphabets under mixing conditions, leaving unknown-order and non-ergodic non-asymptotic minimax redundancy open.
- **Bilodeau et al. · 2 Jul 2020** · [Section 3, Theorems 2–3, p. 5, and Section 6, p. 13, p. 13](<https://arxiv.org/pdf/2007.01160v1#page=13>) — Derives improved minimax log-loss regret bounds via self-concordance and sequential ℓ∞ covering numbers, posing refined sequential complexity measures directly tailored to log-loss as an open problem.
- **Jia et al. · 22 Mar 2025** · [Section 1, p. 4, Theorems 1–4, pp. 5–9, and Appendix, p. 52, p. 4](<https://arxiv.org/pdf/2503.17823v1#page=4>) — Tightly characterizes minimax sequential probability assignment via sequential square-root entropy in the Donsker regime (p ≤ 2), leaving the non-Donsker regime (p strictly above 2) and path-sensitive entropies open.

Bounds valid only in the Donsker regime p ≤ 2, asymptotic fixed-alphabet Markov redundancy as n grows with k fixed, or upper bounds losing polynomial factors over minimax lower bounds do not settle the question.

## Source

Zeyu Jia, Yury Polyanskiy, Alexander Rakhlin · [On the Minimax Regret of Sequential Probability Assignment via Square-Root Entropy](<https://arxiv.org/pdf/2503.17823v1#page=4>) · arXiv 2503.17823v1 · Section 1, p. 4, Theorems 1–4, pp. 5–9, and Appendix, p. 52.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-714) · [All questions](../../../README.md)
