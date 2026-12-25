# What is the exact worst-case exploitability rate of standard alternating CFR+ in two-player zero-sum extensive-form games?

FRL-659 · Revision 1 · Open question · Adapted from the formulation of 26 Oct 2018 · [FrontierRL](https://frontierrltheory.com/questions/frl-659.html)

Optimization › Extensive-form game solving · Alternating CFR+ dynamics · Worst-case exploitability rate

Standard alternating CFR+ with linear iterate averaging routinely exhibits O(1/T) empirical convergence on large poker games, yet the best proved worst-case exploitability bound remains O(1/√T). Does vanilla alternating CFR+ achieve O(1/T) (or o(1/√T)) worst-case exploitability, or can a finite zero-sum game force Ω(1/√T)?

## Formulation

Let G be a finite two-player zero-sum extensive-form game with perfect recall, sequence-form strategy polytopes X and Y, and payoff matrix A in [−1, 1]^(n_1×n_2). Standard alternating CFR+ maintains floored counterfactual regrets Q_I^t(a) = max(Q_I^(t−1)(a) + r_I^t(a), 0) at every information set I, plays local strategies proportional to Q_I^(t−1), alternates updating Player 1 and Player 2 within each iteration t, and outputs the linearly weighted average profile (x̄_T, ȳ_T) with exploitability Expl(x̄_T, ȳ_T) = max_{x in X} x^T A ȳ_T − min_{y in Y} x̄_T^T A y.

$$
\mathrm{Expl}(\bar{x}_T, \bar{y}_T) := \max_{x\in\mathcal{X}} x^\top A \bar{y}_T - \min_{y\in\mathcal{Y}} \bar{x}_T^\top A y \in \left[O\!\left(\frac{C(\mathcal{G})}{T}\right),\ O\!\left(\frac{1}{\sqrt{T}}\right)\right].
$$

For unmodified alternating CFR+ with linear averaging (without added prediction/optimism or regularization terms), determine whether worst-case exploitability decays as O(C(G)/T) (or o(1/√T)) on all finite two-player zero-sum extensive-form and matrix games, or construct a finite zero-sum game exhibiting Ω(1/√T) exploitability.

## What the evidence establishes

- **Burch et al. · 26 Oct 2018** · [Theorems 1–4, pp. 5–6, p. 6](<https://arxiv.org/pdf/1810.11542v1#page=6>) — Repairs the original CFR+ convergence proof and establishes the O(1/√T) worst-case exploitability bound for alternating CFR+ with linear averaging.
- **Burch et al. · 26 Oct 2018** · [Section 1, p. 1, and Section 4, Conclusions, pp. 6–7, p. 7](<https://arxiv.org/pdf/1810.11542v1#page=7>) — Highlights the persistent gap between the proved O(1/√T) bound and the empirically observed O(1/T) convergence of alternating CFR+.

Modified variants such as Predictive CFR+ (adding explicit optimism) and regularized CFR already achieve O(1/T) or linear rates and do not resolve vanilla alternating CFR+.

## Source

Neil Burch, Matej Moravčík, Martin Schmid · [Revisiting CFR+ and Alternating Updates](<https://arxiv.org/pdf/1810.11542v1#page=6>) · arXiv 1810.11542v1 · Section 3, Theorem 4, and Section 4, Conclusions, pp. 5–7, p. 6.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-659) · [All questions](../../../README.md)
