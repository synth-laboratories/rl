# Do N-player closed-loop Nash equilibria of non-monotone mean-field games converge at a quantitative rate and select a canonical equilibrium?

FRL-638 · Revision 1 · Open question · Adapted from the formulation of 7 Jul 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-638.html)

Markov chains › Mean-field games · Non-monotone closed-loop N-player games · Wasserstein rate and selection

Under Lasry–Lions or displacement monotonicity, smooth master equations give quantitative convergence rates from N-player closed-loop Nash equilibria to the unique mean-field equilibrium. Without monotonicity or uniqueness, compactness yields only qualitative weak subsequential limits. Do quantitative rates and general equilibrium selection principles hold?

## Formulation

Consider a symmetric N-player stochastic differential game on [0, T] with dynamics dX_t^i = b(t, X_t^i, μ_t^N, α_t^i) dt + σ dW_t^i + σ_0 dW_t^0 driven by empirical measure μ_t^N = (1/N) ∑_{j=1}^N δ_{X_t^j}, non-degenerate idiosyncratic noise σ greater than 0, and smooth bounded Lipschitz costs that violate Lasry–Lions and displacement monotonicity so that the limiting set E_MFG of weak mean-field equilibria is non-singleton. Players use Markovian closed-loop feedback policies α_t^i = φ^i(t, X_t^1, …, X_t^N).

$$
\mathrm{dist}_{W_1}\!\bigl(\mathcal{L}(\mu^N),\, \mathcal{E}_{\mathrm{MFG}}\bigr) \le C N^{-\beta} \qquad (\beta > 0),
$$

For smooth non-monotone N-player closed-loop differential games without uniqueness, does the 1-Wasserstein distance from N-player Nash empirical-measure laws to E_MFG decay at an explicit algebraic rate O(N^(−β)), and which weak mean-field equilibria can arise as limits of N-player Markovian approximate Nash equilibria?

## What the evidence establishes

- **Lacker & Flem · 7 Jul 2021** · [Section 1, p. 4, p. 4](<https://arxiv.org/pdf/2107.03273v1#page=4>) — Proves every subsequential limit of N-player closed-loop approximate Nash equilibria with common noise is a weak MFG equilibrium, leaving rates and realizability of all weak equilibria open.
- **Laurière et al. · 25 May 2022** · [Section 6, Conclusion and perspectives, p. 37, p. 37](<https://arxiv.org/pdf/2205.12944v1#page=37>) — Surveys learning in mean-field games and highlights non-monotone multi-equilibrium convergence and finite-N approximation guarantees as central open challenges.
- **Yardim et al. · 29 Dec 2022** · [Section 5, Discussion, p. 10, p. 10](<https://arxiv.org/pdf/2212.14449v1#page=10>) — Establishes independent policy mirror ascent convergence under contraction and regularization while leaving unregularized non-monotone stationary equilibria open.

Monotone or small-horizon games with classical smooth master equations are already settled quantitatively. General discrete-time computation of Lipschitz mean-field Nash equilibria is already PPAD-complete and excluded.

## Source

Daniel Lacker, Luc Le Flem · [Closed-loop convergence for mean field games with common noise](<https://arxiv.org/pdf/2107.03273v1#page=4>) · arXiv 2107.03273v1 · Section 1, p. 4.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-638) · [All questions](../../../README.md)
