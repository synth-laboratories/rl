# How costly are small errors when bandit feedback can be revised?

FRL-536 · Revision 1 · Open question · Adapted from the formulation of 27 May 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-536.html)

Learning theory › Online learning · Adversarial multi-armed bandits with revisable losses · Minimax expected regret

A bandit receives a preliminary loss estimate after every play and may get several revisions before the true loss arrives. How much regret can small errors in these estimates force?

## Formulation

Fix K ≥ 2 arms, T rounds, an integer correction window D ≥ 1, an error cap ε ∈ (0,1), and an inaccuracy budget B ≥ 0. Before play, an oblivious adversary fixes true loss vectors ℓₛ ∈ [0,1]ᴷ and report vectors zₛ,ᵤ ∈ [0,1]ᴷ for s ≤ u ≤ T. After playing arm Aᵤ in round u, the learner receives zₛ,ᵤ(Aₛ) for every s ≤ u, labeled by s. Earlier reports remain available. Require zₛ,ᵤ = ℓₛ if u−s ≥ D and ‖zₛ,ᵤ−ℓₛ‖₂ ≤ ε otherwise. For each report let eₛ,ᵤ = ‖zₛ,ᵤ−ℓₛ‖₂. Sum eₛ,ᵤ/(1+eₛ,ᵤ) over 1 ≤ s ≤ u ≤ T−1 and require the sum to be at most B. Reports sent after the last play cannot influence any decision, so the budget ends at T−1. The learner knows K, T, D, ε and B.

$$
\inf_{\mathcal{A}}\sup_{(\ell,z)\,\text{admissible}}\left( \mathbb E_{\mathcal A}\sum_{t=1}^{T}\ell_t(A_t)-\min_{a\in[K]}\sum_{t=1}^{T}\ell_t(a)\right)
$$

What is the order of the displayed minimax expected regret up to factors polylogarithmic in K and T, uniformly over D, B and ε when T ≥ cK(1+D)⁴ for a sufficiently large universal constant c? In particular, can one improve the square-root dependence on KT+B at fixed budget B when the per-report cap ε is small?

## What the evidence establishes

- **Bar-On & Mansour · Feb 2025** · [Corollary 8, Section 3.1.2 (inaccuracy definition on p. 6 and Theorem 7 on p. 8), p. 9](<https://raw.githubusercontent.com/mlresearch/v272/main/assets/bar-on25a/bar-on25a.pdf#page=9>) — With a supplied bound on total inaccuracy and a short enough correction window, Evolving FTRL gives expected regret of order √(KT+B) up to logarithms. This upper bound also holds with a cap on each report error.
- **Bar-On & Mansour · Feb 2025** · [Section 4.1, paragraph after Corollary 11, and Section 4.2, Corollary 12, p. 10](<https://raw.githubusercontent.com/mlresearch/v272/main/assets/bar-on25a/bar-on25a.pdf#page=10>) — One preliminary hint per play with fixed-lag correction is a special case. For permanent corruption, a different bound is O(√(KT)+C), where C sums the immediate errors in the maximum norm. It does not price successive revisions.
- **Zimmert & Seldin · Aug 2020** · [Theorems 1–2, Sections 4.1–4.2, p. 5](<https://proceedings.mlr.press/v108/zimmert20a/zimmert20a.pdf#page=5>) — For delayed losses, the regret guarantee pays for waiting without a numerical report and can improve by skipping a small number of long waits. Bounded-error preliminary estimates supply information during the wait.
- **Esposito et al. · Jul 2023** · [Theorems 5.2 and 5.5, and Section 2 (pp. 2–3), p. 7](<https://proceedings.mlr.press/v202/esposito23a/esposito23a.pdf#page=7>) — With a finite intermediate state signal and fixed delay, lower bounds depend on how the signal maps to the final loss. A signal category does not impose a small pointwise error in the numerical report.

The pointwise Euclidean error cap, known parameters, exact correction deadline and short-window regime specify a version of the authors’ small-error question. Reports revise earlier losses and always retain their round labels. Regret uses the true losses and a fixed-arm hindsight comparator. The error budget includes every arm, although the learner observes only the played coordinate of each report.

## Source

Yogev Bar-On, Yishay Mansour · [Non-stochastic Bandits With Evolving Observations](<https://raw.githubusercontent.com/mlresearch/v272/main/assets/bar-on25a/bar-on25a.pdf#page=11>) · ALT 2025, PMLR 272:204–227 · Section 5, first follow-up question, p. 11.

[Original formulation · May 2024 preprint, p. 10](<https://arxiv.org/pdf/2405.16843v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-536) · [All questions](../../../README.md)
