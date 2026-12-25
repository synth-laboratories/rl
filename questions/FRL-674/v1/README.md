# What is the exact minimax detection delay of constrained-sampling multi-stream quickest change detection with an unknown sparse post-change subset?

FRL-674 · Revision 1 · Open question · Adapted from the formulation of 20 Apr 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-674.html)

Exploration › Quickest change detection · Constrained multi-stream sensing · Minimax detection delay

Single-stream finite-γ Pollak minimax quickest change detection was solved in 2026, yet high-dimensional active-sensing detection—observing only m of N streams per step with an unknown sparse affected subset and unknown post-change parameters—still lacks exact first- and second-order minimax optimality.

## Formulation

Monitor N independent data streams {X_{i,t}} with known pre-change laws f_{0,i}. At an unknown deterministic change-point ν ≥ 0, an unknown sparse subset S ⊆ [N] of size k = |S| switches to post-change laws f_{1,i}^{θ_i} with unknown parameters θ_i in Θ_i. Under active sensing budget m (1 ≤ m ≤ N), at each step t the detector adaptively selects a subset A_t ⊆ [N] of size at most m, observes {X_{i,t} : i in A_t}, and stops at an adapted time τ satisfying average run length E_∞[τ] ≥ γ. Measure worst-case average detection delay WADD_{S,θ}(τ, A) = sup_{ν≥0} ess sup E_{ν,S,θ}[(τ − ν)^+ | F_ν].

$$
\inf_{\tau, A:\,\mathbb{E}_\infty[\tau]\ge\gamma,\,|A_t|\le m}\ \sup_{\nu\ge 0}\operatorname{ess\,sup}\mathbb{E}_{\nu,S,\theta}\bigl[(\tau-\nu)^+\mid\mathcal{F}_\nu\bigr].
$$

Establish the exact minimax lower bound on WADD_{S,θ}(τ, A) jointly in (N, m, k, γ, I(θ))—capturing both the leading log γ confirmation rate and the sharp search-time overhead to locate the unknown subset S—and design a tractable active-sensing stopping rule attaining this bound uniformly across all (S, θ) without knowing k or a positive lower bound on the KL divergence I(θ).

## What the evidence establishes

- **Xie & Siegmund · 10 Jul 2012** · [Sections 1–4 and Discussion, p. 23, p. 23](<https://arxiv.org/pdf/1207.2386v1#page=23>) — Analyzes mixture-CUSUM detection for sparse unknown post-change subsets under full multi-sensor observation and notes structural misspecification trade-offs as open.
- **Kartzman et al. · 30 Jan 2026** · [Abstract, p. 1, Section 1, p. 2, and Future work, p. 13, p. 2](<https://arxiv.org/pdf/2601.22561v1#page=2>) — Proposes an approximately optimal single-stream-at-a-time bandit QCD rule for Gaussian streams with unknown shift magnitude without separation lower bounds, leaving exact minimax optimality and non-Gaussian extensions open.
- **Halme & Koivunen · 20 Apr 2026** · [Section VII, Conclusion, p. 20, p. 20](<https://arxiv.org/pdf/2604.18008v1#page=20>) — Surveys high-dimensional multi-stream QCD under sparsity and sensing constraints, identifying computationally tractable procedures with exact optimality guarantees as open.
- **Tajer · 30 Aug 2026** · [Abstract, p. 1, and Section 1, p. 2, p. 2](<https://arxiv.org/pdf/2608.29491v1#page=2>) — Resolves non-asymptotic finite-γ Pollak minimax optimality in the single-stream setting via variational survival representations, isolating multi-stream active sensing as the primary remaining frontier.

Single-stream (N = 1) finite-γ Pollak optimality, fully observed (m = N) multi-sensor procedures, and algorithms requiring known post-change distributions or separation lower bounds do not settle constrained-sampling multi-stream minimax optimality.

## Source

Topi Halme, Visa Koivunen · [Multi-stream Quickest Change Detection: Foundations and Recent Advances](<https://arxiv.org/pdf/2604.18008v1#page=20>) · arXiv 2604.18008v1 · Sections IV–VI and Conclusion, p. 20.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-674) · [All questions](../../../README.md)
