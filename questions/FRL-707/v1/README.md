# What is the exact minimax trade-off between finite-window coverage error and strongly-adaptive dynamic pinball regret in online conformal prediction under delay and policy shift?

FRL-707 · Revision 1 · Open question · Adapted from the formulation of 1 Jun 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-707.html)

Learning theory › Online conformal prediction · Adversarial, delayed, and policy-shifted sequential scores · Finite-window coverage versus dynamic pinball regret

Strongly adaptive online conformal methods and τ-delayed ACI guarantee long-run coverage, yet achieving simultaneously optimal finite-window coverage and dynamic pinball regret under unknown path-length and delay with bounded non-vacuous thresholds—and breaking horizon blowup under sequential RL policy shifts—remains open.

## Formulation

Over T sequential rounds, non-exchangeable, adversarial, or policy-shifted Markovian nonconformity scores s_1, …, s_T in [0, B] arrive sequentially. At round t, the learner outputs a bounded threshold q_t in [0, B], incurs miscoverage indicator err_t equal to 1 when s_t exceeds q_t and 0 otherwise, pays pinball loss ρ_α(s_t, q_t) = α(s_t − q_t)_+ + (1 − α)(q_t − s_t)_+, and observes s_t after feedback delay τ ≥ 0. On every contiguous window I = [a, b] ⊆ [T], compare finite-window coverage error CovErr(I) = |(1/|I|) ∑_{t in I} err_t − α| against dynamic pinball regret DReg(I; q*) relative to comparator path-length P_I = ∑_{t=a}^{b−1} |q*_{t+1} − q*_t|.

$$
\mathrm{CovErr}(I):=\left|\frac{1}{|I|}\sum_{t\in I}\mathbf{1}\{s_t>q_t\}-\alpha\right|,\qquad \mathrm{DReg}(I;q^*):=\sum_{t\in I}\bigl(\rho_\alpha(s_t,q_t)-\rho_\alpha(s_t,q_t^*)\bigr).
$$

Does a parameter-free online conformal algorithm outputting bounded non-vacuous thresholds q_t in [0, B] simultaneously achieve optimal dynamic pinball regret Õ(√((τ + 1)(1 + P_I)|I|)) and optimal finite-window coverage error across every window I ⊆ [T], or what exact Pareto lower bound couples CovErr(I) and DReg(I; q*)? Furthermore, under sequential RL policy shift over horizon H, can martingale-weighted conformal methods break the horizon blowup of total-variation non-exchangeability bounds?

## What the evidence establishes

- **Gibbs & Candès · 1 Jun 2021** · [Section 4, Proposition 4.1, p. 6, and Section 6, Discussion, p. 9, p. 9](<https://arxiv.org/pdf/2106.00170v1#page=9>) — Introduces Adaptive Conformal Inference with O(1/(γ T)) long-run coverage error and poses delayed feedback and optimal distribution-shift adaptivity as open problems.
- **Barber et al. · 27 Feb 2022** · [Section 4, Theorem 2a, p. 16, and Section 5, p. 21, p. 16](<https://arxiv.org/pdf/2202.13415v1#page=16>) — Quantifies conformal coverage degradation beyond exchangeability via weighted total-variation gaps and leaves data-dependent weighting open.
- **Gibbs & Candès · 17 Aug 2022** · [Section 3, Theorems 3.1–3.2, pp. 7–9, p. 7](<https://arxiv.org/pdf/2208.08401v1#page=7>) — Develops expert-aggregation DtACI for multi-scale local-window coverage and regret under unknown shift rates without simultaneous optimal dynamic pinball regret.
- **Bhatnagar et al. · 15 Feb 2023** · [Section 4, Proposition 4.1 and Theorems 4.2–4.3, pp. 6–7, and p. 11, p. 7](<https://arxiv.org/pdf/2302.07869v1#page=7>) — Introduces strongly adaptive online conformal prediction (SAOCP) targeting local-interval pinball regret and coverage simultaneously, leaving optimal radius and stronger coverage guarantees open.
- **Angelopoulos et al. · 31 Jul 2023** · [Section 2, Theorem 1, p. 3, and Section 3, Proposition 1, p. 6, p. 3](<https://arxiv.org/pdf/2307.16895v1#page=3>) — Frames online quantile tracking as conformal PID control with scorecasting and bounded-score coverage guarantees without a tight minimax dynamic-regret-versus-coverage Pareto curve.
- **Halabi & Brandt · 7 Sept 2026** · [Section 1, pp. 3–4, and Section 3, p. 10, p. 10](<https://arxiv.org/pdf/2609.07251v1#page=10>) — Decomposes τ-delayed ACI into τ interleaved recursions with finite-sample coverage bounds and a delay-to-memory diagnostic, leaving joint minimax dynamic regret under delay open.

Methods that push thresholds to ±∞ (producing vacuous prediction sets), guarantees limited to static pinball regret or zero delay, and total-variation coverage bounds scaling poorly with horizon H do not settle the joint Pareto frontier.

## Source

Isaac Gibbs, Emmanuel J. Candès · [Adaptive Conformal Inference Under Distribution Shift](<https://arxiv.org/pdf/2106.00170v1#page=9>) · arXiv 2106.00170v1 · Section 4, Proposition 4.1, p. 6, and Section 6, Discussion, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-707) · [All questions](../../../README.md)
