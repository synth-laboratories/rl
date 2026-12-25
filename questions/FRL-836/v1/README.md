# Can fixed-confidence pure exploration match Theorem 33.5 in finite time without ad-hoc forced exploration, and what characterizes instance-dependent simple regret?

FRL-836 · Revision 1 · Open question · Adapted from the formulation of Jul 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-836.html)

Exploration › Finite-time fixed-confidence tightness and simple-regret law · Finite-armed stochastic pure exploration under fixed confidence and fixed budget · Finite-δ matching of Theorem 33.5 and instance-dependent distribution of Δ_{A_{n+1}}

In fixed-confidence best-arm identification, Track-and-Stop matches the non-asymptotic lower bound c*(ν) log(1/(4δ)) only as δ → 0 while relying on arbitrary C t^p forced exploration that leaves loose finite-δ bounds. In parallel, fixed-budget pure exploration still lacks tight instance-dependent upper and lower bounds on simple regret E[Δ_{A_{n+1}}] and the full distribution of Δ_{A_{n+1}}.

## Formulation

Let ν = (ν_1, ..., ν_k) in E be a k-armed stochastic bandit with optimal arm i*(ν) and suboptimality gaps Δ_i = μ_{i*} − μ_i. Under fixed confidence δ in (0, 1), every δ-sound policy (π, τ, ψ) satisfies Theorem 33.5's non-asymptotic lower bound E_ν^π[τ] ≥ c*(ν) log(1/(4δ)), where c*(ν)^(−1) = sup_{α in P_{k−1}} inf_{ν' in E_alt(ν)} ∑_i α_i D(ν_i, ν'_i). Under fixed budget n, the learner recommends A_{n+1} with simple regret R_n^{simple}(π, ν) = E_ν^π[Δ_{A_{n+1}}] and suboptimality law Law(Δ_{A_{n+1}}).

$$
\mathbb{E}_\nu^\pi[\tau]\ge c^*(\nu)\log\frac{1}{4\delta}\ \text{(finite-time tight)},\qquad R_n^{\mathrm{simple}}(\pi,\nu)=\mathbb{E}_\nu^\pi[\Delta_{A_{n+1}}],\ \mathbb{P}_\nu^\pi(\Delta_{A_{n+1}}>\varepsilon).
$$

First, determine the extent to which finite-time fixed-confidence best-arm identification upper bounds can match Theorem 33.5's non-asymptotic lower bound at moderate δ without arbitrary C t^p forced-exploration schedules. Second, establish matching instance-dependent upper and lower bounds on fixed-budget simple regret E_ν^π[Δ_{A_{n+1}}]—and characterize the sharp tail distribution of Δ_{A_{n+1}} across arbitrary gap profiles—beyond the exponentially loose reduction (max_i Δ_i) P(Δ_{A_{n+1}} ≠ 0).

## What the evidence establishes

- **Kaufmann et al. · Jan 2016** · [Theorem 12 and Section 4, pp. 18–22, p. 18](<https://www.jmlr.org/papers/volume17/kaufman16a/kaufman16a.pdf#page=18>) — Establishes the fundamental change-of-measure KL sample-complexity lower bounds for fixed-confidence pure exploration in multi-armed bandit models.
- **Degenne et al. · Dec 2019** · [Equation (1), p. 2, and Theorem 2, p. 6, p. 2](<https://papers.neurips.cc/paper_files/paper/2019/file/8d1de7457fa769ece8d93a13a59c8552-Paper.pdf#page=2>) — Eliminates per-round saddle-point optimization via online-learning game solvers to obtain non-asymptotic Track-and-Stop bounds, still carrying non-matching lower-order finite-time overhead relative to Theorem 33.5.
- **Lattimore & Szepesvári · Jul 2020** · [Chapter 33, Theorem 33.5, PDF p. 416, and Section 33.4, Notes 5, 7, and 9, PDF pp. 423–424, p. 424](<https://tor-lattimore.com/downloads/book/book.pdf#page=424>) — Presents the non-asymptotic fixed-confidence lower bound and explicitly poses finite-time matching of Theorem 33.5 without ad-hoc C t^p forced exploration, plus instance-dependent bounds on simple regret and the distribution of Δ_{A_{n+1}}, as open.
- **Zhao et al. · Jul 2023** · [Theorem 1, p. 4, and Theorem 11, p. 30, p. 4](<https://proceedings.mlr.press/v202/zhao23g/zhao23g.pdf#page=4>) — Proves parameter-free Sequential Halving guarantees for returning an ε-good arm under fixed budgets, while leaving a tight instance-dependent minimax characterization of E[Δ_{A_{n+1}}] and its full tail law open.

Asymptotic δ → 0 Track-and-Stop or Top-Two optimality, worst-case O(√(k/n)) simple-regret bounds, Bayesian prior-averaged simple-regret rates, or fixed-budget exact-identification error exponents do not resolve finite-time Theorem 33.5 tightness or the frequentist instance-dependent distribution of Δ_{A_{n+1}}.

## Source

Tor Lattimore, Csaba Szepesvári · [Bandit Algorithms](<https://tor-lattimore.com/downloads/book/book.pdf#page=424>) · Cambridge University Press, 2020 · Chapter 33, Section 33.4, Notes 5, 7, and 9, printed pp. 414–415 (PDF pp. 423–424), p. 424.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-836) · [All questions](../../../README.md)
