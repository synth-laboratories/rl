# Does the sample-based Best-of-n KL estimator upper-bound true KL divergence in expectation, and does W_0(D) universally bound the discrete win-rate–KL Pareto frontier?

FRL-746 · Revision 1 · Conjecture · Adapted from the formulation of 3 Jan 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-746.html)

Learning theory › Best-of-n KL estimation and Pareto frontier · Discrete finite-support reference distributions under Best-of-n selection · Expected KL upper bound and universal win-rate–KL envelope

Best-of-n sampling is the canonical test-time compute alignment baseline, yet its folklore KL formula log n − (n − 1)/n is only an upper bound on discrete distributions. Whether the sample-observable estimator d_n(ε_n) universally upper-bounds true KL in expectation and whether W_0(D) = ℓ^(−1)(D) tightly envelopes the discrete win-rate–KL tradeoff remain open conjectures.

## Formulation

Fix a prompt x, a discrete reference model π_ref(· | x) supported on a finite response set Y*, and a reward r(x, y) with unique values on Y*. Best-of-n policy π^(n)(· | x) draws n i.i.d. samples y_1, ..., y_n from π_ref and returns y = argmax_i r(x, y_i), with observed base probability ε_n = π_ref(y | x). Define d_n(ε) = (1 − ε)^n (log n + (n − 1) log(1 − ε) − (n − 1)/n) + (1 − (1 − ε)^n) log((1 − (1 − ε)^n)/ε), the win rate W_r(π^(n) ‖ π_ref) against π_ref under r, and ℓ(τ) = log(τ/(1 − τ)) + 1/τ − 2 on [1/2, 1) with inverse W_0 = ℓ^(−1).

$$
D_{\mathrm{KL}}(\pi^{(n)}\|\pi_{\mathrm{ref}})\le \mathbb{E}[\widehat{D}_{\mathrm{KL}}(\varepsilon_n)],\qquad \mathcal{W}_r(\pi^{(n)}\|\pi_{\mathrm{ref}})\le W_0\bigl(D_{\mathrm{KL}}(\pi^{(n)}\|\pi_{\mathrm{ref}})\bigr).
$$

First (Conjecture 4.4), for every discrete reference distribution π_ref and every n ≥ 1, does E_{y ~ π^(n)}[d_n(ε_n)] upper-bound D_KL(π^(n) ‖ π_ref)? Second (Conjecture 7.2), does W_0(D_KL(π^(n) ‖ π_ref)) universally upper-bound the win rate W_r(π^(n) ‖ π_ref) across all discrete reference models and all n ≥ 1?

## What the evidence establishes

- **Beirami et al. · 29 May 2025** · [Theorem 3.1, Corollary 4.2, Conjecture 4.4, p. 4, and Conjecture 7.2, p. 8, p. 4](<https://arxiv.org/pdf/2401.01879v3#page=4>) — Disproves the folklore KL equality, proves D_KL ≤ min{log n − (n − 1)/n, d_n(ε_∞)} and looser sample bounds, and poses Conjectures 4.4 and 7.2 for the observable estimator d_n(ε_n) and win-rate–KL frontier W_0.
- **Mroueh · 9 Jun 2024** · [Theorem 1, p. 5, and Theorem 2, p. 8, p. 5](<https://arxiv.org/pdf/2406.05883v1#page=5>) — Establishes information-theoretic f-divergence and reward-improvement bounds for Best-of-n via order statistics and Rényi representations, without resolving the discrete estimator inequality or universal W_0 curve.
- **Gui et al. · 1 Nov 2024** · [Theorems 1–2, pp. 5–6, p. 5](<https://arxiv.org/pdf/2406.00832v3#page=5>) — Characterizes continuous-limit win-rate versus KL curves for Best-of-n and KL-regularized tilting, where continuous densities satisfy exact log n − (n − 1)/n rather than the discrete finite-support regime.
- **Aminian et al. · 8 Jul 2025** · [Sections 3–4, pp. 4–8, p. 5](<https://arxiv.org/pdf/2507.05913v1#page=5>) — Derives KL-divergence and regret guarantees for temperature-smoothed Soft Best-of-N, leaving the sharp discrete hard Best-of-n Conjectures 4.4 and 7.2 open.

Continuous-distribution analyses where D_KL = log n − (n − 1)/n holds identically, bounds requiring the unobservable maximum-reward probability ε_∞ = π_ref(y_max | x), looser sample estimators that retain additive (n − 1)/n slack, or smoothed Soft Best-of-N variants do not settle Conjectures 4.4 and 7.2 for discrete hard Best-of-n.

## Source

Ahmad Beirami, Alekh Agarwal, Jonathan Berant, Alexander D'Amour, Jacob Eisenstein, Chirag Nagpal, Ananda Theertha Suresh · [Theoretical Guarantees on the Best-of-n Alignment Policy](<https://arxiv.org/pdf/2401.01879v3#page=4>) · ICML 2025 · arXiv 2401.01879v3 · Conjecture 4.4, p. 4, and Conjecture 7.2, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-746) · [All questions](../../../README.md)
