# How do finite-width feature learning and non-stationary online RL data streams break the distributional equivalence among Random Network Distillation, deep ensembles, and Bayesian posteriors?

FRL-780 · Revision 1 · Open question · Adapted from the formulation of 23 Feb 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-780.html)

Exploration › Finite-width and online-RL breakdown of RND–ensemble–Bayesian equivalence · Finite-width neural Random Network Distillation trained on non-stationary RL streams · Non-asymptotic TV/W_2 divergence Δ_RND and regret-valid epistemic uncertainty calibration

On fixed datasets in the infinite-width NTK limit under full-batch gradient flow, multi-headed Random Network Distillation (RND) is distributionally equivalent to deep ensembles and, with kernel-aligned targets, exact Bayesian NTK-GP posteriors. Quantifying how finite-width feature learning and non-stationary, policy-coupled online RL streams break this equivalence—and when RND remains a regret-valid epistemic bonus—remains open.

## Formulation

In multi-headed RND, a predictor network u(x; ϑ) of width n and output dimension K is trained by gradient descent to match a fixed random target g(x; ψ_0), yielding intrinsic novelty bonus ε̄_n^2(x; ϑ_t, ψ_0) = (1/K) Σ_{i=1}^K (u_i(x; ϑ_t) − g_i(x; ψ_0))^2. On a fixed dataset X in the infinite-width NTK limit (n → ∞), (1/2) ε̄^2(x; ϑ_∞, ψ_0) has the exact scaled χ^2(K) law of an ensemble variance σ̄_f^2(x; θ_∞^{1…K+1}) of K + 1 independent networks, and kernel-aligned targets recover the exact NTK Gaussian-process posterior predictive distribution. Practical RL instead trains finite-width (n finite) feature-learning networks via minibatch SGD on non-stationary policy-coupled streams X_t.

$$
\Delta_{\mathrm{RND}}(x;n,X_t):=d_{\mathrm{TV}/W_2}\bigl(\mathcal{L}(\tfrac{1}{2}\bar{\epsilon}_n^2(x;\vartheta_t,\psi_0)),\,\mathcal{L}(\bar{\sigma}_{f,n}^2(x;\theta_t))\bigr)\quad\text{for finite }n,\ X_t\sim\pi_t.
$$

Quantify non-asymptotically how finite-width feature learning (outside the lazy NTK regime) and non-stationary policy-coupled online RL streams X_t with SGD updates cause RND prediction errors, deep ensemble variances, and true Bayesian posteriors to diverge, and establish conditions under which ε̄_n^2(x; ϑ_t, ψ_0) remains a calibrated, non-collapsing epistemic uncertainty bonus for provable regret minimization.

## What the evidence establishes

- **Zanger et al. · 26 Feb 2026** · [Section 3.1, Theorem 3.4, pp. 4–5, Section 7, p. 8, and Appendix A, p. 12, p. 8](<https://arxiv.org/pdf/2602.19964v2#page=8>) — Proves the exact static infinite-width NTK distributional equivalence among multi-headed RND, deep ensembles, and Bayesian NTK-GP posteriors, explicitly posing finite-width feature learning and non-stationary online RL streams as open.
- **Fang et al. · 16 May 2025** · [Section 7, p. 10, p. 10](<https://arxiv.org/pdf/2505.11044v1#page=10>) — Addresses RND bonus inconsistency via random distribution distillation in tabular and independent-normal settings while explicitly leaving correlated finite-width neural target distributions open.
- **Lobel et al. · 5 Jun 2023** · [Sections 3–4, pp. 4–7, p. 7](<https://arxiv.org/pdf/2306.03186v1#page=7>) — Derives pseudocount exploration bonuses from Rademacher regression objectives in high-dimensional RL without resolving finite-width feature drift or Bayesian calibration under non-stationary online data.

Static infinite-width NTK lazy-regime equivalences under full-batch gradient flow on fixed datasets, tabular count-bonus analyses, or empirical RND regularizers without non-asymptotic finite-width and online-RL calibration bounds do not settle these questions.

## Source

Moritz A. Zanger, Yijun Wu, Pascal R. Van der Vaart, Wendelin Boehmer, Matthijs T. J. Spaan · [On the Equivalence of Random Network Distillation, Deep Ensembles, and Bayesian Inference](<https://arxiv.org/pdf/2602.19964v2#page=8>) · arXiv 2602.19964v2 · Section 3.1, Theorem 3.4, pp. 4–5, Section 7, p. 8, and Appendix A, p. 12.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-780) · [All questions](../../../README.md)
