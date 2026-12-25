# What are the exact minimax and ill-posedness-adaptive convergence rates for proximal causal functional estimation in the low-smoothness regime?

FRL-686 · Revision 1 · Open question · Adapted from the formulation of 10 Feb 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-686.html)

Learning theory › Proximal causal inference · Ill-posed bridge equations · Adaptive minimax functional rate

Semiparametric proximal causal inference achieves √n-efficiency when outcome and treatment bridge functions are sufficiently smooth relative to conditional-operator ill-posedness. Pinning down the exact minimax rate across the full smoothness and ill-posedness phase diagram—and adapting to unknown ill-posedness degree—remains open.

## Formulation

Observe n i.i.d. tuples (X_i, A_i, Z_i, W_i, Y_i) under unmeasured confounding U with treatment-inducing proxy Z and outcome-inducing proxy W. The average treatment effect ψ_0 = E[Y(1) − Y(0)] is identified via dual Fredholm bridge equations (T_a h_0)(Z, X) = E[Y | Z, A = a, X] and (T_a^* q_0)(W, X) = 1 / P(A = a | W, X). Assume h_0 and q_0 lie in d-dimensional Hölder or Sobolev balls of smoothness s_h, s_q strictly above 0 and the singular values of T_a decay as σ_k(T_a) ≍ k^{−ζ/d} (mild ill-posedness of degree ζ strictly above 0) or exponentially.

$$
(T_a h_0)(Z,X)=\mathbb{E}[Y\mid Z,A=a,X],\quad (T_a^* q_0)(W,X)=\frac{1}{\mathbb{P}(A=a\mid W,X)},\quad \sigma_k(T_a)\asymp k^{-\zeta/d}.
$$

Determine the exact minimax estimation rate inf_{ψ̂} sup_{(h_0, q_0, T)} E[(ψ̂ − ψ_0)^2]^{1/2} across all (s_h, s_q, ζ, d), including the exact √n-estimability elbow as a function of (s_h, s_q, ζ, d). Furthermore, determine whether a data-driven estimator can adapt to unknown (s_h, s_q, ζ) up to logarithmic factors, and characterize how the minimax rate scales with horizon H in longitudinal dynamic treatment regimes.

## What the evidence establishes

- **Chen & Christensen · 13 Aug 2015** · [Section 2.2.3, Theorem 2.1, p. 10, and Corollary 2.1, p. 11, p. 10](<https://arxiv.org/pdf/1508.03365v1#page=10>) — Establishes minimax sup-norm convergence rates and sieve adaptivity for nonparametric instrumental-variable regression under mild and severe ill-posedness.
- **Cui et al. · 17 Nov 2020** · [Section 3, Theorem 3.1, p. 14, and Section 8, Discussion, p. 26, p. 14](<https://arxiv.org/pdf/2011.08411v1#page=14>) — Derives nonparametric proximal identification, the efficient influence function, and doubly robust √n estimation under bridge-function completeness and regularity, noting longitudinal extensions as future work.
- **Kallus et al. · 25 Mar 2021** · [Section 5, Theorems 1–2, pp. 14–15, and Section 8, p. 24, p. 15](<https://arxiv.org/pdf/2103.14029v1#page=15>) — Introduces minimax learning estimators for outcome and treatment bridge functions without completeness, bounding finite-sample error via projected and ill-posedness measures.
- **Bennett et al. · 10 Feb 2023** · [Section 5, Theorems 1–2, pp. 8–9, and Section 6, Discussions, p. 10, p. 9](<https://arxiv.org/pdf/2302.05404v1#page=9>) — Establishes L2 convergence guarantees for minimax IV regression without uniqueness or closedness under source conditions, explicitly leaving minimax rate optimality open.

Regular √n-efficient estimators requiring high-smoothness product-rate assumptions, unconfounded (ζ = 0) higher-order influence function bounds, and projected-risk bounds alone do not settle the low-smoothness ill-posed minimax phase diagram or adaptation to unknown ζ.

## Source

Andrew Bennett, Nathan Kallus, Xiaojie Mao, Whitney Newey, Vasilis Syrgkanis, Masatoshi Uehara · [Minimax Instrumental Variable Regression and L2 Convergence Guarantees without Identification or Closedness](<https://arxiv.org/pdf/2302.05404v1#page=9>) · arXiv 2302.05404v1 · Section 5, Theorem 2, p. 9, and Section 6, Discussions, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-686) · [All questions](../../../README.md)
