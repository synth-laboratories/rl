# What is the exact sample complexity of differentially private PAC learning, and can any finite concept class force a superpolynomial gap over VC(C) + log* |C|?

FRL-694 · Revision 1 · Open question · Adapted from the formulation of Jul 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-694.html)

Learning theory › Differentially private PAC learning · Finite binary concept classes under approximate DP · Private PAC sample complexity

Approximate differentially private PAC learnability is qualitatively equivalent to finite Littlestone dimension, yet quantitatively the universal bounds span Ω(VC(C) + log* LD(C)) to min{Õ(LD(C)^6), O(log |C|)}. Whether any finite concept class forces sample complexity near log |C| or polynomial in LD(C) remains open.

## Formulation

Let X be a domain and C ⊆ {0, 1}^X be a finite binary concept class with Vapnik–Chervonenkis dimension VC(C) and Littlestone dimension LD(C) satisfying VC(C) ≤ LD(C) ≤ log_2 |C|. Fix constant accuracy α = 1/10, confidence β = 1/10, and approximate differential privacy parameters ε = 1/10 and δ = n^{−ω(1)} (or δ ≪ 1/n). Let n_DP(C) denote the smallest sample size n for which an (ε, δ)-differentially private learner (possibly improper) achieves population error at most α with probability at least 1 − β over S ~ D^n for every realizable distribution D over X × {0, 1}.

$$
\Omega\!\bigl(\mathrm{VC}(C)+\log^{*}\mathrm{LD}(C)\bigr)\ \le\ n_{\mathrm{DP}}(C)\ \le\ \min\!\bigl\{\widetilde{O}(\mathrm{LD}(C)^6),\ O(\log |C|)\bigr\}.
$$

What combinatorial quantity tightly characterizes n_DP(C) for every finite concept class C? Specifically, does there exist a sequence of finite classes {C_κ} with log |C_κ| superpolynomial in VC(C_κ) whose private PAC sample complexity is Ω(log |C_κ|)—or even superpolynomial in VC(C_κ) + log* |C_κ|—or does the universal upper bound collapse from Õ(LD(C)^6) to a subpolynomial function of LD(C)?

## What the evidence establishes

- **Alon et al. · 4 Jun 2018** · [Abstract, p. 1, and Theorem 1, p. 3, p. 3](<https://arxiv.org/pdf/1806.00949v1#page=3>) — Proves that every (ε, δ)-DP learner (even improper) for a class of Littlestone dimension d requires Ω(log* d) examples, showing thresholds over the integers are not privately learnable.
- **Bun et al. · 1 Mar 2020** · [Section 1.1, Theorem 1, p. 3, and Future Work, p. 18, p. 3](<https://arxiv.org/pdf/2003.00563v1#page=3>) — Establishes the converse via global stability, proving every class with finite Littlestone dimension d is privately learnable with 2^{O(d)} samples and posing sharper quantitative bounds as a central open question.
- **Ghazi et al. · 7 Dec 2020** · [Section 1.1, Theorem 1.1, p. 2, and Discussion, p. 30, p. 2](<https://arxiv.org/pdf/2012.03893v1#page=2>) — Reduces the universal proper approximate-DP sample-complexity upper bound from exponential to Õ(d^6) via irreducibility, while leaving a tight combinatorial characterization open.
- **Nissim et al. · Jul 2026** · [Section 2, Open Questions 1–2, pp. 3–4, p. 3](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/nissim26a/nissim26a.pdf#page=3>) — Poses as a COLT 2026 Invited Open Problem whether any finite concept class family has private PAC sample complexity Ω(log |C_κ|) or superpolynomial in VC(C_κ) + log* |C_κ|.

Qualitative equivalence theorems for infinite classes, pure-DP (δ = 0) representation-dimension bounds, or bounds restricted to proper learners do not resolve the quantitative approximate-DP sample complexity of arbitrary finite classes.

## Source

Kobbi Nissim, Uri Stemmer, Eliad Tsfadia · [Invited Open Problem: Does Differential Privacy Make PAC Learning Much Harder?](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/nissim26a/nissim26a.pdf#page=3>) · COLT 2026 · PMLR 336 · Section 2, Open Questions 1–2, pp. 3–4.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-694) · [All questions](../../../README.md)
