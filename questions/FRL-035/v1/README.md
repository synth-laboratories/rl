# Can fine-tuning avoid the extra cost of learning where to explore?

FRL-035 · Revision 1 · Open question · Posed 9 Nov 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-035.html)

Exploration › Offline to online · Linear MDP · New episodes

Given a set of logged interactions, an oracle could use the true dynamics and policy gaps to measure the additional coverage needed. Can a learner meet that budget without knowing those quantities?

## Formulation

Take the linear MDPs of the ICML paper with H stages, a fixed start, known unit-bounded d-dimensional features and rewards in [0, 1]. The unknown reward coefficients and vector of transition total variations have norms at most √d. Give the learner a log of adaptive observations satisfying Assumption 2. These need not be full episodes. At each stage h let Bₕ be the sum of logged feature outer products. Let Λ range over feasible mixtures of stage-h feature second moments. The smallest across stages of the supremal minimum eigenvalue of Λ is positive and unknown. For each policy in the finite restricted-action softmax cover in Appendix B, let x be its expected stage-h feature and Δ its value gap to the optimum over all policies. Fix the nets and action representatives before sampling as in the cited Lemma A.14. Under Definitions 4.1–4.2, Tₕ is the smallest integer T ≥ 0 for which the infimum over Λ of the maximum over cover policies of xᵀ(TΛ + Bₕ)⁻¹x divided by max(ε², Δ²) is at most 1/β.

$$
N_{\rm online}\le\iota_0\sum_{h=1}^H T_h
$$

Can one algorithm return an ε-optimal policy and meet this bound on the same event of probability at least 1 − δ for all admissible models, logs and ε, δ in (0, 1/2)? Probability includes logging, online interactions and learner randomness. Any output policy is allowed. Use ι₀ of order log(1/ε) and β from published Theorem 2 with universal constants.

## What the evidence establishes

- **Wagenmaker & Pacchiano · Jul 2023** · [Theorem 2 and Remark 4.2, p. 6](<https://proceedings.mlr.press/v202/wagenmaker23a/wagenmaker23a.pdf#page=6>) — The ICML theorem gives this budget plus a term proportional to ε to the power −8/5. The discussion on page 9 asks whether the whole extra term can go.
- **Wagenmaker & Pacchiano · Jul 2023** · [Theorem 3, p. 8](<https://proceedings.mlr.press/v202/wagenmaker23a/wagenmaker23a.pdf#page=8>) — Under gap-weighted coverage and a separate minimum eigenvalue condition at every stage, the theorem returns an ε-optimal policy using only the log.
- **Tan et al. · 8 Aug 2024** · [Theorem 1 and Corollary 1, p. 8](<https://arxiv.org/pdf/2408.04526v1#page=8>) — RAPPEL measures error using a partition and requires a minimum sample budget.
- **Wagenmaker & Jamieson · 20 Jul 2023** · [Lemma A.14, p. 26](<https://arxiv.org/pdf/2207.02575v2#page=26>) — This version specifies the finite policy cover used here. The original conference supplement uses different net parameters.

This reading uses positive definite designs for the inverse and assigns an infinite infimum to an empty set. It includes a zero budget. The first posting has a different remainder. Here β is dH⁶ times the sum of logarithms specified on pages 4 and 6, plus cH⁴ log(1/δ). There is no computational requirement.

## Source

Andrew Wagenmaker, Aldo Pacchiano · [Leveraging Offline Data in Online Reinforcement Learning](<https://arxiv.org/pdf/2211.04974v1#page=16>) · arXiv 2211.04974v1 · Discussion, Improving FTPEDEL, p. 16.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-035) · [All questions](../../../README.md)
