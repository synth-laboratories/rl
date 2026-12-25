# Does there exist a UTM-invariant, non-dogmatic optimality criterion and universal RL agent over computable environments, and what are sharp interactive error bounds for computable Solomonoff approximations?

FRL-717 · Revision 1 · Open question · Adapted from the formulation of 16 Oct 2015 · [FrontierRL](https://frontierrltheory.com/questions/frl-717.html)

Learning theory › Universal reinforcement learning · Lower-semicomputable chronological environments and computable approximations · UTM-invariant optimality and interactive excess risk

Unlike Kolmogorov complexity and Solomonoff induction, universal Bayesian RL (AIXI) has no universal Turing machine invariance theorem: an adversarial UTM can make any policy Pareto-optimal and cause AIXI to fail asymptotic optimality. Whether a UTM-invariant, non-dogmatic optimality notion exists—and how computable neural approximations behave under interactive shift—remains open.

## Formulation

Let M_LSC be the class of lower-semicomputable chronological semimeasures over action-percept histories with finite alphabets A, O and rewards in [0, 1]. Given a prefix-free universal Turing machine U with universal mixture ξ_U(·) = ∑_ν 2^(−K_U(ν)) ν(·), AIXI_U maximizes discounted expected return V_{ξ_U}^π. Changing U to U' perturbs prior weights by multiplicative compiler-length constants 2^(±O(1)). Separately, let ξ̂ be a computable approximation trained to KL error ε_KL against ξ_U.

$$
\xi_U(\cdot)=\sum_{\nu\in\mathcal{M}_{\mathrm{LSC}}} 2^{-K_U(\nu)}\nu(\cdot),\qquad V_{\mu}^*(\text{\ae}_{<t})-V_{\mu}^{\pi}(\text{\ae}_{<t})\to 0\ \text{invariantly in }U.
$$

Does there exist a natural optimality criterion invariant under switching the reference UTM U (up to compiler constants) and a corresponding non-dogmatic universal RL agent over all computable environments that achieves both nontrivial finite-horizon dominance and asymptotic optimality across recoverable environments? For computable approximations ξ̂ with passive KL error ε_KL, under what structural conditions on the true environment μ can interactive excess value error avoid an exponential 2^(K(μ)) blow-up?

## What the evidence establishes

- **Hutter · 4 Jul 2009** · [Sections 4–6, pp. 11–18, p. 15](<https://arxiv.org/pdf/0907.0746v1#page=15>) — Catalogs the canonical open problems in universal induction and AIXI optimality, including reference-machine dependence and computable universal RL.
- **Lattimore & Hutter · 27 Jul 2011** · [Section 3, Theorem 8, p. 6, Theorem 11, p. 11, and Section 5, p. 18, p. 18](<https://arxiv.org/pdf/1107.5537v1#page=18>) — Proves no deterministic agent can be strongly asymptotically optimal across all computable environments, establishes weak asymptotic optimality for specific discounts, and lists open questions.
- **Leike & Hutter · 16 Oct 2015** · [Section 4, Theorem 7, p. 6, Section 5, Theorem 18, p. 11, and Section 6, p. 14, p. 14](<https://arxiv.org/pdf/1510.04931v1#page=14>) — Proves Pareto optimality is trivial and balanced Pareto optimality is UTM-dependent via bad universal priors, posing good optimality criteria for generally intelligent agents as an open question.
- **Cohen et al. · 4 Mar 2019** · [Section 3, Theorem 3, p. 4, and Section 6, p. 6, p. 4](<https://arxiv.org/pdf/1903.01021v1#page=4>) — Constructs an inquisitive stochastic agent achieving strong asymptotic optimality over general computable environments using explicit exploration rather than pure Bayesian optimality.
- **Cohen & Hutter · 15 Jun 2020** · [Section 4, Corollary 6, p. 8, and Discussion, p. 8, p. 8](<https://arxiv.org/pdf/2006.08753v1#page=8>) — Analyzes pessimistic universal agents querying mentors to avoid unknown catastrophic outcomes while noting attainable optimality in general environments remains open.
- **Wan & Mei · 21 May 2025** · [Section 4, Theorems 2–3, pp. 4–6, and Section 6, p. 9, p. 6](<https://arxiv.org/pdf/2505.15784v1#page=6>) — Formalizes large language models as computable approximations to Solomonoff induction in passive sequence prediction without sharp interactive on-policy RL error bounds.
- **Wyeth & Hutter · 18 Dec 2025** · [Section 4, Theorem 7, p. 6, Theorems 11 & 16, pp. 9–11, and Section 8, p. 12, p. 12](<https://arxiv.org/pdf/2512.17086v1#page=12>) — Generalizes AIXI to broader history utilities under semimeasure ambiguity, leaving UTM-invariant non-dogmatic optimality and tight computable interactive bounds open.

Passive sequence-prediction invariance theorems, non-Bayesian explicit-exploration schedules that lose finite-horizon dominance, or bounds restricted to finite tabular MDPs do not resolve UTM-invariant universal RL.

## Source

Jan Leike, Marcus Hutter · [Bad Universal Priors and Notions of Optimality](<https://arxiv.org/pdf/1510.04931v1#page=14>) · arXiv 1510.04931v1 · Section 4, Theorems 6–7, pp. 5–6, Section 5, Theorem 18, p. 11, and Section 6, p. 14.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-717) · [All questions](../../../README.md)
