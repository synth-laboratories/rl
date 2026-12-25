# What is the exact Q*-recovery objective and offline sample complexity for planning-invariant horizon generalization in stochastic MDPs via quasimetric and successor-distance representations?

FRL-745 · Revision 1 · Open question · Adapted from the formulation of 3 Apr 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-745.html)

Successor representations › Stochastic quasimetric RL and horizon generalization · Offline stochastic goal-conditioned MDPs with short-horizon coverage · Exact Q* recovery and horizon-generalization sample complexity

Quasimetric RL recovers optimal V* without bootstrapping only in deterministic MDPs (leaving Q* recovery open), while contrastive successor distances yield valid quasimetrics in stochastic MDPs yet evaluate the behavior policy β rather than optimal control. A provably consistent stochastic optimal-Q* quasimetric objective and finite-sample horizon-generalization complexity bounds remain open.

## Formulation

Consider offline goal-conditioned RL in a stochastic MDP M = (S, A, P, γ) given N trajectories from a suboptimal behavior policy β covering only short-horizon state–goal pairs B_c = {(s, g) : d_SD^γ(s, g) strictly below c}. Define the optimal successor distance d_SD^γ(s, a, g) = min_{π in Π} log(p_γ^π(s_K = g | s_0 = g) / p_γ^π(s_K = g | s_0 = s, a)) for K ~ Geom(1 − γ), which is a valid quasimetric inducing optimal planning-invariant policies π(a | s, g) in argmin_a d_SD^γ(s, a, g) that generalize from B_c to all (s, g) in the zero-error limit.

$$
d_{\mathrm{SD}}^{\gamma}(s,a,g):=\min_{\pi\in\Pi}\log\frac{p_{\gamma}^{\pi}(s_K=g\mid s_0=g)}{p_{\gamma}^{\pi}(s_K=g\mid s_0=s,a)},\qquad \max_{(s,g)}\bigl[V_g^*(s)-V_g^{\hat{\pi}_N}(s)\bigr]\le \varepsilon.
$$

First, does there exist a bootstrapping-free (or contraction-stable) quasimetric objective whose unique population minimizer over Qmet(S × A) is the optimal stochastic successor distance d_SD^γ(s, a, g) / Q*(s, a; g) from suboptimal behavior data β? Second, what is the sharp offline sample complexity for global horizon generalization from local coverage radius c to global diameter diam(M) ≫ c as a function of (diam(M)/c, (1 − γ)^(−1), stitching coverage, N)?

## What the evidence establishes

- **Wang et al. · Jul 2023** · [Section 3.1.1, Theorems 2–3, p. 4, and Section 3.4, p. 7, p. 7](<https://proceedings.mlr.press/v202/wang23al/wang23al.pdf#page=7>) — Proves exact and approximate V* recovery for QRL in deterministic MDPs via quasimetric LP constraints while explicitly leaving Q* and optimal-policy recovery guarantees open.
- **Myers et al. · 6 Jan 2025** · [Section 5.1, Definitions 3–4, p. 6, Section 5.4, p. 13, and Appendix C, p. 25, p. 13](<https://arxiv.org/pdf/2501.02709v1#page=13>) — Formalizes planning invariance and horizon generalization from local ball B_c in the zero-error limit, noting that finite-data learning of planning-invariant representations remains open.
- **Myers et al. · 10 Mar 2025** · [Sections 3.2–3.3, Definition 3.2 and Theorem 3.4, pp. 4–5, p. 5](<https://arxiv.org/pdf/2406.17098v2#page=5>) — Proves the successor distance d_SD^γ is a valid quasimetric in arbitrary stochastic MDPs, while practical CMD estimates behavioral contrastive occupancies p_γ^β rather than optimal min_π distances.
- **Myers et al. · 2 Dec 2025** · [Section 2, p. 4, p. 4](<https://arxiv.org/pdf/2509.20478v2#page=4>) — Combines quasimetric invariance with contrastive successor features in Temporal Metric Distillation while noting that avoiding TD Q-learning compounding error for optimal values remains open.

Deterministic-only quasimetric LP recovery theorems, behavioral-policy evaluation bounds without optimal-policy improvement, or zero-error population proofs without finite-sample error-compounding analysis in diam(M)/c do not resolve stochastic quasimetric horizon generalization.

## Source

Tongzhou Wang, Antonio Torralba, Phillip Isola, Amy Zhang · [Optimal Goal-Reaching Reinforcement Learning via Quasimetric Learning](<https://proceedings.mlr.press/v202/wang23al/wang23al.pdf#page=7>) · ICML 2023 · PMLR 202 · Section 3.1.1, Theorems 2–3, p. 4, and Section 3.4, p. 7.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-745) · [All questions](../../../README.md)
