# Can hidden-reward exploration achieve a quadratic horizon cost with a known gap?

FRL-588 · Revision 1 · Open question · Adapted from the formulation of 24 Jul 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-588.html)

Exploration › Reward-agnostic exploration · Tabular exploration with a supplied action gap and one hidden reward table · Exploration episodes

An agent collects trajectories before seeing what earns reward. If it knows a lower bound on every positive action gap, can it plan accurately with an episode budget that grows only quadratically with the horizon, up to logarithms?

## Formulation

Consider an episodic tabular MDP with S ≥ 5 states, A ≥ 2 actions, fixed known start state x₁, horizon H ≥ 2 + ⌈log_A S⌉, and unknown time-homogeneous transitions. One deterministic reward table rₕ(s,a) in [0,1] is fixed before exploration. The learner knows a bound ρ in (0, 1/(HS)]. At every state and stage, the gap Vₕ*(s) − Qₕ*(s,a) under this reward is either zero or at least ρ, including states unreachable at that stage from x₁. Take ε in (0,ρ) and δ in (0,1/4]. Exploration receives the public parameters, observes states and transitions over K complete episodes from x₁, and receives no rewards or reward information beyond ρ. The full table is then revealed and the learner returns a possibly randomized policy without further interaction. Its value averages the H-step sum over transitions and execution randomness, including a fresh policy draw at episode start if the returned policy is a mixture.

$$
K\le\left\lceil C\frac{H^2SA}{\rho\epsilon}\left[\log\left(\frac{eSAH}{\rho\epsilon\delta}\right)\right]^b\right\rceil,\qquad \Pr\left(V_1^*(x_1)-V_1^{\widehat\pi}(x_1)\le\epsilon\right)\ge1-\delta
$$

Do one algorithm and universal constants positive C and nonnegative b satisfy both bounds for every stated parameter choice and every admissible transition kernel and reward table fixed before exploration? The success probability includes exploratory data and any randomness in constructing the returned policy. Each fixed table has its own success event.

## What the evidence establishes

- **Wu et al. · 28 Mar 2022** · [Theorem 1 and Algorithm 2, Appendix B Theorem 4 on p. 20, and Theorem 2 with Appendix C on pp. 21–22, p. 5](<https://proceedings.mlr.press/v151/wu22b/wu22b.pdf#page=5>) — The upper bound is H³SA/(ρε) + H⁴S²A/ε up to logarithms for the value of the policy mixture that draws a component during execution. Theorem 2 states a quadratic-horizon lower bound under separate small-gap and confidence cutoffs. Appendix C leaves the induced bandit accuracy and the gap condition across all stages unclear.
- **Li et al. · 23 May 2024** · [Section 4, Theorem 1 and equations (44)–(46), p. 13](<https://arxiv.org/pdf/2304.07278v2#page=13>) — The leading rate is H³SA/ε² simultaneously for a polynomial-size class of fixed reward tables with stage-dependent dynamics, in a small-accuracy regime governed by a minimum sample requirement. The rate is gap-independent.
- **Ridel & Cohen · 15 May 2026** · [Section 3.1, Propositions 3.1–3.2, p. 4](<https://arxiv.org/pdf/2602.16363v2#page=4>) — For a polynomial-size reward class the bound is H³SA/ε² + H⁴S²A/ε up to logarithms. Their separate reward-free lower bound requires simultaneous accuracy over arbitrary rewards and permits stage-dependent dynamics.

This specialization asks for the whole episode budget at the stated scale in the small-gap regime. It permits any exploration and planning algorithm and uses one post-revealed reward, fixed in advance. The exploration algorithm is given the gap bound.

## Source

Jingfeng Wu, Vladimir Braverman, Lin F. Yang · [Gap-Dependent Unsupervised Exploration for Reinforcement Learning](<https://proceedings.mlr.press/v151/wu22b/wu22b.pdf#page=8>) · AISTATS 2022 · PMLR 151 · Section 5, The H Dependence, PDF p. 8 and PMLR p. 4116. Section 2, equations (2.1)–(2.3) and footnotes 4–5, defines the setting. See also ICML 2021 RL Theory Workshop Remark 2, PDF p. 4.

[ICML 2021 RL Theory Workshop, Remark 2, PDF p. 4](<https://lyang36.github.io/icml2021_rltheory/camera_ready/40.pdf#page=4>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-588) · [All questions](../../../README.md)
