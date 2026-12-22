# How well can a reusable skill library approximate the smallest PAC cost bound?

FRL-278 · Revision 1 · Open question · Posed Jun 2014 · [FrontierRL](https://frontierrltheory.com/questions/frl-278.html)

Learning theory › Skill discovery · Known deterministic tasks · Approximation ratio

A library of reusable skills must cover useful decisions in previous tasks and provide a way to continue when a skill ends. How well can an efficient algorithm approximate the best eligible library under a published learning-cost proxy?

## Formulation

Consider m≥1 known discounted MDPs with n≥1 shared states, common finite primitive actions, a common deterministic transition table, task-specific rational rewards in [0,1] and rational discount γ∈(0,1). Every state has an action. The optimal primitive actions in each task and state are supplied. A menu of q options contains every one-step primitive option at each state and terminating single-start deterministic Markov options with explicit paths, positive durations ℓₒ and endpoints. An option is compatible with a task if every action along its path is optimal in that task. A library F is feasible if every state-task pair is visited before termination by a compatible selected option, every selected option ends at a selected initiation state, and for each task compatible with a selected option there is a compatible selected option starting where it ends. The induced semi-Markov MDP starts at selected initiation states.

$$
B(F)\le\rho(n,m,q,\gamma)\min_{F^{\prime}\,\mathrm{feasible}}B(F^{\prime})
$$

Let Fₛ be the selected options starting at s and L their maximum duration over all starts. Define ℓₛ as the minimum duration in Fₛ when Fₛ is nonempty. The cost B(F) is (2+L+1/(1−γ)) times the sum of |Fₛ|/(1−γ^ℓₛ)² over those states. The question asks for the best worst-case factor ρ attainable by a deterministic algorithm that always returns a feasible library in time polynomial in the input bit length. The shared deterministic dynamics, exact optimality, explicit menu and fixed cost inspired by the probably approximately correct (PAC) bound in Equation 1 are editorial choices within the original approximation question.

## What the evidence establishes

- **Brunskill & Li · Jun 2014** · [Theorem 2, Equation 1, p. 3](<https://proceedings.mlr.press/v32/brunskill14.pdf#page=3>) — The reported learning bound for a given option set depends on effective discounts, transition support sizes and waiting times. Equation 1 motivates the deterministic cost proxy.
- **Brunskill & Li · Jun 2014** · [Section 5, Algorithm 1, p. 6](<https://proceedings.mlr.press/v32/brunskill14.pdf#page=6>) — The authors grow options greedily and compare learning-cost estimates for covered state-task pairs. The algorithm has no stated approximation factor for the best eligible option library.
- **Klissarov et al. · 9 Sept 2026** · [Section 4.9.1, Opportunities for Research, p. 64](<https://arxiv.org/pdf/2506.14045v2#page=64>) — The 2025 survey and its September 2026 revision renew the question by calling for performance guarantees for the 2014 greedy method.
- **Fruit & Lazaric · Apr 2017** · [Corollary 1 and Section 5, p. 6](<https://proceedings.mlr.press/v54/fruit17a/fruit17a.pdf#page=6>) — For a supplied option set, UCRL-SMDP has a regret bound in the underlying average-reward MDP with a comparator gap for the restricted policy class. The paper also explains how sample complexity differs between semi-Markov decisions and primitive MDP steps.

The cost is an explicit proxy for a learning bound, with accuracy and logarithmic factors omitted. Actual learning time, approximation of the particular 2014 greedy heuristic, planning iterations and random-walk cover time are separate targets.

## Source

Emma Brunskill, Lihong Li · [PAC-inspired Option Discovery in Lifelong Reinforcement Learning](<https://proceedings.mlr.press/v32/brunskill14.pdf#page=6>) · ICML 2014 · Section 5, footnote 6 and Algorithm 1, renewed in the 2025 survey, Section 4.9.1, p. 6.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-278) · [All questions](../../../README.md)
