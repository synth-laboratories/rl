# Can Monte Carlo control learn when starting states become arbitrarily rare?

FRL-395 · Revision 1 · Conjecture · Posed 9 Jun 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-395.html)

Optimization › Monte Carlo control · Initial-visit policy iteration · Almost-sure convergence

A Monte Carlo learner with a simulator can choose which state begins each episode. Can uniform actions within the chosen state guarantee convergence even if some states become arbitrarily rare as starting points?

## Formulation

Take a finite unknown discounted MDP, γ in [0,1), with rewards of finite second moment conditional on each state-action pair. From a finite deterministic table q₀, at iteration k draw a deterministic greedy policy πₖ, resolving ties independently across states conditional on past data and giving every maximizing action probability at least a common strictly positive constant β. Draw the initial pair from the conditional law μₖ given the past and πₖ, uniform over the actions within each state. Simulate a fresh episode following πₖ after the initial action and receive its full discounted return Gₖ, including the infinite sum if needed. Update only the initial pair by αₖ(Gₖ−qₖ(s,a)). The deterministic scalar steps satisfy αₖ in (0,1] and a finite sum of squared steps. Require ∑ₖαₖμₖ(s,a)=∞ almost surely for every pair.

$$
\Big[\sum_k\alpha_k\mu_k(s,a)=\infty\ \forall(s,a),\;\sum_k\alpha_k^2<\infty\Big]\Longrightarrow q_k\overset{\mathrm{a.s.}}{\to}q^*
$$

Does this iteration converge almost surely to the optimal action-value table for every such MDP, admissible initialization, scalar stepsize sequence, and adaptive start law? The authors expect convergence under the displayed cumulative conditions. No fixed positive sampling lower bound, monotonicity of the scalar steps or comparability of steps on time windows is imposed. The question retains the original greedy tie rule.

## What the evidence establishes

- **Oliviers & Vinnicombe · 9 Jun 2026** · [Proposition 20, p. 25](<https://arxiv.org/pdf/2606.10580v1#page=25>) — Proves almost-sure action-value convergence when initial actions are uniform within states, every initial pair has a uniform positive sampling lower bound and scalar steps are Robbins–Monro, nonincreasing and comparable on specified windows.
- **Oliviers & Vinnicombe · 13 Jun 2026** · [Theorem 1, p. 6](<https://arxiv.org/pdf/2606.15247v1#page=6>) — For nonuniform initial actions, inverse conditional action-probability scaling restores convergence under strict exploring starts and comparable scalar steps. This uses equalized effective update sizes within each state.
- **Chen · 14 Jun 2026** · [Theorem 1, Section 2 on pp. 2–3, p. 6](<https://arxiv.org/pdf/2606.15978v1#page=6>) — Gives positive-probability nonconvergence for a state-value Monte Carlo update with a fixed skewed state law and scalar steps. The paper distinguishes its state-value recursion from within-state action-uniform action-value learning.
- **Delattre & Fournier · 22 Sept 2025** · [Theorem 3 and Proposition 4, p. 6](<https://arxiv.org/pdf/2501.08800v2#page=6>) — A more general family of first-visit updates converges at discounts below one half under sample-based step-mass conditions. Its high-discount nonconvergence example permits unequal effective action updates.

Updating every first-visited pair or using a separate visit-count stepsize for each action changes the conditional sizes of the updates.

## Source

Octave Oliviers, Glenn Vinnicombe · [Convergence of Monte Carlo Optimistic Policy Iteration: Beyond Uniform State-Action Updates](<https://arxiv.org/pdf/2606.10580v1#page=29>) · arXiv 2606.10580v1 · Section 4.4, Equations (76)–(77) and following sentence, p. 29.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-395) · [All questions](../../../README.md)
