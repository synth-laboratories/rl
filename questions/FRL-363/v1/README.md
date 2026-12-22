# Can linear bandits retain both regret rates when several arms tie for best?

FRL-363 · Revision 1 · Open question · Posed Dec 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-363.html)

Exploration › Best-of-both-worlds bandits · Linear bandits · Expected regret

One algorithm can achieve logarithmic stochastic regret and nearly square-root adversarial regret in linear bandits. Existing analyses require a uniquely optimal action in the stochastic environment.

## Formulation

Fix a known finite action set A spanning R^d, with K arms, and a horizon T≥2. The environment selects a loss vector l_t before the action, with all action losses l_t·a in [-1,1]. The learner observes a random loss in [-1,1] with conditional mean l_t·a_t. The sequence can adapt to past play, or l_t can stay equal to one unknown l* throughout. In the latter case define A* as the minimizers of l*·a and Δ as the smallest strictly positive gap among the arms outside A*, which are assumed to exist. Regret is the supremum, over fixed comparators a∈A, of the expected sum of l_t·(a_t−a). The learner is unaware of the regime.

$$
R_T^{\rm sto}=O(d^2\log(T)/\Delta),\quad R_T^{\rm adv}=O(d\sqrt{T\log(T)})
$$

Can a single algorithm, given A and T, achieve both displayed bounds for every admissible loss law, including stochastic instances with several optimal actions? The constants must be universal and independent of K. This is the uncorrupted, finite-action specialization of the uniqueness question posed in Section 6 and of the rates in Corollary 1.

## What the evidence establishes

- **Ito & Takemura · Dec 2023** · [Corollary 1, p. 7](<https://proceedings.neurips.cc/paper_files/paper/2023/file/e262fc23ec7275230ee77c55d0cc9555-Paper-Conference.pdf#page=7>) — With a unique optimal arm and a positive minimum gap, exploration by optimization yields the two displayed rates, including a guarantee under adversarial corruption.
- **Ito · Aug 2021** · [Theorem 2, p. 4](<https://proceedings.mlr.press/v134/ito21a/ito21a.pdf#page=4>) — For ordinary multi-armed bandits, Tsallis-INF has logarithmic regret even with several optimal arms, with gap dependence only on the strictly suboptimal arms.
- **Zhao & Tan · 31 Oct 2026** · [Theorem 3.1 and Section 6, p. 39, p. 15](<https://arxiv.org/pdf/2611.01299v1#page=15>) — A 2026 finite-action FTRL algorithm gives a nearly information-optimal stochastic rate and near-minimax adversarial regret. The authors assume uniqueness and explicitly leave its removal open.

A bound with additional polynomial or logarithmic dependence on the number of arms would leave the dimension-only target unanswered.

## Source

Shinji Ito, Kei Takemura · [An Exploration-by-Optimization Approach to Best of Both Worlds in Linear Bandits](<https://proceedings.neurips.cc/paper_files/paper/2023/file/e262fc23ec7275230ee77c55d0cc9555-Paper-Conference.pdf#page=10>) · NeurIPS 2023 · Section 6, first paragraph; Corollary 1, p. 10.

[Earlier uniqueness question · COLT 2023, p. 6](<https://proceedings.mlr.press/v195/ito23a/ito23a.pdf#page=6>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-363) · [All questions](../../../README.md)
