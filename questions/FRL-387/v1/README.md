# Can goal-reaching regret depend only on the optimal policy's return scale?

FRL-387 · Revision 1 · Open question · Posed 17 Oct 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-387.html)

Exploration › Goal-reaching learning · Stochastic paths · Expected regret

A policy may collect both positive and negative rewards before reaching a goal. Even when the best policy has a modest total reward, exploratory policies can produce much larger fluctuations.

## Formulation

Consider a finite stochastic-path MDP with S nonterminal states, A actions, a fixed initial state s₀, terminal goal g, known deterministic rewards r(s,a) in [−1,1], and unknown transitions. Every deterministic history-dependent policy reaches g almost surely from every state. Each episode ends at g and resets to s₀. The learner obtains one ordinary trajectory of interactions per episode. Let π⋆ be a stationary deterministic policy optimal from every state and let R⋆ be the largest, over starting states, root mean square of its total reward until g. The learner receives the scalar R⋆, with no policy identity. As in the source's normalization, assume |V⋆(s₀)|≥1. Regret after K episodes is KV⋆(s₀) minus the learner's realized cumulative reward.

$$
\mathbb{E}[\operatorname{Reg}_K]\le\widetilde O\!\left(R_\star\sqrt{SAK}\right)
$$

Can one learner achieve the bound for every admissible model and each positive episode budget K, allowing K as an input? Expected regret and exact knowledge of the scale of a specified optimum are editorial conventions for the authors' question. The hidden factors may be logarithmic in S, A, K, R⋆, and the supremum over all policies and all initial states of the root mean square reward sum and expected hitting time.

## What the evidence establishes

- **Dann et al. · Feb 2023** · [Theorem 2, p. 5](<https://proceedings.mlr.press/v201/dann23b/dann23b.pdf#page=5>) — Optimistic value iteration with a known bound on the optimal value magnitude achieves square-root episode regret, but its leading coefficient uses the largest root mean square return attainable by any policy from the start. Additional terms also depend on all-policy quantities.
- **Dann et al. · Feb 2023** · [Theorem 4, p. 7](<https://proceedings.mlr.press/v201/dann23b/dann23b.pdf#page=7>) — A learner ignorant of R⋆ that guarantees Õ(u√(SAK)) on all instances with R⋆ equal to the largest all-policy root mean square return over all starting states and at most u must incur Ω̃(u√(SAK)) on some other instance with R⋆ of constant order, for K at least of order SA.
- **Dann et al. · Feb 2023** · [Theorem 3, p. 6](<https://proceedings.mlr.press/v201/dann23b/dann23b.pdf#page=6>) — The all-policy return scale is necessary in the worst case for unassisted learning. The construction also has large optimal-policy return scale, so it cannot answer the question with that scale supplied.
- **Xu et al. · 8 Nov 2026** · [Theorem 1, pp. 6–7, p. 7](<https://arxiv.org/pdf/2611.11337v1#page=7>) — With strictly positive costs and a supplied upper bound on the optimal expected cost, a posterior-based learner achieves the stochastic-shortest-path minimax leading term with high probability. The positive-cost assumption excludes mixed-sign rewards.

The known scalar and signed reward model are essential hypotheses. Nonpositive rewards, fixed-length episodes and missing scale information are separate settings.

## Source

Christoph Dann, Chen-Yu Wei, Julian Zimmert · [A Unified Algorithm for Stochastic Path Problems](<https://proceedings.mlr.press/v201/dann23b/dann23b.pdf#page=7>) · ALT 2023, PMLR 201 · Section 3.1, paragraph following Theorem 4, p. 7.

[Original formulation · October 2022 preprint, p. 7](<https://arxiv.org/pdf/2210.09255v1#page=7>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-387) · [All questions](../../../README.md)
