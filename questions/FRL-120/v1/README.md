# Which rewards rank every feasible trajectory the same way?

FRL-120 · Revision 1 · Open question · Posed 14 Mar 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-120.html)

Learning theory › Ordinal trajectory feedback · Known feasible paths · Reward identifiability

Suppose a trainer can compare any two complete playthroughs, including declaring a tie. Which different reward tables would give exactly the same answers?

## Formulation

Fix a finite MDP with a known initial-state support, a known transition support, and discount γ in (0,1). A feasible trajectory starts in the initial support and follows an infinite sequence of transitions with positive kernel probability. Its return G_R is the discounted sum of a bounded deterministic reward R(s,a,s′), which may depend on the successor state. If the model has terminal states, they are represented by absorbing states with zero subsequent reward. Keep the support and discount fixed and compare the weak order of all feasible trajectories under R and R′, with every tie preserved.

$$
G_R(\xi)\le G_R(\zeta)\quad\Longleftrightarrow\quad G_{R'}(\xi)\le G_{R'}(\zeta)\qquad\text{for all feasible }\xi,\zeta
$$

Give necessary and sufficient conditions in terms of the transition support, discount and reward tables for the two weak orders to agree. The data consist of the complete exact order.

## What the evidence establishes

- **Skalse et al. · Jul 2023** · [Theorems 3.9, 3.11 and 3.12, p. 7](<https://proceedings.mlr.press/v202/skalse23a/skalse23a.pdf#page=7>) — Scaling, potential shaping constant on the initial support, and arbitrary changes to unreachable transitions preserve the exact order. These changes exhaust the ambiguity for comparisons of expected returns over all trajectory lotteries. Known-temperature Boltzmann comparisons identify the scale as well.
- **Skalse & Abate · Jul 2023** · [Theorem 2 and discussion, p. 5](<https://proceedings.mlr.press/v216/skalse23a/skalse23a.pdf#page=5>) — For successor-independent rewards, γ at least one half, and comparisons of every state-action sequence, two returns with the same order must be related by a positive affine transformation. A tree example in the discussion allows further changes when only feasible trajectories are compared.
- **Bansal et al. · 29 Jul 2022** · [Corollary 4.12, p. 20](<https://lmcs.episciences.org/9865/pdf#page=20>) — For bounded integer weights and a discount equal to the reciprocal of an integer, finite automata can test exact inequalities and equality of discounted sums. This supplies a finite-state comparison tool in a restricted regime.
- **Abel et al. · Dec 2021** · [Theorem 4.3, p. 7](<https://proceedings.neurips.cc/paper_files/paper/2021/file/4079016d940210b4ae9ae7d41c4a2065-Paper.pdf#page=7>) — A polynomial-time procedure can determine whether a Markov reward realizes a supplied ordering over fixed-length trajectories and return a realizing reward when one exists.

Finite fragments, expected returns of policies, and lotteries over complete paths each give a different observation model.

## Source

Joar Skalse, Matthew Farrugia-Roberts, Stuart Russell, Alessandro Abate, Adam Gleave · [Invariance in Policy Optimisation and Partial Identifiability in Reward Learning](<https://proceedings.mlr.press/v202/skalse23a/skalse23a.pdf#page=9>) · ICML 2023 · PMLR 202 · Section 5.1, first open direction after Theorem 3.11, p. 9.

[Original formulation · March 2022 preprint, Remark C.7 p. 21](<https://arxiv.org/pdf/2203.07475v1#page=21>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-120) · [All questions](../../../README.md)
