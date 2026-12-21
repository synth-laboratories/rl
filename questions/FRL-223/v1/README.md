# Can one imitation rule learn quickly under either value model?

FRL-223 · Revision 1 · Open question · Posed 31 Jul 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-223.html)

Imitation learning › Value-based imitation · Interactive expert labels · Expert queries and updates

The same learner can train on states visited by the expert and states it reaches itself. Can it improve its slower rate while keeping the faster guarantee when its value class fits the values of the policies it may generate?

## Formulation

Use an unknown H-stage MDP with finite states, A≥2 actions, hidden rewards in [0,1] and an optimal expert πE. The learner starts episodes from the initial law and may query the expert at visited states. A supplied stagewise class Q, bounded in [0,Qmax], contains the action-value function of the expert or those of all policies in this family. A policy at stage h takes the softmax of a sum of m≤K members of Qₕ times η at m+1, with ηₖ=√(log A/(k Qmax²)). Each stage may use a different m. The learner receives neither the true action values nor the identity of a valid promise. Count every expert query, including ones used to follow the expert. For ε in (0,min{1,2H Qmax}) and δ in (0,1), return a policy within ε of the expert’s expected return with probability at least 1−δ.

$$
J^{\pi_E}-J^{\widehat\pi}\le\epsilon,\qquad K,N_E=\widetilde O(\epsilon^{-2})\ \text{under either promise}
$$

The authors ask whether the expert-value branch can improve while retaining the faster branch’s guarantees. Displayed is one benchmark for a stagewise algorithm, with K update rounds per stage and N_E total expert queries. The powers isolate the explicit accuracy dependence, with horizon, value bounds and the applicable log covering numbers suppressed. Those covering numbers may themselves depend on accuracy. The same rule must work whichever premise holds.

## What the evidence establishes

- **Viano et al. · Dec 2026** · [Theorem L.1, p. 77](<https://infoscience.epfl.ch/bitstreams/16800cdb-7a82-4a15-9198-f4ed4699b985/download#page=77>) — Representation-adaptive OVI gives inverse-fourth and inverse-square factors for the two promises, respectively, for the per-stage sample count and update rounds. One common run uses the larger budget.
- **Viano et al. · Dec 2026** · [Theorem J.1, p. 65](<https://infoscience.epfl.ch/bitstreams/16800cdb-7a82-4a15-9198-f4ed4699b985/download#page=65>) — Discretizing the value class gives inverse-square expert queries and rollouts under the expert-value promise. Constructing and using the cover can be computationally expensive.
- **Moulin et al. · Dec 2025** · [Theorem 1 and Assumption 1 on p. 4, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2025/file/e8aafe8b2b771540af5ee68c531b4fa9-Paper-Conference.pdf#page=6>) — Offline SPOIL gives an inverse-square sample dependence for a linear softmax value family in a discounted MDP. Its guarantee is in expectation.

Revealing a valid promise lets the learner choose a method for that case in advance.

## Source

Luca Viano, Antoine Moulin, Audrey Huang, Volkan Cevher, Philip Amortila, Dylan J. Foster · [When Does On-Policy Interaction Help? Representational Tradeoffs in Value-Based Imitation Learning](<https://infoscience.epfl.ch/bitstreams/16800cdb-7a82-4a15-9198-f4ed4699b985/download#page=77>) · NeurIPS 2026 accepted version · Appendix L, discussion after Theorem L.1, p. 77.

[Original formulation · July 2026 preprint, p. 71](<https://arxiv.org/pdf/2607.29617v1#page=71>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-223) · [All questions](../../../README.md)
