# Can a planner decide almost-sure reachability under two-sided hidden-state control?

FRL-420 · Revision 1 · Open question · Posed 29 Sept 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-420.html)

Partial observability › Robust partial observability · Two-sided robust planning · Decidability

A controller and an adversarial environment may each see only part of the state. Can one decide whether the controller has a strategy that reaches a goal with probability one against every permitted environment?

## Formulation

The input is a finite robust POMDP with states S, actions A, initial state s₀ and goal set G⊆S. Each state-action pair has a convex uncertainty set P(s,a) of next-state distributions specified by a list of rational vertices. The agent and environment have their own finite observation alphabets and deterministic observation maps. At each step the agent samples an action from a distribution depending only on its observation history. After seeing that action, the environment picks one complete transition assignment in the product of all uncertainty sets using its own observation history and the current action. A fresh assignment is allowed at every step. The actual next state is sampled from the corresponding component. Both strategies may use unbounded observation-history length; previous actions are available only insofar as encoded by those observations.

$$
\exists\sigma\ \forall\pi:\quad\Pr^{\sigma,\pi}_{s_0}(\exists t\ge0:s_t\in G)=1
$$

Is there a terminating algorithm deciding whether a single agent strategy reaches G with probability one against every environment strategy, for every finite rational instance? This uses the paper’s almost-sure quantifier order and specializes the general parity objective to reachability. The rational vertex input convention makes the computational problem explicit.

## What the evidence establishes

- **Latha et al. · 29 Sept 2026** · [Theorem 3.4 and complexity discussion, p. 9](<https://arxiv.org/pdf/2608.24986v2#page=9>) — The authors prove polynomial-time reductions between the dynamic rectangular robust model and alternating-control partially observable stochastic games with state-indexed minimizing prescriptions. Their Appendix A, Lemma A.3, also gives a polynomial-time reduction from prescription games to ordinary observation-based games.
- **Chatterjee et al. · Oct 2013** · [Theorem 3 and Table 3, p. 13](<https://research-explorer.ista.ac.at/download/3128/4882/IST-2014-303-v1%2B1_Survey_Partial-Observation_Stochastic_Parity_Games.pdf#page=13>) — For randomized strategies using observation histories alone, almost-sure reachability is EXPTIME-complete when the adversary has full state information. In ordinary two-sided games winning strategies can use finite memory, while non-elementary memory may be necessary.
- **Latha et al. · 29 Sept 2026** · [Table 1, p. 3](<https://arxiv.org/pdf/2608.24986v2#page=3>) — The weaker limit-sure reachability decision, in which a family of strategies can approach success probability one, is undecidable even when only the agent has partial observation.

Giving the adversary complete state information, recalling one's sampled actions, or fixing the uncertain transition assignment across time are different decision problems.

## Source

Durgam Latha, Dion Reji, S. Akshay, Đorđe Žikelić, Shankaranarayanan Krishna · [Solving Robust POMDPs with Omega-regular Objectives via Partially Observable Stochastic Games](<https://arxiv.org/pdf/2608.24986v2#page=3>) · arXiv 2608.24986v2 · Table 1, almost-sure reachability, two-sided RPOMDP; revised strategy definitions on PDF p. 4, p. 3.

[Earlier ordinary-game question · survey, p. 13](<https://research-explorer.ista.ac.at/download/3128/4882/IST-2014-303-v1%2B1_Survey_Partial-Observation_Stochastic_Parity_Games.pdf#page=13>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-420) · [All questions](../../../README.md)
