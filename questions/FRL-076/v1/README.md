# How hard is it to tell whether every step of a plan could be necessary?

FRL-076 · Revision 1 · Open question · Posed 16 Sept 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-076.html)

Planning › Inverse symbolic planning · Actions-only demonstration · Decision complexity

An observer sees the actions in a successful plan, while the states and rules behind them are hidden. Could those rules make every shorter version of the plan fail?

## Formulation

The input is one nonempty finite sequence π of action symbols. A candidate domain has any finite set of Boolean variables. Each symbol has fixed sets of positive preconditions, additions and deletions, shared across all its occurrences. Its additions are disjoint from its preconditions and deletions. All variables start false. An action is executable when all its preconditions hold, and then it applies its deletions and additions. The full sequence must be executable, with the final symbol serving as the goal action. Perfect justification requires that every proper subsequence ending in the same action symbol be inexecutable. The input gives no observations of intermediate states and no separate model constraints.

$$
\exists D\;[\pi\in\Pi(D)\land\neg\exists\,\pi^{\prime}\in\Pi(D)\;(\pi^{\prime}\lhd\pi)]
$$

Does this coNP decision problem have a matching coNP-hardness result under polynomial-time many-one reductions? Π(D) denotes sequences executable from the empty state in domain D. The relation in the formula means a proper subsequence with the same final symbol. This specifies one of the tight lower bounds requested by the authors.

## What the evidence establishes

- **Bachor et al. · 16 Sept 2025** · [Theorem 2, p. 6](<https://staff.fnwi.uva.nl/p.m.dekker/Bachoretal2025.pdf#page=6>) — The existence of a domain that perfectly justifies an action sequence is in coNP when there is no variable limit.
- **Bachor et al. · 16 Sept 2025** · [Theorem 1, p. 6](<https://staff.fnwi.uva.nl/p.m.dekker/Bachoretal2025.pdf#page=6>) — A polynomial-time test suffices for the weaker requirement that no individual action before the goal can be removed.
- **Bachor & Behnke · Mar 2024** · [Theorem 2, p. 5](<https://staff.fnwi.uva.nl/g.behnke/papers/Bachor2024ComplexLearning.pdf#page=5>) — Perfect justification is coNP-complete when the learner receives the full observed state trace as part of its input.
- **Gösgens et al. · 2 May 2025** · [Theorem 15, p. 5](<https://arxiv.org/pdf/2411.14995v2#page=5>) — For complete traces from a lifted planning instance, the learned model preserves the tested action applicability. That setting supplies a collection of traces and aims to recover a model with matching behavior.

Bounding the number of Boolean variables or giving the observer the states visited along the plan changes the decision problem.

## Source

Pascal Bachor, P. Maurice Dekker, Gregor Behnke · [Is This Plan Necessarily Redundant? On the Computational Complexity of Unobserved Domain Learning](<https://staff.fnwi.uva.nl/p.m.dekker/Bachoretal2025.pdf#page=8>) · ICAPS 2025 · Conclusion, lower bounds for perfect justification, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-076) · [All questions](../../../README.md)
