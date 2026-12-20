# Can we decide the exact chance of reaching a goal?

FRL-017 · Revision 1 · Open question · Posed 24 Aug 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-017.html)

Planning › Multiple environments · Hidden fixed model · Threshold decision

The planner knows several possible environments and a prior over them. Can it decide whether the best reachability value meets a threshold, even at equality?

## Formulation

Consider a finite list of MDPs with common observed states, actions and initial state, and rational transition probabilities. A hidden index i is drawn once from a known rational prior μ. The selected dynamics then persist forever. One randomized strategy σ can use the observed history. T is a set of target states.

$$
v_\mu(T)=\sup_\sigma\sum_i\mu(i)\Pr_i^\sigma(\exists t,\ S_t\in T)
$$

Is there an algorithm that always halts and decides whether this supremum is at least a given rational v in [0,1]? The equality case is part of the question, even if no single strategy attains the supremum.

## What the evidence establishes

- **Bordais & Raskin · Jul 2026** · [Theorem 10, p. 10](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/LIPIcs.ICALP.2026.171/LIPIcs.ICALP.2026.171.pdf#page=10>) — Bordais and Raskin give a decision procedure with a promised gap for parity objectives, which include reachability via absorbing targets. The procedure allows an uncertainty interval around the threshold.
- **Raskin · 24 Aug 2026** · [End of §2, p. 7](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol391-concur2026/LIPIcs.CONCUR.2026.4/LIPIcs.CONCUR.2026.4.pdf#page=7>) — The survey singles out exact value comparison for reachability under both prior and universal criteria. This entry treats the prior criterion.

The average uses a fixed known prior. Requiring success in every environment gives another criterion. An arbitrarily accurate numerical approximation can still leave equality undecided.

## Source

Jean-François Raskin · [An Introduction to Multi-Environment Markov Decision Processes](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol391-concur2026/LIPIcs.CONCUR.2026.4/LIPIcs.CONCUR.2026.4.pdf#page=7>) · CONCUR · LIPIcs 391 · End of §2 · exact value problem, p. 7.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-017) · [All questions](../../../README.md)
