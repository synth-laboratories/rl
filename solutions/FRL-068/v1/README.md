# How much data reveals the long-run variance of rewards?

FRL-068 · Submission 1 · 23 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

**Lower bounds.** The cost jumps at three states. With Poisson norm at most one and a gap floor a satisfying aS ≤ 1/8, accuracy ε ≤ 2⁻¹⁸ costs order 1/ε² transitions on two states and 1/(aε²) from three states on.

Lean checks the lower bounds for every feasible state count and the stationary limit. The matching rates away from the feasibility boundary use additional upper bounds proved in the paper.

## Question

[**How much data reveals the long-run variance of rewards?**](../../../questions/FRL-068/v1/) · Revision 1

Shubhada Agrawal, Prashanth L. A., Siva Theja Maguluri. [Markov Chain Variance Estimation: A Stochastic Approximation Approach](https://arxiv.org/pdf/2409.05733v2#page=25). Section 6, first direction (PDF p. 25).

## Evidence

The main declaration is `FrontierRL.Risk068.lower_three_or_more`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

OpenAI Codex produced the argument, formalization and exposition. The precise solver variant and inference usage were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
