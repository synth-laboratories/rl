# Which rewards rank every feasible trajectory the same way?

FRL-120 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Two rewards rank every feasible discounted trajectory identically iff their GDIFS return compacts admit a Bellman-conjugate strictly increasing homeomorphism; interval SCCs force affine-plus-potential rigidity (with sharp thresholds gamma >= 1/3 for single-state or successor-independent complete graphs and gamma >= 1/2 in full R), while for every gamma in (0, 1) the equivalence and rigid locus are non-semialgebraic via the Target Discounted-Sum problem.

Lean checks global GDIFS Bellman conjugacy, the exact indifference subspace, one-point differentiability downstream interval rigidity, all three sharp gamma = 1/3 and 1/2 thresholds, finite-lookahead open polyhedral cones, and literal multivariate non-semialgebraicity for every gamma in (0, 1).

## Question

[**Which rewards rank every feasible trajectory the same way?**](../../../questions/FRL-120/v1/) · Revision 1

Joar Skalse, Matthew Farrugia-Roberts, Stuart Russell, Alessandro Abate, Adam Gleave. [Invariance in Policy Optimisation and Partial Identifiability in Reward Learning](https://proceedings.mlr.press/v202/skalse23a/skalse23a.pdf). .

## Evidence

The main declaration is `FrontierRL.RewardRanking120.Certificate.checkedTheorem1`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
