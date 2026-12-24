# Can we find the nearest change to a Pareto set efficiently?

FRL-569 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No polynomial-time algorithm in (K, d) exists under W[1] != FPT or ETH_R (and unconditionally P_R^0 != DNP_R^0), while for fixed d a tie-proof exact O_d(K^(d+1)) algorithm computes the minimum perturbation to the Pareto set.

Lean checks the variational decomposition, Multicolored Clique and direct 3SAT reductions, hardness and inapproximability corollaries, algebraic complexity barrier, tie-proof exact O_d(K^(d+1)) algorithm, and main resolution.

## Question

[**Can we find the nearest change to a Pareto set efficiently?**](../../../questions/FRL-569/v1/) · Revision 1

Élise Crépon, Aurélien Garivier, Wouter M. Koolen. [Sequential learning of the Pareto front for multi-objective bandits](https://proceedings.mlr.press/v238/crepon24a/crepon24a.pdf). .

## Evidence

The main declaration is `FrontierRL.ParetoChange569.Certificate.checkedMainResolutionFRL569`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
