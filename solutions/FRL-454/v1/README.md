# Do TD-learned features converge to the leading transition subspace?

FRL-454 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. On an explicit minimal 3-state, 2-dimensional rational upper-triangular transition matrix satisfying Assumption 1, a non-leading subspace attracts a positive-measure open set of initializations.

Lean checks the rational 3-state transition matrix, sum-of-squares Assumption 1 certificate, integer Lyapunov matrix, Picard-Lindelof flow, and 6D positive-measure basin of attraction.

## Question

[**Do TD-learned features converge to the leading transition subspace?**](../../../questions/FRL-454/v1/) · Revision 1

Charline Le Lan, Stephen Tu, Mark Rowland, Anna Harutyunyan, Rishabh Agarwal, Marc G. Bellemare, Will Dabney. [Bootstrapped Representations in Reinforcement Learning](https://proceedings.mlr.press/v202/le-lan23a/le-lan23a.pdf). .

## Evidence

The main declaration is `FrontierRL.BootstrappedTD454.Certificate.checkedDisproof`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
