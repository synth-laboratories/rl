# Can goal-reaching regret depend only on the optimal policy's return scale?

FRL-387 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No burn-in-free all-K bound holds (single-episode regret is Omega(R_* (S + A)) for signed rewards), whereas SM-OVO achieves minimax leading-term regret 130 R_* sqrt(S A K) Lambda_max + 102000 R_* S^2 A Lambda_max^2 depending on non-optimal horizon T_max only logarithmically.

Lean checks the structural characterization, single-state and alternating-lock burn-in lower bounds, all-K disproof, concentration and feasibility, sign-free variance telescoping, and SM-OVO regret bound.

## Question

[**Can goal-reaching regret depend only on the optimal policy's return scale?**](../../../questions/FRL-387/v1/) · Revision 1

Christoph Dann, Chen-Yu Wei, Julian Zimmert. [A Unified Algorithm for Stochastic Path Problems](https://proceedings.mlr.press/v201/dann23b/dann23b.pdf). .

## Evidence

The main declaration is `FrontierRL.SignedSSP387.Certificate.checkedSMOVOUpperBound`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
