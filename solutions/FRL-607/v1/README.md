# What is the sharp action-count dependence in locally observable finite partial monitoring?

FRL-607 · Submission 1 · 27 December 2026 · **With a linear outcome factor the sharp action exponent is one half, up to logarithms.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Every nondegenerate locally observable game admits regret at most 64 m √(kn log k). A family with shared outcomes forces the product of m and √(kn), up to the horizon cap. With a fixed number of outcomes a different learner removes all dependence on the number of actions.

Lean checks the upper bound and a finite lower family with exponentially many outcomes. The manuscript extends the lower bound up to logarithms to polynomially many outcomes and proves the fixed-outcome result. The exact joint rate at intermediate sizes and the remaining logarithms stay open.

## Question

[**What is the sharp action-count dependence in locally observable finite partial monitoring?**](../../../questions/FRL-607/v1/) · Revision 1

Tor Lattimore, Csaba Szepesvári. [Exploration by Optimisation in Partial Monitoring](https://arxiv.org/pdf/1907.05772v2#page=15). Section 5, Discussion, p. 15.

## Evidence

Lean 4.24.0 checked 110 declarations. The featured theorem is `Monitoring.action_exponent`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
