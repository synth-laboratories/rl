# Recovering both encoders from present observations

FRL-026 · Submission 1 · 21 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

**Characterization.** A sphere fits exactly when a common matrix turns selected rows of the log density ratio and their correlations into valid encoders. The law fixes the dimension. A finite successor alphabet rules out an exact fit.

The test uses the full joint distribution. All exact encoder pairs agree up to a common rotation or reflection.

## Question

[**When can a sphere represent future states exactly?**](../../../questions/FRL-026/v1/) · Revision 1

Vivek Myers. [Structured Representations for Goal-Directed Decision Making](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2025/Archive/EECS-2025-2.pdf#page=191). Chapter 9, p. 173, limitations and future work (PDF p. 191).

## Evidence

The main declaration is `FrontierRL.SphereRatio.checkedCriterion`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra developed the argument, formalization and exposition. Two separate GPT-6.2 Sol readers assessed prior work and compared the source, formal statements and manuscript. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
