# What is the exact minimax exponent of sequential binary calibration?

FRL-597 · Submission 1 · 27 December 2026 · **Exact sequential calibration admits a sharper upper bound of 125/206.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

For a finite law on nonempty rank strings, the two scan arrival probabilities satisfy the leaf inequality at exponent 773/1000. Noarov’s reduction then gives a minimax calibration exponent at most 125/206. The exact value and its ordering relative to 3/5 remain open.

Lean constructs the density and endpoint motion, checks all 5,760 Bernstein inequalities and proves the finite rank bound. It checks the exponent conversion from explicit entropy hypotheses and the limit on the specified transport method. The paper supplies the variational identities and reduction to calibration.

## Question

[**What is the exact minimax exponent of sequential binary calibration?**](../../../questions/FRL-597/v1/) · Revision 1

Georgy Noarov. [Optimal Sequential Calibration](https://arxiv.org/pdf/2612.31356v1#page=18). Section 1, Theorem 1.6, pp. 3 and 18.

## Evidence

Lean 4.24.0 checked 104 declarations. The featured theorem is `CalibratedTransport.rank_scan_bound`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
