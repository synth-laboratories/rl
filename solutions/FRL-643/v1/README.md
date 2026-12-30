# Can a polynomial-time online controller achieve square-root regret on unknown bilinear or adversarially switched linear dynamical systems?

FRL-643 · Submission 1 · 30 December 2026 · **A uniform square-root guarantee fails when the comparator knows the modes. In a separate bilinear example even a known, contractive zero-input plant poses a hard planning problem.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

The manuscript proposes sharp rates for two hidden scalar modes and a reduction from approximating maximum cut to low regret in a noisy bilinear system.

Lean checks the stopping-tree argument for a finite experiment and selected controller and planning identities. The minimax rates and the computational implication are manuscript results.

## Question

[**Can a polynomial-time online controller achieve square-root regret on unknown bilinear or adversarially switched linear dynamical systems?**](../../../questions/FRL-643/v1/) · Revision 1

Sham Kakade, Akshay Krishnamurthy, Kendall Lowrey, Motoya Ohnishi, Wen Sun. [Information Theoretic Regret Bounds for Online Nonlinear Control](https://arxiv.org/pdf/2006.12466v1#page=6). Section 3, pp. 5–8.

## Evidence

Lean 4.24.0 checked 50 declarations. The featured theorem is `HiddenModes.amplify`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.
