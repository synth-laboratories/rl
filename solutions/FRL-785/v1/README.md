# Under what spectral and initiation-set conditions do global-initiation eigenoptions reduce the ε-greedy random-walk covering length to polynomial while point-initiation covering options fail?

FRL-785 · Submission 1 · 26 December 2026 · **Separation and counterexamples** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

On a center-biased path, two signed eigenoptions give linear-time coverage while the primitive walk and a pair of point options take exponential time. A reset mechanism shows why global initiation alone can fail.

Lean checks the spectral and conditional hitting-time arguments. The paper derives the model-specific hypotheses and distinguishes the worst individual median from joint coverage.

## Question

[**Under what spectral and initiation-set conditions do global-initiation eigenoptions reduce the ε-greedy random-walk covering length to polynomial while point-initiation covering options fail?**](../../../questions/FRL-785/v1/) · Revision 1

Marlos C. Machado, André Barreto, Doina Precup, Michael Bowling. [Temporal Abstraction in Reinforcement Learning with the Successor Representation](https://jmlr.org/papers/volume24/21-1213/21-1213.pdf#page=19). Section 6.2, pp. 19–20.

## Evidence

Lean 4.24.0 checked 12 declarations. The featured theorem is `H16_10.theorem1a_center_attractor`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

The initial model-generated research draft preceded this review. Its exact solver and inference provider are unconfirmed. OpenAI Codex prepared the release and checked the formalization. Separate GPT-6.2 Sol review examined the mathematical claims, the primary sources and the literature. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
