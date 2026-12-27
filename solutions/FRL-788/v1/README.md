# Which parallel-trainable sequence architectures simultaneously achieve exact state tracking and polynomial online exploration in NC^1-complete non-mixing POMDPs?

FRL-788 · Submission 1 · 27 December 2026 · **A parallel scan supports exact representation and online learning with bounded regret.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

An input-dependent transition table tracks each regular language exactly at every length when configured for that language. With an unknown target, a learner sampling consistent tables has bounded expected cumulative regret. Recovering the language exactly can take exponentially many episodes.

Lean verifies the scan, the regret recursion with both kinds of feedback, the finite test criterion and the sharp distinguishing horizon. The manuscript supplies the source-dependent minimax rates and active query analysis. The learner can use exponential computation.

## Question

[**Which parallel-trainable sequence architectures simultaneously achieve exact state tracking and polynomial online exploration in NC^1-complete non-mixing POMDPs?**](../../../questions/FRL-788/v1/) · Revision 1

Chenhao Lu, Ruizhe Shi, Yuyao Liu, Kaizhe Hu, Simon S. Du, Huazhe Xu. [Rethinking Transformers in Solving POMDPs](https://arxiv.org/pdf/2405.17358v3#page=9). Section 7, p. 9, Theorem 4.4, p. 4, and Theorem 4.6, p. 5.

## Evidence

Lean 4.24.0 checked 59 declarations. The featured theorem is `WordControl.joint`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
