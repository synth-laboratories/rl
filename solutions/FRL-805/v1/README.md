# When do non-convex neural optimization dynamics achieve coherence-based Bregman self-improvement, and how does generator-invariant rigidity extend to general convex sets?

FRL-805 · Submission 1 · 26 December 2026 · **Scoped guarantees** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

A uniform trajectory bound yields convergence of sampled SGD for shared logits with a full-row-rank feature path. Finite interpolation tests detect rigidity on arbitrary closed convex constraints. A convex program learns a mixture of candidate transformations under a bound on task distortion.

Lean checks the finite-direction path bound, sampled steps and selected gradient, interpolation, transformation and geometric inequalities. The analytic network, convex extension and minimax arguments are in the manuscript. The results do not identify the true map or cover arbitrary neural networks.

## Question

[**When do non-convex neural optimization dynamics achieve coherence-based Bregman self-improvement, and how does generator-invariant rigidity extend to general convex sets?**](../../../questions/FRL-805/v1/) · Revision 1

Mehryar Mohri, Jon Schneider, Yifan Wu. [Coherence Mechanisms for Provable Self-Improvement](https://arxiv.org/pdf/2511.08440v2#page=51). Sections 11–12, pp. 51–52, Theorem 6.5, p. 22, and Theorems 9.1–9.2 and Lemma 9.4, pp. 32–36.

## Evidence

Lean 4.24.0 checked 35 declarations. The featured theorem is `Coherence.bounded_motion`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

An earlier model-generated draft informed this submission. Its solver and inference provider are unconfirmed. OpenAI Codex developed the revised results and wrote the formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
