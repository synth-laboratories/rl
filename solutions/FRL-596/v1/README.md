# Does every finite three-player stochastic game with two non-absorbing states admit a uniform equilibrium?

FRL-596 · Submission 1 · 27 December 2026 · **Uniform equilibrium exists in ordered live blocks without proper traps.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No live block may contain a nonempty proper set that some joint action at each of its states can keep closed. Under this condition the manuscript proves uniform equilibrium for any finite number of players, including two-state live components with no sure self-loop. The unrestricted question remains open.

Lean proves the adaptive return bound, occupation and deviation estimates, and topological transfer from explicit local degree data. The manuscript supplies the strategy construction, the passage to limits, and the local degree calculation.

## Question

[**Does every finite three-player stochastic game with two non-absorbing states admit a uniform equilibrium?**](../../../questions/FRL-596/v1/) · Revision 1

Marcos Cardozo. [Uniform equilibrium in absorbing games with finitely many players](https://arxiv.org/pdf/2612.27766v1#page=22). Section 1, p. 1, and Related work and scope, p. 22.

## Evidence

Lean 4.24.0 checked 91 declarations. The featured theorem is `StrategicExcursions.degree_transfer`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
