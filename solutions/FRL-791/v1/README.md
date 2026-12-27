# Do nonlinear loss-of-plasticity manifolds trap finite-step SGD, what normal-curvature law governs escape time, and does recovery restore fresh-initialization generalization?

FRL-791 · Submission 1 · 27 December 2026 · **A curved attention trap can attract under stochastic training. At the critical label law, a kick escapes almost surely with infinite mean delay. Full-rank recovery can retain a test error gap.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

In a two-key attention head, equal population losses can produce opposite stability. For pure plus kicks the manuscript gives three passage regimes and an order-m advantage for reassigning visits across m independent critical columns. It characterizes which column resets suffice for a uniform comparison on unseen contexts.

Lean proves finite-law contraction and passage bounds, including probability tending to one with divergent truncated mean at criticality. It also checks allocation inequalities, training convergence, the reset criterion and explicit rank witnesses. The manuscript proves the stochastic limit laws and the sharp scheduling asymptotics.

## Question

[**Do nonlinear loss-of-plasticity manifolds trap finite-step SGD, what normal-curvature law governs escape time, and does recovery restore fresh-initialization generalization?**](../../../questions/FRL-791/v1/) · Revision 1

Amir Joudaki, Giulia Lanzillotta, Mohammad Samragh Razlighi, Iman Mirzadeh, Keivan Alizadeh, Thomas Hofmann, Mehrdad Farajtabar, Fartash Faghri. [Barriers for Learning in an Evolving World: Mathematical Understanding of Loss of Plasticity](https://arxiv.org/pdf/2510.00304v3#page=9). Section 5, p. 9, Definition 2.1, p. 3, and Theorem 2.1, p. 4.

## Evidence

Lean 4.24.0 checked 144 declarations. The featured theorem is `Plasticity.critical_escape`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
