# What are the exact finite-width nonlinear effective-rank collapse dynamics in bootstrapped Q-learning, and what minimal regularizer guarantees both non-collapse and convergence to Q*?

FRL-793 · Submission 1 · 27 December 2026 · **Full effective rank can persist while every copied policy takes the wrong action. A single extra replay visit can correct it.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Replay count alone cannot predict rank or optimality. In a two-action problem, the parity of replay counts selects between different limiting policies. For a shared ReLU network, sufficiently scaled and well-conditioned initial features permit convergence with both layers trained.

Lean checks the two-action updates, the exact basin split, the lasting-correction criterion, a finite-horizon recovery bound, pathwise delay and rebalancing estimates, and a sufficient convergence theorem for shared features. The paper develops the stochastic limits, local stability beyond balanced rows and further control examples.

## Question

[**What are the exact finite-width nonlinear effective-rank collapse dynamics in bootstrapped Q-learning, and what minimal regularizer guarantees both non-collapse and convergence to Q*?**](../../../questions/FRL-793/v1/) · Revision 1

Aviral Kumar, Rishabh Agarwal, Dibya Ghosh, Sergey Levine. [Implicit Under-Parameterization Inhibits Data-Efficient Deep Reinforcement Learning](https://arxiv.org/pdf/2010.14498v2#page=7). Section 4.2, Eq. 5 and Theorem 4.2, pp. 6–7, and Section 5, p. 8.

## Evidence

Lean 4.24.0 checked 139 declarations. The featured theorem is `Replay.copy_bad_policy`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
