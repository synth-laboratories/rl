# What is the optimal instance-dependent sample complexity for finding an ε-approximate Nash equilibrium in general noisy two-player zero-sum matrix games?

FRL-832 · Submission 1 · 27 December 2026 · **The proposed affine dependence on log confidence fails for unrestricted real payoffs.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

The optimal pointwise cost minimizes a support count plus a confidence-weighted verification cost over candidate equilibria. The cheapest candidate can change with confidence.

Lean proves the obstruction to a fixed affine fit, checks the sampling designs and distances to invalidating alternatives, and gives a finite expected-query lower bound for adaptive query trees. The manuscript proves the statistical characterization and the uncoupled strict-saddle algorithm.

## Question

[**What is the optimal instance-dependent sample complexity for finding an ε-approximate Nash equilibrium in general noisy two-player zero-sum matrix games?**](../../../questions/FRL-832/v1/) · Revision 1

Arnab Maiti. [Open Problem: Optimal Instance-Dependent Sample Complexity for finding Nash Equilibrium in Two Player Zero-Sum Matrix games](https://raw.githubusercontent.com/mlresearch/v291/main/assets/maiti25b/maiti25b.pdf#page=2). Section 2, boxed Open Problem, p. 2, and Section 3, p. 4.

## Evidence

Lean 4.24.0 checked 96 declarations. The featured theorem is `MatrixGames.no_affine`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
