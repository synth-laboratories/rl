# Must every non-adaptive stochastic approximation algorithm query suboptimal iterates infinitely often?

FRL-834 · Submission 1 · 26 December 2026 · **Sharp quadratic query bounds** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

The best asymptotic loss at precommitted streaming least-squares queries costs a square-root condition factor over a separate estimate. With no curvature floor the sharp uniform anytime rates are t^(−2/3) for excess loss and t^(−4/5) for squared gradient on quadratics under their respective noise bounds. A variational formula gives the leading scalar-coefficient constant.

Lean checks a finite noisy and noiseless query lower bound, energy and coefficient identities, determinant inequalities and selected rate estimates. The stochastic limits, variational formula and sharp constants use manuscript arguments. The streaming theorem uses a fourth-moment envelope. The general smooth nonlinear question remains open.

## Question

[**Must every non-adaptive stochastic approximation algorithm query suboptimal iterates infinitely often?**](../../../questions/FRL-834/v1/) · Revision 1

Rong Ge, Prateek Jain, Sham M. Kakade, Rahul Kidambi, Dheeraj M. Nagaraj, Praneeth Netrapalli. [Open Problem: Do Good Algorithms Necessarily Query Bad Points?](https://proceedings.mlr.press/v99/ge19b/ge19b.pdf#page=3). Section 2.2, p. 3.

## Evidence

Lean 4.24.0 checked 60 declarations. The featured theorem is `Queries.hard_queries`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

An earlier model-generated draft informed this submission. Its solver and inference provider are unconfirmed. OpenAI Codex developed the revised results and wrote the formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
