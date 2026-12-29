# What is the assumption-free minimax regret for heavy-tailed bandits with unknown moment parameters?

FRL-613 · Submission 1 · 29 December 2026 · **Genalti and Metelli give the polynomial tradeoff. This proposal removes the logarithms and treats every cap on the moment scale.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Even at unit moment bound, the finite-variance target forces a worse exponent than the balanced target at each order 1+ε with 0<ε<1/4. The proposed policy matches the profile across orders at each cap up to universal factors.

Lean checks a simultaneous lower bound for history-dependent policies tested on explicit reward laws, the deterministic batch charges and several tail estimates. The complete upper bound and fixed-instance limits are proved in prose.

## Question

[**What is the assumption-free minimax regret for heavy-tailed bandits with unknown moment parameters?**](../../../questions/FRL-613/v1/) · Revision 1

Gianmarco Genalti, Alberto Maria Metelli. [Open Problem: Regret Minimization in Heavy-Tailed Bandits with Unknown Distributional Parameters](https://raw.githubusercontent.com/mlresearch/v291/main/assets/genalti25a/genalti25a.pdf#page=2). Section 2, Open Question 1, p. 2.

## Evidence

Lean 4.24.0 checked 52 declarations. The featured theorem is `TailProfile.adaptive_frontier`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.
