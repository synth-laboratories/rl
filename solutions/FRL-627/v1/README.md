# Can a linear bandit algorithm with unknown misspecification simultaneously match linear and finite-arm minimax regret?

FRL-627 · Submission 1 · 29 December 2026 · **No. On one fixed list of arms, good performance with exact features can force linear regret when a single arm changes.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

The proposed bounds quantify the cost at every level of approximation error. A policy with a fixed regret budget for the linear case can attain the tradeoff without knowing that error.

Lean checks the finite index comparison, the sparse binary test and algebra used in the bounds. The statistical estimates and changing-menu extensions are in the manuscript.

## Question

[**Can a linear bandit algorithm with unknown misspecification simultaneously match linear and finite-arm minimax regret?**](../../../questions/FRL-627/v1/) · Revision 1

Dylan J. Foster, Claudio Gentile, Mehryar Mohri, Julian Zimmert. [Adapting to Misspecification in Contextual Bandits](https://arxiv.org/pdf/2107.05745v1#page=2). Section 1.1, p. 2, and Theorem 1, p. 5.

## Evidence

Lean 4.24.0 checked 96 declarations. The featured theorem is `FixedFeatures.master_bound`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.
