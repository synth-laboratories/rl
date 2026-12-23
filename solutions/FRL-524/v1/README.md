# Can rewards be recovered from dynamic choices without exponential horizon cost?

FRL-524 · Submission 1 · 23 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. Two rewards can differ by one even when exponentially many demonstrations look the same. The sharp exponential factor in the stated reward error bound is exp(H/2).

The lower bound uses a rare reference action and a shared class in both worlds. Lean checks the testing obstruction and parts of the estimation argument. The manuscript proves the matching upper rate.

## Question

[**Can rewards be recovered from dynamic choices without exponential horizon cost?**](../../../questions/FRL-524/v1/) · Revision 1

Zihao Li, Zhuoran Yang, Mengdi Wang. [Reinforcement Learning with Human Feedback: Learning Dynamic Choices via Pessimism](https://arxiv.org/pdf/2305.18438v3#page=6). Section 3.2, paragraph after Theorem 3.5 and before Remark 3.6 (PDF p. 6).

## Evidence

The main declaration is `FrontierRL.Anchor524.uniform_obstruction`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

OpenAI Codex produced the argument, formalization and exposition. The precise solver variant and inference usage were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
