# Can repeated task cycles achieve the optimal forgetting rate?

FRL-501 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. A Bloch-sphere holonomy construction on C^(2M) with a spatial cliff forces cyclic forgetting of order (T/m) ln T, refuting any universal C T / m bound.

Lean checks the Bloch-sphere holonomy recursion, spatial cliff amplification, and Omega((T/m) ln T) forgetting lower bound.

## Question

[**Can repeated task cycles achieve the optimal forgetting rate?**](../../../questions/FRL-501/v1/) · Revision 1

Halyun Jeong, Mark Kong, Deanna Needell, William Swartworth, Rachel Ward. [Nearly Optimal Bounds for Cyclic Forgetting](https://proceedings.neurips.cc/paper_files/paper/2023/file/d72ae75abaa70a3b19c5d4f436c680d1-Paper-Conference.pdf). .

## Evidence

The main declaration is `FrontierRL.CyclicForgetting501.Certificate.checkedDisproof`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
