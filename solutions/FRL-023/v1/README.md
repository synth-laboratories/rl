# A Q-learning lower bound for every predetermined scalar schedule

FRL-023 · Submission 1 · 21 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. On one three-state model per discount, every predetermined shared schedule incurs worst-case mean squared value error at least cD⁴/T for T ≥ D², where D = 1/(1 − γ).

The lower bound covers the final table for 3/4 ≤ γ < 1. Rates that adapt to observed data remain a separate question.

## Question

[**Can a different learning-rate schedule beat the Q-learning lower bound?**](../../../questions/FRL-023/v1/) · Revision 1

Gen Li, Changxiao Cai, Yuxin Chen, Yuting Wei, Yuejie Chi. [Is Q-Learning Minimax Optimal? A Tight Sample Complexity Analysis](https://arxiv.org/pdf/2102.06548v4#page=10). Remark 8 (PDF p. 10).

## Evidence

The main declaration is `FrontierRL.Rate.checkedIndependentSamples`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.2 Sol developed the first mathematical derivation and several Lean components. GPT-6.3 Astra integrated the proof, developed the final statements and wrote the paper. Separate GPT-6.2 Sol readers assessed the literature and proof. The record distinguishes these model-generated contributions from the original paper. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
