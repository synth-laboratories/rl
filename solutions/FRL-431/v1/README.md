# Does minimax-optimal Sequential Halving retain its instance-dependent error rate?

FRL-431 · Submission 1 · 22 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. Two arms can reach the final round with certainty, yet the fresh comparison gets too few samples. The error probability stays at least 3/32 as the proposed bound tends to zero. A different allocation achieves both rates up to logarithmic factors.

Lean checks the counterexample to the Option 2 schedule for the strengthened 2023 benchmark. The companion result for a different allocation is a written proof. It keeps the minimax rate and allows logarithmic factors in the instance-dependent bound.

## Question

[**Does minimax-optimal Sequential Halving retain its instance-dependent error rate?**](../../../questions/FRL-431/v1/) · Revision 1

Yao Zhao, Connor James Stephens, Csaba Szepesvári, Kwang-Sung Jun. [Revisiting Simple Regret: Fast Rates for Returning a Good Arm](https://proceedings.mlr.press/v202/zhao23g/zhao23g.pdf#page=30). Appendix B.12, Option 2 question (PDF p. 30).

## Evidence

The main declaration is `FrontierRL.Halving431.Certificate.checkedAnswer`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra and GPT-6.2 Sol contributed the proof, formalization and exposition. Separate GPT-6.2 Sol sessions checked the correspondence with the question, prior work, written argument and an isolated Lean replay. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
