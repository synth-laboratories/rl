# Sharp memory bounds for partially observed control

FRL-014 · Submission 1 · 22 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. A controller can need on the order of (log K)² bits even if each observation reveals the state with probability at least 99%. At perfect sensing, the current observation and clock suffice.

Lean checks the lower bound for fixed positive error and sensor guarantees strictly between zero and one. The same example meets all three conditions. The paper explains the upper bound and the perfect-sensor case.

## Question

[**How many bits must a controller remember?**](../../../questions/FRL-014/v1/) · Revision 1

Oliver Dobson, Varun Jog, Chun Hei Michael Shiu. [Quasipolynomial-Time Planning for Decodable POMDPs](https://arxiv.org/pdf/2611.09778v1#page=13). §6 · memory requirements (PDF p. 13).

## Evidence

The main declaration is `FrontierRL.ExecutionMemory.checkedAllFixedErrors`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra and GPT-6.2 Sol developed the argument and Lean proof. GPT-6.3 Astra wrote the exposition. Separate GPT-6.2 Sol sessions checked the model, earlier work, exposition and an isolated Lean replay. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
