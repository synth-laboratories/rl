# The value of a second well-sampled arm

FRL-202 · Submission 1 · 22 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

**Proof.** Two tests on expected arm counts give the minimax loss up to logarithmic factors. With two winners among three arms, shifting samples between the two most common arms can turn a vanishing loss into a permanent error.

The learner knows the logging probabilities and the exact number of inferior arms. Lean checks both minimax bounds under common independent sub-Gaussian noise. The paper also gives explicit three-arm examples.

## Question

[**How much do many optimal actions help when the data are uneven?**](../../../questions/FRL-202/v1/) · Revision 1

Kaixuan Ji, Qiwei Di, Heyang Zhao, Qingyue Zhao, Quanquan Gu. [On the Optimal Sample Complexity of Offline Multi-Armed Bandits with KL Regularization](https://arxiv.org/pdf/2605.02141v2#page=17). Appendix B.3, Remark B.3 (PDF p. 17).

## Evidence

The main declaration is `FrontierRL.Offline.Certificate.checkedMinimaxCharacterization`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra and GPT-6.2 Sol contributed the proof, formalization and exposition. Separate GPT-6.2 Sol sessions checked the correspondence with the question, prior work, written argument and an isolated Lean replay. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
