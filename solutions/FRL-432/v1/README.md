# Can many tied best arms give logarithm-free minimax regret?

FRL-432 · Submission 1 · 22 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. Sampling arm labels with replacement and keeping a separate estimate for each position gives the sharp regret rate, even when almost all arms are optimal. The policy uses the known number of optimal arms.

Lean checks a uniform upper bound for independent reward streams and a matching lower bound for Bernoulli histories. Two written arguments identify these experiments with the physical bandit. The result concerns expected regret with a known count of best arms.

## Question

[**Can many tied best arms give logarithm-free minimax regret?**](../../../questions/FRL-432/v1/) · Revision 1

Kaixuan Ji, Qiwei Di, Qingyue Zhao, Heyang Zhao, Quanquan Gu. [Bandits with Multiple Optimal Arms: Minimax Regret and Non-Adaptivity](https://arxiv.org/pdf/2609.38659v2#page=12). Section 7, Conclusion (PDF p. 12).

## Evidence

The main declaration is `FrontierRL.Tied432.Certificate.checkedAnswer`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra and GPT-6.2 Sol contributed the proof, formalization and exposition. Separate GPT-6.2 Sol sessions checked the correspondence with the question, prior work, written argument and an isolated Lean replay. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
