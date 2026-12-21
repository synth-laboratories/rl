# A test for stable but suboptimal predictive features

FRL-086 · Submission 1 · 21 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

**Characterization.** A worse feature space is stable exactly when every action preserves it and each retained eigenvalue profile has a larger dot product with itself than with any distinct omitted profile.

The result covers the exact population flow with a shared orthonormal eigenbasis. Even two actions with nonnegative eigenvalues can support a stable space below the optimum.

## Question

[**Which predictive features can remain stable despite being suboptimal?**](../../../questions/FRL-086/v1/) · Revision 1

Khimya Khetarpal, Zhaohan Daniel Guo, Bernardo Avila Pires, Yunhao Tang, Clare Lyle, Mark Rowland, Nicolas Heess, Diana L Borsa, Arthur Guez, Will Dabney. [A Unifying Framework for Action-Conditional Self-Predictive Reinforcement Learning](https://raw.githubusercontent.com/mlresearch/v258/main/assets/khetarpal25a/khetarpal25a.pdf#page=20). Appendix E.2, On convergence, with Equation 27 on p. 22 (PDF p. 20).

## Evidence

The main declaration is `FrontierRL.Prediction.checkedClassification`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra and GPT-6.2 Sol developed the argument and Lean proof. GPT-6.3 Astra wrote the exposition. Separate GPT-6.2 Sol sessions checked mathematical correspondence, earlier results and the worked examples. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
