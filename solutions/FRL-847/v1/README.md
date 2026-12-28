# When must policy-preserving reward shaping come from a potential?

FRL-847 · Submission 1 · 28 December 2026 · **Every branching-row deletion must leave a full-rank choice.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Delete each state-action row with several possible successors, one at a time. For n states the remaining rows must supply n independent discounted edge vectors, using each row at most once. This test is necessary and sufficient at every discount strictly between zero and one.

Lean proves the graph criterion and the space of preserving additions using optimal discounted state-action marginals. The paper explains the policy interpretation and proves dimension, experiment design and stability results, including a sharp worst-case count of n² deterministic experiments.

## Question

[**When must policy-preserving reward shaping come from a potential?**](../../../questions/FRL-847/v1/) · Revision 1

Erik Jenner, Herke van Hoof, Adam Gleave. [Calculus on MDPs: Potential Shaping as a Gradient](https://arxiv.org/pdf/2208.09570v2#page=8). Section 6, first future-work paragraph, PDF p. 8, following Proposition 2 and Theorem 3.

## Evidence

Lean 4.24.0 checked 44 declarations. The featured theorem is `FrontierRL.Shaping.policyGraph`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. OpenAI GPT-6.2 Sol also contributed to the quantitative stability proof.
