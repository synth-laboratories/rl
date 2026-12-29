# What is the exact horizon exponent in dynamic regret for model-free non-stationary episodic MDPs with unknown variation budget?

FRL-636 · Submission 1 · 29 December 2026 · **The proposed drift exponent is two thirds in the large-sample regime. There is a separate stationary term, even at some positive budgets.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

A model-free learner compares fresh policies with its main policy over the same intervals. The sum of squared confidence widths limits the cost of changes missed by short tests.

Lean checks finite width, drift and sampling calculations. The concentration, adaptation and minimax arguments are in the manuscript.

## Question

[**What is the exact horizon exponent in dynamic regret for model-free non-stationary episodic MDPs with unknown variation budget?**](../../../questions/FRL-636/v1/) · Revision 1

Weichao Mao, Kaiqing Zhang, Ruihao Zhu, David Simchi-Levi, Tamer Başar. [Model-Free Non-Stationary RL: Near-Optimal Regret and Applications in Multi-Agent RL and Inventory Control](https://arxiv.org/pdf/2010.03161v1#page=9). Theorems 1–3 and Section 5, pp. 6–10.

## Evidence

Lean 4.24.0 checked 69 declarations. The featured theorem is `MovingStarts.width_budget`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.
