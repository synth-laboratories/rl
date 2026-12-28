# What is the exact parallel-versus-sequential test-time compute frontier for bounded-depth Transformers and sequential reward-filtered inference?

FRL-803 · Submission 1 · 28 December 2026 · **No. A growing trace can beat proportionally many vertex queries. The best way to spend a sampling budget depends on feedback.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. A bounded-depth decoder can recover graph connectivity on a family where neighborhood queries stay at chance. For reward-guided sampling, the exact finite game compares which answer sets a policy can reach. In one mixture, the number of rounds needed to match sequential feedback changes from logarithmic to linear.

Lean checks the matching-bit barrier and parity readout, finite minimax reductions, feedback budgets, the one-decoy tail and parts of the general filter analysis. It proves two-sided bounds on the left of a likelihood threshold given explicit moment and comparison conditions. The manuscript builds the Transformer, proves the probabilistic classification and completes the uniform estimates.

## Question

[**What is the exact parallel-versus-sequential test-time compute frontier for bounded-depth Transformers and sequential reward-filtered inference?**](../../../questions/FRL-803/v1/) · Revision 1

Parsa Mirtaheri, Ezra Edelman, Eran Malach, Samy Jelassi, Enric Boix-Adserà. [Let Me Think! A Long Chain-of-Thought Can Be Worth Exponentially Many Short Ones](https://arxiv.org/pdf/2505.21825v2#page=13). Section 6, p. 13, and Theorems 1–3, pp. 4–7.

## Evidence

Lean 4.24.0 checked 165 declarations. The featured theorem is `Allocation.growing_trace`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
