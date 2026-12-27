# Do discounted (s, a)-rectangular L1/TV robust MDPs (at fixed γ) or variable-γ L∞/L1 robust MDPs admit a strongly polynomial-time algorithm?

FRL-711 · Submission 1 · 27 December 2026 · **Both full-simplex balls admit a strongly polynomial algorithm with an input discount.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

The manuscript gives a dimension-only arithmetic bound for exact planning with total-variation and box uncertainty, even with different norms and radii by row. It fixes one unknown payment, certifies state comparisons and recovers the payment by scalar search.

Lean proves the row reductions, finite comparison bound, optimality and payment tests, plus matrix and logarithmic search lemmas. The manuscript combines them with published LP pricing and compression results and supplies the resource analysis.

## Question

[**Do discounted (s, a)-rectangular L1/TV robust MDPs (at fixed γ) or variable-γ L∞/L1 robust MDPs admit a strongly polynomial-time algorithm?**](../../../questions/FRL-711/v1/) · Revision 1

Ali Asadi, Krishnendu Chatterjee, Ehsan Goharshady, Mehrdad Karrabi, Alipasha Montaseri, Carlo Pagano. [Strongly Polynomial Time Complexity of Policy Iteration for L∞ Robust MDPs](https://arxiv.org/pdf/2601.23229v1#page=13). Section 1, pp. 2–3, Corollary 18, p. 13, and Section 6, p. 13.

## Evidence

Lean 4.24.0 checked 88 declarations. The featured theorem is `RobustPayment.robust_planning`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
