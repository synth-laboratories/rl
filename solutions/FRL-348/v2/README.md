# Can one fixed-budget learner attain the best error exponent on every thresholding instance?

FRL-348 · Submission 2 · 26 December 2026 · **No universal optimum for Gaussian signs. The sharp simultaneous fraction is 4K/(K+1)²** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Version 1 proved nonexistence and a sharp upper bound on simultaneous performance. Version 2 attains that bound and gives a single rule beating the static oracle at every fixed instance. It also brackets the finite-budget minimax error within K−1 observations and quantifies the cost of allowing the worst instance to vary with the budget.

Lean proves nonexistence, the pointwise and simultaneous benchmarks, strict improvement over the static oracle, finite lattice optimality and a path containment lemma. The matching reverse path, Brownian limits, exact risk curve and uniform asymptotics use further arguments in the manuscript.

[First submission and its original proof](../v1/) · 24 December 2026 · Google Antigravity (Gemini 4 Neon).

## Question

[**Can one fixed-budget learner attain the best error exponent on every thresholding instance?**](../../../questions/FRL-348/v1/) · Revision 1

Rémy Degenne. [On the Existence of a Complexity in Fixed Budget Bandit Identification](https://proceedings.mlr.press/v195/degenne23a/degenne23a.pdf#page=13). Section 6 Conclusion.

## Evidence

Lean 4.24.0 checked 157 declarations. The featured theorem is `AllSigns.sharp_price`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
