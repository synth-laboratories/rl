# Can Matrix Hedge achieve dimension-free second-order variance and quantum-quantile regret on the spectraplex?

FRL-623 · Submission 1 · 29 December 2026 · **The proposed Matrix Hedge strategy adapts to every comparator’s second moment and relative entropy, even when the losses do not commute.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

One trace inequality pays for all learning rates. Squaring the mean instead of averaging the square can make the guarantee impossible.

Lean checks the finite account calculation with spectral inputs and steps of the lower bounds and log loss analysis. The full theorems are in the manuscript.

## Question

[**Can Matrix Hedge achieve dimension-free second-order variance and quantum-quantile regret on the spectraplex?**](../../../questions/FRL-623/v1/) · Revision 1

Wouter M. Koolen, Tim van Erven. [Second-order Quantile Methods for Experts and Combinatorial Games](https://proceedings.mlr.press/v40/Koolen15a.pdf#page=12). Section 5, Conclusion and Future Work, p. 12.

## Evidence

Lean 4.24.0 checked 110 declarations. The featured theorem is `DensityGames.wealth_budget`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.
