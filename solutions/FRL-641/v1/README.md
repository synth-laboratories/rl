# Can a tractable adaptive LQG controller close the T^(2/3) to square-root regret gap without closed-loop persistence of excitation?

FRL-641 · Submission 1 · 30 December 2026 · **Well-conditioned local information still allows exponential startup cost. In an identifiable three-state family a Fisher singularity can even coexist with no limiting regret exponent.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

The manuscript gives matching bounds for unknown orthogonal actuators, a rate formula for a family of nonlinear response curves and a scalar example with a vanishing actuator.

Lean checks the adaptive reflection argument, a frame bound under explicit moment assumptions, information inequalities and parts of the scalar estimator. The probabilistic and minimax conclusions are in the manuscript.

## Question

[**Can a tractable adaptive LQG controller close the T^(2/3) to square-root regret gap without closed-loop persistence of excitation?**](../../../questions/FRL-641/v1/) · Revision 1

Sahin Lale, Kamyar Azizzadenesheli, Babak Hassibi, Anima Anandkumar. [Regret Minimization in Partially Observable Linear Quadratic Control](https://arxiv.org/pdf/2002.00082v1#page=12). Section 6, Conclusion and Future Work, p. 12.

## Evidence

Lean 4.24.0 checked 43 declarations. The featured theorem is `BlindActuator.startup`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.
