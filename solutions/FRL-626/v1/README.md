# Does uncoupled single-timescale policy gradient descent-ascent converge globally to the Nash equilibrium in zero-sum LQ dynamic games?

FRL-626 · Submission 1 · 29 December 2026 · **A single scalar game defeats every shared simultaneous step rule from the same feasible start. No fixed schedule works from every start under either alternating order.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Recomputing the second gradient can rescue the scalar game. In a second family the best margin a controller-first recovery can preserve has exponent three to the power of a spectral approximation degree.

Lean checks the scalar cost and derivatives, the stable-prefix budget, failure of every common starting step, and a spectral lower bound on the required margin loss. The global recovery rule, sharpness and perturbation arguments are in prose.

## Question

[**Does uncoupled single-timescale policy gradient descent-ascent converge globally to the Nash equilibrium in zero-sum LQ dynamic games?**](../../../questions/FRL-626/v1/) · Revision 1

Kaiqing Zhang, Zhuoran Yang, Tamer Başar. [Policy Optimization Provably Converges to Nash Equilibria in Zero-Sum Linear Quadratic Games](https://arxiv.org/pdf/1906.00729v1#page=10). Section 5, Theorems 5.2–5.3, pp. 10–11.

## Evidence

Lean 4.24.0 checked 37 declarations. The featured theorem is `SharedStep.no_recovery`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.
