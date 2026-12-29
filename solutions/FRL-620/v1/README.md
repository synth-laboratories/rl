# Does direct policy gradient converge globally on the noisy dynamic output-feedback LQG landscape?

FRL-620 · Submission 1 · 29 December 2026 · **Ordinary gradient descent can fail from a minimal, nonstationary controller. The proposed perturbed method gives geometric cost convergence for each fixed instance.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

The method tries small offsets in controller coordinates, runs ordinary gradient steps, and retains the best stable result. The bound needs exact cost and gradient queries, including rejection of unstable trials. The constants can be large.

Lean checks the scalar obstruction in both time conventions, the minimal realization tangent identity and the schedule bound given compactness and local hypotheses. The control theory needed to verify those hypotheses is in prose.

## Question

[**Does direct policy gradient converge globally on the noisy dynamic output-feedback LQG landscape?**](../../../questions/FRL-620/v1/) · Revision 1

Yang Zheng, Yujie Tang, Na Li. [Analysis of the Optimization Landscape of Linear Quadratic Gaussian (LQG) Control](https://arxiv.org/pdf/2102.04393v1#page=35). Section 5, Conclusion and Discussion, p. 35.

## Evidence

Lean 4.24.0 checked 50 declarations. The featured theorem is `DirectLoop.minimal_trap`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.
