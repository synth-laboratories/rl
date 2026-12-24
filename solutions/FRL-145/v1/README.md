# Does good coverage make clipped fine-tuning efficient?

FRL-145 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. Staged Proximal-Mirror Subspace-Tracking Clipped Ascent (SPMSCA) obeys the raw-reward clipped update rule with adaptive scalar steps and returns an epsilon-optimal policy with probability >= 1 - delta in poly(C_0, d, B_phi, B_*, 1/epsilon, log(1/delta)) samples and steps.

Lean checks exact subspace tracking, proximal-mirror potential descent, canonical Markov-kernel product space concentration, uniform coverage preservation, last-iterate monotonicity, and main polynomial-complexity theorem.

## Question

[**Does good coverage make clipped fine-tuning efficient?**](../../../questions/FRL-145/v1/) · Revision 1

Audrey Huang, Nan Jiang, Sham M. Kakade, Sadhika Malladi, Akshay Krishnamurthy, Dylan J. Foster. [A Theory of Policy Optimization in Post-Training: Coverage Collapse and Reference Resets](https://arxiv.org/pdf/2611.14467v1). .

## Evidence

The main declaration is `FrontierRL.ClippedFineTuning145.Certificate.checkedMainTheorem`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
