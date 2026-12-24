# Can a learner predict a long computation from polylogarithmically many state labels?

FRL-140 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. Proper non-adaptive end-to-end ERM using only terminal-state queries achieves n_s = n_q <= O((1/epsilon) (d log(d T |S| / epsilon) + log(1/delta))), uniformly bounded by one degree-3 polynomial in d, log(2|S|), 1/epsilon, log(1/delta), and log(2T).

Lean checks the effective-alphabet restriction, self-contained Natarajan lemma, realizable ERM symmetrization, self-contained measurable projection theorem, threshold-parity Omega(log T) sharpness, and main theorem.

## Question

[**Can a learner predict a long computation from polylogarithmically many state labels?**](../../../questions/FRL-140/v1/) · Revision 1

Nived Rajaraman, Audrey Huang, Miroslav Dudík, Robert Schapire, Dylan Foster, Akshay Krishnamurthy. [Learning to Reason with Curriculum II: Compositional Generalization](https://arxiv.org/pdf/2606.27721v1). .

## Evidence

The main declaration is `FrontierRL.LongComputation140.Certificate.checkedMainTheorem`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
