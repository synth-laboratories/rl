# Can sampled Retrace converge without commuting transition operators?

FRL-442 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. On an explicit 2-state, 2-action episodic MDP with non-commuting transitions and predictable per-pair Robbins-Monro gains, sampled Retrace is trapped near a spurious Filippov sliding equilibrium at distance > 31 from Q* with probability >= 1 - epsilon.

Lean checks the exact episodic Retrace model, uniform non-commutation, rational LDL^T sliding coercivity, degree-4 polynomial Lyapunov drift, stopped supermartingale trapping, and Doob convergence to the spurious limit.

## Question

[**Can sampled Retrace converge without commuting transition operators?**](../../../questions/FRL-442/v1/) · Revision 1

Rémi Munos, Thomas Stepleton, Anna Harutyunyan, Marc G. Bellemare. [Safe and Efficient Off-Policy Reinforcement Learning](https://papers.nips.cc/paper_files/paper/2016/file/c3992e9a68c5ae12bd18488bc579b30d-Paper.pdf). .

## Evidence

The main declaration is `FrontierRL.RetraceCommutation442.Certificate.checkedMainDisproofArbitraryProbability`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
