# Can one dataset serve all reward weights at quadratic horizon cost?

FRL-555 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. A single deterministic preference-free exploration-and-planning algorithm (PF-UCB-B) serves all convex reward weights simultaneously using O_tilde((min(d, S) H^2 S A / epsilon^2) + (H^2 S^2 A / epsilon)) episodes with quadratic horizon dependence.

Lean checks the MDP model and law of total variance, domination and variance bounds, concentration and epsilon-net grids, log-inversion sample bound, and main preference-free MORL theorem.

## Question

[**Can one dataset serve all reward weights at quadratic horizon cost?**](../../../questions/FRL-555/v1/) · Revision 1

Jingfeng Wu, Vladimir Braverman, Lin F. Yang. [Accommodating Picky Customers: Regret Bound and Exploration Complexity for Multi-Objective Reinforcement Learning](https://arxiv.org/pdf/2011.13034v3). .

## Evidence

The main declaration is `FrontierRL.PrefFreeMORL555.Certificate.checkedMainTheorem`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
