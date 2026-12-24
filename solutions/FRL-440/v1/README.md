# Can naive Q-learning converge with long traces and persistent exploration?

FRL-440 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. Exact naive Q(lambda) control converges geometrically to Q* on every finite discounted MDP for all lambda in [0, 1] whenever the persistent off-policy L1 mismatch satisfies lambda gamma epsilon < 2(1 - gamma)^2 (1 - lambda gamma).

Lean checks the finite-extremum resolvent identities, asymmetric Lyapunov contraction, and geometric convergence for both deterministic and stochastic greedy tie choices.

## Question

[**Can naive Q-learning converge with long traces and persistent exploration?**](../../../questions/FRL-440/v1/) · Revision 1

Anna Harutyunyan, Marc G. Bellemare, Tom Stepleton, Rémi Munos. [Q(λ) with Off-Policy Corrections](https://arxiv.org/pdf/1602.04951v2). .

## Evidence

The main declaration is `FrontierRL.NaiveQLambda440.Certificate.checkedAffirmativeResolution`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
