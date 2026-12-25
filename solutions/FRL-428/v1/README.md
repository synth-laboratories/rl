# Can a Gaussian bandit rank arms independently and attain all three regret guarantees?

FRL-428 · Submission 1 · 25 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. An explicit deterministic measurable hybrid clock-and-count true-index policy for Gaussian bandits simultaneously attains minimax regret <= 3120 sqrt(K T), sub-UCB instance-dependent regret <= 1.1e9 sum_{Delta_i > 0} (Delta_i + log(T) / Delta_i), and exact Lai-Robbins asymptotic optimality lim_{T -> infinity} R_T(mu) / log T = sum_{Delta_i > 0} 2 / Delta_i.

Lean checks the hybrid clock-and-count true-index policy measurability and construction, the minimax sqrt(K T) upper bound, the sub-UCB instance-dependent bound, exact Lai-Robbins asymptotic optimality, and simultaneous tri-optimality.

## Question

[**Can a Gaussian bandit rank arms independently and attain all three regret guarantees?**](../../../questions/FRL-428/v1/) · Revision 1

Tor Lattimore. [Refining the Confidence Level for Optimistic Bandit Strategies](https://jmlr.org/papers/volume19/17-513/17-513.pdf). .

## Evidence

The main declaration is `FrontierRL.FRL428.hybridPolicy_simultaneous_tri_optimality`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
