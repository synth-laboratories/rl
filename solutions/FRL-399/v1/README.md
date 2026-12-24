# Is inverse-linear greedy-policy loss unavoidable in average-reward planning?

FRL-399 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. For every k >= 0, there exists an explicit communicating and even strictly ergodic (k+2)-state, 2-action average-reward MDP with rewards in [0, 1] and bias span D in (0, 1] on which every span-constrained iterate sequence (V^0, ..., V^k) and every greedy policy pi_k suffers policy loss Omega(1/(k+1)), with worst-case supremum at least 2/(k+1) for k >= 1 and 1 for k = 0.

Lean checks Bellman optimality, deterministic and strictly ergodic chain structures, span-constrained Krylov subspace invariance and greedy policy selection, single-instance lower bounds, and the communicating and ergodic supremum theorems.

## Question

[**Is inverse-linear greedy-policy loss unavoidable in average-reward planning?**](../../../questions/FRL-399/v1/) · Revision 1

Matthew Zurek, Yudong Chen. [Faster Fixed-Point Methods for Multichain MDPs](https://papers.nips.cc/paper_files/paper/2025/file/bd8284e53b6d177cbede82def77d4951-Paper-Conference.pdf). .

## Evidence

The main declaration is `FrontierRL.AverageRewardGreedy399.Certificate.checkedTheorem2ErgodicSupremum`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
