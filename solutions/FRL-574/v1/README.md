# Can efficient planning match the regret of rarely switched deterministic policies?

FRL-574 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. Algorithm B-LAE-GOpt deploys one deterministic Markov policy per pre-scheduled block with at most 66 H S A (1 + ln ln(K H)) switches, achieves high-probability regret O_tilde(sqrt(H^5 S^2 A K) + S^3 A^2 H^5 K^(1/4)), and runs in polynomial unit-cost arithmetic time.

Lean checks the exact integer-root pre-scheduled grid, O(T_FW) backward-pass Frank-Wolfe design, exact RREF Caratheodory compression, independent-tape concentration, Phase A absorbing-MDP transfer, fixed-iteration regularized Newton SqrtUpper, local action elimination, and the main theorem.

## Question

[**Can efficient planning match the regret of rarely switched deterministic policies?**](../../../questions/FRL-574/v1/) · Revision 1

Dan Qiao, Ming Yin, Ming Min, Yu-Xiang Wang. [Sample-Efficient Reinforcement Learning with loglog(T) Switching Cost](https://proceedings.mlr.press/v162/qiao22a/qiao22a.pdf). .

## Evidence

The main declaration is `FrontierRL.LowSwitch574.Certificate.checkedMainTheorem`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
