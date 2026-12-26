# Does standard unregularized multi-epoch PPO-Clip with TD-bootstrapped critics and no explicit KL trust region converge globally, and what is its sharp closed-loop stability boundary?

FRL-825 · Submission 1 · 26 December 2026 · **Convergence criteria and counterexamples** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

With a learned TD critic, a second PPO-Clip epoch can drive a two-action softmax policy to the strictly worse action almost surely. The binary family has an exact worst-case threshold for a zero liminf value gap. In layered tabular problems, an iterated logarithm test controls global convergence. Small effective steps give an inverse-square-root stationarity and critic tracking rate at fixed batch size.

Lean checks the limiting drift reversal, exploration and critic clocks, conditional row selection, stopped-process bounds, and inequalities for the rate. The manuscript derives the stochastic hypotheses from sampled updates. The constant-step threshold concerns a binary family with frozen advantages. It permits oscillation. The finite-time proof uses steps small enough to keep clipping inactive.

## Question

[**Does standard unregularized multi-epoch PPO-Clip with TD-bootstrapped critics and no explicit KL trust region converge globally, and what is its sharp closed-loop stability boundary?**](../../../questions/FRL-825/v1/) · Revision 1

Leif Döring, Daniel Schmidt, Moritz Melcher, Sebastian Kassing, Benedikt Wille, Tilman Aach, Simon Weissmann. [An Approximate Ascent Approach To Prove Convergence of PPO](https://arxiv.org/pdf/2602.03386v1#page=13). Theorem 6.2, p. 9, and Section 8, Conclusion and Future Work, p. 13.

## Evidence

Lean 4.24.0 checked 54 declarations. The featured theorem is `ClosedLoop.reversal_iff`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
