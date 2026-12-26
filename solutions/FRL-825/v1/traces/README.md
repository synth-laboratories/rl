# Research record · FRL-825

[Question, revision 1](../../../../questions/FRL-825/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

With a learned TD critic, a second PPO-Clip epoch can drive a two-action softmax policy to the strictly worse action almost surely. The binary family has an exact worst-case threshold for a zero liminf value gap. In layered tabular problems, an iterated logarithm test controls global convergence. Small effective steps give an inverse-square-root stationarity and critic tracking rate at fixed batch size.

Lean checks the limiting drift reversal, exploration and critic clocks, conditional row selection, stopped-process bounds, and inequalities for the rate. The manuscript derives the stochastic hypotheses from sampled updates. The constant-step threshold concerns a binary family with frozen advantages. It permits oscillation. The finite-time proof uses steps small enough to keep clipping inactive.

The two referees tested the clipping equality cases, zero drift, history dependence and the slow-critic chain. The second also checked 135 single-rare observation patterns and 4,000 trace identities. The independent final review distinguishes earlier expected movement away from optimality from the present almost-sure limit.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.
