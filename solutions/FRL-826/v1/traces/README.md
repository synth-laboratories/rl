# Research record · FRL-826

[Question, revision 1](../../../../questions/FRL-826/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

When a verifier is accessible only through samples, the effective batch size can count prompts, responses, or the smaller of the two group dimensions. The stationarity bounds match up to logarithms for sufficiently long horizons. With independent logits, refreshed finite-group updates converge almost surely under the stated step schedule. With a shared logit, two clipped passes can select the worse policy.

Lean checks the tracking inequality, information bounds, group moments, clipping tests and a drift reversal. The manuscript proves the sampling reductions and stochastic convergence. The minimax upper bound permits a different update. It does not settle the exact rate for a fixed number of reuse steps of a named algorithm.

The first referee constructed an observation-dependent stepsize counterexample and found a length-normalization condition. The revised proof fixes the schedule before sampling and states the missing factor. The second referee checked the repaired results. Independent replay and review cover the estimator and finite-tree hypotheses separately.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.
