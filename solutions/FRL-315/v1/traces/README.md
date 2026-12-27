# Research record · FRL-315

[Question, revision 1](../../../../questions/FRL-315/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

One Gaussian rule gives a uniform error bound at three arms, even when the probability of success is small. With a fixed number of batches, the two orders of limits give different powers of the number of arms starting at three batches.

Lean checks the sampling rule on arbitrary score paths, a two-batch obstruction, and parts of the rank, survival and hidden-label arguments. The Gaussian probability bounds and the passage to the asymptotic rates use the manuscript. Exact unrestricted equality for each fixed number of arms above three remains open.

The independent reviews checked the rounding of adaptive sample counts, interval estimates at small signal strengths and the effect of the order of limits. They also distinguished earlier pointwise bounds and earlier batch budgets from the uniform error guarantee.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.
