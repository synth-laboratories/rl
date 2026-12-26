# Research record · FRL-347

[Question, revision 1](../../../../questions/FRL-347/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

The original deterministic rule has a finite expected time to permanent correct leadership and sufficient exploration. The tail decays exponentially, and all counts eventually grow at least linearly. The manuscript also determines when an added logarithmic challenger penalty restores a finite mean in the presence of inferior ties and gives a pairwise stopping test with a sharp second term.

Lean proves the stated Gaussian exploration conclusion, a common bound over tie choices, an infinite-moment obstruction with equal inferior means and a finite tracking estimate. The full tie classification, stopping-time expansions, optimal quantiles and moderate deviations use further arguments in the manuscript.

Two independent referees checked the six results against the frozen rule. The checks included the transient under ties, the likelihood calculation with an unknown common mean and the use of recent noise at a random stopping time. The result on moderate deviations with ties permits an initial batch. The exploration result uses the original initialization.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.
