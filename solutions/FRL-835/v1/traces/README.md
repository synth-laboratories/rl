# Research record · FRL-835

[Question, revision 1](../../../../questions/FRL-835/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

For every horizon and list of gaps, including ties, a binomial calculation determines the minimax pseudo-regret up to universal factors when action losses are independent. Three noisy selection rules attain this rate after Bernoulli conversion. With a unique best action, a simpler horizon-free formula also covers dependence within each round. Two actions and two records expose a privacy calibration error.

Cesari and Colomboni already settle the worst-case minimum-gap rate. The manuscript treats each gap profile separately, proves the full-block Laplace bound and tests the proposed uniformity of mistakes. Lean checks the row swap, binomial comparison, block costs, privacy ratios and conditional winner estimates. The passage to stochastic regret, including the concentration and lower-bound arguments, is completed in prose.

Both independent referees passed the four theorems. The first caught another scale issue in the prior literature and checked the revised three-noise result. The second tested both tails near the endpoints, subsampling probabilities and the distinction between the product and vector models.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.
