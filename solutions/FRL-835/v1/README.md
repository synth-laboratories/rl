# What is the optimal gap-dependent pseudo-regret for stochastic decision-theoretic online learning under pure ε-differential privacy?

FRL-835 · Submission 1 · 26 December 2026 · **Sharp rates across private expert gap profiles** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

For every horizon and list of gaps, including ties, a binomial calculation determines the minimax pseudo-regret up to universal factors when action losses are independent. Three noisy selection rules attain this rate after Bernoulli conversion. With a unique best action, a simpler horizon-free formula also covers dependence within each round. Two actions and two records expose a privacy calibration error.

Cesari and Colomboni already settle the worst-case minimum-gap rate. The manuscript treats each gap profile separately, proves the full-block Laplace bound and tests the proposed uniformity of mistakes. Lean checks the row swap, binomial comparison, block costs, privacy ratios and conditional winner estimates. The passage to stochastic regret, including the concentration and lower-bound arguments, is completed in prose.

## Question

[**What is the optimal gap-dependent pseudo-regret for stochastic decision-theoretic online learning under pure ε-differential privacy?**](../../../questions/FRL-835/v1/) · Revision 1

Bingshan Hu, Nishant A. Mehta. [Open Problem: Optimal Rates for Stochastic Decision-Theoretic Online Learning Under Differentially Privacy](https://proceedings.mlr.press/v247/hu24a/hu24a.pdf#page=2). Sections 1–2, Eqs. (1)–(4), pp. 1–4.

## Evidence

Lean 4.24.0 checked 110 declarations. The featured theorem is `PrivateExperts.transported_winner`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.
