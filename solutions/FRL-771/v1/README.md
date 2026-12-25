# What decoder-free latent world-model loss and learned-model regularity condition achieve polynomial sample complexity under state-action coverage in stochastic MDPs?

FRL-771 · Submission 1 · 25 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Two minimax-debiased one-step latent objectives (MLE-DF and DVL-Bellman) break both self-predictive collapse and open-loop compounding simultaneously to achieve polynomial offline sample complexity under state-action coverage C_sa(pi) with zero observation decoder, paired with verifiable model-side coverage C_M(pi) and Lipschitz value smoothness L_M (while a sharp counterexample refutes rescuing open-loop reward prediction via C_M and 1-Lipschitz V_M alone).

Lean checks the 34 structural, information-theoretic, population-debiasing, latent-simulation, Hellinger-variance, coverage change-of-measure, dual-coverage, Kantorovich-Rubinstein, and parametric counterexample theorems; i.i.d. finite-sample concentration and variance-telescoping sharpening are proved in the manuscript.

## Question

[**What decoder-free latent world-model loss and learned-model regularity condition achieve polynomial sample complexity under state-action coverage in stochastic MDPs?**](../../../questions/FRL-771/v1/) · Revision 1

Nan Jiang. [A Note on Loss Functions and Error Compounding in Model-based Reinforcement Learning](https://arxiv.org/pdf/2404.09946v1). .

## Evidence

The main declaration is `H15_08.theorem_2B_dvl_ope_bound`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
