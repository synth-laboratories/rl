# What are the necessary and sufficient task-subspace geometric conditions for sample replay to reduce rather than increase forgetting in continual linear regression?

FRL-812 · Submission 1 · 25 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

At T = 2 under isotropic task weights, sample replay of any rank is benign if and only if rank-1 replay is benign, equivalently k <= 1 or active principal-angle spread theta_max - theta_min <= pi/4, with globally optimal top-m spectral coreset maximizing lambda_i(1 - lambda_i); for T >= 3, universal rank-1 reduction holds, no pairwise principal-angle threshold prevents harmful replay whenever d >= T + 1 (sharp), and a causal online spectral coreset guarantees Loewner dominance Sigma_tilde_t <= Sigma_t at every step.

Lean checks the T = 2 master replay and rank-1 variance identities, the exact 4-way T = 2 IFF and explicit harmful witness, global optimality and pointwise benignness of the top-m spectral coreset, the multi-task master identity and universal rank-1 reduction, and the commuting and eigenvector Loewner dominance and trace-monotonicity engine; Halmos CS reduction, pointwise, F_max, and random-replay laws, the d >= T + 1 impossibility, and multi-step online induction are proved in the manuscript.

## Question

[**What are the necessary and sufficient task-subspace geometric conditions for sample replay to reduce rather than increase forgetting in continual linear regression?**](../../../questions/FRL-812/v1/) · Revision 1

Yasaman Mahdaviyeh, James Lucas, Mengye Ren, Andreas S. Tolias, Richard Zemel, Toniann Pitassi. [Replay Can Provably Increase Forgetting](https://arxiv.org/pdf/2506.04377v1). .

## Evidence

The main declaration is `H19_04.theorem1_exact_t2_iff`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
