# Does exact Bayesian best-arm search learn exponentially fast at almost every Gaussian instance?

FRL-450 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. Exact finite-horizon Bayes-optimal three-arm Gaussian best-arm identification achieves exponential simple-regret decay liminf -(1/T) log R_mu(T) >= Delta_min^4 / (393216 Delta_max^2) > 0 at every pairwise-distinct mean vector, hence for Lebesgue-almost every mu in R^3.

Lean checks the flat-prior Gaussian Bellman recursion, the deterministic count-cap theorem N_i(T) < (2/3)T, the exact two-arm reduction and margin bound, and the Lebesgue-almost-everywhere exponential decay theorem.

## Question

[**Does exact Bayesian best-arm search learn exponentially fast at almost every Gaussian instance?**](../../../questions/FRL-450/v1/) · Revision 1

Junpei Komiyama, Sarvesh Gharat. [Suboptimal Frequentist Performance of the Bayes Optimal Algorithm in Best Arm Identification](https://arxiv.org/pdf/2202.05193v4). .

## Evidence

The main declaration is `FrontierRL.BayesBAI450.Certificate.checkedMainAlmostEverywhereConjecture`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
