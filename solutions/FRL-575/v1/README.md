# How much profit is lost while learning to pay for accurate information?

FRL-575 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

The sharp minimax cumulative regret order in T is Theta_tilde(sqrt(T)), proving that the T^(2/3) upper rate is not tight: DOUBLING-GAUGE-UCB achieves O(sqrt(T log(2T))) uniformly while every adaptive policy incurs at least (1/60) sqrt(T).

Lean checks benchmark attainment, concave sandwich and radial gauge, max-volume simplex rounding, recursive minimization and certified Opt, 2K-tape concentration, uniform sqrt(T log(2T)) upper bound, (1/60) sqrt(T) lower bound, and T^(2/3) refutation.

## Question

[**How much profit is lost while learning to pay for accurate information?**](../../../questions/FRL-575/v1/) · Revision 1

Siyu Chen, Jibang Wu, Yifan Wu, Zhuoran Yang. [Learning to Incentivize Information Acquisition: Proper Scoring Rules Meet Principal-Agent Model](https://proceedings.mlr.press/v202/chen23ah/chen23ah.pdf). .

## Evidence

The main declaration is `FrontierRL.ScoringRegret575.Certificate.checkedSharpMinimaxResolution`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
