# Can a bandit attain the exact logarithmic regret with only a kurtosis bound?

FRL-430 · Submission 1 · 25 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. For every known kurtosis bound kappa_0 > 1 and K >= 2 arms, the explicit Borel-measurable anytime policy Kurtosis-KL_inf-UCB is consistent on H_{kappa_0}^K and attains the exact Burnetas-Katehakis logarithmic regret limsup_{n -> infinity} R_n / log n <= sum_{i : Delta_i > 0} Delta_i / D_{kappa_0}(nu_i, mu*).

Lean checks convex location-scale slicing and 3D strong duality, the universal ceiling D_infinity(kappa_0) and dispersion continuity, Ville supermartingale anytime upper-tail and three-regime exponential lower-tail concentration, policy measurability, and exact Burnetas-Katehakis asymptotic optimality.

## Question

[**Can a bandit attain the exact logarithmic regret with only a kurtosis bound?**](../../../questions/FRL-430/v1/) · Revision 1

Tor Lattimore. [A Scale Free Algorithm for Stochastic Bandits with Bounded Kurtosis](https://proceedings.neurips.cc/paper_files/paper/2017/file/fed33392d3a48aa149a87a38b875ba4a-Paper.pdf). .

## Evidence

The main declaration is `FrontierRL.KurtosisBandit430.theorem9_main_resolution`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
