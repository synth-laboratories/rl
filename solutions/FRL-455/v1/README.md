# Can harmonic stochastic approximation match the iterated-logarithm rate?

FRL-455 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. Harmonic stochastic approximation for nonlinear nonsmooth kappa-contractions under an arbitrary norm and abstract measurable Markov noise achieves the almost-sure iterated-logarithm rate limsup n ||theta_n - theta_*||^2 / log log n <= C_* < infinity.

Lean checks the complete zero-prose-bridge almost-sure law of the iterated logarithm for arbitrary norms and abstract measurable Markov spaces.

## Question

[**Can harmonic stochastic approximation match the iterated-logarithm rate?**](../../../questions/FRL-455/v1/) · Revision 1

Xinyu Liu, Zixuan Xie, Shangtong Zhang. [Almost Sure Convergence Rates of Stochastic Approximation and Reinforcement Learning via a Poisson-Moreau Drift](https://arxiv.org/pdf/2605.07104v3). .

## Evidence

The main declaration is `FrontierRL.HarmonicSA455.Certificate.checkedHarmonicSALIL`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
