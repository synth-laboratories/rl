# Does first-visit Monte Carlo control converge at high discounts?

FRL-123 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. On an explicit 3-state finite MDP with 21 actions at s, uniformly bounded transition-dependent rewards, gamma = 99/100 >= 1/2, fixed full-support reset law mu_0, and exploration exponent theta = 3/5, Delattre-Fournier Algorithm 2 initialized at Q_0 = 0 fails to converge to V* with positive probability (sustaining a persistent suboptimality gap >= 9005/199).

Lean checks the 3-state asynchronous burst-crash MDP, optimal values and strict gap, initialization event positive probability, inductive lock-in on the good trajectory event, burst-crash martingale tail bounds, and the main positive-probability non-convergence disproof.

## Question

[**Does first-visit Monte Carlo control converge at high discounts?**](../../../questions/FRL-123/v1/) · Revision 1

Sylvain Delattre, Nicolas Fournier. [Markov decision processes: on the convergence of the Monte-Carlo first visit algorithm](https://arxiv.org/pdf/2501.08800v2). .

## Evidence

The main declaration is `FrontierRL.MonteCarloControl123.Certificate.checkedMainDisproof`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
