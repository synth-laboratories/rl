# Can exact truthfulness coexist with low regret under noisy rewards?

FRL-525 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. At K = 2 under pure Gaussian noise, every truthful Nash-equilibrium mechanism (behavioral or arbitrarily correlated randomized) incurs linear regret at least Delta(1 - Delta) / (2(3 + Delta)) T (and sharp supremum Delta(1 - Delta) / (2(1 + Delta)) T).

Lean checks the 3-point sub-Gaussian lemma, Gaussian convolution analyticity, backward-induction box collapse, Kuhn behavioral reduction, and Jittered Zigzag Bandit Dice linear regret lower bound.

## Question

[**Can exact truthfulness coexist with low regret under noisy rewards?**](../../../questions/FRL-525/v1/) · Revision 1

Thomas Kleine Buening, Aadirupa Saha, Christos Dimitrakakis, Haifeng Xu. [Strategic Linear Contextual Bandits](https://proceedings.neurips.cc/paper_files/paper/2024/file/d390199c28b467315b454789b6584f19-Paper-Conference.pdf). .

## Evidence

The main declaration is `FrontierRL.StrategicBandits525.Certificate.checkedRandomizedDisproof`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
