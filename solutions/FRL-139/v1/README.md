# What does a learner lose when it sees only the exact episode total?

FRL-139 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. Exact episode-total feedback cannot match the step-labeled O_tilde(H sqrt(C log(|M|/delta) / n)) rate uniformly: the exact minimax rate is Theta_tilde(min(H, H sqrt(C log(|M|/delta)/n) + H^(3/2) C log(|M|/delta)/n)) with sharp uniform exponent alpha* = 5/4.

Lean checks the two-highway parity-switching bridge disproof, m-copy minimax lower bound, dyadic square-function and discrete Fourier transfers, variance-aware MLE upper bound, and sharp horizon-gap characterization.

## Question

[**What does a learner lose when it sees only the exact episode total?**](../../../questions/FRL-139/v1/) · Revision 1

Zeyu Jia, Alexander Rakhlin, Tengyang Xie. [Do We Need to Verify Step by Step? Rethinking Process Supervision from a Theoretical Perspective](https://raw.githubusercontent.com/mlresearch/v267/main/assets/jia25f/jia25f.pdf). .

## Evidence

The main declaration is `FrontierRL.EpisodeTotal139.Certificate.checkedCorollary4SharpHorizonGap`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
