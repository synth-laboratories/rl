# Earlier results and scope of the comparison · FRL-597

## Calibration and rank games

[Qiao and Valiant](https://arxiv.org/abs/2012.03454) introduced the sign-preservation game in a calibration lower bound. [Dagan, Daskalakis, Fishelson, Golowich, Kleinberg and Okoroafor](https://arxiv.org/abs/2406.13668v4) introduced reuse and related the game to both directions of exact calibration. [Zhang](https://arxiv.org/abs/2607.12928) studied efficient forecasting below the classical \(2/3\) exponent. [Dai and Fishelson](https://arxiv.org/abs/2610.07623) gave an explicit bound through recursive labeling. [Chen](https://arxiv.org/abs/2612.20611) proved bounds in both directions and a limitation for the reductions studied there.

[Zou](https://arxiv.org/abs/2612.26869) gives a characterization by the growth of sign preservation with reuse, equality of the adaptive and oblivious exponents, quantitative bounds, a polynomial-bit forecaster and a formalization. [Noarov](https://arxiv.org/abs/2612.31356v1) gives an exact characterization by rank games, the common exponent for the adversaries, a forecaster that attains the exponent up to a subpower factor, an effective approximation and the interval \(0.58008<\gamma^\star<0.60791\). The present work relies on his paper.

## What changes in Part A

The two walks killed on meeting, the observable likelihood, the stationary comparison and the entropy argument are all present in [Noarov, §6](https://arxiv.org/pdf/2612.31356v1#page=62). The inequality used here is obtained from [equation (52)](https://arxiv.org/pdf/2612.31356v1#page=66) and Lemma 6.1. The present paper uses two geometrically decaying memories of the first walk, retains the correlations between them, and estimates both signs of a polarized inverse-operator term. The squared-generator argument in A.5 and the finite coefficient tables in A.6 are needed for the asserted numerical margin. The proof leaves the rank-game characterization unchanged.

The [first FrontierRL submission](https://github.com/synth-laboratories/rl/blob/48af3707065b2ab7e265f90f8bece817986b15c0/solutions/FRL-597/v1/manuscript.md) uses a transport estimate to give \(\gamma^\star\le125/206\). Its bound and formal certificate are separate. This revision supplies the lower endpoint and includes the earlier upper endpoint for comparison.

## Approximation and a limitation

[Noarov, Proposition 4.1 and Appendix A.1](https://arxiv.org/pdf/2612.31356v1#page=69) already make it possible to approximate the exponent by a finite calculation. [Noarov, pp. 43–45](https://arxiv.org/pdf/2612.31356v1#page=43) and [Appendix C, p. 74](https://arxiv.org/pdf/2612.31356v1#page=74) also track surviving contributions by rank and round tables of weights for a stationary rule with weak records. Part B uses level crossings of monotone profiles, exact block extrema and one rounding per binary merge level to obtain a prescribed relative accuracy. The general device of controlling rounding error by successive binary merges is standard. See [Streaming statistical models via Merge & Reduce](https://link.springer.com/article/10.1007/s41060-020-00226-0). Part B proposes a pair of threshold profiles specific to surviving weighted records, with an exact rule for concatenation. It bounds the bit cost of evaluating the resulting finite games and approximating the exponent. This is distinct from the running time of an online forecaster.

Part C uses the entropy scans, optimizing-law identity and interpolation from [Noarov, §5](https://arxiv.org/pdf/2612.31356v1#page=53). Its two-branch estimate uses a consequence of [Wyner and Ziv's binary entropy convexity theorem](https://cris.technion.ac.il/en/publications/a-theorem-on-the-entropy-of-certain-binary-sequences-and-applicat/). The paper gives a short proof of the needed inequality. The separated-tree extremum, the uniform leaf obstruction and the entropy comparison address a particular weakness of bounding every law before interpolation. Chen's reduction barrier and the earlier submission's transport obstruction have different hypotheses.

## Search and limitations

Searches in December 2026 covered exact binary sequential calibration, the adaptive and oblivious exponents, sign preservation with reuse, ordered-walk lower bounds, algorithms for weighted rank games and the cost of approximating the exponent. The closest comparisons found were the works above. Public indexing of recent preprints can be incomplete. No claim of priority, a best possible algorithm, or a solution of the exact exponent question is made. Human technical review remains pending.

[Paper](../manuscript.md) · [Scope of the formalization](scope.md)
