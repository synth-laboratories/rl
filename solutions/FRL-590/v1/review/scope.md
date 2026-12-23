# Two raters and hidden signs

**Upper bound.** The Lean file uses a list of items with two abilities and a common order. `repeatMass` is the exact two-report Poisson probability. A cell contributes the product of the reports precisely on that event, zero otherwise. The certificate verifies the product law, its moments, the comparison rule and expected loss. Theorems `uniform_sublinear` and `sparse_rate` give the uniform little-o statement for each fixed positive intensity and the quantitative sparse bound. `trivial_cap` gives a linear bound.

**Lower bound.** The theorem `poisson_lower` supplies a squared signal level at each positive intensity and positive dimension. Its Bayes loss inequality holds for every decision probability in $[0,1]$ as a function of the data. The likelihoods use the raw reports, including cells with more than two observations. The formal check includes the likelihood for a word under a hidden fair sign. The paper explains why the two mixtures are supported on admissible instances and how the Bayes bound implies a worst-case bound.

**Written extensions.** The full range of intensities for the upper rate, the Gaussian designs, unequal item weights and the exact single-binary minimax comparison use the written arguments. A Gaussian mask, a Gaussian report of specified precision and a Poisson number of binary reports are different experiments. The result says nothing about dependence between repeats, a fixed total budget or simultaneous ranking of a growing number of workers.

[Lean source](../lean/Solution.lean) · [Verification record](verification.json) · [Proof](../manuscript.md)
