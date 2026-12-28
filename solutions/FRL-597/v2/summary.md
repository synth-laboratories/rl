# What two time scales reveal about calibration error

A forecaster announces a probability before each binary outcome. If a probability \(p\) occurs ten times, it contributes the absolute difference between the number of ones on those rounds and \(10p\). Add this absolute error over the **exact** values of \(p\). Two arbitrarily close forecasts can count separately.

## How large is the error?

Let \(\gamma^\star\) be the growth exponent of the smallest possible worst-case expected error. Combining this paper's lower bound with the [first submission](https://github.com/synth-laboratories/rl/blob/48af3707065b2ab7e265f90f8bece817986b15c0/solutions/FRL-597/v1/manuscript.md) gives
\[
                    0.580275433 < \gamma^\star \le 125/206 .
\]
This interval applies to ordinary oblivious outcomes and to an adaptive adversary that does not see the forecaster's fresh random draw. It still contains \(3/5\).

## Why memory helps a lower bound

[Noarov's reduction](https://arxiv.org/pdf/2612.31356v1#page=62) compares a single Gaussian walk with a pair of walks killed when they meet. A likelihood test may see the first walk only. Learning something about how the second walk constrains the first makes the test more effective.

The test remembers two weighted sums of past observations. One forgets seven times as fast as the other. Both use only the visible walk. To prove a bound on their joint effect we change the law of the pair, keep the correlation between the two sums and estimate the cost of hidden information by a second quadratic inequality. For the coefficients in the paper, omitting that correction loses the strict inequality. The proof gives integer coefficient tables and a positive margin after accounting for rounding.

Lean checks the finite score inequality, the predictor’s dependence on the observed history and the numerical certificate. The construction of the Gaussian path law and the small-step limit are in the paper.

## How to compute an interval

In a different reduction, ranks arrive one at a time. A rank can contribute to the final payoff only while it remains a strict record against later arrivals. Instead of storing a long list of ranks, store how much weight would survive each possible threshold. Concatenate two lists by clipping the old thresholds at the new extremes and adding the weights. Binary blocks allow only logarithmically many rounds of rounding per contribution.

For any integer \(m\ge3\), this gives a rational lower endpoint within \((12+\lceil\log_2(m+1)\rceil/2)/m\) of the exponent using \(2^{O(m^4)}\) bit operations. Noarov already proved effective approximation. This result concerns the cost of approximation. The worst-case running time is too large to improve the displayed interval in practice.

## A limit of the upper-bound argument

A binary search tree on ordered ranks forces a particular method of bounding the exponent to stop at or above \(\log_{10}4>3/5\). Yet the maximum entropy excess on separated trees grows only as \(\log\log n+O(1)\). A proof that uses additional constraints on entropy maximizers may avoid this loss.

[Paper](manuscript.md) · [Exercise](exercise.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md)

Human technical review is pending. Priority remains unestablished.
