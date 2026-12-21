# Can one trajectory give exponential tails without reversibility?

FRL-046 · Published solution · [Bernoulli 2026](<https://doi.org/10.3150/25-BEJ1901>) · Archive revision 1

**Yes. Huang and Li prove an exponential tail bound with the singular-value gap in the exponent. The same result handles other starting laws with an extra factor.**

## What the original question asked

[Sourav Chatterjee](<https://arxiv.org/pdf/2310.10876v1#page=9>) · Section 1.9, concentration of empirical averages

Successive observations from a fixed policy are correlated. Can a single number computed from its transition law tell us how unlikely a large error in the average reward is, even if the chain looks different backwards?

## How the question was answered

**De Huang, Xiangyuan Li** · [Bernstein-type Inequalities for Markov Chains and Markov Processes: A Simple and Robust Proof](<https://arxiv.org/pdf/2408.04930v4#page=7>) · Theorem 2.4 · author version, p. 7

Huang and Li bound the exponential moment of the sum of observations. Their iterated Poincaré gap is the smallest singular value of I − P on centered functions. A larger gap gives a faster exponential decrease in the probability of a large error. The authors developed their argument independently. The journal article appeared in Bernoulli 32(2), pages 1267–1284.

[First version · 9 Aug 2024](<https://arxiv.org/pdf/2408.04930v1#page=5>)

## Scope

The display is a bounded, stationary specialization of the published inequality. It controls averages under a fixed transition rule. A policy changing during training can generate a different law, and the bound does not estimate the gap from samples.

[Question](../../../questions/FRL-046/v1/) · [Source record](provenance.json) · [Review method](../../../VERIFICATION.md) · [FrontierRL](https://frontierrltheory.com/results#frl-046)
