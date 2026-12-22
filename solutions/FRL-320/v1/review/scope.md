# What the negative answer covers

[FRL-320, revision 1](../../../../questions/FRL-320/v1/) asks for an equality on **every** fixed instance with at least two arms. The certificate supplies counterexamples for every pair of positive means $a>b$. It lower-bounds the actual expected regret of the sampling rule. Divergence of a candidate upper bound alone would leave the question unanswered.

## The experiment in Lean

- [Rewards, probabilities and counts](../lean/Solution.lean#L26-L77). Independent streams have exponential laws with rates $1/a$ and $1/b$. Each is read in order of pulls of that arm. Fresh uniforms independent of both streams select the second arm using the normalized weight. Each arm starts with one pull. Both initial orders give the same post-initialization experiment.
- [Construction of the probability space](../lean/Solution.lean#L1812-L1874). The inputs are realized on a product space for every pair of positive means with $a>b$. The theorem does not assume existence of an experiment with the desired outcome. Exponential observations are positive almost surely, so the logarithms at the empirical means have their intended meaning along the sample path.
- [Actual counts and adaptive selection](../lean/Solution.lean#L1939-L1977). The inferior count is measurable, bounded between one and $T-1$ for $T\ge2$, and gives an integrable regret. The probability identity for the next pull holds against every measurable event of the two reward streams and the uniform draws already used. In particular it applies to events determined by the observable history. The policy itself uses only the two sampled prefixes and the fresh uniform.

## Why the contributions add

[Two probability estimates](../lean/Solution.lean#L1979-L1996) hold in the same experiment. For each $0<q<1/D(b,a)$ the probability of at least $q\log T$ inferior pulls tends to one. There is also a fixed $c>0$ such that the probability of at least $M$ inferior pulls is at least $c/M$ whenever $1\le M\le T-2$.

The lower bound on the expectation uses the first estimate up to the typical threshold and the second on a higher range of counts. Thus even a path satisfying both estimates is charged at most its actual count. Multiplying by $a-b$ gives the expected regret in the question. [The final comparison targets](../lean/Solution.lean#L1998-L2032) give a positive eventual excess, strict inequalities for both lower and upper limits in the extended reals, and existence of counterexamples at every such pair of means.

## Review limits

An independent model rebuilt the released Lean file from nineteen fragments and replayed nine comparisons. The reported axioms were propositional extensionality, classical choice and quotient soundness. This covers Theorem 1 in the [paper](../manuscript.md). Theorem 2 evaluates the exact excess by summing the contribution at each fixed count of the better arm. The exact limit, the stage calculations and the discussion of changing the rule are written arguments.

The proof does not determine the exact coefficient for three or more arms or settle the behavior of a modified sampling rule. The [prior-work review](literature.md) explains the importance of the exponent and the reward family. The mathematical interpretation of the certificate, the additional written results and priority await human review.
