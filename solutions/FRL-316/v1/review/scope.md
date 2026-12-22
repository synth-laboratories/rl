# Which tail inequality fails?

**No.** The [archived question](../../../../questions/FRL-316/v1/) asks for one finite logarithmic power that works on all fixed instances. The counterexample fixes just one instance, one confidence level and a legal least-label rule. On this instance every such power fails, even if the exponential constant can depend on that confidence level.

## The finite experiment

At horizon $T$, take four independent uniform subsets of the positions $0,\ldots,T-1$. A position belongs to a uniform subset with probability $1/2$, independently across positions. The first arm succeeds at positions that belong to either of the first two sets. The other arms each use one of the remaining sets. This is precisely the prefix law of three independent Bernoulli streams with means $(3/4,1/2,1/2)$.

- [Decision rule](../lean/Solution.lean#L22-L357). Each trace begins with one pull per arm and uses the original decision clock, radius, leader and challenger. The trace may continue sampling after a virtual stop. The first strict separation defines the actual stop, with infinity allowed. A concrete least-label choice supplies a trace for every input.
- [Counting](../lean/Solution.lean#L358-L587). The fair words satisfy positivity and a prefix discrepancy bound. Balanced blocks supply a cardinality lower bound.
- [Comparison](../lean/Solution.lean#L588-L687). At $T=m(m+1)$ the lower bound eventually exceeds each proposed envelope with arbitrary real power $b\ge0$ and constant $C>0$.
- [Probability](../lean/Solution.lean#L688-L809). The ratio of favorable to total outcomes is bounded below for every admissible choice of maximizers. The proof also instantiates the least-label rule.
- [Causality](../lean/Solution.lean#L810-L979). For the least-label rule, completing the streams after the first $T$ bits per arm cannot affect survival to $T$.

## Review limits

The finite experiment uses normalized counts. The elementary identification of a uniform subset with independent fair bits, and hence of that probability with the stopped process on infinite streams under the concrete least-label rule, is given in words above. The [seven target comparisons](../lean/Solution.lean#L980-L1050) include a concrete negation of the proposed inequality. A separate model session reconstructed the 44,607-byte file from eight components and reproduced all seven axiom reports using the pinned compiler.

Sections 3–6 of the [manuscript](../manuscript.md) give an additional written classification, including the exact logarithmic decay exponent. The Lean proof addresses the counterexample. The power in its finite lower bound need not be optimal. Neither result treats positive recommendation slack, a different confidence schedule, or an algorithm with restarts. Human review is pending.
