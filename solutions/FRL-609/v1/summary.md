# FRL-609 · How much can a domination number say about regret?

Even when both cover costs equal the same growing integer \(m\), the cubed long-run regret coefficient can be arbitrarily small compared with \(m\). The [simpler separation at unit cost](review/literature.md#separated-groups-and-shared-observations) follows from earlier work. The reason is visible in a simple example. Suppose the actions are divided into groups and each action reveals the other losses in its group. Once two actions in a group compete for much of the learner's probability, each helps the learner assess the other. The expensive part is checking isolated contenders from different groups. A single probe can sometimes do several of these checks at once. [Manuscript §§6–7](manuscript.md#6-only-pay-for-the-contenders-that-cannot-see-one-another)

## Which integrality gap?

Let \(m\) be the fractional cost of covering all targets without self-loops, \(d\) the integer cover cost and \(\nu\) the integer optimum for the dual packing. The [frozen question](../../../questions/FRL-609/v1/question.json) uses \(d/m\) in its lower bound. [Chen, Huang, Li and Zhang, Theorem 3](https://arxiv.org/pdf/2105.14260v2#page=2) use \(m/\nu\). The distinction matters even when \(d=m\).

For each integer \(s\ge2\), take \(s^2\) groups of \(s\) targets and allow a probe for each ordered list of \(s\) targets. This gives \(m=d=s^2\) and \(\nu=1\). With \(K\) actions and \(T\ge sK^9\), the learner in [§7.1](manuscript.md#71-a-finite-counterexample-family-with-a-specified-learner) has expected regret at most \(99(sT^2)^{1/3}\) against every oblivious loss sequence. Hence no positive absolute constant works in the proposed cover-gap lower bound. The source's packing-gap lower bound is consistent with the example.

## What the cover predicts

For a fixed known weakly observable graph write \(R(G,T)\) for minimax expected regret. Every action has an observer, and some loopless action is missed by another action. For each integer \(1\le x\le K\), under **any** of \(m=d=x\), \(m=x\) or \(d=x\), the worst graph on \(K\ge3\) actions has
\[
 \max_G R(G,T)\asymp
 \min\{T,\sqrt{KT}+[x\log(eK/x)T^2]^{1/3}\}.
\]
The maximum ranges over graphs satisfying the chosen constraint. This comparison uses absolute constants and holds at every positive integer horizon.

The easiest graphs give a different answer. Put \(r(x)=\max\{j\ge1:j\text{ is an integer and }j^j\le K/x\}\) and \(B(x)=x/r(x)+\log(ex)\). At \(m=x\) or \(m=d=x\) the smallest value of \(\limsup_{T\to\infty}R(G,T)^3/T^2\) has order \(B(x)\). Fixing only \(d=x\) gives order \(B(\max\{1,x/\log(eK/x)\})\). The same comparisons hold for the lower limit. Strongly observable graphs admitted by the broader wording of the question can have zero coefficient. [Manuscript §1](manuscript.md#1-experiment-and-statements) · [Alon et al., Theorem 2](https://proceedings.mlr.press/v40/Alon15.pdf#page=7)

## What remains open

Even fixing all the degrees and both integrality gaps leaves room for a growing ratio between coefficients. [Sections 11–13](manuscript.md#11-a-full-range-of-rates-with-the-same-degrees-and-both-integrality-gaps) give a family with a sharp rate, a lower bound for overlapping groups and a comparison for each weak graph. The latter leaves at most a factor of order \(1+\log\log(eK)\) in the cubed coefficient. A constant-factor characterization for every graph and the sharp short-horizon minimum remain open.

The [scope](review/scope.md) separates the finite regret statements in Lean from the analytical extremal constructions. The [exercise](exercise.md) explains why the two integer optima diverge. Human technical review is pending. Priority remains unestablished.
