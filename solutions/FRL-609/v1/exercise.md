# Exercise · One cover and two gaps

Fix an integer \(s\ge2\). There are \(s^2\) groups of \(s\) targets. Playing a target reveals the other targets in its group. For every ordered list of \(s\) targets, repetitions allowed, there is one probe. Playing that probe reveals its own loss and the losses of the listed targets. These are all the observations. [Manuscript §7.1](manuscript.md#71-a-finite-counterexample-family-with-a-specified-learner)

For an action \(j\), let \(A_j\) be the set it reveals. A fractional cover assigns weights \(y_j\ge0\) with \(\sum_{j:i\in A_j} y_j\ge1\) for every target \(i\). A fractional packing assigns weights \(z_i\ge0\) to targets with \(\sum_{i\in A_j}z_i\le1\) in every row, interpreting probe weights as zero. Write \(m\) for the minimum total cover weight, \(d\) for the minimum number of covering actions, and \(\nu\) for the maximum number of targets that can each have packing weight one.

1. Count the actions and check weak observability. For \(s=2\), give two distinct targets whose losses a single probe can reveal even though no target reveals both.
2. Find \(m,d,\nu\) for general \(s\). Which gap remains equal to one?
3. Use the bound \(R(G,T)\le99(sT^2)^{1/3}\) for all \(T\ge sK^9\) to test lower bounds of the form \(c(mT^2/g)^{1/3}\) for \(g=d/m\) and \(g=m/\nu\). Allow the lower bound to start at any finite graph-dependent horizon. What must happen to \(c\)?

## Answer key

**1. Count lists with their order.** There are \(s^3\) targets and \((s^3)^s\) probes. Every probe observes itself. A constant list reveals its repeated target. Every target lacks a self-loop, and a different group's targets all miss it. This is a witness to weak observability. When \(s=2\), choose the first target in each of the first two groups. A probe listing the pair sees both, whereas a target sees just its companion. The graph then has 72 actions.

The [Lean definition](lean/Solution.lean) treats the two types of action as the two sides of a sum. For a target, the first component is its group. The following four cases specify every directed edge.

```lean
def panel (s : ℕ) : Act s → Act s → Prop
  | .inl j, .inl i => j.1 = i.1 ∧ j ≠ i
  | .inl _, .inr _ => False
  | .inr f, .inl i => ∃ k, f k = i
  | .inr f, .inr g => f = g
```

**2. Cover groups and pack individual targets.** As an alternative to the cross-group lists in the Lean proof, take one probe per group. A probe listing a whole group covers that group, so \(d\le s^2\). Every row contains at most \(s\) targets. Thus \(z_i=1/s\) on each target is feasible, with total weight \(s^2\). To see why no cheaper cover works, multiply each coverage constraint by \(z_i\), sum over \(i\) and interchange the sums. This gives \(\sum_i z_i\le\sum_j y_j\). Hence \(s^2\le m\le d\le s^2\). Any pair of distinct targets fits in a probe, so only one target can be assigned unit weight. A singleton is feasible. Consequently \(d/m=1\) and \(m/\nu=s^2\).

**3. Fix the graph before taking a long horizon.** For the cover gap choose \(s>(99/c)^3\), then choose \(T\) above both thresholds. The two bounds would require \(c^3s^2\le99^3s\), a contradiction. Thus no positive uniform \(c\) works. For the packing gap the same comparison requires only \(c^3\le99^3s\). It permits a positive absolute constant. This consistency check leaves the proof of the packing-gap lower bound to [Chen et al., Theorem 3](https://arxiv.org/pdf/2105.14260v2#page=2).
