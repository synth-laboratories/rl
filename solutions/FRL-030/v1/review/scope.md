# Scope review · FRL-030 v1

**Accept the disproof of the statewise improvement guarantee.** The explicit policy greedy for the switching value loses relative to the baseline. The proof does not depend on a failure of a sufficient intermediate inequality.

## The most serious objection

The initial mode is easy to misread. If the first action had to use the target, the numerical values in this proof would not follow. The [source, Definition 3.2, p. 4](https://arxiv.org/pdf/2611.13275v1#page=4) sets the previous mode and samples before acting. Write $A=T_\pi u$ and $B=T_\mu w$. Eliminating $A$ gives $w=(1-\lambda)u+\lambda B$, hence $B=T_\mu((1-\lambda)u+\lambda B)$. This recovers the baseline branch of Theorem 3.5. The two equations also follow directly by conditioning on the first mode. Bounded rewards and discounting make the expected tail go to zero. Lean checks unique Bellman solutions.

## Comparison with the listed problem

- [Revision 1](../../../../questions/FRL-030/v1/) asks for a guarantee over all finite discounted models. Deterministic four-state models with two actions are members of this class. One interior triple would suffice. Both checked propositions cover every interior triple.
- [Solution.lean, lines 20–52](../lean/Solution.lean#L20-L52) defines the reward and transitions, evaluation equations, mode pair, greediness and the local test. `checkedBadUpdate` at line 150 exhibits the world and values, proves the pair dominates the baseline in its initial mode, establishes uniqueness and gives a state of strict loss. Its target need only be locally improving.
- [Lines 226–250](../lean/Solution.lean#L226-L250) strengthen the target premise to unique greediness at the baseline. In this second world the target takes action one at $x$. This is the construction in the manuscript. `checkedBadIteration` proves its own evaluation, greedy choice and loss. The numerical table is a rescaling of that construction.
- Strict comparisons rule out choosing a different maximizer to avoid the loss. Bellman uniqueness excludes an arbitrary choice of value. Neither certificate establishes the fate of a full sequence of iterations.

A fresh GPT-6.2 Sol reader compared the source, formulation and original Lean target on 21 December 2026. It accepted the scope, subject to separating the two witnesses. GPT-6.3 Astra checked the stronger certificate and the correspondence above. These are AI assessments. Human technical review is pending.
