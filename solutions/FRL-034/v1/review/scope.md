# Scope review · FRL-034 v1

**Accept the equivalence for the stated finite stationary problem.** The [original thesis](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2020/Archive/EECS-2020-224.pdf#page=25) asks for useful restrictions more broadly. The theorem answers [revision 1](../../../../questions/FRL-034/v1/), with all real arrival rewards, a fixed lag and a common finite code alphabet at least as large as the state set.

## The most serious objection

The formal definition of the best return uses a supremum over state-action occupation flows. Is that the same as optimizing over policies? Every history-dependent continuation induces a feasible flow by total probability. Bounded discounted reward tails justify evaluating its expected payoff from these marginals. The compiled `checkedVerification` proves summability, the bound for all such flows and attainment by a common deterministic stationary continuation. Its state-action marginals are given by the same forward recursion as the policy’s trajectory law. This proves equality of the optima. Section 2 of the manuscript supplies the path-space interpretation. No assertion that an arbitrary family of marginals determines the entire path law is needed.

## Correspondence

- [Solution.lean, lines 20–87](../lean/Solution.lean#L20-L87) defines a shared stochastic channel, product randomization, the objective, all maximizers and Bellman test. `checkedOptimum` handles empty symbols and zero transitions. A single shared positive symbol forces both row equalities. `checkedCriterion` includes an attaining merger for any matching pair. Equality of entire code distributions is the merge rule in the final equivalence.
- [Lines 539–577](../lean/Solution.lean#L539-L577) fix the first action and pay the first reward at the next state. `checkedFixed`, `checkedVerification` and `checkedAllRewards` establish existence, uniqueness and attained infinite payoffs. The reward $f-\gamma Mf$ is allowed because all real state rewards are quantified over.
- [Lines 778–835](../lean/Solution.lean#L778-L835) use the controlled kernels, behavior policy, strictly positive invariant law and actual matrix powers. `checkedAtLag` at line 921 combines the two parts. Permitting zero behavior probabilities for some actions, lag zero and discount zero extends the theorem’s domain. It removes no case of the question. `checkedNesting` and `checkedCutoff` concern the entire sets of maximizers.
- The proof establishes no finite-sample guarantee, no analogue for a small alphabet and no method of identifying the action-specific rows from state observations alone.

A fresh GPT-6.2 Sol reader checked the source, quantifiers and formal targets on 21 December 2026. It accepted the argument with the explicit flow interpretation above. GPT-6.3 Astra checked the distributed artifact. These are AI assessments. Human technical review is pending.
