# Scope review · FRL-027 v1

**Accept the disproof for fresh full-horizon forecasts.** The result concerns [the exact update in revision 1](../../../../questions/FRL-027/v1/). The proof neither contests the published episode-start result nor addresses every convention for prediction near reset.

## The most serious objection

The source refers informally to the true task policy as optimal. [A1](https://arxiv.org/pdf/2510.20264v2#page=5) specifies greediness against a first-action change followed by that policy’s own continuation. This does not imply optimality for a shrinking residual horizon. The benchmark in the question is the true policy. The proof verifies A1 directly. It makes no claim that this policy is globally optimal in a three-step episode. The manuscript gives an explicit better route.

## Correspondence

- [Solution.lean, lines 19–36](../lean/Solution.lean#L19-L36) defines a full forecast including the current feature and two successors. A deterministic point reset is an independent reset law. The two tasks and scalar bounded features satisfy the dimensional and norm constraints. Zero noise is conditionally zero-sub-Gaussian.
- [Lines 40–49](../lean/Solution.lean#L40-L49) use the unconstrained ridge update in Equation 8 as used by Algorithm 1, together with the Equation 41 confidence ellipsoid. The source also prints a constrained optimization in Equation 7. Substituting a projection onto the two tasks there would change the listed rule. The optimizing task and confidence weight are separate choices.
- [Lines 53–78](../lean/Solution.lean#L53-L78) accumulate the actual rewards and design statistic across resets and quantify over every exact selector. The proof constructs a selector, so that quantifier cannot be vacuous. At root and right the maximizing tasks are strict for every nonnegative starting statistic. No additional tie rule can alter the loss.
- `checkedCounterexample` at line 199 proves the exact linear identity for all episode counts. The expectation of a constant equals that constant. The comparison to any fixed power of the logarithm times square root growth is elementary asymptotics outside the Lean statement.

A fresh GPT-6.2 Sol reader compared the question, source, formal statement, witness and receipts on 21 December 2026 and accepted the finite counterexample. GPT-6.3 Astra checked the distributed artifact. The conclusion is a disproof in a single admissible setting. Other horizon and noise cases receive no separate certification. Human technical review is pending.
