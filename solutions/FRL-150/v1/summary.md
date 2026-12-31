# Answer

Yes. Policy iteration that rebuilds its groups of similar states in every round can go back and forth between two policies forever.

The reason is a conflict between the two groupings. In a two-state model, one policy leads away from state X and earns 1 once. Under that policy the two states look different, so each forms its own group, and the evaluation shows that staying at X is better. Under the policy that stays, the two states look similar and are merged. The merged value hides the future gain of staying, so leaving looks better again. The model, the discount, the radius and the number of metric steps never change.

For every number n ≥ 1 of metric steps there is such a two-state model. One fixed three-state model does the same for every n ≥ 18 and also with the exact policy metric, so the cycle does not come from stopping the metric early.
