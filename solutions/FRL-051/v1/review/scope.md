# What the formal proof covers

**Yes.** Under the assumptions in [FRL-051](../../../../questions/FRL-051/v1/), the [paper](../manuscript.md) gives a corrected convex estimator. The formal check covers the correction for a finite law, the deterministic fit bounds and the small game. It leaves calculus, probability tails and the operation count to the paper.

## Random state draws and actions

[Lines 17–105](../lean/Solution.lean#L17-L105) use an arbitrary scalar projection of the features. A finite sample space carries a law on paths. The conditional expectation identities in **Laws** express the given initial and transition probabilities and the expert's conditional action probabilities. The expert's table satisfies the suffix feature recursion. The pilot table is arbitrary. Stage zero in Lean corresponds to the first decision in the paper.

- [Path identity](../lean/Solution.lean#L167-L198). Subtracting the pilot's state-draw differences gives the action noise plus the state-draw differences of the error in the pilot, after subtracting the true mean.
- [Unbiasedness](../lean/Solution.lean#L239-L284). The expectation equals the initial mean of the expert's suffix feature table.
- [Variance identity](../lean/Solution.lean#L296-L335). Distinct increments are orthogonal. The exact second moment about the true mean is the sum of the action and residual variances.
- [Variance bound](../lean/Solution.lean#L336-L363). If the projected action variance is $\beta$ and the squared projected table errors are bounded by $b$ with $Tb\le\beta$, the corrected variance is at most $2\beta$.
- [Action budget](../lean/Solution.lean#L486-L508). The variance of the action component is at most the bound on the squared feature sum. The paper identifies this variance with the corresponding Hessian quadratic form times $\beta$.

## From concentration events to fits

[The scalar assumptions](../lean/Solution.lean#L115-L157) describe an objective along the feasible segment from the true parameter to the fitted one. The radius in Lean is $r\sqrt\lambda$ in the intrinsic norm. The formal variable for optimization tolerance is the square root of objective tolerance in the first three results below.

- [Localization](../lean/Solution.lean#L372-L396). A segment satisfying convexity and the local quadratic lower bound stays in the allowed region up to the fit. The argument works at the boundary.
- [Pilot](../lean/Solution.lean#L398-L403). The first scale inequality implies the pilot error bound and membership in the required neighborhood.
- [Final fit](../lean/Solution.lean#L405-L417). The weighted combination of the two fold bounds implies the squared-error guarantees with constants 676 and 8192 from the scalar hypotheses.
- [Optimization](../lean/Solution.lean#L419-L431). Summing the per-step inequality with approximate gradients proves the objective tolerance for the averaged fit.

## A finite comparison

[The example](../lean/Solution.lean#L448-L476) has a binary choice and an independent fair state draw. [Two checks](../lean/Solution.lean#L510-L520) verify the means and variances by expansion and the two exact binomial tallies at eight demonstrations. The reasoning connecting the sign of a constrained minimizer to a comparison of counts is in the paper.

[Closing checks](../lean/Solution.lean#L524-L546) match all eleven declarations against their target types and print the axiom dependencies. The soft policy identities, smoothness argument, concentration and conditioning over folds, sample threshold, derivation of the projection inequality and numerical tolerances are mathematical arguments outside Lean. Human technical review is pending.
