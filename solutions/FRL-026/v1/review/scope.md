# Scope review · FRL-026 v1

[Revision 1](../../../../questions/FRL-026/v1/) concerns the spherical specialization of [Myers’s question](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2025/Archive/EECS-2025-2.pdf#page=191). The scale is one positive global constant. The present and future maps may differ. Only the future marginal is specified to be uniform. The Gaussian setting and a tied pair of encoders are separate questions.

## From a joint distribution to the Lean hypotheses

For a law with no density relative to the product of its marginals, the identity in the question already fails. Otherwise take a nonnegative product-measurable density $r$, finite after changes on a product-null set. Integrating over one coordinate gives one almost everywhere in the other coordinate. For example, the integral of the row integral over any measurable set of present observations is the marginal probability of that set. Fubini and uniqueness of the density give the row equation. The same argument gives the column equation.

[Lines 16–42](../lean/Solution.lean#L16-L42) start from these two equations and measurability. The transfer from a joint probability measure to its density is the preceding argument in prose. Lean permits any measurable real function satisfying the equations. Its conclusions apply in particular to every density under discussion. The supplied uniform probability is concentrated on unit vectors and invariant under all orthogonal maps. This is the usual characterization of uniform surface probability. The formalization works with any such probability and needs no construction of surface measure.

## What the seven comparisons check

- **Calibration.** [Lines 122–220](../lean/Solution.lean#L122-L220) derive full support for continuous identities, centering and the second moments. [Lines 238–349](../lean/Solution.lean#L238-L349) recover the two constants, including the strict upper bound on the normalizer. Lean writes the variance and mean as iterated integrals under independent draws.
- **Reconstruction.** [Lines 366–488](../lean/Solution.lean#L366-L488) extend the column identity to the sphere, show that the present vectors span on any set of full marginal measure, choose the reference rows and recover both maps almost everywhere.
- **Criterion.** [Lines 48–105](../lean/Solution.lean#L48-L105) define the score, readings, matrix test and statements. [Lines 506–578](../lean/Solution.lean#L506-L578) prove measurability, repair null sets and prove both directions. The test uses the exponential identity directly. Thus a zero or negative density on positive product measure cannot pass, regardless of how the logarithm is defined there. Lean’s integral is totalized. Even if an exceptional row were used, a passing witness constructs a valid solution, and the forward direction then supplies regular rows. The manuscript restricts attention to regular reference rows from the start.
- **Rigidity.** [Lines 594–656](../lean/Solution.lean#L594-L656) give one linear isometric equivalence relating both encoders in a fixed dimension. The equivalence may reverse orientation.
- **Row support, exclusion and dimension.** [Lines 672–703](../lean/Solution.lean#L672-L703) specify the least closed support separately for almost every row, the finite-value obstruction and uniqueness across dimensions. [Lines 719–834](../lean/Solution.lean#L719-L834) prove them using plane projections and the variance formula. The dimension result compares arbitrary exact fits, allowing the stated uniform measures to differ.

[Lines 836–850](../lean/Solution.lean#L836-L850) compare each proof against its retained target and print the axiom dependencies.

## Additional mathematical arguments

The [corollary and the two circle examples](../manuscript.md) are in prose. This includes uniformity of the present law, almost-sure success of independent reference draws under a fit and the explicit inverse square root. The checked equivalence uses existentially chosen observations and one matrix. Neither the proof nor the examples give statistical guarantees on empirical estimates, loss optimization or policy performance.
