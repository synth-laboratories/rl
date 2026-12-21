# What has been checked

**Yes.** The submission answers [FRL-084, revision 1](../../../../questions/FRL-084/v1/) by combining a Lean proof of the statistical bound with a written polynomial-time implementation proof. The implementation uses the classical polynomial-time theorem for exact rational linear programming. **Human technical review is pending.** No priority claim is made.

## The question and its quantifiers

[Zhang et al., ICML 2025](https://proceedings.mlr.press/v267/zhang25l.html) ask about computational efficiency on PDF page 2. Their Theorem 5.6 gives the statistical benchmark. The archived question fixes an interpretation of “sufficiently large” by requiring a polynomial threshold uniform in the model. It also specifies total computation including planning. The answer permits an unknown initial distribution.

The learner is selected using the finite labels, horizon, budget, confidence exponent, fixed public anchor, coordinate order and fallback action. **The same rule** then faces any fixed stage-dependent dynamics, initial distribution and collection of reward distributions on $[0,1]$. Each episode starts afresh. The trajectory is visible and rewards are independent conditional on that trajectory. No positive lower bound on transition probabilities or action gaps is assumed.

Regret sums differences of expected returns of the deployed policies. These policies depend on earlier episodes, so the sum is random. For each fixed $K$ and $\delta$, the probability of exceeding the displayed radius is at most $\delta$. This is a statement for the chosen budget. It gives no simultaneous guarantee across all stopping times.

## Reading the certificate

The [leading theorem](../lean/Solution.lean#L24947-L24996) is FrontierRL.CreditResult.checkedObservedLeadingRate. The [last lines](../lean/Solution.lean#L25001-L25018) compare all nine declarations to their target propositions and report their axiom dependencies.

- **Rate.** Write $D=HSA$ and $x=\log_2(2/\delta)$. The threshold is $10^4[416\cdot 2^{30}D(53+16D+x)]^{416}$. It is independent of $K$. The leading radius is $2(2^{28}+33/32)H\sqrt{DK(22+16\log_2(DK+2)+x)}$. Since $H\sqrt{DK}=\sqrt{SAH^3K}$, only a logarithm and uniform constant separate this expression from the requested scale. The [finite-report result](../lean/Solution.lean#L24901-L24923) also covers smaller budgets with an additive term.
- **Observations.** The formal path contains a successor after the final action. The algorithm supplies a public constant for that entry. [Observation equivalence](../lean/Solution.lean#L24926-L24943) proves the one-episode mass identity, equality for tests of the ordinary path and reward-row list, and preservation of expected returns. To use it repeatedly, append that label to each observed episode. At a common augmented history both procedures select the same action law. Apply the test identity to each next bin probability and ordinary path indicator. The resulting next-history laws agree. Induction through $K$ episodes transfers the regret statement without access to an extra observation.
- **Precision.** The [prefix and measured bounds](../lean/Solution.lean#L24764-L24801) distinguish exact binary floors from approximate totals. A [finite report](../lean/Solution.lean#L24278-L24313) is a fixed measurable rule for all episodes. Its numerator may depend on the total and the independent shift. The theorem includes ordinary rounding that ignores the shift. [Integer readout](../lean/Solution.lean#L24816-L24828) checks existence, a bound on every numerator and the division used in the paper. The proof does not give the observation service access to earlier episodes.
- **Policy choices.** [Solver independence and action draws](../lean/Solution.lean#L24729-L24761) identify the chosen rule for every correct exact rational optimization primitive and realize each deployed action distribution with a finite uniform word.
- **Planning.** The [schedule and optimizer bounds](../lean/Solution.lean#L24831-L24898) give the reserved calls for the specified epoch lengths, the primitive calls per canonical optimization, and a height bound on the selected rational vertex.

## Written computation argument

The [paper](../manuscript.md) gives the chronological evaluator. A cached success bit prevents repeated calibration solves. Each design step reuses one oracle result for both the stopping test and the update. The chosen policy is stored across both estimation blocks and the remaining tail. These choices connect the mathematical decision rule to the checked schedule.

The proof then bounds all intermediate lengths, including the equalities added during tie-breaking. It uses one bounded-length report per episode and charges the learner for processing every input. The generation of observations by the environment is external. The LP algorithm, its Turing cost, and the entire evaluator's bit-complexity bound are proved or invoked in writing. No executable implementation or machine-checked runtime theorem is claimed.

The theorem concerns stochastic tabular control with the full state and action trace. Hidden paths, arbitrary correlations between stages, neural optimization and practical training budgets require separate analysis.
