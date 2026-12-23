# What the proof establishes · FRL-520

The claims concern fixed positive price, a known finite context law, a fixed stochastic gap for the logarithmic guarantee, a known horizon and exact real arithmetic. The two algorithms use predictable arm- and context-specific query probabilities with shared information across contexts. Neither assumes an independent feedback sample at each virtual point.

The main [Lean declaration](../lean/Solution.lean) is `FrontierRL.Paid520.signed_comparisons`. The verification record covers 26 target declarations. The correspondence between the formal definitions and the original model remains open to human review.

## Two proofs

The stronger result is in §§7–11. Sections 1–6 give a simpler variant that also meets the question's stated rate. The two query formulas must be evaluated separately.

### Checks on the first rule

- The rule uses a global minimum estimated second gap and a common lower bound on querying. The displayed probabilities vary with arm and context. The additional local factor can change the rate of a query by at most two. Thus the mechanism resolving the minimum-mass issue is the finite geometric comparison. A stronger interpretation requiring all control parameters to be functions of the current context alone would need a different proof.
- The initial coefficient and arithmetic cost are polynomial. The stochastic constant can be exponential in dimension and can grow rapidly as the gap tends to zero. The actual number of points added never exceeds twice dimension times support size. The finite bound independent of support size enters the analysis only. The price enters the regret linearly for fixed price. No optimal price dependence is claimed.
- The calibration event is measurable from the stopped prefix and the fixed unknown instance. A subsequent estimate need only have the right first moment conditional on the arm being queried, the current context and the past. The second moment uses boundedness. Dependence between arms is allowed.
- At a real context the empirical runner-up can be compared with the true best. If that best has lost the lead, compare it with the empirical leader. A small signed difference is enough and the direction of the pair is significant. The constant true best over the certified hull is what permits the convex-combination witness.
- The start cost of each fixed-context argument is bounded using every calibration estimate at a vertex, including vertices chosen after calibration. This uses a deterministic norm bound. No concentration inequality is applied retrospectively to chosen vertices.
- If certification fails by the cap on a good stochastic prefix, the cap itself is logarithmic on that instance over the affected horizons. No subsequent claim about the auxiliary points is needed. No gap is required for the adversarial argument.

### Lean coverage of the common arguments and first rule

The file defines fitted policies using strictly positive square roots summing in squares to one. It proves existence, uniqueness and the exact objective identity, the stability and penalty bound including a change of leader, the query price, and the two deterministic budget bounds. It also proves the geometric margin arithmetic, signed-vertex weights and the inequality for arbitrary changing witnesses. The initial and terminal objectives, one-point telescope and absorption across all vertices include explicit accumulated noise terms.

The inverse-weighting results take solutions of two specified covariance linear systems. They prove the leverage and variance bounds and the mean identity using supplied conditional first and second moments. The centered-error inequality reduces the residual to predictable multiples of first and second moment deviations. For the trace, take $M$ to be the maximum absolute estimate. Taking conditional expectations and summing is a written step. There is no axiom of independence or distributional oracle in the Lean file.

The global theorem on a trace assumes the fitted updates, score relations and their inequalities. The certificate is substantial but partial. Matrix invertibility from positive definiteness, calibration concentration, construction and counting of the centers, assembly of the trace with the probability law of the observations, the final asymptotic interpretation and real-arithmetic complexity are given in the [manuscript](../manuscript.md). These are the main targets for independent review.

## Checks on the stronger rule

- The halting test now uses $J=d+1$. Auxiliary comparisons are indexed by a pair and a signed projected basis point. At each point run a two-arm calculation. There is no need to establish a margin against the remaining arms at that point. The support points can have arbitrarily small probabilities.
- At calibration the best arm is determined using the estimated mean. It need not be the true best for the pathwise comparison. For the transfer from a real second gap the pair may be ordered in the opposite direction, in which case the test vector is negated. Its score is then rescaled by a positive number at most one. Using absolute values in the comparison clock instead of clipping negative scores can fail. For example take $x=1$, scores $(0,1/3,1/3+10^{-5})$ at calibration and their negatives at the test time. The resulting minimum absolute auxiliary score is $1/6$ while the real second gap is $10^{-5}$.
- The two terms of the maximum in (7) control different moments. Each actual arm uses the larger of a local stability weight and the largest squared projection for comparisons involving that arm. A shared coefficient and the minimum over a finite list of auxiliary calculations remain. Section 3.3 of the source defines locality by arm- and context-dependent matching and explicitly allows covariance expectations. The stronger rule gives this dependence. It does not implement the cumulative-entropy clock or avoid distributional information.
- Do not use the pointwise variance estimate from the first proof at every real point here. Some query probabilities can be below the budget $b_t$. On real contexts the weighted second moment is controlled only in aggregate. The second-moment estimate $B/b_t$ holds separately at each auxiliary comparison arm, which is what the stochastic absorption requires.
- The two lower bounds use independent binary feedback and a paid query protocol with no free played-arm observation. They are comparisons to standard lower-bound methods, not claimed as new. The positive-price condition matters for the inverse-square statement. No matching dependence on $K,d,B,c$ is asserted.

### Lean coverage of the stronger rule

There are twelve additional checked targets. They establish the projected hull score bound with both signs, the pivot-coordinate and projected-norm inequalities, the margin transfer, probability and price scales in (7), the projection variance bound, the exact covariance trace identity, the integrated real variance inequality, the locally weighted FTRL increment and its averaged cost, the real-policy telescope, and the stochastic absorption on the two-arm traces. In the formal interface, the field $\rho$ in a comparison trace is the effective variance scale $b_t$. It is unused in the real weighted telescope. It must not be interpreted as a universal lower bound on the refined queries.

The geometric identities linking the abstract scores to the actual list, prefix concentration, linear system existence, construction of a common filtration and conditional expectations, arithmetic complexity, horizon translation and lower bounds remain written. A referee should inspect these bridges, particularly the use of an independent evaluation context in (8). The 26-target certificate checks components and traces. A full formalization over the stochastic environments would also need the written steps above.
