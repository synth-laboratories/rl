# What the proof establishes · FRL-572

The evaluator observes a known function of the frequency of each action in the preceding $M$ actions. The mean report equals this multiplier times a stationary arm mean. Independent unit normal noise is added after multiplication. The learner knows the window length, response function, horizon and gap scale. It sees the initial ordered history. The supremum includes every such history.

## Checked argument

The formal development proves superadditivity, existence of first crossings, the information bounds for high and low occurrence counts, and the comparison between the integer crossing and the closed expression. For unit normal observations it integrates the log density ratio. It bounds stopped experiments by a variational test inequality under the stated likelihood and conditional expectation hypotheses. The upper bound checks a Gaussian comparison, the survivor recurrence and pull budget under the stage-count hypotheses, and an integrated sum of elimination probabilities. It also checks the constants in the linear-window expression.

The central declarations are [transcript_lower, stagewise_upper and linear_constants](../lean/Solution.lean). The [verification record](verification.json) gives their exact types. The risk variables in these declarations are normalized by the gap scale.

## Written argument

The paper constructs the comparison models and selects a rarely pulled arm from the null policy. For the formal lower bound take the null stopped law as the probability space. The two charges are the number of recorded choices of the changed arm times $K-1$ and the number of other choices, respectively. Include the crossing choice. Under the corresponding full runs the expected charges are at most $r$. If the crossing occurs the first charge is at least $(K-1)(m+1)$. Otherwise the second is at least $T-m$. Zero-pad the observations but include no density increment for the crossing choice. The common action kernels and conditional Gaussian densities give the likelihood assumptions and chain identity in the formal theorem.

For the upper bound the paper constructs the block schedule. A block of length $n$ contributes a weight at least $g(\min(i,M))$ at index $i$ starting from zero. The full action list is fixed given the stage-start history. The conditional difference of the two estimation errors has the stated Gaussian law, including when some weights vanish. The first-loss event and the allocation of the horizon between tournament and exploitation supply the formal charge assumptions. Passing to worst cases and then the infimum over policies is a written step. No claim is made for hidden histories, unequal noise scales, arbitrary gaps or performance scored by the reported means.
