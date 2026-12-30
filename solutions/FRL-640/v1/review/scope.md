# Formal scope

## What does the test check?

The named theorem is `PolicyEvidence.case_test`. In a finite model with independent next state and reward, suppose the proposed policy has an evaluation vector and some action has strictly positive advantage at that vector. For any finite tree of fresh observations, the probability that all retained products reach a common positive threshold at the terminal node is at most its reciprocal. The tree may select rows or stop using the observed history. The theorem needs no bound on how often individual rows are sampled.

The input includes a finite list of cases. Every possible deviation must have a box on the list containing that evaluation vector. The center and radius may vary by case. The formal argument bounds the movement of the Bellman residual, finds one case covering every true row, and proves that this case survives the feasibility check. The bets must have nonnegative scores, a positive normalization and a valid upper bound on the sum of their mean scores throughout each retained row set. The proof uses independence and the arithmetic and geometric mean inequality to bound the expected product. One valid product suffices even if there are many false cases.

`better_policy_test` starts with an evaluated competitor whose value is higher at some state. `pilot_bound` averages errors over a finite distribution of proposals and designs with fresh sampling trees. Applied to a communicating two-state example, the calculation in `nonzero_error` gives false acceptance with probability $1/4$ at threshold $5/2$, within the bound $2/5$.

## The early test

`signed_discrepancy` shows that a better competitor forces a large error of one sign in at least one row if the predicted policy evaluation has a positive gap. `early_test` derives the error bound for the additional test in §11. In the opposite regime of small row errors, `early_growth` bounds the expected log increase on the tested row by $\theta^2/128$ from below. `early_rate` weights it by a common lower bound on the row masses. This last calculation concerns a weighted average. Turning it into a guarantee for the sampled trajectory requires the manuscript.

## Limits of this check

The formal model uses finite alphabets and reward values in $[0,1]$. It takes exact evaluation identities, the cover condition for the relevant vector and valid bounds for the scores as inputs. Constructing the grid and computing the bets are manuscript steps. The finite mixture calculation does not construct the pilot or prove the required conditioning statement for general observations.

The continuous-law variational arguments, allocation approximation, linear-program implementation, chain estimates, vanishing failure probabilities, fallback analysis, bit bounds and linear-model construction all require the manuscript. Finite checks do not establish the pointwise asymptotic claim or a dimension-uniform rate. Human review and priority are pending.
