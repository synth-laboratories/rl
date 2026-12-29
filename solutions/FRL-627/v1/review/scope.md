# Scope of the adaptation result

The main question uses one fixed feature matrix, nonnegative means and conditional subgaussian noise. The error is measured by the best uniform linear approximation with unrestricted coefficients. The policy receives its linear regret budget in advance. A single run has to give both guarantees. The reference and alternatives keep the same features and satisfy the same noise assumptions.

## Finite arguments in Lean

* The master comparison uses a finite set of options, their individual counts and cumulative reward errors. It assumes the index rule at selection times, a per-call gap bound, and bounds on the comparator and noise deviations along the observed prefixes. Its conclusion charges the sum of the losses to the comparator allowance and the prices of the other options. It does not assume a regret bound on any other option.
* The sparse test is the binary observation version in §2.3. A decision tree specifies which arm is chosen after each possible sequence of observations. A change of one bit probability at the tested arm affects later choices through these observations. The proof compares the resulting expected counts and uses a small reference count to bound performance under the alternative. The Gaussian calculation in §2 is separate.
* Other formal statements concern the reference and alternative features, regret budgets, selection thresholds and parts of the rate calculation. In particular the error in §5.3 includes the statistical threshold even if the excess noise is zero.

## What remains in prose

The probability bounds for martingales, the moment estimates and the complete algorithms' guarantees require the written arguments. These include the dimension-dependent constructions, the grouped feature results and both changing-menu upper bounds. The finite checks test arithmetic and small histories only.

The generic changing-set problem allows unlimited fresh arm identities. A fallback based solely on visible set size can then be impossible even with known misspecification. The positive results in §8 require a fixed dictionary. For the sharper bound on fixed menu sequences we also assume independence across rounds conditional on the menus. The optimal dimension dependence for arbitrary adaptive subsets is unresolved here.

The lower and upper bounds concern error balls and match up to logarithms in general. The constant-factor multiplier concerns the benchmark as written, with its logarithm and the trivial cap. It does not resolve sharp logarithmic factors of all minimax risks. Human review and priority remain pending.
