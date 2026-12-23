# Dependence on the distributional expansion

**What answers the rate question.** The manuscript gives the deterministic weight analysis, lag estimates, Markov-chain normal approximation, transfer to convex sets and a nonvanishing covariance derivative. These are written arguments. The proposed log-free rate for general Markov temporal-difference learning depends on them.

**What Lean proves.** The theorem `FrontierRL.TDProfile.leading_limit` starts with a uniform approximation to signed probability differences, positive normalization eventually, a negligible error relative to that normalization and an integrable centered convex score. It identifies the limiting supremum using the negative-score set. The uniform approximation is an explicit hypothesis. The theorem `reflect_score` handles the reflection identity. The theorem `balanced_rule` proves the factor $4\sqrt6/9$ against every positive scale for two nonnegative integrable scores with positive expectations. The two-point witness concerns general matched scores.

**Other formal steps.** The certificate includes the fourth-moment transfer calculation, arithmetic for the adjacent-pair example and the scalar derivative identity. The manuscript applies these to the normal law, derives the optimizer and treats constraints on the coefficient. The numerical root is illustrative. It is unnecessary for the guarantee.

The rate concerns a full average at its original target and limiting covariance. It uses instance-dependent constants. It gives no dimension-uniform bound, no total variation limit for potentially atomic iterates and no guarantee for a coefficient selected using the same training record.

[Lean source](../lean/Solution.lean) · [Verification record](verification.json) · [Proof](../manuscript.md)
