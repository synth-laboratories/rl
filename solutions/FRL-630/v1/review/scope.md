# Scope of the same-policy result

The preference matrix is fixed and complementary, the actions are observed and each bit has the stipulated conditional mean given the past and both responses. The two draws in a round are independent from the same current policy. There is no KL term in the objective, no unknown condition number and no final switch to a different policy.

## Formal components

The Lean statements treat finite tables and real arithmetic. They check the first and second moments of the importance-weighted loss under the product law, the fair auxiliary mean, and the inequality controlling the expected normalization of the reciprocal update. They also check one-step comparison and progress estimates, elementary parts of the tagged reduction and the action constraints used in the memory lower bound. The update uses a weighted movement toward an auxiliary distribution. No theorem assumes that this auxiliary distribution is an approximate equilibrium.

## Written components

The filtration and maximal argument, integration of the tail, confidence and sample bounds, implementation costs, discrepancy estimate and the asymptotic packing results depend on the manuscript. The exact fixtures cover only small tables, rounding histories and sign configurations. The comparison rate has a prior implication via the matrix-game theorem. We leave removal of the logarithmic losses open.

The bit bounds distinguish a game-independent list of possible policies from the memory needed to select a policy using comparisons. The decoder must have access only to its state and independent coins. The upper bound on list size is existential. Working memory is matched in order in the specified high-precision range. The conclusion makes no assertion that a language model admits a comparable number of parameters. Human review and priority remain pending.
