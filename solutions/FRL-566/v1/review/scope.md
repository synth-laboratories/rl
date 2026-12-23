# What the proof establishes · FRL-566

Take any integer $a\ge 2^{60}$. The schedule $a,a^2,\ldots,a^{2k+1}$ has growth parameter $a$. For $k=2$ the witness uses at most $a^2$ arms. For each learner we choose the hard labeling after fixing its decision rule, before its random draws. Regret is in expectation. No claim is made that every labeling is hard.

## Checked argument

The formal gap expression $c w_i^4 a/(a^i a^{2^{-i}})$ is the power law in the paper. The group counts are rounded down. Lean bounds the count and inverse-gap sum, checks the costs of changes in event probability for binary decision trees with common random splits, and charges lost probability to the occupancy table of a uniformly marked arm. The terminal inequalities use the resulting survival probability and a final table of occupations. They include the five-batch and quadratic conclusions. A finite averaging lemma extracts a hard labeling from an average.

## Written argument

The manuscript constructs the hidden labeling and proves that every learner yields the tables and trees in the hypotheses. In a comparison, a newly committed batch can contribute to the event through its actions, but its rewards cannot yet be seen. This is why only earlier draws of the marked arm are needed to run the binary test. The reduction of a randomized history-dependent policy to these finite inputs, the identification of the expected sum of gaps with regret, and the choice of $k$ from $a$ are written arguments. Lean does not quantify directly over bandit algorithms.

The main [Lean declaration](../lean/Solution.lean) is `FrontierRL.Batches566.five_batches`. The [verification record](verification.json) covers 37 target declarations. Human mathematical review remains pending.
