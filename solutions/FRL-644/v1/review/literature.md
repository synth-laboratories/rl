# Literature and attribution

[Kidambi, Chang and Sun](https://arxiv.org/pdf/2102.10769v1#page=3) specify a state cost, a single transition kernel and expert policy, with demonstrations starting at the beginning of the episode. Their Theorem 4 uses a calibrated model learner. Theorem 7 gives the known-best-mean bandit comparison. The catalogue sharpens the future directions of §7 into its own sample complexity question. We distinguish the cost in that paper from an unknown action reward.

## Earlier ways to learn without expert actions

[Sun, Vemula, Boots and Bagnell](https://arxiv.org/pdf/1905.10948v1#page=5) already give FAIL with forward training, initial-state resets and oracle implementations. Their Theorem 3.3 has a squared horizon factor on a layer error before normalization. The proposed policy cuts collect data across layers and compare the two entire state laws through the sum of two capped errors.

[Rajaraman et al.](https://proceedings.neurips.cc/paper/2021/file/09dbc1177211571ef3e1ca961cc39363-Paper.pdf#page=6) and [Foster, Block and Misra](https://arxiv.org/pdf/2407.15007v1#page=7) analyze imitation with action information. The latter work emphasizes the role of repeated policy parameters and Hellinger distance. The [sequential Hellinger chain rule](https://www.stat.yale.edu/~yw562/teaching/SDS677/chainrule-H2.pdf) is an established tool. We supply a proof for a split between two path laws with a cap applied separately on each path.

## Matching individual times

[Moulin, Neu and Viano](https://arxiv.org/pdf/2502.13900#page=45) describe state indicators as a way to use FRA-IL with demonstrations that omit actions. Their reward player works with discounted feature expectations in a linear MDP. The additional replay result here targets every individual time marginal in one finite-horizon policy mixture.

[Xu, Li, Yu and Luo](https://arxiv.org/pdf/2306.06563v1#page=1) study adversarial imitation with unknown transitions. [Li, Zhou and Zhang](https://arxiv.org/pdf/2510.09487v2#page=8) provide second-order results using a transition model class. [Xu et al.](https://arxiv.org/pdf/2605.01778v1#page=3) give both model-based and model-free methods with general function approximation. The policy updates in the streaming result here do not require value fitting. The separate replay construction does use fitted values. In that construction the test rewards can be computed entirely from the demonstrated states and learner experience.

The regret proof for the replay construction uses classical optimism and variance accounting. See [Zhang, Chen, Lee and Du](https://proceedings.mlr.press/v247/zhang24a.html) for minimax online tabular RL with a given objective. The proposed simultaneous comparison uses a product formula for the tests and deterministic pairs of earlier observations to estimate variation at each fitted row. We do not claim priority for the underlying concentration, ellipsoid, minimax or online learning techniques. Human review and priority are pending.
