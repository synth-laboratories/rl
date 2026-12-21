# Earlier results and the remaining distinction

**The rate was known.** The contribution proposed here is to achieve it with total polynomial computation, including planning, in the specified stochastic problem. A search through 21 December 2026 found no earlier result establishing that combination. This is a search assessment. Priority remains unestablished.

## Original problem

[Zhang, Chen, Lee, Du and Wang](https://proceedings.mlr.press/v267/zhang25l.html) give the sharp leading dependence in Theorem 5.6, PDF page 8. Their policy elimination procedure starts with all deterministic policies. The computational efficiency discussion on page 2 asks for an efficient solution or an obstruction. The [archived formulation](../../../../questions/FRL-084/v1/) makes the uniform polynomial startup and the count of all planning work explicit. Those conventions belong to the question record.

## Efficient algorithms with related guarantees

- [Efroni, Merlis and Mannor, Theorem 5 and §5.3](https://arxiv.org/pdf/2008.06036v2#page=6) handle trajectory feedback with unknown time-homogeneous dynamics. Their polynomial approach has larger state and action factors. [Cassel et al., Theorem 1](https://arxiv.org/pdf/2405.07637v2#page=4) obtain an efficient high-probability rate in a linear model. With tabular features its leading factors are larger.
- [Lancewicki and Mansour, §5](https://proceedings.mlr.press/v267/lancewicki25a.html) give efficient policy optimization with aggregate losses. [Levy et al., Theorem 6.1](https://arxiv.org/pdf/2611.36067v2#page=8) treat oblivious adversarial costs and unknown tabular transitions with high probability. Their bound scales as $H^{5/2}\sqrt{S_\ell AK}$ up to logs. Here $S_\ell$ counts all layered states. Expanding stage-dependent dynamics of width $S$ into layers gives order $H^3\sqrt{SAK}$ up to logs. The smaller bound in their Appendix F.4 assumes policy-independent occupancies and controls an expectation.
- [Ito et al., Theorem 3](https://arxiv.org/pdf/2510.17103v2#page=9) cover a stochastic regime with expected regret depending on inverse gaps. The uniform guarantee has larger dimension factors. [Liu, Wei and Zhou, Theorem 2.1](https://arxiv.org/pdf/2610.30801v1#page=3) get square-root episode dependence in an adversarial linear model with expected regret and larger feature and horizon factors.
- [Liu et al., Theorem 6](https://arxiv.org/pdf/2610.08271v1#page=20) allow one sum segment and separate variance-sensitive reward estimation from transition learning. The latter contribution retains larger leading powers. [Du et al., Theorem 4.3](https://arxiv.org/pdf/2502.01876v2#page=8) analyze sum segments in a time-homogeneous setting, with larger state and action powers.

Additional powers multiplying $\sqrt K$ matter here. Waiting longer cannot remove such a factor uniformly over growing state and action sets. An additive polynomial can instead be absorbed once the budget passes a fixed polynomial threshold.

## Why stronger lower bounds are compatible

[Lancewicki and Mansour, Theorem 6.2 and Appendix D](https://proceedings.mlr.press/v267/lancewicki25a.html) invoke the multi-task construction of [Cohen, Hazan and Koren, §3.1](https://proceedings.mlr.press/v65/cohen17a/cohen17a.pdf#page=3). It uses shared noise within a round. Even with independent episodes, that noise can correlate rewards along the path. The conditional variance bound used here requires independent reward draws given the path. A [hidden-trajectory lower bound](https://arxiv.org/pdf/2602.02260v1#page=16) also concerns a different observation model. The present learner sees every visited state and action.

## Which ideas have precedents?

- [Rosenberg and Mansour](https://proceedings.mlr.press/v97/rosenberg19a/rosenberg19a.pdf#page=5) use confidence sets with extended occupancies. [Zhang, Ji and Du](https://proceedings.mlr.press/v178/zhang22a/zhang22a.pdf#page=11) use a reference model in exploration. [Li, Yan, Chen and Fan, §3.2](https://arxiv.org/pdf/2304.07278v2#page=8) give a smoothed log-occupancy objective, a linear oracle and a stopping test.
- Fitting totals to visit counts appears in Efroni et al. and Zhang et al. Comparing conditional whole returns cancels the expected past in [Lancewicki and Mansour, §3](https://arxiv.org/html/2502.04004v1#S3) and [Levy et al., §6.1](https://arxiv.org/html/2611.36067v2#S6.SS1). The limits of using inferred rewards directly for planning also appear in [Chen et al., Appendix F.1](https://arxiv.org/pdf/2505.20268v2).

The step to scrutinize in the [paper](../manuscript.md) is the combination of gap-constrained exploration, a fit on one batch, a residual comparison on another and the successor variance estimate in equation (9). Equations (10)–(13) turn those estimates into a new nonnegative score for planning. The individual primitives have prior art.

## Search limits

Model-generated reviews checked the original source, related papers, later preprints, recent author work, possible stronger lower bounds, public AI solution claims and indexed Lean work. Searches included trajectory, aggregate, sum-segment and outcome feedback, self-normalized policy optimization and the exact question ID. Sources can be unindexed or use different terminology. A human technical and priority review remains outstanding.
