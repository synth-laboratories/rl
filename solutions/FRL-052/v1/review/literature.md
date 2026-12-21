# Which parts were already known?

[Tan, Fan and Wei, §5 in the preprint](https://arxiv.org/pdf/2408.04526v1#page=14) and [§5 in NeurIPS 2024](https://proceedings.neurips.cc/paper_files/paper/2024/file/d9251dc20346dffe9b6db86dcc6f8cc9-Paper-Conference.pdf#page=10) ask about the leading offline rate $\sqrt{d^2H^3/N}$ for linear Markov decision processes. [FRL-052](../../../../questions/FRL-052/v1/) specifies the strong-coverage interpretation. At every stage the population second moment has minimum eigenvalue at least $c/d$ for fixed $c>0$. Compare [Xiong et al., Assumption 1](https://weixiongust.github.io/WeiXiongUST/offlinelinearrl.pdf#page=3). A lower bound of constant size on an unnormalized regularized sum by itself would be too weak.

## The reference value and the variance budget

[Xiong et al., Eq. 5 and Theorem 1](https://weixiongust.github.io/WeiXiongUST/offlinelinearrl.pdf#page=5) already separate the fixed optimal value from a data-dependent difference. [Appendix D](https://weixiongust.github.io/WeiXiongUST/offlinelinearrl.pdf#page=21) uses uniform concentration on a localized class. Their unweighted leading bound under this coverage scales as $dH^2/\sqrt N$ up to logarithms. [Theorem 2 and its discussion](https://weixiongust.github.io/WeiXiongUST/offlinelinearrl.pdf#page=7) use variance-weighted matrices. The cubic interpretation there uses tabular features.

[Zhou, Zhang and Du, Lemma 42](https://proceedings.mlr.press/v202/zhou23t/zhou23t.pdf#page=32) control cumulative variance along executed trajectories. Tan, Fan and Wei also use variance under the logging law in [Appendix B](https://proceedings.neurips.cc/paper_files/paper/2024/file/d9251dc20346dffe9b6db86dcc6f8cc9-Paper-Conference.pdf#page=19) and analyze weighted matrices in [Lemma 17](https://proceedings.neurips.cc/paper_files/paper/2024/file/d9251dc20346dffe9b6db86dcc6f8cc9-Paper-Conference.pdf#page=30).

The [argument here](../manuscript.md) uses these ideas with an ordinary unweighted inverse. It takes the norm of the regression noise before applying the inverse. Summing the coordinate variances then charges the logged variance only once. The proposed contribution is the resulting rate for the stated model. Neither the reference decomposition nor the variance principle nor the concentration inequalities are new.

## Similar bounds with different hypotheses

[Hu et al., Theorem 4.2](https://papers.nips.cc/paper_files/paper/2023/file/a1c8a68e52499c9396854e3f967e37c0-Paper-Conference.pdf#page=6) give a bound involving a relative covariance factor. Marginal coverage alone can allow a target policy to concentrate on a direction that has only order $1/d$ of the logging second moment. For instance, in a single state with $d$ one-hot action features, uniform logging and a policy that selects just one action, the ratio on that action is $d$.

[Di et al., Theorem 5.1](https://arxiv.org/pdf/2310.01380v2#page=7) also give a weighted guarantee. [Zhao et al., Theorem 5.1](https://arxiv.org/pdf/2611.23596v1#page=11) obtain the corresponding order of regret in an online problem. There the algorithm can choose its own data collection. [Xi and Xie](https://arxiv.org/pdf/2612.22753v1#page=5) study discounted learning with a different sampling model. The telescoping calculation in this submission needs compatible stage marginals from trajectories.

## Where the example comes from

The lower bound in §7 adapts the sign-vector construction in [Zhou, Gu and Szepesvári, Theorem 8 and Appendix E.1](https://proceedings.mlr.press/v134/zhou21a/zhou21a.pdf#page=39). The comparison here fixes a uniformly random logging rule, mixes the initial states to cover the absorbing direction, and lets the reward schedule vary. We use the example to check sharpness under the stated sampling conditions.

Model-assisted searches through 21 December 2026 covered prior work on fitted Q-iteration, variance weighting, offline and online linear control, fixed-policy evaluation, trajectory sampling, preprints, and publicly indexed AI and formal proofs. We found no earlier theorem giving the full guarantee under precisely these assumptions. These searches can miss results. We make no priority claim.
