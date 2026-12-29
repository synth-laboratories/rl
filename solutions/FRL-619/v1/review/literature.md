# One trajectory, local variance and ties

Reviewed on 29 December 2026. Priority is unestablished. Human technical review is pending.

## Where the question comes from

[Mou, Pananjady, Wainwright and Bartlett, §7, page 46](https://arxiv.org/pdf/2112.12770v2#page=46) discuss extending their analysis of linear stochastic approximation to nonlinear settings. The catalogue combines this direction with specific requirements on Q estimation, memory and burn-in. The source locator in the frozen record says §6. The relevant discussion is in §7 of the linked version.

[Khamaru et al.](https://arxiv.org/pdf/2003.07337v1) study policy evaluation. [Their control counterpart, Theorems 1 and 2](https://arxiv.org/pdf/2106.14352v1#page=8) uses access to a generative model. Its upper result imposes regularity and sample conditions. A comparison that lets the smallest gap approach zero must retain those restrictions. [Li et al., equation 27](https://arxiv.org/pdf/2006.03041v3#page=12) already use a reference estimate with variance reduction for asynchronous Q-learning on a Markov trajectory.

## Earlier statistical results

[Zhu, Dong and Lam, Theorem 1 and equation (5)](https://arxiv.org/pdf/1910.05471v3#page=10) identify the limiting covariance of a plug-in Q estimator under their model. Their formula includes both the policy resolvent and inverse observation frequencies. [Their Theorem 2](https://arxiv.org/pdf/1910.05471v3#page=12) gives a piecewise-linear Gaussian limit for plug-in state values at multiple optimal policies. Section 6 draws the corresponding distinction between a single selected policy and a directional limit in the local estimation problem.

[Li et al.](https://proceedings.mlr.press/v206/li23b.html) analyze averages in the synchronous setting. [Liu, Theorem 4](https://arxiv.org/pdf/2509.18964#page=4), [Rubtsov et al., A4](https://arxiv.org/pdf/2604.07323#page=7) and [Liu, Assumption 4.1](https://arxiv.org/pdf/2611.19850#page=12) give asynchronous limit or approximation results with regularity assumptions. At unique optima a Gaussian limit for averaging is established prior work.

[Zhang, Huo, Chen and Xie, Theorem 5](https://arxiv.org/pdf/2404.06023#page=21) study stationary bias with constant steps, including an order equal to the square root of the step under a positive-definiteness condition. Section 7 of the submission gives a proposed finite test for a decaying common step and a single trajectory. Noise can be absent from many coordinates in that test. Its example separates transient noise propagation from the static sensitivity of a fixed point.

The two-action argument uses ideas from [Cai and Low](https://arxiv.org/abs/1105.3039) and [Jiao, Han and Weissman](https://arxiv.org/abs/1705.00807) on estimating nonsmooth functionals, and the [hypercube analysis by Meisami](https://arxiv.org/pdf/2612.11476#page=8) on optimal-value estimation. Here a transition experiment produces randomly many sign observations per context, with support chosen to keep all optima unique.

## Scope of the search

The search included Markov stochastic approximation, variance reduction with one trajectory, local lower bounds, averaged Q-learning with ties, Gaussian approximation, constant-step bias, and estimation of absolute means. The comparison concerns whether an estimator using a linear number of words can attain the local leading term with the specified remainder, and what happens to ordinary averaging at a singular tie. A bound for a fixed problem does not in itself give a uniform remainder. The proposal leaves logarithmic differences in parts of the parameter range.
