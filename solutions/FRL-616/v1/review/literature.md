# Markov policies, action counts and experimental batches

## What question is being studied?

The question record combines a sharp horizon and action dependence with Markov output. [Feng et al., p. 2](https://arxiv.org/pdf/2308.08858v2#page=2) explicitly pose the model-free horizon question and answer it. Their [discussion on p. 9](https://arxiv.org/pdf/2308.08858v2#page=9) explains what remains about the action count. The combined target is the catalogue's formulation. The relevant lower benchmark appears in [Bai, Jin and Yu, Table 1](https://arxiv.org/pdf/2006.12007v2#page=3). For Nash-VI the [Bernstein theorem of Liu, Yu, Bai and Jin](https://arxiv.org/pdf/2010.01604v2#page=9) has a leading product dependence and another term of lower order in the accuracy.

**A correction to the context in the question.** [Jin, Liu, Wang and Yu, Theorem 8](https://arxiv.org/pdf/2110.14555v1#page=13) already give Markov policies via a monotonic version of V-learning. This retains the [Theorem 5 guarantee](https://arxiv.org/pdf/2110.14555v1#page=10) with the fifth power of the horizon in sample complexity. In a zero-sum game the two unilateral improvements sum to the duality gap, so a maximum-deviation guarantee loses at most a factor two in accuracy. The final communication in that procedure is compatible with centralized self-play.

## What earlier batch and product bounds assume

[Qiao and Wang, Theorem 4.2](https://arxiv.org/pdf/2402.01111#page=11) lower-bound batch complexity subject to a regret guarantee throughout learning. Their [Theorem 4.3](https://arxiv.org/pdf/2402.01111#page=11) also gives a Markov guarantee for the maximizing player in $\widetilde O(H^3 S^2 AB/\varepsilon^2)$ episodes. Here the final Markov policies are evaluated, and all the training episodes may be suboptimal. Their [Algorithm 2](https://arxiv.org/pdf/2402.01111#page=9) already plans to maximize visits to each joint cell layer by layer, removing infrequent transitions for further exploration. See also the [earlier single-agent construction](https://arxiv.org/pdf/2202.06385#page=9). We use this idea in one of the preliminary designs and take fixed blocks of episodes, retaining only the designated measurements. The proposed refinement in §7 uses the resulting estimates to localize strategies and correct payoffs in two simultaneously planned experiments.

The [reward-free lower bound in Theorem 6 of Liu et al.](https://arxiv.org/pdf/2010.01604v2#page=12) also forces a product. Here even the learner in the lower bound can see all reward functions before training. The unknown parameters are transition probabilities. The fixed reward makes adaptation to the location of the crucial observation the issue.

## Other comparisons

[Hadiji et al.](https://arxiv.org/abs/2304.12768) and [Kornowski and Shamir](https://arxiv.org/abs/2412.06990) study first-order query complexity for matrix games. An episode in our example exposes a single successor at a reached cell. A noiseless matrix-vector oracle would give a different experiment. [Maiti, Jamieson and Ratliff](https://proceedings.mlr.press/v206/maiti23a.html) study instance-dependent sample complexity in noisy matrix games. We use a polyhedral distance bound of [Hoffman](https://nvlpubs.nist.gov/nistpubs/jres/049/4/V49.N04.A05.pdf) for the two optimal strategy sets at each true stage game.

## Sources of the methods

[Canonne and Gur](https://arxiv.org/pdf/1702.05678#page=8) use pointer following to separate levels of adaptivity in property testing. We use a chain of hidden addresses in a zero-sum payoff matrix. Its saddle point and the information carried by transitions at a pair of hidden addresses are specific to this construction.

[Li, Yan, Chen and Fan, Lemma 2](https://arxiv.org/pdf/2304.07278#page=12) bound summed occupancy ratios by maximizing a sum of shifted logarithms. Here we must also transport the design from a single preliminary opponent to nearby opponents under the true dynamics. [Song, Lee and Yang, Lemma G.5 and Corollary G.6](https://arxiv.org/pdf/2303.03095#page=66) use a matrix distance bound at equilibrium continuation matrices and give earlier references for the bound. The present application tracks how its constant affects the onset of a statistical rate.

[Carmon et al.](https://arxiv.org/pdf/1907.02056#page=8) use centered estimators in matrix games. In §7 the fresh observations estimate responses to a fixed opponent. The pilot data correct deviations from that opponent and changes in the continuation value. [Jiang and Zhang](https://arxiv.org/abs/2602.12513) give an instance-dependent guarantee on the bias of an estimated equilibrium in a noisy matrix game. Controlling bias alone need not control the gap with high probability.

The proposed lower bounds concern adaptive batches of episodes and distinguish a common game from a game allowed to vary with the experimental budget. The pointwise upper and the quadratic threshold are separate from a uniform bound for unrestricted online interaction. The latter remains open in this submission. These comparisons cannot establish priority. Human technical review is pending.
