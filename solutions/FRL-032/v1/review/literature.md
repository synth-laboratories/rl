# Prior work · FRL-032 v1

**Priority remains unestablished.** The question asks whether maximum likelihood needs only a near-linear number of demonstrations under a uniform one-sided loss bound. In the counterexample the policy class has size two for every horizon. Several existing quadratic lower bounds have a different dependence on class size or on the permitted losses.

## Earlier recoverability bounds

[Rajaraman et al., NeurIPS 2021, Theorem 3](https://proceedings.neurips.cc/paper_files/paper/2021/file/09dbc1177211571ef3e1ca961cc39363-Paper.pdf#page=6) already give an offline lower bound under ordinary recoverability. Their construction hides a recovery action. The theorem assumes at least $H$ actions and bounds expected suboptimality in an unrestricted tabular problem. For general time-dependent deterministic tabular policies, the logarithm of the class size alone is $H|S|\log |A|$. That dependence matters in the [listed bound](../../../../questions/FRL-032/v1/). Here a strict error has constant probability with three actions and two stationary stochastic candidates.

[Theorem 4.4 of Rajaraman et al.](https://arxiv.org/pdf/2009.05990#page=11) analyzes the expected loss of imitating empirical action distributions. The learner here must select between two specified policies by likelihood. The difference affects what the learner can do on an ambiguous sample.

## The source paper

[Foster, Block and Misra, equation (13)](https://arxiv.org/pdf/2407.15007v2#page=12) control the magnitude of both gains and losses. Their [Theorem 3.2](https://arxiv.org/pdf/2407.15007v2#page=11) gives a variance-dependent lower bound with absolute deviation at most $v/H$. The proof in [Appendix E.2](https://arxiv.org/pdf/2407.15007v2#page=52) uses a near-balanced choice between complementary block rewards. A bad choice can forfeit a constant fraction of a block. Long blocks therefore also allow large positive shortfalls. Our construction puts the long-lasting payoff behind a rare favorable action, keeping all shortfalls small.

The [pairwise comparisons in Appendix G](https://arxiv.org/pdf/2407.15007v2#page=60) allow variation of rewards or experts. A large value gap for some choice of direction does not by itself control losses everywhere for the expert generating the data. The [proof here](../manuscript.md) keeps one reward and one expert and checks the strict ordering under that expert’s own trajectory law.

## Other comparisons and search limits

- [Setlur et al., Theorem A.10](https://arxiv.org/pdf/2502.12118v2#page=30) use a variance-based construction for verifier-free learning. That result supplies no uniform bound on losses for every single action at every state.
- [STAGGER, Theorem 3](https://arxiv.org/pdf/2412.07057v3#page=4) uses interactive annotation and deterministic realizability. [Distributional DAgger, Definition 4](https://arxiv.org/pdf/2606.05152v2#page=26) keeps an absolute-value restriction.

Searches covered the footnote, signed and ordinary recoverability, stochastic behavior cloning, horizon lower bounds, preprints and indexed public proof repositories including AI-generated results. No matching fixed-class counterexample surfaced. Access to the OpenReview discussion was incomplete. An earlier solution could exist outside the material checked. See the [scope review](scope.md) for the exact claim.
