# Does ordinary averaging retain the Neyman exponent?

**Yes.** The result uses the fixed bounds in the [question](../../../../questions/FRL-317/v1/). Earlier work supplies the benchmark and a particularly useful conditional Gaussian law. The key remaining step for this policy is quantitative control of large deviations of the sample counts.

## The question and its versions

Kato and coauthors [conjectured the result for an earlier rule called RS-SA in January 2022](https://arxiv.org/pdf/2201.04469v1#page=10). The [December 2022 revision](https://arxiv.org/pdf/2201.04469v8#page=9) calls the sample-average procedure NA-SA. Kato’s [March 2024 version, pp. 12–13](https://arxiv.org/pdf/2312.12741v2#page=12) discusses the difficulty of controlling the error probability after adaptive sampling.

The [2025 conference paper, §II.A](https://iaiai.org/conference/aai2025-proc/pdfs/IIAI-AAI2025-6mCqpKXTrYfFEjgyyyOyrf/993700a735/993700a735.pdf#page=2) specifies the four initial observations, empirical second moment less the squared average, clipping of that variance estimate and randomized allocation using its square root. [Appendix B](https://iaiai.org/conference/aai2025-proc/pdfs/IIAI-AAI2025-6mCqpKXTrYfFEjgyyyOyrf/993700a735/993700a735.pdf#page=7) describes the conjecture for ordinary averages. The main analysis uses an augmented inverse-probability weighted estimator. Our argument starts directly from the allocation rule and the reward streams.

For known variances, [Kaufmann, Cappé and Garivier, Theorem 12 and the Gaussian specialization](https://www.jmlr.org/papers/volume17/kaufman16a/kaufman16a.pdf#page=18) give the relevant fixed-budget benchmark. Sampling in proportion to the two true standard deviations gives the exponent $\Delta^2/[2(\sigma_1+\sigma_2)^2]$. The question asks whether a specified adaptive rule can reach the same local constant when those standard deviations have to be estimated.

## What Wu and Zhou had already proved

Wu and Zhou’s 2018 ranking-and-selection paper contains three important precedents.

- [Definition 4.1 and Lemma 4.1](https://arxiv.org/pdf/1811.12183v1#page=13) describe rules driven by the history of sample variances. For a normal sample, the terminal average is independent of the entire preceding variance history. This joint independence is much stronger than independence of the mean and variance at a single time.
- [Corollary 4.1 and Proposition 4.1](https://arxiv.org/pdf/1811.12183v1#page=14) give the conditional independent normal laws of the two terminal means and the lower bound on error at the ideal allocation. With independent randomization one can include the allocation uniforms in the conditioning argument. This yields the lower side of our relative-error comparison.
- [Algorithm 3](https://arxiv.org/pdf/1811.12183v1#page=6) is a close randomized predecessor. [Proposition 3.1 and Theorem 3.1](https://arxiv.org/pdf/1811.12183v1#page=7) show why convergence of the sampling proportions alone is insufficient. With fixed initialization the unclipped procedure can have zero error exponent. An early variance estimate can be so small that its arm almost disappears from the allocation. The fixed lower clipping bound rules out this cause of failure.

Their [Theorems 4.1–4.2](https://arxiv.org/pdf/1811.12183v1#page=15) also analyze other sampling designs. In particular, independent assignments at a **fixed** probability give a cost for the observed sampling fraction. The NA-SA probabilities are updated after every draw. The [present proof](../manuscript.md) controls the accumulated error of these probabilities, including a uniform exponential moment for the squared count deviation divided by the budget.

## Which lower bounds apply?

[Li and Wan, Theorem 1](https://arxiv.org/pdf/2611.41669v2#page=11) study consistent procedures that track the target across an unrestricted class of Gaussian configurations. Their change of measure uses alternative variances approaching zero. The clipped rule has a uniform positive sampling floor and is required to track only inside a fixed interval. Its behavior outside that interval does not meet the tracking premise. The [general criterion in Theorem 2](https://arxiv.org/pdf/2611.41669v2#page=14) does not supply the sharp exponent of this particular rule.

[Wang, Tzeng and Proutiere, Theorem 1](https://papers.nips.cc/paper_files/paper/2023/file/364d565b4b726c607aa40e1632045873-Paper-Conference.pdf#page=4) relate deviations of sample proportions to deviations of empirical means. This explains why a bound for the allocation can suffice. Our first proof uses a direct comparison over possible terminal splits. Other results evaluate [minimax simple regret with a different recommendation rule](https://arxiv.org/pdf/2412.17753v2#page=4) or [two-stage treatment choice](https://arxiv.org/pdf/2512.08513v1#page=17). The order of limits matters. Here one fixes a nonzero gap, lets the budget grow and only then lets the gap shrink.

The search included the source versions, ranking and selection, adaptive experimental design, follow-up preprints and publicly indexed automated and formal results. We found no earlier resolution for this exact clipped policy and budget-first exponent. Searches can miss differently named results and unindexed work. Priority is unconfirmed.
