# Prior results and credit

## The question and the obstruction

The [primary paper of Foster, Gentile, Mohri and Zimmert, §1.1](https://arxiv.org/pdf/2107.05745v1#page=2) addresses adapting to unknown misspecification under changing action sets. Its [Theorem 1](https://arxiv.org/pdf/2107.05745v1#page=5) gives a weighted-regression reduction. The linear specialization uses a bounded comparison class. The simultaneous fallback to a guarantee for $K$ unrelated arms is an additional question in this catalogue.

[Lattimore, Szepesvári and Weisz, Algorithm 1 and Proposition 5.1](https://proceedings.mlr.press/v119/lattimore20a/lattimore20a.pdf#page=5) already give an unknown-error algorithm on fixed menus. The known-error modification improves the dependence on a logarithm. Their paper also uses [low-coherence feature lists](https://proceedings.mlr.press/v119/lattimore20a/lattimore20a.pdf#page=3). We use that idea and [DeVore's construction, p. 922](https://doi.org/10.1016/j.jco.2007.04.002) to limit the uniform model error of one-arm alternatives. The integer design estimate is [Madan et al., Lemma 9](https://proceedings.mlr.press/v99/madan19a/madan19a.pdf#page=6).

[Ghosh, Ray Chowdhury and Gopalan, Theorem 1](https://arxiv.org/pdf/1704.06880#page=3) already give the key obstruction by changing one mean. In reproducing that argument care is needed with the horizon and arm count. The [appendix construction](https://arxiv.org/pdf/1704.06880#page=8) uses a constant times the square root of the horizon in the number of extra arms and a constant in the clean guarantee. An unspecified logarithmic multiplier on the clean guarantee need not be constant. We keep the actual clean regret in the calculation and give a separation allowing any fixed polylogarithmic multiplier.

## Prices for asymmetric guarantees

[Lattimore, Theorem 2 and Corollary 3](https://arxiv.org/pdf/1511.00048#page=5) give a constant-factor result for individual arms with different regret targets. This already supplies a scalar special case with independent noise. [Zhu and Nowak](https://arxiv.org/pdf/2102.06593#page=4) study unknown intrinsic dimension, and [Liu, Attias and Roy](https://arxiv.org/pdf/2407.00950#page=6) give a related product law for a causal structure with additional observations. [Cutkosky, Das and Purohit](https://arxiv.org/pdf/2012.13115#page=5) already use a master index with a price subtracted for each bandit learner. We use a different index with a constant initial credit and bound the cost of an unknown additive approximation slope.

The layered procedure uses the separation of data in [Chu et al., SupLinUCB](https://proceedings.mlr.press/v15/chu11a/chu11a.pdf#page=4) and the [self-normalized argument of Abbasi-Yadkori, Pál and Szepesvári](https://arxiv.org/pdf/1102.2670#page=3). [Jin](https://arxiv.org/pdf/2609.15170#page=1) treats a different protocol allowing entirely new adaptive menus each round.

The proposed advances concern the full radius-dependent guarantee, its matching tests, the simultaneous multiplier and extensions. Searches covered model selection, linear versus unrelated arms, sparse perturbations, uniform misspecification, adaptive contexts, asymmetric regret and rested learners. These distinctions leave priority unestablished. Human review is pending.
