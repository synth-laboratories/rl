# Prior work and attribution

## The offline question

[Foster and Rakhlin](https://arxiv.org/pdf/2002.04926v1#page=7) distinguish online and offline regression on pp. 7–8, just before §2.3, and return to the question in §6 on p. 15 of this version. [Simchi-Levi and Xu](https://arxiv.org/pdf/2003.12699v1#page=8) give a positive result with stochastic contexts. [Foster, Rakhlin, Simchi-Levi and Xu](https://arxiv.org/pdf/2010.03104v1#page=19) study structural conditions and the role of the gap under adversarial contexts.

The negative answer with arbitrary domains already follows by encoding the hidden order of [Attias, Hanneke and Ramaswami, Theorem 3.1 and Appendix D.1](https://arxiv.org/pdf/2506.00135v1#page=19). Section 2 explains why the learner's weighted regression queries still meet the same obstruction. Its finite alphabet variant loses a factor for the number of locations in a query. The main result allows arbitrarily dense queries on a known finite pool, even with just as many possible contexts as rounds.

## Predicting on a known list

[Wu](https://arxiv.org/pdf/2611.28757v2#page=5) proves the order of the realizable mistake bound in the transductive game for polynomial calls at fixed power exponents. His random restriction, halfspace comparisons, composition and size control are the basis of §§3–5. His Remark 7.1 already gives very large call budgets at each fixed exponent loss, and Remark 10.2 gives the enumeration comparison, crediting [Attias et al., Lemma 4.1](https://arxiv.org/pdf/2506.00135v1#page=8) for traversing prefixes. [Wu's Theorem 8.1](https://arxiv.org/pdf/2611.28757v2#page=16) already grows the depth for smaller classes along sequences of horizons. The proposed refinement uses a halfspace estimate with a smaller leading logarithmic cost. It gives an explicit range of query counts with a uniform coefficient in (4). Condition (3) leaves open the full-list problem for classes with polylogarithmic log size. Proposition 6 tests the cost of this particular comparison method.

[Attias et al., Appendix D.2](https://arxiv.org/pdf/2506.00135v1#page=20) repeat hidden points with fair labels in an agnostic problem. In §6 the target is fixed and the rewards are biased. Fair bits are used only in a simulated prefix. The lower bound needs an ordered selection of difficult coordinates. Counting mistakes only at these positions allows the proof to spend many rounds at each one, with only a single simulated transcript for each marginal comparison. Section 9 uses a different comparison set and a uniform omitted row to obtain a polynomial size class on a larger public domain.

## Perturbation and stability

[Syrgkanis, Krishnamurthy and Schapire](https://proceedings.mlr.press/v48/syrgkanis16.pdf#page=4) study perturbations in contextual learning with an oracle. [Wang, Hu, Muthukumar and Abernethy](https://arxiv.org/pdf/2210.09385#page=5) use multiplicative stability to obtain small-loss guarantees. Their [Lemma 5](https://arxiv.org/pdf/2210.09385#page=9) and [Appendix B.5](https://arxiv.org/pdf/2210.09385#page=33) also give one column per possible context with signed unit shifts. [Block and Shetty](https://arxiv.org/pdf/2502.10292#page=10) study Gaussian perturbations with a separation condition. Section 7 uses a shift of an integer perturbation and controls selection of the wrong sign. Equation (2) lets either chosen action generate a signed update with the necessary conditional mean. This distinction matters when the comparator's realized loss is large.

## Profiles and large pools

[Foster and Krishnamurthy](https://arxiv.org/pdf/2107.02237#page=1) use online log-loss regression for first-order contextual bandits. [He and Gu](https://arxiv.org/pdf/2503.12020#page=1) address variance-dependent lower bounds. Theorem 9 fixes the unordered pair of possible means separately at each coordinate. It compares the case of an explicit class with the case of an offline oracle, for the same profile.

The enumeration argument uses classical binary partition, as reviewed by [Merino and Mütze, §1.6.1](https://tmuetze.de/papers/greedy.pdf#page=10). The count of calls here has no computational delay guarantee. In Theorem 11 the lower bound uses an omitted row and charges requests only while that row can still cause a first change. The reduction in (24) uses [Diakonikolas, Raghavendra, Servedio and Tan, §7.1](https://arxiv.org/pdf/0909.5011v2#page=32), following [Peres](https://arxiv.org/pdf/math/0412377#page=3). [Kane, Corollary 4](https://cseweb.ucsd.edu/~dakane/halfspaces.pdf#page=5) gives the construction with a sign for each bin. We use equal-sized parts and flip only the marked positions in each part. The final inequality is the standard influence bound for monotone Boolean functions. The large pool can require exponentially many coefficients to write one dense query.

[Li](https://arxiv.org/pdf/2609.10196#page=1) gives a linear obstruction for deterministic learners with a specified consistency oracle for thresholds. Theorem 11 allows randomized strategies and arbitrary linear maximization. [Banihashem and Hajiaghayi](https://arxiv.org/pdf/2611.17109#page=1) give oracle guarantees with sampleable independent contexts. Here the learner knows only the pool of possible contexts before play.

The submission makes no claim of priority. Human review is pending.
