# Literature and attribution

Reviewed on 29 December 2026. Human review is pending. Priority is unestablished.

## The question and the previous resolution

[Genalti and Metelli, COLT 2025, p. 2](https://raw.githubusercontent.com/mlresearch/v291/main/assets/genalti25a/genalti25a.pdf#page=2) pose the rate and algorithm questions together. The separate question on structural conditions is outside this result. The catalogue fixes $u\ge1$ and asks about uniform attainability of a proposed exponent. The normalization by the moment root matters because otherwise one can enlarge rewards without limit.

[Genalti and Metelli, Parameter-Free Heavy-Tailed Bandits](https://arxiv.org/pdf/2607.29460#page=4) directly address the first two questions. Theorems 4–6 give a tradeoff between distribution-free regret and a gap-sum coefficient for fixed instances, with a median-of-means exploration strategy. [Theorems 7–8 and Corollary 9](https://arxiv.org/pdf/2607.29460#page=9) give an upper profile, a cross-order obstruction and failure of uniform sublinearity. Theorem 10 considers other calibrations. Their approach to uncertainty about the scale and their endpoint exponents are prior results. At unbounded scale the present endpoint conclusion has the same powers of $T$ and $K$. A doubling argument is suggested in their concluding section.

[Genalti and Metelli's earlier technical note, Theorem 2.1, pp. 2–4](https://gianmarcogenalti.github.io/papers/lowerboundheavytail/technicalnoteHT.pdf#page=2) states a lower bound for every fixed law and uses the same replacement atom as §8. At the uncapped operating point studied there, its stated gap-sum order follows by substituting the distribution-free rate for any order with $q(1+t)<1$. The manuscript recovers this order with a separate proof. It does not use the note's numerical constant. The gap-dependent choice of the mixing probability under a requirement at every cap gives the additional term for small gaps.

## What is different here

The proposal keeps constants bounded as $e$ tends to zero and removes the logarithmic slack. One lower-bound allocation works across orders at a given cap on the moment root. A separate small-gap construction works at the unit cap, where an argument that sends the moment scale to infinity would not rule out arbitrary fixed-class multipliers. The upper bound covers all caps with a single policy per budget. The theorem about fixed instances differentiates the cost under that requirement from the cost when judged only on the uncapped profile. It gives limits for each fixed law. It provides no common threshold in $T$ for all laws sharing a vector of gaps.

## Neighboring results

[Hadiji and Stoltz](https://arxiv.org/abs/2006.03378) study adaptation to unknown bounded ranges. [Genalti and coauthors, COLT 2024](https://proceedings.mlr.press/v247/genalti24a.html) establish adaptation barriers and study a condition on truncated means. Their [Theorem 3](https://proceedings.mlr.press/v247/genalti24a/genalti24a.pdf#page=7) already compares two orders at unit moment against known-parameter benchmarks. Here §9 starts from a prescribed finite-variance rate and tests whether the balanced unknown-scale powers can hold at every order. The replacement of a rarely pulled arm by a mixture is part of this line of lower bounds. Neither bounded support nor a favorable sign assumption on the missing tail is imposed here.

[Do and Nguyen, Visible Tails](https://arxiv.org/pdf/2611.12140#page=3) study a visibility condition on the optimal arm. Their logarithmic fixed-instance guarantee uses that condition and does not imply a logarithmic bound over the unrestricted classes considered here. Conversely, the fixed-instance lower bound here requires an algorithm that meets the stipulated distribution-free guarantees. It says nothing against a guarantee restricted to visible instances.

[Zhao, Stephens, Szepesvári and Jun, Appendix B.12](https://arxiv.org/pdf/2210.16913#page=30) analyze a halving schedule for minimax simple regret with sub-Gaussian noise. Section 3 uses several arities and median estimates to work without knowing a moment order or a scale.

Searches covered the original title, the 2026 follow-up, moment-free regret, scale and range adaptation, best-arm selection with unknown moments and competing heavy-tail assumptions. The closest identified result is the 2026 follow-up. These searches cannot exclude independent or subsequent proofs.
