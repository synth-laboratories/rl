# Literature and attribution

## What the two sources actually prove

[Chen and Honda, Theorem 1](https://arxiv.org/pdf/2506.12490v1#page=6) analyze adversarial regret. [Chen, Lee, Kim and Honda, §2](https://arxiv.org/pdf/2603.11764v1#page=4) specify losses, the stochastic model and arm gaps. Their [Theorem 4](https://arxiv.org/pdf/2603.11764v1#page=9) also includes an additive term. We keep their comparison to the most expensive leg of the best set when testing the proposed extension. We grant positivity of every outside gap. This matters even before asking about the perturbation distribution.

## Existing lower bounds and general algorithms

The distinguishability argument is classical. [Kveton et al.](https://proceedings.mlr.press/v38/kveton15.pdf#page=6) already give correlated paths with only one coin of information per play. Section 3 adapts that example to unequal sizes. The classification in §2 instead uses independent losses, a ratio of deleted to added arms and an alternative on which only the adversarial guarantee is needed.

[Zimmert, Luo and Wei, Theorem 1](https://proceedings.mlr.press/v97/zimmert19a/zimmert19a.pdf#page=4) give both a general semi-bandit algorithm and an optimization formula for its leading constant. Equation (5) is a dual expression for their constant. They supply the positive side of the robustness comparison. The stochastic-only game in §4 uses the extra order promise and different confidence tests. Its final mixing calculation is an LP. We make no claim of an optimization-free general algorithm on the basis of that game.

## Perturbations and scales

[Honda, Ito and Tsuchiya](https://proceedings.mlr.press/v201/honda23a.html) and [Lee et al.](https://proceedings.mlr.press/v247/lee24a.html) study Fréchet and related perturbations for bandits. [Neu and Bartók](https://arxiv.org/abs/1305.2732) introduced geometric resampling for combinatorial online learning. [Bubeck et al.](https://arxiv.org/abs/1705.09700) consider arm-specific scales, including guarantees indexed by the comparator's own range. The bound in §5 is a common worst-case estimate using the Euclidean norm of the ranges. The calculation under consideration here orders the arms by offset and uses the running norm of their scales, then treats the well-separated best arm separately. It applies to a product given by disjoint lists.

The proposed contributions have no established priority. Human review remains pending.
