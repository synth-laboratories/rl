# What does Lean establish?

The [certificate](../lean/Solution.lean) disproves a universal logarithmic regret bound through an explicit three-type experiment. It charges only the first group and awards the maximum possible reward after a reset. The actual policy can do no better in expectation. The correspondence with the published algorithm is detailed below.

## A finite experiment for each budget

The types pay one, three quarters and one quarter times a fair bit. The type probabilities are equal. At $n=2^{32j}$ for integer $j\ge1$, the two key prefixes each use $257j$ bits.

- [Counting and test separation](../lean/Solution.lean#L299-L390). A family of pairs of bit strings has probability at least $2^{-20j}$. With the stated Gaussian offsets, every pair passes every test up to count $257j$.
- [Pathwise reasoning](../lean/Solution.lean#L635-L756). On compatible tapes a first-epoch UCB path cannot reach a failed test before the horizon. This holds for every choice of maximizing arm. A concrete choice rule is constructed.
- [The random inputs](../lean/Solution.lean#L773-L866). The law is the product of a uniform type triple, two independent uniform subsets encoding the prefixes, three independent standard normals and independent extra randomness. The event probability is computed exactly. Strict positivity of the Gaussian tail is proved in Lean.
- [Generating the first group](../lean/Solution.lean#L1042-L1211). Extra fair subsets supply remaining bits. Lean checks the first failed test capped at the horizon, the reward stream, measurability, integrability and a lower bound $p^3 2^{12j}/108$ for the expected shortfall, where $p=\Pr(G>1{,}000{,}065)$.
- [Continuation and growth](../lean/Solution.lean#L1217-L1360). Giving reward one after the first failed test bounds the shortfall of every integrable continuation on the explicit experiment that agrees before the stop and pays at most one. The resulting benchmark violates every eventual logarithmic bound. A separate comparison permits arbitrary independent auxiliary randomness and any maximizing tie choices on the relevant type draw.

## Why this answers the archived question

The type indices in the code start at zero. The bad draw $(1,2,2)$ corresponds to $(2,3,3)$ in the [paper](../manuscript.md). A uniform subset of $k$ positions encodes $k$ independent fair bits since every word has probability $2^{-k}$. On the two designated tapes the special prefixes and remaining coordinates use independent subsets. Every random reward through the horizon therefore has the required conditional law. This finite experiment can be coupled to the original streams by retaining their corresponding finite coordinates.

At completed count $s$ the next source clock is $s+1$. The logarithm is $\log s$. The minimum starts at one and can increase by only one in a step. The three offsets are reused, so repeated checks at an unchanged minimum agree. The generated path and the policy coincide until the first discard when their tie orders agree. For any tie order, the more general [trace condition](../lean/Solution.lean#L885-L938) only needs compatible rewards and maximizing choices up to that first discard on the bad type draw. Use the remaining independent streams, future groups and future offsets as the auxiliary randomness. The actual trace satisfies these requirements. All decisions and rewards up to any finite horizon are measurable by finite recursion and the shortfall lies in $[0,n]$. This identifies the expected deficit of the actual policy with the risk in the general trace theorem. It also follows directly by charging just the no-reset event.

These are written steps connecting the experiment to [Algorithm 4](https://proceedings.mlr.press/v201/kalvit23a/kalvit23a.pdf#page=18). The implementation stops modeling new groups once a reset occurs. The sharp rate, its dependence on variance, and the analysis of the modified policy are written proofs only.

A separate model session reconstructed the 56,352-byte source from twelve components. It reproduced [nine target comparisons and axiom reports](../lean/Solution.lean#L1364-L1382) with the pinned compiler and shared prebuilt imports. Dependencies were not rebuilt. Human technical review and priority assessment remain pending.
