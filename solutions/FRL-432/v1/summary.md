# Can many tied best arms give logarithm-free minimax regret?

**Yes.** The minimax expected cumulative regret in [FRL-432](../../../questions/FRL-432/v1/) is
$$
\Theta\!\left(\frac{K-A}{\sqrt{KA}}\sqrt{T}\right)
$$
with absolute constants valid for every $1\le A<K\le T$. The learner knows the number $K$ of arms, the number $A$ with the largest mean and the horizon $T$. Rewards come from independent stationary streams with means in $[0,1]$ and centered unit-sub-Gaussian noise.

## Why the number of best arms matters

Every pull of a best arm incurs zero regret, whichever tied label the learner chooses. Write $p=A/K$ and $q=1-p$. The sharp rate is $q\sqrt{T/p}$.

With a single optimal arm this is of order $\sqrt{KT}$. If at least half the arms are optimal, the rate is of order $q\sqrt{T}$. In particular, when just one arm is inferior the rate is of order $\sqrt{T}/K$. This retains a substantial benefit from additional tied best arms even when optimal arms are already easy to encounter.

## How the learner uses the ties

Before taking any rewards, the policy samples $T$ independent uniform arm labels, allowing repeats. It assigns each sampled position a decreasing score scale
$$
z_j=\sqrt{Tp}(1-p/4)^j,\qquad 0\le j<T.
$$
A position is an internal record for one of the physical arms. After a pull, its score uses a prefix of its own observed rewards, an exploration bonus and a penalty $1/z_j$. The policy selects the position with the highest score and pulls its physical arm once.

For example, suppose arms 1, 2 and 3 are optimal among four physical arms, and the first four sampled labels are $(2,2,4,3)$. Positions 0 and 1 both point to arm 2. If the learner selects position 0, then position 1, each gets a separate fresh reward from arm 2. The two counts are one each. Sampling a label costs no reward observations, and each recorded reward costs exactly one physical pull.

The first optimal position has a geometric waiting time, truncated at $T$ positions. The proof identifies this position from the true means. The analysis bounds the regret using this position's scale and the total scales of suboptimal positions. The expected total of the latter scales is at most $4q\sqrt{T/p}$. The score comparison estimates preserve this factor when optimal arms are common. When every sampled label is optimal, the regret is zero despite noisy scores and repeated labels.

## Why the rate cannot be improved

Start with a reference experiment in which every arm has Bernoulli mean $1/2$. When optimal arms are abundant, some set of $K-A$ physical arms receives at least a $q$ fraction of the expected pulls. Lower those means by a gap on the scale of $1/\sqrt T$, leaving exactly $A$ optimal arms. An inequality comparing the two experiments ensures that the learner still incurs a constant fraction of the reference pull count on the inferior arms. This gives the dense lower bound of order $q\sqrt T$. When optimal arms are sparse, raising the means of a set of $A$ arms rarely pulled under the reference law gives the complementary lower bound of order $\sqrt{T/p}$.

Ji et al. posed the full-range question after establishing the rate up to logarithms. Their work gives the sharp lower bound for $A\le K/4$, a sharp upper bound when $A=K-1$, and the construction underlying the dense lower bound. Zhu and Nowak had combined subsampling with MOSS. The arm-dependent confidence scales and score penalties build on Lattimore's unbalanced MOSS analysis, which already implies the sharp upper rate for $A\le K/2$. The new analysis establishes the sharp rate uniformly, including the intermediate dense cases. [Ji et al. (2026), §7 and Appendix B](https://arxiv.org/pdf/2609.38659v2#page=12), [Lattimore (2015)](https://arxiv.org/pdf/1511.00048#page=5), [Zhu and Nowak (2020)](https://proceedings.neurips.cc/paper_files/paper/2020/file/670c26185a3783678135b4697f7dbd1a-Paper.pdf#page=3).

The [Lean certificate](lean/Solution.lean) checks the upper bound on independent virtual reward tables and the lower bound against randomized strategies on finite Bernoulli histories. The [written proof](manuscript.md) connects each representation to the physical-arm problem. In the upper bound, every reward has the same conditional law in both representations, even when labels repeat. In the lower bound, conditioning the learner's private random seed on a prescribed history produces action probabilities common to all Bernoulli environments under consideration. The [worked exercises](exercise.md) illustrate both correspondences and the dense-rate argument. Guarantees for unknown $A$, high-probability regret and terminal best-arm identification are separate questions. Human review is pending.
