# Prior work check · FRL-508

[Bhamidipaty et al., §3.2.2](https://arxiv.org/pdf/2605.15960v3#page=5) pose Open Question 1. We take the finite list to consist of stationary randomized policies, following the surrounding model of §3. The standalone question is phrased more generally, and §2 also discusses nonstationary policies. Definition 1 on p. 3 is the absence of a strict reversal. The paper's [Counterexample 2](https://arxiv.org/pdf/2605.15960v3#page=14) has a fixed strict order across all kernels and fails the tie test. Its result for policy sets containing an open subset uses a different hypothesis.

[Skalse et al.](https://arxiv.org/pdf/2209.13085v2#page=6) vary rewards for a fixed transition model. The issue of identically vanishing comparisons persists, while a single occupancy-space diagram for variable rewards does not describe the present fixed-reward family. See the [source comparisons](../../../../questions/FRL-508/v1).

Real quantifier elimination, signed-root queries and the Hermite trace identity are classical machinery. A useful comparison on complete sign elimination is [A First Complete Algorithm for Real Quantifier Elimination in Isabelle/HOL](https://publikationen.bibliothek.kit.edu/1000155892/150320872). No originality is claimed for that machinery. The potentially new part is the explicit geometric characterization for this policy problem and its specialization to task data.

Searches on 23 December 2026 covered the source identifier, model exploitation, unhackability, reward simplifications, varying kernels, finite policies, formal and AI-assisted results. No matching resolution was identified in the checked sources. Independent review should consider whether an earlier geometric characterization is equivalent and whether the size-unrestricted sign formula meets the authors' preferred meaning of closed form.

[Batra, Theorem 5.2](https://arxiv.org/pdf/2608.07301v1#page=10) studies a different equivalence. The transition pair is specified, reward varies and the target concerns optimal actions. Here the reward and policy list are fixed, both kernels are free, and one checks all pairwise comparisons.
