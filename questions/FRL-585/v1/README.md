# Is RAW-UCB nearly minimax when related tasks share a depletion clock?

FRL-585 · Revision 1 · Conjecture · Adapted from the formulation of 9 Sept 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-585.html)

Learning theory › Nonstationary bandits · Shared trigger counts and chosen-arm feedback · Minimax expected policy regret

A pull can reduce future rewards from its arm and from related arms. Can RAW-UCB compete with a policy that is told which arms share a clock?

## Formulation

Fix integers T≥K≥3, a partition ℂ of K arms with at least two nonempty blocks and at least one nonsingleton block, and a variation budget v between zero and one. An instance ν specifies a reward law for every arm i and trigger count n from 1 to T. The means μᵢ(n) are in [0,1] and nonincreasing in n, with centered unit-sub-Gaussian noise. Let Vν(T) be the sum, over n from 1 to T−1, of the largest single-arm drop μᵢ(n)−μᵢ(n+1), and require Vν(T)≤v. On each round, a pull advances the shared count of its block by one from initial count zero. Only the chosen arm produces a reward, drawn at the updated count conditional on the past and choice. Expected policy regret R is the difference between the maximum total mean reward of a length-T sequence and the policy’s expected total reward. The maximizing sequence runs from its own zero counts. Let R⋆(ℂ,T,v) be the infimum over causal randomized policies given ℂ, T and v of the worst expected policy regret over admitted instances. RAW-UCB receives neither ℂ nor v. It pulls arms once in index order, then chooses the arm with the largest index, breaking ties by smallest index. The index is the minimum over available positive window lengths h of the mean of the arm’s last h observed rewards plus the square root of 2 log(2t⁵)/h at round t.

$$
\sup_{\nu:V_\nu(T)\le v}R(\pi_{\mathrm{RAW}},\nu,\mathcal{C},T)\le C[\log(2KT)]^bR^\star(\mathcal{C},T,v)
$$

Do universal finite constants with C positive and b nonnegative make this comparison hold for every admitted partition, horizon and budget? The two worst cases range over the same reward laws. The policy in the minimax benchmark can use the supplied partition, horizon, variation budget and known noise proxy. It is chosen before the reward laws are known. Its only observations are rewards of chosen arms.

## What the evidence establishes

- **Genalti et al. · Jun 2026** · [Section 4.2.1, Theorem 10, p. 19, and Appendix C.1, pp. 40–41., p. 19](<https://jmlr.org/papers/volume27/24-1466/24-1466.pdf#page=19>) — Theorem 10 reports a graph-sensitive regret bound for RAW-UCB. Appendix C.1’s final allocation inequality needs verification before using the stated clique-size factors.
- **Seznec et al. · Aug 2020** · [Section 4, Proposition 3 and Theorem 1, PDF p. 5., p. 5](<https://proceedings.mlr.press/v108/seznec20a/seznec20a.pdf#page=5>) — For one block, the calendar-time rotting model has matching rates up to logarithms in its specified variation regime. Its means lie between minus the variation budget and zero, and the lower bound uses a positive variation threshold.
- **Seznec et al. · Aug 2020** · [Section 5, Proposition 6, PDF p. 7., p. 7](<https://proceedings.mlr.press/v108/seznec20a/seznec20a.pdf#page=7>) — With independent own-pull clocks and a bounded one-step decrement, the paper gives a gap-free regret guarantee for the rested endpoint.
- **Genalti et al. · Jun 2026** · [Section 4.2.2, Theorem 11, p. 20., p. 20](<https://jmlr.org/papers/volume27/24-1466/24-1466.pdf#page=20>) — For trigger graphs that are not unions of cliques, the paper gives a linear regret lower bound.

The source conjectures near-optimality on intermediate block-diagonal graphs. This version uses an explicit polylogarithmic comparison against a graph-aware minimax benchmark with a bounded total decrement. It takes the arm order from Seznec et al.’s Algorithm 1 and fixes the tie rule.

## Source

Gianmarco Genalti, Marco Mussi, Nicola Gatti, Marcello Restelli, Matteo Castiglioni, Alberto Maria Metelli · [Bridging Rested and Restless Bandits with Graph-Triggering: Rising and Rotting](<https://jmlr.org/papers/volume27/24-1466/24-1466.pdf#page=20>) · JMLR 27(151) · Section 4.2.1, Comparison with Known Results from Literature, PDF p. 20.

[RAW-UCB on intermediate block-diagonal graphs · Section 4.2.1, p. 19](<https://arxiv.org/pdf/2409.05980v1#page=19>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-585) · [All questions](../../../README.md)
