# Can a multiple-play bandit control realized swap regret efficiently?

FRL-360 · Revision 1 · Open question · Posed 2 Feb 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-360.html)

Learning theory › Swap regret · Multiple-play bandits · Realized swap regret

An online learner chooses several items each round and sees their total reward. Can it ensure in a single learning run that no fixed rule for substituting a different combination would have earned much more?

## Formulation

Fix integers d≥2, m from 1 to d−1 and T≥3. The action set A is the binary vectors in {0,1}^d having exactly m entries equal to one. Before play an oblivious adversary fixes vectors r_1,…,r_T∈ℝ^d satisfying r_t·x∈[0,1] for every t and x∈A. On round t the learner draws M_t∈A and observes only the aggregate reward r_t·M_t. Define the realized swap regret S_T=max_{φ:A→A}Σ_{t=1}^T r_t·(φ(M_t)−M_t), where a swap map is chosen in hindsight and its output is the same at all recurrences of an action. The learner knows d,m,T, and must initialize and take each round using arithmetic time polynomial in d,m,log T, with no explicit enumeration of A.

$$
\Pr\{S_T\le C T\log(d\log T)/\log T\}\ge0.9
$$

Does there exist a learner and universal constant C attaining the displayed realized-regret probability bound uniformly over d,m,T and every such adversary? The source asks for high-probability realized swap guarantees similar to its existing pseudo-swap rate. Specializing to fixed-size subsets, using 90% confidence and specifying polynomial arithmetic complexity are explicit conventions.

## What the evidence establishes

- **Kontogiannis et al. · 30 Aug 2026** · [Theorem 4.1 and Section 4.2, p. 8](<https://raw.githubusercontent.com/mlresearch/v300/main/assets/kontogiannis26a/kontogiannis26a.pdf#page=8>) — Swap-ComBCP bounds max_φ E[Σ_t r_t·(φ(M_t)−M_t)] by order T log(d log T)/log T. The paper gives an efficient per-round implementation for fixed-size subsets.
- **Dagan et al. · 24 Feb 2025** · [Theorem 3.12, p. 25](<https://arxiv.org/pdf/2310.19786v4#page=25>) — The unstructured N-action BanditTreeSwap guarantees expected realized average swap regret at most ε when T≥N(log(N)/ε)^{O(1/ε)}. Its N-dependence can be exponential in d for fixed-size subsets.
- **Huang & Pan · 2 Jul 2023** · [Theorem 5.3, p. 6](<https://proceedings.mlr.press/v216/huang23b/huang23b.pdf#page=6>) — For an unstructured N-action bandit in a multi-agent game, LCE-IX has a high-probability instantaneous swap-regret bound of order N√(T log(N/δ)) plus log(1/δ). Here N is the number of available actions.

The swap map acts on full played subsets after observing the action sequence. The existing pseudo-swap bound places expectation inside the maximization.

## Source

Andreas Kontogiannis, Vasilis Pollatos, Panayotis Mertikopoulos, Ioannis Panageas · [Efficient Swap Regret Minimization in Combinatorial Bandits](<https://raw.githubusercontent.com/mlresearch/v300/main/assets/kontogiannis26a/kontogiannis26a.pdf#page=9>) · AISTATS 2026 · PMLR 300 · Section 5, Conclusion, last question, p. 9.

[Original formulation · February 2026 preprint, p. 12](<https://arxiv.org/pdf/2602.02087v1#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-360) · [All questions](../../../README.md)
