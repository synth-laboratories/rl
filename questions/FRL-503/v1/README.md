# Can regret in tallying bandits grow with just the square root of memory?

FRL-503 · Revision 1 · Open question · Posed 24 Apr 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-503.html)

Learning theory › History-dependent bandits · Online stochastic tallying bandits with known finite memory · Expected minimax complete policy regret

Suppose the cost of practicing a task depends on how often it appeared in the last few rounds. Can the learner compete with the best schedule at the cost of learning one mean for each task and each possible recent count?

## Formulation

Let K≥2, m≥1 and T≥100mK be integers. For any sequence u∈[K]^T let nₜ(u) count the indices s from max(1,t−m+1) through t for which uₛ=uₜ. There are unknown, time-invariant loss functions hₓ mapping {1,…,m} to [0,1] for x∈[K], without shape constraints. A causal randomized learner chooses one action aₜ each round using only its past actions, observed losses and randomness. At round t it observes a fresh loss in [0,1] from the unknown fixed law for the pair (aₜ,nₜ(a)). Conditional on the history and chosen action this law has mean h_{aₜ}(nₜ(a)). The learner knows K,m,T and the model class. Define L(u)=∑ₜh_{uₜ}(nₜ(u)) for any complete sequence. The complete policy regret is L(a)−min_{u∈[K]^T}L(u), with each sequence evaluated from its own empty history. Let R*(K,m,T) be the infimum over such learners of the supremum over fixed admissible loss laws of the expected complete policy regret.

$$
R^*(K,m,T)\le\widetilde O\!\left(\sqrt{mKT}+mK\right)
$$

Does an algorithm attain the displayed expected complete policy regret bound uniformly over K,m,T with a universal multiplicative constant and fixed powers of logarithms of these parameters? Malik, Li and Singh explicitly ask to close their upper and lower rate gap. The displayed upper-bound question is an editorial test of sharpness at the scale suggested by their lower-bound construction. The restriction T≥100mK avoids saturation and lies in the time-horizon range of the stochastic lower-bound proof, whose construction also assumes sufficiently large m. The case m=1 already has the ordinary stochastic bandit rate. Computation is unrestricted.

## What the evidence establishes

- **Maillard & Munos · Apr 2011** · [Theorem 1 and Eq. (1), p. 3, p. 4](<https://proceedings.mlr.press/v15/odalric11a/odalric11a.pdf#page=4>) — With known history classes, Φ-UCB gives square-root regret in the horizon and the product of the action and history-class counts. The comparator evaluates a greedy choice at the learner’s realized history.
- **Warlop et al. · Dec 2018** · [Theorem 1 and Eq. (6), with Eq. (1) on p. 2, p. 5](<https://proceedings.neurips.cc/paper_files/paper/2018/file/210f760a89db30aa72ca258a3483cc7f-Paper.pdf#page=5>) — In a shift-register MDP with mean rewards that are bounded-parameter polynomials of a known recency statistic and sub-Gaussian noise, LINUCRL yields square-root-horizon regret against the optimal average reward, plus a lower-order memory cost. The bound depends on the degree through d+1-dimensional reward features.
- **Malik et al. · Jul 2022** · [Proposition 1 and Appendix C, pp. 28–29, p. 7](<https://proceedings.mlr.press/v178/malik22a/malik22a.pdf#page=7>) — With noiseless feedback, the authors prove a complete policy regret upper bound m(K+1) and show the mK scale is necessary in their deterministic lower-bound construction for sufficiently large K.
- **Malik et al. · Jul 2022** · [Theorem 1 and Appendix A, p. 10](<https://proceedings.mlr.press/v178/malik22a/malik22a.pdf#page=10>) — Successive elimination over cyclic policies gives a high-probability upper bound of order mK√T up to logarithms.
- **Malik et al. · Jul 2022** · [Theorem 2 and Appendix B, pp. 25–27, p. 11](<https://proceedings.mlr.press/v178/malik22a/malik22a.pdf#page=11>) — Their stochastic lower-bound construction yields the √(mKT) scale for sufficiently large m and in its horizon regime. Together with Proposition 1 it motivates the benchmark in the question.
- **Awasthi et al. · Jul 2022** · [Theorem 1 and §2, p. 3, p. 4](<https://proceedings.mlr.press/v162/awasthi22a/awasthi22a.pdf#page=4>) — In the congestion model with unknown multiplicative congestion factors and Gaussian observations, CARMAB achieves a high-probability bound of order √(KΔT)+KΔ² up to logarithms when T exceeds ΔK. The comparator is the best stationary policy on histories of the Δ preceding actions.
- **Clerici et al. · 25 May 2023** · [Theorem 1, with §2 and Appendix A.4, p. 7](<https://arxiv.org/pdf/2302.08345v2#page=7>) — For linear rewards under a known power of the past-action outer-product memory matrix, OFUL-memory yields a T^(3/4) regret bound against the optimal action sequence with dimension and memory factors, in the theorem’s horizon regime.
- **Malik et al. · Jul 2023** · [Theorem 3.1 and discussion of statistical optimality, p. 5](<https://proceedings.mlr.press/v202/malik23a/malik23a.pdf#page=5>) — Under exact repeated-exposure optimality, a weighted tallying bandit with known memory admits a high-probability bound of order √(KT)+mK up to logarithms. Arbitrary tallying functions may violate that premise.
- **Malik · Nov 2024** · [§3.6, discussion, with Chapter 3, pp. 26–40, p. 40](<https://ml.cmu.edu/research/phd-dissertation-pdfs/dhruvm_phd_mld_2024.pdf#page=40>) — The thesis retains the 2022 regret bounds and repeats the unresolved joint rate question, distinct from adapting to unknown memory.
- **Ann et al. · 16 Aug 2026** · [Theorem 1 and Appendix F, with Theorem 2 on p. 8, p. 5](<https://arxiv.org/pdf/2608.15848v1#page=5>) — For the specified memory matrix and a bounded shared linear parameter, a sharper OFUL-memory analysis replaces T^(3/4) by √T, with dimension and memory factors. The generalized-linear extension also attains square-root horizon scaling under its link-function and warm-up assumptions.
- **Hwang et al. · 1 Oct 2026** · [Theorem 1 and §2, pp. 3–4, p. 7](<https://arxiv.org/pdf/2610.00911v1#page=7>) — For stable controlled latent linear dynamics with bilinear rewards and the open-loop sequence benchmark, block optimism improves the expected-regret horizon dependence from T^(2/3) to √T, with stability and dimension factors.
- **Liu & Jia · 5 Oct 2026** · [Theorems 1–2, pp. 8–9 and Eq. (1), p. 4, p. 8](<https://arxiv.org/pdf/2610.05659v1#page=8>) — With a known bounded matrix-valued memory map, d-dimensional unknown linear reward parameter and conditionally sub-Gaussian noise, RSM-LinUCB attains a high-probability bound of order dRS(M+1)+σd√T up to logarithms. The matching lower bound ranges over admissible action sets. R and S bound the map and parameter norms. The result retains a full d factor in the statistical term.

The memory length can grow with the horizon, so joint parameter dependence is essential. Both learner and comparator start with empty history. Congestion results use a stationary history-policy comparator, a full preceding-history state and a different reward law. Their bound also contains a quadratic memory term. Parametric memory-bandit rates carry feature-dimension and model-norm parameters. Exact repeated-exposure optimality imposes a separate structural condition. This statistical question permits arbitrary computation and supplies the memory length.

## Source

Dhruv Malik, Yuanzhi Li, Aarti Singh · [Complete Policy Regret Bounds for Tallying Bandits](<https://proceedings.mlr.press/v178/malik22a/malik22a.pdf#page=13>) · COLT 2022 · Section 6, first open direction, with Theorems 1 and 2 (pp. 10–11), p. 13.

[Original formulation · April 2022 preprint, p. 13](<https://arxiv.org/pdf/2204.11174v1#page=13>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-503) · [All questions](../../../README.md)
