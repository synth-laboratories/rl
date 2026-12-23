# Can local queries recover the full-information rate as prices fall?

FRL-538 · Revision 1 · Open question · Adapted from the formulation of 8 Sept 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-538.html)

Exploration › Online learning · Linear contextual bandits with paid observations · Expected cost-inclusive contextual regret

Cheap observations bring a paid contextual bandit close to full information. Can the learner get the benefit of that extra information while keeping query decisions sensitive to each arm and context?

## Formulation

In each of T ≥ 3 rounds, draw Xₜ independently from a supplied finite-support distribution on ℝᵈ with positive definite second-moment matrix Σ. There are 2 ≤ K ≤ T arms, and the conditional mean loss of arm a is ⟨Xₜ,θₜ,ₐ⟩ in [−1,1]. After seeing Xₜ the learner plays an arm and may independently query any subset of arms at known price c ≥ 0 per query. Only queried arms deliver observations in [−1,1], with conditional mean equal to the current loss given the history, context and that arm being queried. The comparator at each x minimizes Σₜ ⟨x,θₜ,ₐ⟩ over arms, summing over all T rounds. Regret is expected excess loss against that fixed rule at the realized contexts, plus expected query cost. Let B be max |xᵀΣ⁻¹y| over support points. The environment either fixes the loss-parameter sequence before play or uses a single fixed parameter for each arm with a unique best arm at every context and positive minimum gap Δ. The learner knows the horizon and context law. The learner must use the same rule in both regimes without being given the regime or Δ. Use the Tsallis follow-the-regularized-leader policy qₜ at exponent α=1−1/log T on cumulative estimated losses, with a single predictable positive inverse learning rate per round. Use exact expectations under the context law. The estimate for arm a is zero without a query. Otherwise it is its observation times Mₜ,ₐ⁻¹Xₜ, where Mₜ,ₐ is the conditional expectation of XXᵀ times the query probability for that arm given X and the past, averaged over a fresh context. Require each Mₜ,ₐ to be invertible.

$$
R_T^{\rm adv}\le\widetilde O\!\left((cKd)^{1/3}T^{2/3}+\sqrt{(d+cKB)T}+B\right).
$$

Can one rule achieve the displayed adversarial bound together with stochastic regret Õ(K(d+cB)/min{Δ,1}+cKd/min{Δ,1}²+B)? Allow only logarithmic factors in T, K and d, uniformly over prices and context laws subject to B. For a positive price, set z equal to qₜ(a|x) raised to the power 2−α. For a single most probable arm, breaking ties by index, replace q by min(q,1−q) before taking that power. Query each arm independently given history and context with probability min{1,uₜz+vₜ}, using nonnegative predictable scalars uₜ and vₜ shared across contexts and arms. At zero price query every arm. The scalars and the entire learning-rate schedule may adapt to the past and known inputs.

## What the evidence establishes

- **Baudry et al. · 8 Sept 2026** · [Theorem 4.1 and Theorem B.1 in Appendix B, p. 9](<https://arxiv.org/pdf/2510.07424v3#page=9>) — The aggregate exact-importance-weighted method has the desired price dependence in its leading adversarial terms. Its queries use a common rate and its stochastic bound depends explicitly on the least context mass.
- **Baudry et al. · 8 Sept 2026** · [Theorem 4.2, Remark C.4 and Section 5.1 on p. 14, p. 11](<https://arxiv.org/pdf/2510.07424v3#page=11>) — The local cumulative-entropy method removes inverse context mass from its stochastic bound. Its unified adversarial tuning pays an extra square-root K in the term that remains as c approaches zero. At c=0 a separate tuning removes that factor.
- **Gong & Zhang · Jul 2026** · [Theorem 2.1 and Section 2.1, p. 3, p. 4](<https://raw.githubusercontent.com/mlresearch/v306/main/assets/gong26i/gong26i.pdf#page=4>) — An adversarial algorithm with a supplied finite class competes with that policy class and adapts to the query costs. Its complexity uses the log of the policy-class size and it gives no corresponding local-FTRL stochastic guarantee.
- **Tsuchiya & Ito · 16 Feb 2025** · [Appendix G, Corollary 17, p. 29](<https://arxiv.org/pdf/2405.20028v2#page=29>) — Exact paid-query algorithms can simultaneously attain logarithmic stochastic regret and the two-thirds adversarial horizon exponent without contexts.

The authors ask for a smoother transition to the full-information rate. This version fixes a class of local queries and requires the stochastic guarantee at the same time. The learner sees the played loss only if it pays for that observation or the price is zero.

## Source

Dorian Baudry, Nathan Boyer, Patrick Rebeschini · [Linear contextual bandits with paid observations](<https://arxiv.org/pdf/2510.07424v3#page=14>) · arXiv 2510.07424v3 · Section 5.1, Adversarial regime, p. 14.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-538) · [All questions](../../../README.md)
