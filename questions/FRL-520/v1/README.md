# Can paid-feedback bandits learn logarithmically without a rare-context penalty?

FRL-520 · Revision 1 · Open question · Adapted from the formulation of 8 Sept 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-520.html)

Exploration › Contextual bandits · Per-arm paid observations · Cost-inclusive expected regret

A learner can pay to inspect the loss of any arm it chooses to query. Can it spend enough to remain effective when losses change, then learn at a logarithmic cost when the losses are stable, even if some contexts are very rare?

## Formulation

At each of T rounds a context Xₜ in ℝᵈ is drawn independently from a known finite-support law D, with positive definite second-moment matrix Σ. Arm a has conditional mean loss ℓₜ(x,a)=⟨x,θₜ,ₐ⟩ in [−1,1]. The learner sees the context, plays an arm Aₜ and chooses a query set Oₜ among the K arms. It pays known cost c per queried arm, where c is fixed and positive. Only queried feedback is visible and is bounded in [−1,1]. For each arm its observation is unbiased conditional on that arm being queried, the past and the current context. At each context x the comparator uses an arm minimizing the sum of its mean losses at x over all T rounds and pays zero query costs. R_T is the expected cumulative excess loss plus query costs. Loss vectors are either fixed with a unique optimal arm at each context and minimum gap Δ positive, or are chosen in advance by an oblivious adversary. The learner knows T. It does not know the regime, loss vectors or Δ. Write B for the maximum of |xᵀΣ⁻¹y| over support points x,y.

$$
R_T^{\rm stoch}=O(\log(2T)),\qquad R_T^{\rm adv}=\widetilde O(T^{2/3})
$$

Can one rule in the source’s follow-the-regularized-leader template with exact importance weighting achieve both rates? It should use predictable arm- and context-dependent query probabilities and balance estimation stability, the regularization penalty and the price of feedback. Fix c, upper bounds on K, d and B, and a positive lower bound on Δ for the stochastic instances. Require the stochastic constant and any initialization costs to be uniform over such laws, independently of support size and minimum context mass. Dependence through the covariance quantity B is allowed. Allow a polynomial number of exact real arithmetic operations and comparisons per round in the model dimensions and the support size. These uniformity, fixed-cost and computational conventions make the authors’ local matching objective explicit.

## What the evidence establishes

- **Tsuchiya & Ito · 16 Feb 2025** · [Appendix G, Corollary 17, p. 29](<https://arxiv.org/pdf/2405.20028v2#page=29>) — For noncontextual bandits with paid observations, one algorithm attains logarithmic stochastic regret and the two-thirds adversarial horizon exponent. Context-dependent querying changes the covariance used to estimate losses.
- **Baudry et al. · 8 Sept 2026** · [Theorem 4.1, p. 9](<https://arxiv.org/pdf/2510.07424v3#page=9>) — Aggregate matching gives both horizon rates. Its stochastic analysis incurs explicit inverse powers of the smallest context mass.
- **Baudry et al. · 8 Sept 2026** · [Theorem 4.2 with the comparison in Section 5.1 on pp. 14–15, p. 11](<https://arxiv.org/pdf/2510.07424v3#page=11>) — The local observation rule uses an entropy-based update and avoids inverse minimum-context-mass dependence. Its stochastic bound has additional logarithms in the horizon.
- **Baudry et al. · 8 Sept 2026** · [Appendix C, Lemma C.11, p. 39](<https://arxiv.org/pdf/2510.07424v3#page=39>) — On a deterministic two-arm full-information instance with zero observation price, the current local update can suffer polynomial stochastic regret if its Tsallis exponent is fixed strictly below one. The question asks for an improved rule at positive price.

Every arm is eligible for paid feedback, even when another arm is played. The price enters the regret directly, and the learner can make several queries in one round.

## Source

Dorian Baudry, Nathan Boyer, Patrick Rebeschini · [Linear contextual bandits with paid observations](<https://arxiv.org/pdf/2510.07424v3#page=16>) · arXiv 2510.07424v3 · Section 5.3, Closing the stochastic gap, p. 16.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-520) · [All questions](../../../README.md)
