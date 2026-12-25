# Is there a formal algorithmic separation between incremental policy-cover exploration (PC-PG) and Bellman-backup methods under local transfer-error misspecification?

FRL-781 · Revision 1 · Conjecture · Adapted from the formulation of 16 Jul 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-781.html)

Exploration › Algorithmic separation of policy-cover exploration under local transfer error · Partially well-specified MDPs with small transfer error ε_bias and Θ(1) global misspecification · Formal lower bound separating Bellman-backup exploration from incremental policy covers

Incremental policy-cover exploration (PC-PG) achieves polynomial sample complexity and suboptimality O(√(A ε_bias)/(1 − γ)) governed solely by average-case transfer error along the comparator policy π*, even when global ℓ_∞ linear misspecification is Θ(1). Agarwal, Henaff, Kakade, and Sun conjectured that this robustness is fundamentally algorithmic—separating incremental policy-cover methods from Bellman-backup and global-optimism value algorithms.

## Formulation

Consider an episodic or discounted MDP with feature map φ : S × A → ℝ^d (or RKHS with maximum information gain I_N(1)) that is locally well-specified along the visitation distribution d^{π*} of a comparator π* yet arbitrarily misspecified off-support (‖ε_misspec‖_∞ = Θ(1), global linear dimension Ω(2^H), as in the Section 4.4 binary tree). Under bounded average-case transfer error ε_bias from cover distribution ρ_cov^n to d*(s, a) = d^{π*}(s) ∘ Unif_A(a), PC-PG uses poly((1 − γ)^(−1), log A, ε^(−1), I_N(1), W, ln(1/δ)) samples to achieve V^{π*}(s_0) − V^π(s_0) ≤ ε + √(2 A ε_bias)/(1 − γ).

$$
V^{\pi^*}(s_0)-V^{\pi}(s_0)\le\varepsilon+\frac{\sqrt{2A\,\varepsilon_{\mathrm{bias}}}}{1-\gamma}\quad\text{for PC-PG}\quad\text{vs.}\quad\Omega(2^H)\text{ or }\Omega(\|\varepsilon_{\mathrm{misspec}}\|_\infty)\text{ for Bellman backups.}
$$

Prove or refute the conjecture that Bellman-backup and optimistic value-iteration methods (such as LSVI-UCB, Q-learning, or global-optimism fitted value algorithms) incur Ω(2^H) sample complexity or Ω(‖ε_misspec‖_∞) suboptimality on partially well-specified MDPs where incremental policy-cover exploration succeeds under small local transfer error ε_bias—and characterize the exact algorithm class achieving transfer-error robustness.

## What the evidence establishes

- **Agarwal et al. · 13 Aug 2020** · [Theorems 4.2–4.3 and Sections 4.2 and 4.4, pp. 13–17, p. 14](<https://arxiv.org/pdf/2007.08459v2#page=14>) — Proves the first average-case transfer-error agnostic guarantee for incremental policy-cover exploration and explicitly conjectures an algorithmic separation from Bellman-backup methods via the Section 4.4 binary-tree construction.
- **Lattimore et al. · Jul 2020** · [Section 4 and Corollary 3.3, pp. 3–7, p. 3](<https://proceedings.mlr.press/v119/lattimore20a/lattimore20a.pdf#page=3>) — Proves universal exponential sample-complexity lower bounds under global ℓ_∞ linear misspecification Ω(1/√d), which apply to all algorithms rather than separating Bellman backups from policy covers under local transfer error.
- **Mhammedi et al. · Jul 2023** · [Theorem 3.2, p. 6, p. 6](<https://proceedings.mlr.press/v202/mhammedi23a/mhammedi23a.pdf#page=6>) — Demonstrates that non-optimistic policy-cover construction avoids global-optimism failure modes in Block MDPs without establishing a formal separation lower bound against Bellman-backup algorithms.

Global ℓ_∞ misspecification lower bounds affecting all algorithms equally, informal delusional-bias examples without sample-complexity lower bounds against general Bellman-backup algorithms, or positive guarantees requiring global Bellman completeness do not settle the algorithmic separation conjecture.

## Source

Alekh Agarwal, Mikael Henaff, Sham Kakade, Wen Sun · [PC-PG: Policy Cover Directed Exploration for Provable Policy Gradient Learning](<https://arxiv.org/pdf/2007.08459v2#page=14>) · NeurIPS 2020 · arXiv 2007.08459v2 · Sections 4.2–4.4, Theorems 4.2–4.3 and Conjecture, pp. 13–17, p. 14.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-781) · [All questions](../../../README.md)
