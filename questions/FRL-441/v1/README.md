# Which discounts and trace lengths make clipped trajectory products converge?

FRL-441 · Revision 1 · Open question · Posed 26 Jan 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-441.html)

Optimization › Eligibility traces · Finite off-policy evaluation · Asymptotic convergence

Off-policy eligibility traces can recover weight that was cut earlier by clipping the product of importance ratios rather than each individual ratio. For which settings does repeating this update reliably recover the target-policy values?

## Formulation

Take any finite discounted MDP with bounded rewards, discount γ in (0,1), fixed behavior μ with full action support and fixed target policy π. Write ρ_i=π(A_i|S_i)/μ(A_i|S_i), β_0=1 and β_t=λ^t min(1,∏_{i=1}^t ρ_i) for λ in [0,1]. Let δ_t(Q)=R_t+γ∑_a π(a|S_{t+1})Q(S_{t+1},a)−Q(S_t,A_t). Define the exact update M Q(s,a)=Q(s,a)+E_μ[∑_{t≥0} γ^t β_t δ_t(Q)|S_0=s,A_0=a]. Start from an arbitrary finite real action-value table Q_0 and repeatedly apply M. Both policies stay fixed and the same expected operator is applied each time. Q^π is the ordinary discounted target-policy value.

$$
\mathcal{M}_{\gamma,\lambda}^{k}Q_0\to Q^\pi\quad(k\to\infty)
$$

Characterize the pairs (γ,λ) for which the displayed limit holds for every finite MDP, pair of supported policies and initial table in this setting. The uniform parameter region is the editorial formulation of the authors’ open convergence-conditions question. An eigenvalue instability can refute such a guarantee. A one-step failure of sup-norm contraction by itself cannot.

## What the evidence establishes

- **Daley et al. · Jul 2023** · [Condition 5.1 and Theorem 5.2, p. 4](<https://proceedings.mlr.press/v202/daley23a/daley23a.pdf#page=4>) — When each trajectory weight is at most the previous weight times the latest importance ratio, the operator is contractive and converges to the target-policy value.
- **Daley et al. · Jul 2023** · [Proposition 5.6 and Counterexample 5.7 (Appendix C.1, p. 14), p. 6](<https://proceedings.mlr.press/v202/daley23a/daley23a.pdf#page=6>) — Clipping the entire ratio product violates Condition 5.1. Counterexample 5.7 reports an induced sup norm above one, which disproves universal one-step contraction but does not by itself establish divergence under repeated updates.
- **Daley & Amato · 23 Dec 2021** · [Theorem 1 (also p. 9, Truncated IS), p. 5](<https://arxiv.org/pdf/2112.12281v1#page=5>) — The 2021 manuscript claimed contraction for any clipped cumulative ratio. Its stronger contraction claim is contradicted by the same clipped-product setting in the later paper’s Counterexample 5.7. The earlier claim therefore cannot settle the convergence region.
- **Daley et al. · Aug 2024** · [Appendix B.3, Eq. (18) and concluding paragraph, p. 18](<https://rlj.cs.umass.edu/2024/papers/RLJ_RLC_2024_126.pdf#page=18>) — A later paper shows the generic recency condition is sufficient but unnecessary for convergence of trajectory-aware returns. It does not characterize the parameter region for clipped products.

Changing the target policy during control, using sampled rather than expected updates, or clipping the successive ratios instead of their whole product changes the problem.

## Source

Brett Daley, Martha White, Christopher Amato, Marlos C. Machado · [Trajectory-Aware Eligibility Traces for Off-Policy Reinforcement Learning](<https://proceedings.mlr.press/v202/daley23a/daley23a.pdf#page=6>) · ICML 2023, PMLR 202 · Section 5.3, discussion following Proposition 5.6, p. 6.

[Original formulation · January 2023 preprint, p. 8](<https://arxiv.org/pdf/2301.11321v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-441) · [All questions](../../../README.md)
