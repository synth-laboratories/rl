# Can every fixed emphasis decay still permit unstable average-reward TD?

FRL-394 · Revision 1 · Conjecture · Posed Dec 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-394.html)

Learning theory › Temporal difference learning · Off-policy average reward · Population stability

Importance-weighted traces can stabilize temporal-difference prediction from another policy’s experience. He, Wan and Mahmood conjecture that each fixed trace decay admits a continuing-task instance with unstable mean dynamics.

## Formulation

Consider a finite average-reward MDP with deterministic rewards and a trajectory under behavior policy μ. Both μ and target policy π induce irreducible chains, and μ covers π. Let Φ be a full-column-rank state-feature matrix excluding the constant vector from its column space. Write ρₜ=π(Aₜ|Sₜ)/μ(Aₜ|Sₜ), δₜ=Rₜ₊₁−j+φ(Sₜ₊₁)ᵀθ−φ(Sₜ)ᵀθ and Fₜ₊₁=1+βρₜFₜ with F₀=1. Update u=(j,θ) by αρₜFₜδₜ(η,φ(Sₜ)ᵀ)ᵀ for positive gains α and η. Initialize the state chain in its behavior stationary law. Define the limiting mean drift hᵦ(u)=limₜ Eμ[ρₜFₜδₜ(η,φ(Sₜ)ᵀ)ᵀ] with u held fixed, and write it as bᵦ−Bᵦu.

$$
\forall\beta\in(0,1)\;\exists\,(\mathcal M,\pi,\mu,\Phi),\,\eta>0:\;\min_{z\in\sigma(B_\beta)}\operatorname{Re}z\leq0
$$

For every fixed β strictly between zero and one, is there an admissible MDP, policy pair, feature matrix and relative reward-rate gain η for which the limiting mean-update matrix has an eigenvalue with nonpositive real part? The existential choice of gain specifies one reading of the authors’ conjecture, and stationary behavior initialization specifies the mean drift. Stability here refers to that matrix. The sampled recursion requires a separate convergence analysis.

## What the evidence establishes

- **Hallak et al. · Feb 2016** · [Theorem 1, p. 3](<https://cdn.aaai.org/ojs/10227/10227-13-13755-1-2-20201228.pdf#page=3>) — For discounted one-step generalized emphatic TD, the projected Bellman operator is a contraction when β exceeds γ²(1−κ), where κ measures the discrepancy between behavior and emphatic state weights.
- **He et al. · Dec 2022** · [Section 4, “Average emphatic TD”, Proposition 2 (Informal), p. 6](<https://openreview.net/references/pdf?id=xY8QI5Gtx#page=6>) — The authors’ derivation identifies the normalized average trace’s limiting mean-update matrix with on-policy differential TD and argues for stability. They leave convergence of the sampled recursion for future work.
- **He et al. · Aug 2023** · [Theorem 3.2, p. 5](<https://proceedings.mlr.press/v216/he23a/he23a.pdf#page=5>) — For discounted TD, a class of time-varying normalized traces produces the on-policy mean update if the limiting conditional trace and eligibility means exist.
- **Chen et al. · 14 Sept 2026** · [Section 2.7, Equations (2) and (6), p. 6](<https://arxiv.org/pdf/2609.19170v1#page=6>) — A 2026 preprint gives a discounted two-state example where the emphatic mean map contracts but the constant-step sampled error grows almost surely. It addresses sample-path instability with a fixed discount.

The conjecture concerns the exact fixed-decay differential emphatic update in Equation (6), with a simultaneously estimated reward rate. Changing the objective to discounted prediction or replacing the trace or recursion gives a distinct problem.

## Source

Jiamin He, Yi Wan, A. Rupam Mahmood · [The Emphatic Approach to Average-Reward Policy Evaluation](<https://openreview.net/references/pdf?id=xY8QI5Gtx#page=7>) · NeurIPS 2022 Deep RL Workshop, earlier anonymous submission version · Section 4, AETD as an extension of generalized ETD, following Eq. (6), p. 7.

[OpenReview anonymous workshop submission, p. 7](<https://openreview.net/references/pdf?id=xY8QI5Gtx#page=7>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-394) · [All questions](../../../README.md)
