# Can average-reward TD diverge almost surely with a global clock?

FRL-112 · Revision 1 · Open question · Posed 7 May 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-112.html)

Optimization › Differential TD stability · Off-policy tabular prediction · Almost-sure unboundedness

A TD learner can shrink its step size by elapsed time or by visits to the current state. A model with the first schedule has unstable mean dynamics. Can its actual value estimates become unbounded on almost every run?

## Formulation

Use a finite average-reward MDP with bounded rewards. One trajectory follows a fixed behavior policy μ while the learner evaluates a fixed target policy π. Both induce irreducible, aperiodic chains, and μ covers the support of π. Let ρₜ=π(Aₜ|Sₜ)/μ(Aₜ|Sₜ) and δₜ=Rₜ₊₁−Jₜ+vₜ(Sₜ₊₁)−vₜ(Sₜ). At step t, add αₜρₜδₜ to vₜ(Sₜ) and add ηαₜρₜδₜ to Jₜ, for fixed positive η. Take αₜ=c(t+t₀)⁻ᵝ with c,t₀ positive and β in (1/2,1], so steps depend only on elapsed time. Start from a deterministic state and finite deterministic estimates. The differential value is defined up to a common additive constant. The same αₜ is used in both updates, and all other value coordinates stay fixed.

$$
\Pr\!\left[\limsup_{t\to\infty}\inf_{b\in\mathbb R}\|v_t-b\mathbf 1\|_2=\infty\right]=1
$$

Does there exist an MDP, a pair of policies, an η, a step schedule of the stated form and a deterministic initialization for which the displayed event has probability one? The power-law schedule and unboundedness modulo constants specify a version of the authors’ question.

## What the evidence establishes

- **Antrobius & Zhang · 3 Nov 2026** · [Example 4.5 and Figure 2, p. 9, p. 6](<https://arxiv.org/pdf/2605.06874v2#page=6>) — One instance has unstable limiting mean dynamics for an interval of η. At η=2ε, the global-clock simulation with step size 0.45/(10⁴+t+1)⁰·⁶ shows growing distance to the line of constant vectors.
- **Antrobius & Zhang · 3 Nov 2026** · [Theorems 4.3–4.4, p. 5](<https://arxiv.org/pdf/2605.06874v2#page=5>) — The positive-stability region of the mean-dynamics matrix can be characterized and can be disconnected as η changes.
- **Blaser et al. · May 2026** · [Corollaries 4.10 and 4.13, p. 7](<https://raw.githubusercontent.com/mlresearch/v300/main/assets/blaser26a/blaser26a.pdf#page=7>) — Global-clock differential TD converges almost surely for sufficiently small η under the stated conditions. Corollary 4.13 supplies a threshold when every entry of the target n-step transition matrix is positive. Antrobius and Zhang give step-size qualifications in Appendix C, p. 18.
- **Wan et al. · Jul 2021** · [Theorem 3, p. 6](<https://proceedings.mlr.press/v139/wan21a/wan21a.pdf#page=6>) — The proof of Theorem 3 uses visit-indexed steps under its coverage, visitation and step-size conditions. It gives almost-sure convergence for every fixed positive η.

Using visit counts as the clock, discounting future rewards or proving instability only for the mean equation changes the question.

## Source

David Antrobius, Shangtong Zhang · [On the Divergence of Differential Temporal Difference Learning without Local Clocks](<https://arxiv.org/pdf/2605.06874v2#page=10>) · NeurIPS 2026 camera-ready · arXiv 2605.06874v2 · Section 6, almost-sure divergence, p. 10.

[Original formulation · May 2026 preprint, p. 9](<https://arxiv.org/pdf/2605.06874v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-112) · [All questions](../../../README.md)
