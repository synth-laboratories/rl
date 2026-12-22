# Can a learner handle slow hidden reward dynamics with only square-root stability cost?

FRL-408 · Revision 1 · Open question · Posed 16 Nov 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-408.html)

Partial observability › Hidden reward dynamics · Dynamical linear bandit · Expected regret

A decision may affect rewards for many subsequent rounds through an unobserved dynamical state. How much harder does learning become as those effects take longer to decay?

## Formulation

A dynamical linear bandit has hidden xₜ∈ℝⁿ and actions uₜ in a supplied nonempty compact subset U of ℝᵈ. A deterministic policy chooses uₜ using past inputs and outputs, sees yₜ=ωᵀxₜ+θᵀuₜ+ηₜ, then xₜ₊₁=Mxₜ+Buₜ+εₜ. The matrices, reward coefficients, state and n are unknown. Conditional on the full past and current action, the two noises are independent, centered and σ²-subgaussian in every unit direction. The state norm is almost surely bounded for all policies. The learner receives fixed upper bounds on the state, action, B, ω and θ norms and on the noise scale σ. It also receives C≥1 and ρ̄ in [0,1) with ‖Mʲ‖₂≤Cρ(M)ʲ for every integer j≥0 and ρ(M)≤ρ̄. Put h=θ+Bᵀ(I−M)⁻ᵀω and assume |hᵀu|≤1 for all u∈U. With J*=maxᵤ hᵀu, regret is R_T=TJ*−Σ_{t=1}^T yₜ over T rounds.

$$
\mathbb E R_T\le\widetilde O\left(\frac{d\sqrt T}{\sqrt{1-\bar\rho}}+\frac{1}{(1-\bar\rho)^2}\right)
$$

Can a learner given T and these bounds attain the displayed expected-regret rate uniformly in T, d, undisclosed hidden order n and ρ̄, with the other bounds held fixed? Only logarithmic factors in T, d and the reciprocal spectral gap may be suppressed. The source defines the learner’s policy to be deterministic and observation-based. The exponent one half is the quantitative target suggested by Remark 3.1, with the published transient allowance retained. The state cap follows Assumption 2.2. Holding all other constants fixed as d, n and ρ̄ vary is an editorial uniformity convention. The authors’ lower-bound construction has Gaussian state noise and dimension-dependent action and reward-vector norm bounds, making sharpness in this normalized class a separate question.

## What the evidence establishes

- **Mussi et al. · Jul 2023** · [Theorem 3.2, p. 5](<https://proceedings.mlr.press/v202/mussi23a/mussi23a.pdf#page=5>) — DynLin-UCB persists with a chosen action until approximately steady reward. The stated expected-regret upper bound has leading terms dσ√T/(1−ρ̄) and √(dT)/(1−ρ̄)^(3/2) up to logs, plus a transient of order (1−ρ(M))⁻².
- **Mussi et al. · Jul 2023** · [Theorem 2.2; proof, pp. 13–16; state-bound caveat, p. 3 n. 4, p. 4](<https://proceedings.mlr.press/v202/mussi23a/mussi23a.pdf#page=4>) — The authors state a lower bound of order d√(T/(1−ρ(M))) for sufficiently large T, even with state observation. The construction uses Gaussian state noise and norm bounds growing with dimension. It motivates the target exponent without establishing a lower bound in the fixed-cap class.
- **Hwang et al. · 1 Oct 2026** · [Theorem 1; model comparison, p. 3, p. 7](<https://arxiv.org/pdf/2610.00911v1#page=7>) — Block optimism gives expected square-root-time regret in a related hidden linear dynamical system with bilinear rewards and a finite-horizon open-loop comparator. Its stated stability and dimension factors are larger than the target here.
- **Liu & Jia · 5 Oct 2026** · [Theorem 1 and model on p. 4, with Theorem 2 on p. 9, p. 8](<https://arxiv.org/pdf/2610.05659v1#page=8>) — For linear bandits with a known bounded finite-memory map, the reported high-probability regret is Õ(dRS(M+1)+σd√T), with R and S norm bounds and M the known memory length. The memory dynamics are a supplied function of the last M actions.

Observing the hidden state, supplying the memory dynamics, or competing against a horizon-specific optimum changes the model or comparator.

## Source

Marco Mussi, Alberto Maria Metelli, Marcello Restelli · [Dynamical Linear Bandits](<https://proceedings.mlr.press/v202/mussi23a/mussi23a.pdf#page=6>) · ICML 2023 · Remark 3.1 following Theorem 3.2, p. 6.

[Original quantitative formulation · November 2022 preprint, p. 6](<https://arxiv.org/pdf/2211.08997v1#page=6>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-408) · [All questions](../../../README.md)
