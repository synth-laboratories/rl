# Can bigger buffers and batches make fixed-step linear TD arbitrarily accurate?

FRL-480 · Revision 1 · Open question · Posed 16 Jun 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-480.html)

Learning theory › Temporal-difference learning · Linear on-policy TD with Markovian replay · Last-iterate root mean square error

A tabular temporal-difference learner can reduce its long-run prediction error by training on larger random batches from a larger replay buffer, even at a fixed learning rate. Can this also be guaranteed when the value function is represented by linear features?

## Formulation

Let (Sₖ) be a finite irreducible aperiodic Markov chain started in its stationary law, with bounded deterministic transition reward R(s,s′), discount γ in (0,1), and features φ(s) ∈ ℝᵈ of Euclidean norm at most one. Assume E[φ(S)φ(S)ᵀ] under the stationary law is positive definite. Let θ* be the unique solution of E[φ(S)(R(S,S′)+γφ(S′)ᵀθ*−φ(S)ᵀθ*)]=0, where (S,S′) is a stationary transition. Fix a deterministic initial θ₀ independent of the chain and replay randomness. Prefill the buffer with B consecutive transitions. At each subsequent step k, advance the chain once, replace the oldest transition by the new one, and draw L indices uniformly with replacement from the B entries. These indices use fresh independent randomness across iterations, independent of the environmental trajectory. With a constant step size α update θₖ₊₁=θₖ+(α/L)∑ⱼ φ(sⱼ)[R(sⱼ,s′ⱼ)+γφ(s′ⱼ)ᵀθₖ−φ(sⱼ)ᵀθₖ], using the L sampled entries simultaneously and no projection or iterate averaging.

$$
\bigl(\mathbb E\|\theta_k-\theta_*\|_2^2\bigr)^{1/2}\le C\bigl(q^k\|\theta_0-\theta_*\|_2+B^{-1/4}+L^{-1/4}\bigr).
$$

For every fixed admissible model and deterministic initial parameter, is there a positive step size threshold α₀ such that for every fixed α in (0,α₀] there are a positive C, q in (0,1) and positive integer thresholds B₀,L₀ for which the bound holds for all B≥B₀, L₀≤L≤B and k≥0? The threshold α₀ is independent of B,L. The constants C,q,B₀,L₀ may depend on the fixed model, initialization and step size and must be uniform in B,L,k. Lim and Lee explicitly ask to extend their tabular analysis to linear approximation. The displayed last-iterate root mean square bound is an editorial quantitative analogue of their Theorem 3.6(1), restricted to stationary on-policy data and formulated with arbitrary deterministic parameter initialization and a sufficiently small fixed gain chosen independently of buffer and batch sizes.

## What the evidence establishes

- **Srikant & Ying · Jun 2019** · [Theorem 7, equation (12), and Corollary 11, p. 12, p. 8](<https://proceedings.mlr.press/v99/srikant19a/srikant19a.pdf#page=8>) — Unprojected constant-step linear TD admits geometric mean-square convergence up to a remainder proportional to ατ, where τ is a mixing horizon for coefficient expectations. The theorem requires κ₁ατ+αγₘₐₓ≤0.05 and leaves the dependence on the replay process open.
- **Shashua et al. · Jul 2022** · [Theorems 2–3, Section 4, p. 7](<https://proceedings.mlr.press/v162/di-castro22a/di-castro22a.pdf#page=7>) — A rolling buffer has an augmented Markov representation that permits almost-sure critic and actor convergence under diminishing step-size and function-approximation assumptions in an average-reward setting.
- **Patil et al. · Apr 2023** · [Introduction, p. 2, and Theorem 1, equations (14)–(15), p. 5, p. 2](<https://proceedings.mlr.press/v206/patil23a/patil23a.pdf#page=2>) — Patil and coauthors identified analysis of linear TD with different replay strategies as future work before the Lim–Lee preprint. Their fixed-step tail-averaged linear TD theorem under independent observations has squared error with geometric initial decay and inverse-linear sampling error.
- **Huo et al. · 21 Aug 2023** · [Theorem 4.1, equations (4.2)–(4.4), p. 8](<https://arxiv.org/pdf/2210.00953v3#page=8>) — For Markov linear stochastic approximation, a sufficiently small product ατ_α ensures geometric Wasserstein convergence to a unique stationary law with variance of order ατ_α. This bound depends on the input mixing horizon and leaves uniform control at fixed gain under growing replay windows unresolved.
- **Lim & Lee · 15 Apr 2025** · [Theorem 3.6(1), equation (15), pp. 10–11, p. 10](<https://arxiv.org/pdf/2306.09746v2#page=10>) — For tabular on-policy TD, a stationary chain and bounded initial value table yield a squared last-iterate error bound with geometric decay and remainder terms of orders B⁻¹ᐟ², L⁻¹ᐟ², α/B and α/L at fixed model parameters. Its square root gives the displayed benchmark.
- **Nakul et al. · 4 Jan 2026** · [Section 5.2, Corollary 3 and Algorithm 1, p. 15](<https://arxiv.org/pdf/2601.01502v1#page=15>) — Multiscale replay gives finite-time projected Bellman solution guarantees for linear policy evaluation using deterministic spacing of active samples in a fixed buffer, epoch restarts and constrained iterates.

The target concerns simultaneous batch updates from a continuously refreshed FIFO buffer and the last parameter iterate. The gain is held fixed as both replay sizes increase. Fresh-observation, fixed-dataset, reverse-order, diminishing-step and averaged-iterate results address other procedures. The off-policy and Q-learning extensions named by Lim and Lee are separate.

## Source

Han-Dong Lim, Donghwan Lee · [Finite-Time Analysis of Temporal Difference Learning with Experience Replay](<https://arxiv.org/pdf/2306.09746v2#page=13>) · TMLR 2024, arXiv 2306.09746v2 · Section 4, Conclusion, final sentence, p. 13.

[Original formulation · June 2023 preprint, p. 25](<https://arxiv.org/pdf/2306.09746v1#page=25>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-480) · [All questions](../../../README.md)
