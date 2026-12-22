# Is the excess cost bound for robust linear control sharp?

FRL-485 · Revision 1 · Conjecture · Posed 17 Feb 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-485.html)

Learning theory › Domain randomization · Linear quadratic control with Gaussian identification data · Instance-dependent high-probability excess cost

A controller can be synthesized to perform well in the worst plausible model of a system estimated from experimental data. How large can the resulting controller’s excess cost on the actual system be once the model uncertainty becomes small?

## Formulation

Let the unknown discrete-time system be Xₜ₊₁=AXₜ+BUₜ+Wₜ, with positive state and input dimensions dₓ and dᵤ and independent process noise Wₜ∼N(0,I). All entries of A and B are unknown, with column-stacked parameter θ=vec[A B] of dimension dθ=dₓ(dₓ+dᵤ). The true parameter θ* is stabilizable and the known quadratic penalties satisfy Q⪰I and R=I. Observe N independent reset experiments, each with X₁=0 and T recorded transitions for a fixed T≥2. The exploratory inputs Uₜ∼N(0,Σᵤ) have positive definite covariance and are independent across steps and experiments and of all process noise. Estimate θ by least squares θ̂ as in Eq. (5). For Zₜ=(Xₜ,Uₜ) stacked as a column, let F̂ₙ be the empirical Fisher matrix formed by summing (Zₜⁿ(Zₜⁿ)ᵀ⊗I) over all N experiments and T times and dividing by N, as in Eq. (7) and F=E[F̂ₙ] its positive definite expectation from Eq. (6). Let C(K,θ) be the limsup of expected average quadratic cost under static feedback Uₜ=KXₜ, using cost +∞ if the closed loop is unstable. For stabilizable θ let K(θ) be its optimal LQR gain. Let H be the Hessian at v=θ* of the function v↦C(K(v),θ*). With δ=1/4 put Gₙ={θ | (θ−θ̂)ᵀ(NF̂ₙ)(θ−θ̂)≤16(dθ+log(2/δ))}. Let Dₙ be the event that F̂ₙ is invertible, Gₙ admits a common stabilizing static gain, and the minimum over gains K of sup over θ∈Gₙ of [C(K,θ)−C(K(θ),θ)] is finite and attained. On Dₙ select a measurable exact minimizer Kₙ using the data. Else set Kₙ=0. Define Eₙ=C(Kₙ,θ*)−C(K(θ*),θ*).

$$
\liminf_{N\to\infty}\Pr\!\left(D_N\cap\{N E_N\ge c\,d_\theta\|HF^{-1}\|_{\rm op}\}\right)\ge c
$$

Does there exist a universal c in (0,1) and a sequence of fixed system instances with tr(HF⁻¹) positive and dθ∥HF⁻¹∥op/tr(HF⁻¹) tending to infinity, such that on each instance the displayed inequality holds for every sequence of measurable exact-minimizer rules? Each instance must admit such rules and measurable Dₙ with Pr(Dₙ) tending to one. Its plant, costs, exploration covariance and T are fixed as N tends to infinity. The matrix norm is the Euclidean operator norm on the literal product HF⁻¹ in the authors’ statement. The confidence level, probability lower bound, minimizer and failure conventions, instance-family condition and order of limits are editorial specifications of their conjecture about tightness of the leading term. The family condition separates the two leading expressions in their Table 1 and can reflect conditioning as well as dimension.

## What the evidence establishes

- **Dean et al. · 13 Dec 2018** · [Corollary 4.3 (with Theorem 4.1, p. 19), p. 20](<https://arxiv.org/pdf/1710.01688v3#page=20>) — A different robust synthesis method based on system-level synthesis gives a high-probability relative excess-cost bound of order N⁻¹ᐟ² for independent identification experiments.
- **Wagenmaker et al. · Jul 2021** · [Theorem 2.1, p. 5](<https://proceedings.mlr.press/v139/wagenmaker21a/wagenmaker21a.pdf#page=5>) — For sufficiently regular exploration and a stable true system, certainty-equivalent decision synthesis attains the local minimax task-dependent leading statistical rate, up to the stated logarithmic factor and lower-order terms.
- **Fujinami et al. · 17 Feb 2025** · [Theorem 1 and Table 1 (p. 5), p. 7](<https://arxiv.org/pdf/2502.12310v1#page=7>) — Uniform domain randomization over the least-squares confidence ellipsoid has a reported trace term of order tr(HF⁻¹)/N in the authors’ bound, together with an operator-norm deviation term proportional to ∥HF⁻¹∥op log(2/δ)/N and an N⁻³ᐟ² remainder. The table lists the trace leading expression.
- **Fujinami et al. · 17 Feb 2025** · [Theorem 3 (pp. 8–9), p. 8](<https://arxiv.org/pdf/2502.12310v1#page=8>) — Under the stated robust stabilizability and burn-in conditions, the authors bound the true-system excess cost by 64(dθ+log(2/δ))∥HF⁻¹∥op/N plus a system-dependent remainder of order N⁻³ᐟ². They explicitly conjecture tightness of this leading term.
- **Fujinami et al. · 17 Feb 2025** · [Appendix D, Theorem 4, and Appendix E, Theorem 5 (p. 26), p. 24](<https://arxiv.org/pdf/2502.12310v1#page=24>) — The local minimax expected lower bound has a trace scale under its stability, neighborhood and sample-size assumptions. The certainty-equivalent upper bound contains a trace term, an operator-norm deviation term proportional to ∥HF⁻¹∥op log(2/δ)/N and a lower-order remainder. These are benchmarks for synthesis from the experimental data.
- **Fujinami et al. · 31 Mar 2025** · [Theorem V.1 (with Theorems III.1, IV.1), p. 6](<https://arxiv.org/pdf/2503.24371v1#page=6>) — The authors later analyze optimization over sampled simulated systems, with a finite-scenario population-cost guarantee under a small-heterogeneity condition. This concerns a sample-average synthesis objective and its approximation error.

Performance is evaluated on the fixed true plant, with the excess-cost exceedance event restricted to samples on which exact worst-excess synthesis succeeds. Simulated-system counts, worst-case objective values over the empirical ellipsoid and online adaptive regret are different metrics. The family condition compares the authors’ leading expressions. The full confidence bounds for nominal and domain-randomized synthesis also contain deviation terms. The question fixes a single order of limits for the asymptotic conjecture.

## Source

Tesshu Fujinami, Bruce D. Lee, Nikolai Matni, George J. Pappas · [Domain Randomization is Sample Efficient for Linear Quadratic Control](<https://arxiv.org/pdf/2502.12310v1#page=9>) · arXiv 2502.12310v1 · Section 3.2, paragraph following Theorem 3, and Section 5, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-485) · [All questions](../../../README.md)
