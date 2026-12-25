# What is the exact first-order query complexity of non-log-concave sampling in relative Fisher information, and can any sampler break the d^(1/2) dimension barrier?

FRL-696 · Revision 1 · Open question · Adapted from the formulation of 15 May 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-696.html)

Markov chains › Non-log-concave sampling · L-smooth potentials with first-order oracle · Relative Fisher information query complexity

Proximal sampling with approximate restricted Gaussian oracles lowered non-log-concave relative Fisher information sampling from O(L^2 d^2 / ε^2) to inherit the Õ(d^(1/2)) high-accuracy log-concave scaling, with a converse reduction linking both frontiers. The exact minimax dimension exponent and unconditional polynomial-in-d query lower bounds remain open.

## Formulation

Let π ∝ exp(−V) be a target probability density on ℝ^d whose potential V is L-gradient-Lipschitz (possibly non-convex), initialized at μ_0 with initial KL divergence KL(μ_0 ‖ π) ≤ Δ_KL. A randomized first-order sampler queries an oracle returning (V(x), ∇V(x)) to draw a sample X ~ μ with ε^2-relative Fisher information FI(μ ‖ π) = E_μ[‖∇ log(dμ/dπ)‖_2^2] ≤ ε^2, the squared Wasserstein-2 gradient norm of KL(· ‖ π).

$$
\mathrm{FI}(\mu\|\pi):=\mathbb{E}_{\mu}\!\left[\left\|\nabla\log\frac{\mathrm{d}\mu}{\mathrm{d}\pi}\right\|_2^2\right]\le \varepsilon^2,\quad N^*(d,L,\Delta,\varepsilon)=\Theta\bigl(d^{\alpha^*}\mathrm{poly}(L,\Delta,1/\varepsilon)\bigr).
$$

What is the exact minimax first-order query complexity N*(d, L, Δ_KL, ε) for achieving FI(μ ‖ π) ≤ ε^2 on arbitrary L-smooth non-log-concave potentials? Specifically, can any sampler beat d^(1/2) dimension scaling—which by Chewi and Wibisono's converse reduction would simultaneously break the Õ(d^(1/2)) frontier for high-accuracy strongly log-concave sampling—or is an Ω(d^{α*}) lower bound with α* strictly above 0 unavoidable?

## What the evidence establishes

- **Balasubramanian et al. · 10 Feb 2022** · [Section 4, Theorems 2–3, p. 5, and Section 7, p. 10, p. 10](<https://arxiv.org/pdf/2202.05214v1#page=10>) — Initiates non-log-concave first-order stationarity theory in relative Fisher information, proving O(L^2 d^2 / ε^2) query complexity for averaged Langevin Monte Carlo and posing sharper complexity bounds as open.
- **Altschuler & Chewi · 20 Feb 2023** · [Section 1, Theorem 1.1, p. 5, and Open Question, p. 6, p. 5](<https://arxiv.org/pdf/2302.10249v1#page=5>) — Establishes Õ(d^(1/2)) high-accuracy Rényi mixing for strongly log-concave sampling via algorithmic warm starts (underdamped LMC plus MALA), setting the log-concave benchmark inherited by proximal sampling.
- **Chewi & Wibisono · 15 May 2026** · [Theorems 2–3, pp. 11–12, and Section 5, p. 15, p. 15](<https://arxiv.org/pdf/2605.15859v1#page=15>) — Uses the proximal sampler with approximate RGOs to transfer Õ(d^(1/2)) log-concave scaling to non-log-concave Fisher-information sampling, proves a converse reduction, and highlights polynomial-in-d lower bounds as open.

Bounds requiring global isoperimetry (log-Sobolev or Poincaré inequalities), exact restricted Gaussian oracles, or dimension-free query lower bounds with no polynomial dependence on d do not settle the minimax exponent α*.

## Source

Sinho Chewi, Andre Wibisono · [Complexity of Non-Log-Concave Sampling in Fisher Information](<https://arxiv.org/pdf/2605.15859v1#page=15>) · arXiv 2605.15859v1 · Section 1, pp. 5–6, Theorems 2–3, pp. 11–12, and Section 5, p. 15.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-696) · [All questions](../../../README.md)
