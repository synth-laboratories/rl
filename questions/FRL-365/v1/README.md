# Can ordinary Gaussian-process UCB match minimax regret under noise?

FRL-365 · Revision 1 · Open question · Posed Aug 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-365.html)

Exploration › Kernel bandits · Noisy Matérn RKHS · Cumulative regret

For a smooth landscape, many algorithms have optimal worst-case exploration rates. Does the simple policy that always maximizes one global upper confidence bound have the same guarantee?

## Formulation

The action set is [0,1]^d. An unknown deterministic reward function f belongs to the radius-B reproducing kernel Hilbert space (RKHS) ball of a known Matérn kernel k with smoothness ν above 1/2 and fixed positive length scale. Each query x_t returns f(x_t) plus independent centered Gaussian noise of known positive variance. Using all observed (action, reward) pairs, compute the posterior mean μ and standard deviation s of a zero-mean GP surrogate with kernel k and positive scalar ridge regularization ρ_t. The learner selects a maximizer on the full cube of μ(x)+sqrt(β_t)s(x) with one positive scalar β_t. Both scalars may depend on past data, the horizon T and the requested failure level δ. Let R_T be cumulative regret relative to the maximum of f.

$$
\Pr_f\{R_T\le C T^{(\nu+d)/(2\nu+d)}\log^q(T/\delta)\}\ge 1-\delta
$$

Can one tuning rule obtain this bound for every fixed d≥1 and ν above 1/2, every f in the RKHS ball, T≥2 and δ in (0,1), with C and q depending only on fixed kernel, dimension, radius and noise parameters? Ties use a fixed measurable rule. Gaussian noise and the Matérn family specialize the 2021 question. Predictable scalar tuning and the absence of a mandatory uniform confidence event follow the later formulation. The exponent is the minimax benchmark across all policies.

## What the evidence establishes

- **Whitehouse et al. · Dec 2023** · [Theorem 2 (p. 7) and Corollary 2, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2023/file/6ec2be0bb10be9a0e5db4cc2a921f301-Paper-Conference.pdf#page=8>) — A regularization-aware analysis proves a global UCB high-probability regret exponent (ν+2d)/(2ν+2d), sublinear for general Matérn smoothness ν above 1/2 in the stated regime.
- **Wang & Zhang · 20 May 2026** · [Theorem 1 and Assumptions 1–2 on p. 5, p. 6](<https://arxiv.org/pdf/2312.01386v2#page=6>) — For nondecreasing polynomial-logarithmic schedules satisfying Assumption 1 and a simultaneous uniform confidence condition, a hard instance gives expected regret at least of order T^((ν+d)/(2ν+d))(ρ_Tβ_T)^(ν/(2ν+d)). Polynomial growth of this product precludes minimax optimality in that regime.
- **Takeno et al. · 20 Oct 2026** · [Theorem 4.1, p. 10](<https://arxiv.org/pdf/2610.28136v1#page=10>) — Under Gaussian noise, a modified UCB-style algorithm with independent thinned data and phased elimination attains the minimax exponent up to logarithms on finite action sets. The discussion extends the bound to suitable continuous domains via discretization.
- **Xu · 15 Nov 2026** · [Section 6.5, discussion of Theorem 6.3, p. 27](<https://arxiv.org/pdf/2606.11171v11#page=27>) — Two globally calibrated GP-UCB rules have a polynomial minimax gap for a fixed, spatially inhomogeneous kernel on a countable compact domain. The author explicitly leaves Matérn kernels and more flexible tuning unresolved.

A sampled Gaussian-process reward model, noiseless observations, or phased elimination with independently constructed confidence intervals changes the problem.

## Source

Sattar Vakili, Jonathan Scarlett, Tara Javidi · [Open Problem: Tight Online Confidence Intervals for RKHS Elements](<https://proceedings.mlr.press/v134/vakili21a/vakili21a.pdf#page=4>) · COLT 2021 · Section 4, final paragraph, p. 4.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-365) · [All questions](../../../README.md)
