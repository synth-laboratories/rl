# Can computationally efficient inference-time exploration extend beyond linear softmax policies, and can non-softmax training regularizers bypass the ETH barrier for proper alignment?

FRL-747 · Revision 1 · Open question · Adapted from the formulation of 10 Mar 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-747.html)

Exploration › Computationally efficient inference-time exploration · Sampling-oracle foundation-model RL with nonlinear policy classes · Reward-query complexity, inference compute and proper-alignment tractability

Under linear softmax policies, SpannerSampling achieves polynomial-time, coverage-independent reward queries via improper inference-time exploration, whereas proper training-time alignment is ETH-hard. Extending efficient inference-time exploration to nonlinear policy classes—or restoring tractable proper exploration via non-softmax regularizers—remains open.

## Formulation

Consider KL-regularized alignment with prompt distribution ρ, base model π_ref accessed through a weak sampling oracle (compute cost T_comp), reward r*(x, y) in [0, R_max] queried via a reward oracle (sample cost T_data), positive regularization β, and optimal policy π*_β(y | x) ∝ π_ref(y | x) exp(r*(x, y)/β) in policy class Π with base-model coverage C_cov(π*_β) = E_{x ~ ρ}[sup_y π*_β(y | x) / π_ref(y | x)].

$$
T_{\mathrm{data}}(\varepsilon,\delta)\le \mathrm{poly}\bigl(\mathrm{stat}(\Pi),H,\beta^{-1},\varepsilon^{-1}\bigr),\qquad T_{\mathrm{comp}}(\varepsilon,\delta)\le \mathrm{poly}\bigl(C_{\mathrm{cov}}(\pi^*_{\beta}),T_{\mathrm{data}}\bigr).
$$

First, does a polynomial-time inference-time exploration algorithm exist for realistic nonlinear or Transformer policy classes Π beyond linear softmax policies, attaining coverage-independent reward complexity T_data and poly(C_cov(π*_β), T_data) inference compute? Second, can alternative training-time regularizers or non-softmax policy parameterizations (such as χ²-tilting) bypass the Randomized ETH computational barrier for proper exploration?

## What the evidence establishes

- **Xie et al. · 31 May 2024** · [Section 3, Theorems 3.1–3.2, pp. 6–8, p. 6](<https://arxiv.org/pdf/2405.21046v1#page=6>) — Proves Exploratory Preference Optimization attains coverage-independent sample complexity for general function classes via the sequential extrapolation coefficient, relying on an optimistic proper-alignment oracle.
- **Huang et al. · 18 Feb 2025** · [Sections 3–4, Theorems 3.1 and 4.1, pp. 7–11, p. 7](<https://arxiv.org/pdf/2407.13399v3#page=7>) — Demonstrates statistical advantages of χ²-regularized policy parameterizations over KL-softmax tilting in offline alignment, motivating non-softmax regularizers for tractable online exploration.
- **Foster et al. · 13 Mar 2025** · [Theorems 3.1, 4.1 and 5.1, pp. 10–14, and Section 6, p. 14, p. 14](<https://arxiv.org/pdf/2503.07453v2#page=14>) — Establishes SpannerSampling and MTSS for linear softmax policies, proves Randomized ETH hardness of proper softmax alignment, and explicitly poses nonlinear inference-time exploration and non-softmax proper regularizers as open.
- **Chen et al. · 22 Oct 2025** · [Section 7.2, p. 15, p. 15](<https://arxiv.org/pdf/2510.15020v2#page=15>) — Develops coverage-profile theory linking pre-training to post-training while noting that fine-grained representation-aware and nonlinear active exploration remain open.

Statistically efficient algorithms relying on intractable optimistic proper-alignment oracles, linear-softmax-only spanner methods, or offline alignment guarantees that require full coverage without active exploration do not resolve either question.

## Source

Dylan J. Foster, Zakaria Mhammedi, Dhruv Rohatgi · [Is a Good Foundation Necessary for Efficient Reinforcement Learning? The Computational Role of the Base Model in Exploration](<https://arxiv.org/pdf/2503.07453v2#page=14>) · arXiv 2503.07453v2 · Section 6, p. 14, and Theorems 3.1, 4.1 and 5.1, pp. 10–14.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-747) · [All questions](../../../README.md)
