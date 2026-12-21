# Can a policy-gradient diffusion keep a larger step without paying more regret?

FRL-218 · Revision 1 · Open question · Posed 10 Mar 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-218.html)

Optimization › Stochastic policy gradient · Bandit diffusion · Expected cumulative regret

The current bound for a continuous-time policy gradient model requires a smaller learning rate when training lasts longer. Can the rate depend on the reward gap alone while preserving the same regret guarantee?

## Formulation

Take a continuous-time bandit with k≥2 arms, means in [0,1], ordered from largest to smallest with μ₁ alone at the top and noise variances 0≤σₐ²≤1. Start the logit vector θ at zero and write π for its current softmax. A vector reward signal X has incremental mean diag(π)μ dt. Its noise increment in coordinate a is σₐ√πₐ dBₐ, with independent standard Brownian motions Bₐ. Set dθ=η(I−π1ᵀ)dX, where I is the identity matrix and 1 is the all-ones vector. Keep η positive and fixed during each run. Put Δ=μ₁−μ₂. At any time n≥max(3,k), cumulative regret Regₙ integrates μ₁−⟨π,μ⟩ over [0,n]. Its expectation is over the Brownian motions.

$$
0<\eta\le c\Delta^2\quad\Longrightarrow\quad \mathbb E[\operatorname{Reg}_n]\le  Ck\log(k)\log(n)/\eta
$$

Lattimore’s bound uses the same right-hand side when η≤Δ²/(8 log(2n²)). Do universal constants c and C, both positive, give the displayed bound for all admissible instances, training times and steps? The allowed step threshold uses the true gap and is independent of both duration and arm count.

## What the evidence establishes

- **Lattimore · 10 Mar 2026** · [Theorem 6, p. 5](<https://arxiv.org/pdf/2603.10219v1#page=5>) — The diffusion has the stated regret order when the learning rate shrinks inversely with the logarithm of the training time.
- **Jia & Ouyang · 31 Jul 2026** · [Theorem 1, p. 6](<https://arxiv.org/pdf/2607.29593v1#page=6>) — For the same diffusion at unit variances, the time-independent threshold is 2Δ/k. The logarithmic regret bound also has an additive term that depends on the gaps, step and number of arms.
- **Lattimore · 10 Mar 2026** · [Theorem 10, p. 7](<https://arxiv.org/pdf/2603.10219v1#page=7>) — For k at least a constant times log(n/Δ), a step between a large constant times Δ² and a small constant times 1/k can incur regret of order nΔ in a family with two noisy arms.
- **Lattimore · 10 Mar 2026** · [Proposition 4, p. 4](<https://arxiv.org/pdf/2603.10219v1#page=4>) — The two-arm result gives logarithmic regret for a time-independent step below Δ with unit variances. The remaining comparison requires uniform bounds as the number of arms grows.

The benchmark uses a continuous Brownian reward signal. Discrete one-action-per-round updates raise a separate question.

## Source

Tor Lattimore · [A Diffusion Analysis of Policy Gradient for Stochastic Bandits](<https://arxiv.org/pdf/2603.10219v1#page=11>) · arXiv 2603.10219v1 · Section 5, Logarithmic factors, p. 11.

[Original formulation · March 2026 preprint, p. 11](<https://arxiv.org/pdf/2603.10219v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-218) · [All questions](../../../README.md)
