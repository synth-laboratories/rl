# Can harmonic stochastic approximation match the iterated-logarithm rate?

FRL-455 · Revision 1 · Open question · Posed 8 May 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-455.html)

Learning theory › Stochastic approximation · Markovian contractive updates · Almost-sure squared error

A learning rule may converge quickly in expectation while fluctuating more along individual runs. Can the almost-sure accuracy of general contractive stochastic approximation reach the classical iterated-logarithm benchmark?

## Formulation

Let Yₙ follow a fixed Markov kernel P on a measurable state space with unique invariant probability law π, from any initial law. From deterministic θ₀ ∈ ℝᵈ update θₙ₊₁=θₙ+aF(θₙ,Yₙ)/(n+1). Put f(θ)=∫F(θ,y)π(dy). Assume T=I+f is κ-contractive, κ∈(0,1), in a vector norm with fixed point θ*. The function F is jointly measurable, uniformly Lipschitz in θ and uniformly bounded at θ*. Also assume a jointly measurable Poisson solution H satisfies Hθ(y)−(PHθ)(y)=F(θ,y)−f(θ) at every θ,y, is uniformly Lipschitz in θ, and is uniformly bounded at θ*. All Lipschitz and boundedness conditions are in the contraction norm. Fix a positive so that 2a(1−κ) exceeds one. Allow nonlinear, possibly nonsmooth T and arbitrary contraction norms.

$$
\limsup_{n\to\infty}\frac{n\|\theta_n-\theta_*\|^2}{\log\log n}<\infty\quad\text{a.s.}
$$

For every admissible instance and every such gain a, does the unaveraged iterate have squared error O(log log n/n) on almost every trajectory, with an almost surely finite constant that may depend on the trajectory? The strict gain margin is an editorial restriction to the regime above the critical harmonic exponent in Theorem 1. The question asks for the order of an upper bound, without a limiting covariance or matching lower bound.

## What the evidence establishes

- **Tadić · Jul 2002** · [Theorem 1, p. 3](<https://skoge.folk.ntnu.no/prost/proceedings/ifac2002/data/content/02523/2523.pdf#page=3>) — Discounted linear TD already attains the iterated-logarithm rate under the theorem’s recurrence, moment and gain conditions.
- **Qian et al. · Nov 2026** · [Theorem 3, p. 6](<https://www.jmlr.org/papers/volume27/24-2075/24-2075.pdf#page=6>) — Under geometric mixing, the harmonic-step squared-error rate for general contractive updates is stretched logarithmic in iteration time.
- **Liu et al. · 4 Nov 2026** · [Theorem 1, p. 4](<https://arxiv.org/pdf/2605.07104v3#page=4>) — With the uniform Poisson bounds and the stated gain margin, n^ζ times the squared error tends to zero almost surely for every ζ between zero and one.
- **Chen et al. · 18 Mar 2026** · [Appendix, Assumption 3, Lemma 6 and concluding paragraph (pp. 11–12), p. 12](<https://arxiv.org/pdf/2508.20823v2#page=12>) — Under Euclidean contraction, the appendix states an iterated-logarithm upper bound for a selected harmonic gain when the update error is conditionally centered and uniformly sub-Gaussian. This allows state-dependent error subject to the uniform bound. General Markovian bias and arbitrary contraction norms lie outside those assumptions.

Conditionally unbiased, uniformly sub-Gaussian updates under Euclidean contraction and locally linearized or averaged iterates have separate fluctuation theories.

## Source

Xinyu Liu, Zixuan Xie, Shangtong Zhang · [Almost Sure Convergence Rates of Stochastic Approximation and Reinforcement Learning via a Poisson-Moreau Drift](<https://arxiv.org/pdf/2605.07104v3#page=10>) · arXiv 2605.07104v3 · Section 6, second open question, p. 10.

[Original formulation · May 2026 preprint, p. 10](<https://arxiv.org/pdf/2605.07104v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-455) · [All questions](../../../README.md)
