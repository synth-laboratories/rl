# Does full-count Maillard sampling attain optimal regret for exponential rewards?

FRL-320 · Revision 1 · Open question · Posed 26 May 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-320.html)

Exploration › Stochastic bandits · Exponential rewards · Expected cumulative regret

A randomized bandit rule weights arms by empirical likelihood distances. In families with a suitable variance bound, a one-count correction suffices for the optimal logarithmic coefficient. Can the uncorrected rule attain that coefficient for exponential rewards?

## Formulation

Consider K independent arms, with K at least two, each paying independent exponential rewards of unknown fixed positive mean μₐ. The means have a unique largest value μ*. The learner knows the exponential family and pulls each arm once. At each following round t choose arm a with probability proportional to exp[−Nₐ(t−1)D(μ̂ₐ(t−1),μ̂*(t−1))], where Nₐ counts pulls, μ̂ₐ is the sample mean, μ̂* is the largest sample mean and D(x,y)=x/y−1−log(x/y) is the KL divergence between exponential laws with means x and y. Estimates are never clipped. Write Δₐ=μ*−μₐ and R(T)=ΣₐΔₐ E[Nₐ(T)] for the expected cumulative regret.

$$
\limsup_{T\to\infty}\frac{R(T)}{\log T}=\sum_{a:\Delta_a>0}\frac{\Delta_a}{D(\mu_a,\mu^*)}
$$

Does the equality hold for every K and every such fixed instance? The authors conjecture that the full-count rule has a fundamental limitation in general one-parameter exponential families. They identify exponential rewards as a case in which their proof bound diverges. This is an editorial specialization of their question to the unrestricted exponential family and the exact logarithmic coefficient.

## What the evidence establishes

- **Qin et al. · 4 Nov 2026** · [Corollary 3 and Assumption 2 on p. 4, p. 9](<https://arxiv.org/pdf/2502.14379v3#page=9>) — Using k−1 in place of the sample count k gives the sharp logarithmic coefficient under Assumptions 1–3, which include a uniform variance bound on the reward family.
- **Qin et al. · 4 Nov 2026** · [Theorem 13 (Corollary 9, p. 29), p. 27](<https://arxiv.org/pdf/2502.14379v3#page=27>) — Under a Lipschitz variance-function assumption on a bounded mean domain, the full-count rule has a logarithmic instance-dependent bound with an additional leading logarithmic term.
- **Qin et al. · Dec 2023** · [Theorem 4, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2023/file/bdebb4549d5a79501bc151411abdb6d7-Paper-Conference.pdf#page=8>) — For Bernoulli arms the full-count sampling rule achieves the asymptotically optimal coefficient.
- **Baudry et al. · 13 Nov 2024** · [Theorem 1 and Corollary 2 on p. 26, p. 16](<https://arxiv.org/pdf/2303.06058v3#page=16>) — The minimum-empirical-divergence framework gives asymptotic optimality for single-parameter exponential families using suitable positive attenuation tending to zero. Its zero-attenuation theorem additionally assumes a uniformly bounded divergence.

The empirical means use the complete exponential family, with no truncation or reduction of the sampling exponent.

## Source

Hao Qin, Kwang-Sung Jun, Chicheng Zhang · [Achieving Adaptivity and Optimality for Multi-armed Bandits using Exponential Kullback-Leibler Maillard Sampling](<https://arxiv.org/pdf/2502.14379v3#page=12>) · arXiv 2502.14379v3, accepted at TMLR · Section 6, final paragraph before Section 7, and Appendix D.4, p. 12.

[Explicit conjecture · May 2025 preprint, p. 9](<https://arxiv.org/pdf/2502.14379v2#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-320) · [All questions](../../../README.md)
