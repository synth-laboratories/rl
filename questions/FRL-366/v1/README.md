# Can smooth kernel bandits adapt to instance difficulty at the minimax rate?

FRL-366 · Revision 1 · Open question · Posed 12 Mar 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-366.html)

Exploration › Instance-dependent exploration · Matérn kernel bandit · Expected regret

Two reward functions in the same smoothness class may have very different near-optimal regions. Can one learner attain the rate appropriate to each function while retaining the optimal worst-case rate?

## Formulation

The actions are X=[0,1]^d. Let F be the radius-M RKHS ball on X for a known Matérn kernel K_ν with fixed positive length scale and positive smoothness ν. Each query x reveals f(x)+independent N(0,σ²) noise. The learner knows M, the positive noise standard deviation σ and its budget n. Define gaps D(x)=max_X f−f(x) and cumulative regret R_n as the sum of queried gaps. For an instance with norm (1−λ)M, λ∈(0,1), define C_f(u)=Σ_{j≥0} m_j/(2^{j+2}u). Here m_j is the largest number of points with pairwise Euclidean distances at least 2w_j in the region D(x) in [2^j u,2^{j+1}u), and w_j=(3·2^j u M_ν/(λ M))^(1/ν). The constant M_ν is the Matérn RKHS norm of the unit bump exp(1−1/(1−||x||₂²)) for ||x||₂ below one and zero elsewhere.

$$
\sup_{f\in F}\mathbb E R_n=\widetilde O(n^{a_0}),\quad \mathbb E_f R_n=\widetilde O(C_f(n^{-(1-a)})),\quad a_0=\frac{d+\nu}{d+2\nu}
$$

Can one learner achieve both bounds, with the second for every f of norm (1−λ)M for some λ∈(0,1) and every fixed a in (a_0,1), simultaneously without knowing a or f? This is the exponent range used in the source’s lower-bound construction. Tilde-O hides powers of log n. The instance-dependent constants may depend on f and a. The minimax guarantee covers the entire ball.

## What the evidence establishes

- **Shekhar & Javidi · Jul 2022** · [Theorem 1 and Definition 3 on p. 5, p. 6](<https://proceedings.mlr.press/v162/shekhar22a/shekhar22a.pdf#page=6>) — The theorem states a lower bound proportional to σ² C_f(n^(−(1−a))) for a_0-consistent algorithms and a strictly above a₀. The proof in Appendix B.3 uses the cutoff 16 n^(−(1−a)); the formula here follows the open question as printed.
- **Shekhar & Javidi · Jul 2022** · [Theorem 2, Proposition 2, p. 9](<https://proceedings.mlr.press/v162/shekhar22a/shekhar22a.pdf#page=9>) — The adaptive partitioning analysis achieves near-minimax worst-case regret and a bound with a different packing scale involving min(ν,1). For functions satisfying a local growth condition the bound can improve on the minimax rate.
- **Takeno et al. · 20 Oct 2026** · [Theorem 4.1, p. 10](<https://arxiv.org/pdf/2610.28136v1#page=10>) — A UCB-style algorithm with Gaussian data thinning and phased elimination attains near-optimal cumulative regret on the full class up to logarithms. It establishes no C_f instance bound.
- **Potfer & Perchet · 23 Oct 2026** · [Theorem 1, p. 5](<https://arxiv.org/pdf/2605.29748v2#page=5>) — An analysis of stochastic Lipschitz bandits gives an upper bound involving a truncated integral of the gap landscape. Its assumptions and geometric scale concern Lipschitz functions.

The Bayesian model in which f is drawn from a Gaussian process and regret is averaged over f has a different performance criterion.

## Source

Shubhanshu Shekhar, Tara Javidi · [Instance-dependent Regret Analysis of Kernelized Bandits](<https://proceedings.mlr.press/v162/shekhar22a/shekhar22a.pdf#page=9>) · ICML 2022 · Section 5, first question, p. 9.

[Original explicit question · March 2022 preprint, p. 10](<https://arxiv.org/pdf/2203.06297v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-366) · [All questions](../../../README.md)
