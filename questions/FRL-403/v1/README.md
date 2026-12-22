# Can stabilization attain the sharp sample bound in controllability depth?

FRL-403 · Revision 1 · Open question · Posed 27 May 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-403.html)

Learning theory › Adaptive linear control · Online stabilization · Sample complexity

A control input may influence some coordinates only through a chain of other coordinates. Tsiamis and colleagues show exponential sample bounds in the length of this chain and ask about the optimal multiplier in the exponent.

## Formulation

Observe one trajectory x(t+1)=Ax(t)+Bu(t)+Hw(t), x(0)=0, with n states, p inputs, and iid standard Gaussian noise w(t). A, B, H and noise dimension are unknown. Assume ρ(A)≤1, all matrix operator norms at most 2, and B,H of full column rank. Let V_i=span(B,AB,…,A^(i−1)B), V_0={0}, and κ be the first i with V_i equal to the state space. Let W_i=V_i∩V_(i−1)^⊥. Require the least singular value of B and of each surjection W_i→W_(i+1) given by A and orthogonal projection onto W_(i+1) to be at least μ in (0,1/2]. Each causal exploration control must have E||u(t)||²≤1 for every model. Following N transitions return a gain K satisfying spectral radius ρ(A+BK) below one with probability at least 1−δ uniformly over this class.

$$
N\le (C/\mu)^{2\kappa}\operatorname{poly}(n,\mu^{-1},\log(1/\delta))
$$

Can a single exploration and stabilization procedure, allowed to know n, p, κ, μ and δ, attain the displayed sample bound for all feasible choices of these parameters and δ in (0,1/4)? C is an absolute constant and the polynomial has fixed degree and coefficients. The norm and energy bounds and an absolute constant in the base specify an editorial version of the authors’ exponent question. Fixing the norm bound leaves a separate question about its role.

## What the evidence establishes

- **Tsiamis et al. · Jul 2022** · [Theorem 5, p. 8](<https://proceedings.mlr.press/v178/tsiamis22a/tsiamis22a.pdf#page=8>) — Under the robust coupling assumptions, the required number of transitions times the allowed input energy per transition is at least a constant times μ to the power −2κ, times (1−μ)² and log(1/(3δ)).
- **Tsiamis et al. · Jul 2022** · [Theorem 7, p. 10](<https://proceedings.mlr.press/v178/tsiamis22a/tsiamis22a.pdf#page=10>) — White-noise exploration followed by robust controller design gives a sample bound polynomial in (M/μ)^κ, M^κ, n and log(1/δ) for norm bound M. The authors explicitly identify a larger exponent in their proof.
- **Zeng et al. · 18 Nov 2023** · [Theorem 1, p. 3](<https://arxiv.org/pdf/2311.11151v1#page=3>) — Even full-rank noise permits exponentially difficult stabilization in the state dimension. The lower-bound systems have strictly unstable modes and are outside the class with spectral radius at most one.
- **Zhang et al. · Jul 2025** · [Theorem 4.2, p. 6](<https://raw.githubusercontent.com/mlresearch/v286/main/assets/zhang25b/zhang25b.pdf#page=6>) — A single-trajectory algorithm bounds transient state growth for a controller applied at intervals, using the number of strictly unstable modes and additional eigenvalue and coupling assumptions.

Independent resets, a known stabilizing gain or a model class restricted to strictly stable A would change these data requirements.

## Source

Anastasios Tsiamis, Ingvar Ziemann, Manfred Morari, Nikolai Matni, George J. Pappas · [Learning to Control Linear Systems can be Hard](<https://proceedings.mlr.press/v178/tsiamis22a/tsiamis22a.pdf#page=10>) · COLT 2022 · Section 4, paragraph after Theorem 7, p. 10.

[Original formulation · 2022 preprint, p. 9](<https://arxiv.org/pdf/2205.14035v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-403) · [All questions](../../../README.md)
