# Can pessimistic soft policy iteration reach a square-root rate?

FRL-502 · Revision 1 · Open question · Posed 13 Jun 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-502.html)

Learning theory › Offline reinforcement learning · Discounted MDPs and finite general function classes · High-probability policy suboptimality

An offline learner that searches a fixed set of policies can make its error shrink as the inverse square root of the sample size. Can pessimistic soft policy iteration keep that rate when it uses the same data to generate new policies and evaluate them?

## Formulation

Consider a discounted MDP with finite state and action spaces S and A, at least two actions, known initial state s₀, deterministic rewards R(s,a) in [0,1], unknown transition kernel P, and discount γ in (0,1). Write Vmax=1/(1−γ), J(π)=Eπ[Σₕ≥₀ γʰR(Sₕ,Aₕ)] starting from s₀, and dπ(s,a)=(1−γ)Σₕ≥₀ γʰ Prπ(Sₕ=s,Aₕ=a) for stationary π. Let Tπf(s,a)=R(s,a)+γ E[f(S′,A′)|s,a], where S′ is drawn from P given (s,a) and A′ from π given S′. The only data D are n i.i.d. tuples (s,a,r,s′) with (s,a)∼μ for an unknown law μ, r=R(s,a) and s′∼P(·|s,a). Fix a known bound C≥1 and a nonempty ordered finite class F of functions on S×A taking values in [0,Vmax]. Suppose an optimal stationary policy π* satisfies dπ*(s,a)≤Cμ(s,a) for all (s,a). Before observing D choose a positive integer T and positive constants η and λ. Let Π consist exactly of π*, the uniform policy and the policies proportional at each state to exp(η Σᵢ fᵢ(s,a)) for all sequences of one through T functions fᵢ in F. For every π in Π there exists one f in F with f=Tπf almost everywhere under μ and every dπ′ for π′ in Π. For every π in Π and f in F there exists g in F with g=Tπf almost everywhere under μ. Put L(g,f,π)=(1/n)Σ_{(s,a,r,s′)∈D}[g(s,a)−r−γ Σᵦ π(b|s′)f(s′,b)]², counting repeated samples. Put E(f,π)=L(f,f,π)−min_{g∈F} L(g,f,π). Run Algorithm 1 from the uniform π₁. For t=1,…,T, let fₜ be the first minimizer in the supplied order on F of Σₐπₜ(a|s₀)f(s₀,a)+λE(f,πₜ). Then update πₜ₊₁(a|s)=πₜ(a|s)exp(ηfₜ(s,a))/Σᵦπₜ(b|s)exp(ηfₜ(s,b)). Keep λ and η fixed throughout the run. Return π̄ as the uniform mixture of π₁,…,π_T, sampling the index once per trajectory. The comparator π* is unknown to the learner.

$$
\Pr_{D_n}\!\left[J(\pi^*)-J(\bar\pi)\le K_{\gamma,C}\,\frac{\log^p(2n|F||A|/\delta)}{\sqrt n}\right]\ge 1-\delta
$$

Do there exist a universal finite exponent p≥0, positive finite constants K depending only on γ and C, and choices of T, η and λ depending only on n, δ, γ, C, |F| and |A|, with T bounded by a polynomial in n, log(2|F|), log(2|A|) and log(1/δ) for fixed γ,C, such that for every n≥2, δ in (0,1/2) and every instance satisfying the hypotheses for those choices, the displayed bound holds? The probability is over D and J(π̄) includes the mixture randomization. The bound must be uniform in the number of states, the function class and its order, the unknown MDP and the unknown data law. The 2021 authors posed the broader sample-complexity gap, and Brandfonbrener et al. asked about the sample exponent again in 2022. The displayed rate is an editorial sharpening in the exact finite-class setting. It isolates the statistical exponent at fixed discount and coverage, requires polylogarithmic dependence on class sizes, allows retuning both constants before sampling, and bounds the number of policy-improvement rounds. The residual conditions are the zero-error case of Assumptions 1–2 of Xie et al.

## What the evidence establishes

- **Xie et al. · 23 Oct 2023** · [Corollary 2 on p. 6, Theorem 4.1 on p. 9 and Corollary 5 on p. 10, p. 6](<https://arxiv.org/pdf/2106.06926v6#page=6>) — Constrained version-space search has a square-root statistical exponent, with the logarithms of both the function and candidate policy class sizes in its bound. Corollary 5 gives the regularized iterative PSPI algorithm a fifth-root bound under the general induced-class analysis and the authors’ prescribed tuning.
- **Brandfonbrener et al. · 11 Jan 2023** · [Section 5.1, final paragraph, p. 7](<https://arxiv.org/pdf/2206.01079v3#page=7>) — The authors compare return-conditioned supervised learning against Xie et al.’s practical and information-theoretic methods and explicitly ask whether the practical method’s sample exponent is tight.
- **Cheng et al. · Jul 2022** · [Theorem 5 on p. 5 and comparison on p. 6, p. 5](<https://proceedings.mlr.press/v162/cheng22b/cheng22b.pdf#page=5>) — A related relative-pessimism actor-critic gives a cube-root statistical term for a controlled-complexity policy class, with optimization regret separate. Its constrained-critic variant is discussed as attaining a square-root statistical term.
- **Zhu et al. · 9 Oct 2023** · [Theorem 1 and Proposition 4.1 on p. 9, p. 8](<https://arxiv.org/pdf/2301.12714v2#page=8>) — A-Crab gives a square-root statistical rate using marginalized importance weighting and a realized ratio class. Its Proposition 4.1 gives a cube-root lower bound for the distinct ATAC objective with specified tuning and a stochastic-reward example.
- **Nguyen-Tang & Arora · 6 Feb 2024** · [Theorem 2 on p. 11, Proposition 1 on p. 13, comparison on p. 14 and Section 4.3 on p. 15, p. 14](<https://arxiv.org/pdf/2401.03301v2#page=14>) — A related regularized episodic actor-critic obtains a square-root statistical rate when induced policy entropy is controlled up to logarithms in the iteration count. In the general finite-class comparison it improves a fifth-root rate to a fourth-root rate. The upper bounds retain the induced policy complexity, and the authors expect extensions to discounted models.
- **Li et al. · 10 Nov 2026** · [Section 3, Assumption 2 on p. 3 and Theorem 1 on p. 4, Appendix B.1 pp. 15–16, p. 4](<https://arxiv.org/pdf/2602.23811v6#page=4>) — The authors extend the actor-side regret rate to large action spaces. An assumed efficient pessimistic critic oracle controls the value-estimation errors separately.

The formulation fixes the empirical penalized critic and exponential actor update and permits any positive constant tuning chosen before seeing the batch. Results using fresh batches, an additional realized density-ratio class, a constrained version-space critic, a separately bounded actor complexity or a linear representation cover different models. The policy-iteration budget is a bound on the number of rounds with exact minimization, with generic loss-minimization costs left unmodeled.

## Source

Tengyang Xie, Ching-An Cheng, Nan Jiang, Paul Mineiro, Alekh Agarwal · [Bellman-consistent Pessimism for Offline Reinforcement Learning](<https://arxiv.org/pdf/2106.06926v6#page=10>) · arXiv 2106.06926v6, corrected NeurIPS 2021 paper · Section 5, first future-work question, referring to Algorithm 1 and Corollary 5, p. 10.

[Original question · June 2021 preprint, p. 11](<https://arxiv.org/pdf/2106.06926v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-502) · [All questions](../../../README.md)
