# Can online reinforcement learning avoid a linear horizon penalty for model misspecification?

FRL-389 · Revision 1 · Conjecture · Posed 22 Jan 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-389.html)

Learning theory › Approximate value classes · Online episodic MDP · Regret

Small errors in approximating Bellman backups can accumulate over a long episode. Researchers conjecture that the resulting regret must grow linearly with the horizon even when all the greedy policies in the supplied class have good coverage.

## Formulation

Consider an unknown finite H-stage MDP with a fixed start, stage-dependent transitions and deterministic nonnegative rewards totaling at most one per episode. The learner receives a nonempty finite product action-value class F=F₁×⋯×F_H of [0,1]-valued functions, with F_{H+1}={0}. For each stage and each g∈F_{h+1}, the optimal Bellman backup T_hg=R_h+P_h(max_a g) is within ε∞ in sup norm of some member of F_h. There is also one chain in F with every successive Bellman residual at most ε∞. Let Π contain the greedy policies induced by F, using a fixed tie rule. Assume C_cov=inf_μ max_{h,π∈Π}‖d_h^π/μ_h‖∞≤C, where d_h^π is the stage occupancy and each μ_h a distribution on state-action pairs. The learner sees ordinary trajectories with step rewards.

$$
\operatorname{Reg}_T\le b(H)\varepsilon_\infty T+p(C,H,\log(|F|/\delta))r(T),\quad b(H)=o(H),\ r(T)=o(T)
$$

Does there exist a learner that satisfies this bound with probability at least 1−δ uniformly over the stated models, with ε∞∈[0,1/H], T≥1 and δ∈(0,1)? Here p is a fixed polynomial and b and r are nonnegative functions independent of the instance and of all other parameters. The learner may know ε∞ and C, and may deploy policies outside Π. It has no reference-distribution samples. Regret sums episode value gaps to a true optimal policy. The uniform little-o formulation and the small-error regime make the authors’ proposed necessity of the horizon factor explicit as an editorial convention. The authors conjecture a negative answer.

## What the evidence establishes

- **Amortila et al. · Jun 2024** · [Theorem 4.2, p. 13](<https://proceedings.mlr.press/v247/amortila24a/amortila24a.pdf#page=13>) — GOLF.DBR achieves regret of order ε∞HT plus H√(C_cov T log(TH|F|/δ) log T), with high probability. The approximation penalty is independent of the coverage coefficient.
- **Xie et al. · 9 Oct 2022** · [Theorem 1, p. 6](<https://arxiv.org/pdf/2210.04157v1#page=6>) — Exact Bellman completeness and realizability under the same coverability notion suffice for the corresponding statistical regret bound without a misspecification term.
- **Lattimore et al. · Jul 2020** · [Corollary 3.3 and Proposition 4.2, p. 3](<https://proceedings.mlr.press/v119/lattimore20a/lattimore20a.pdf#page=3>) — Approximating linear bandit rewards in sup norm can require exponentially many noiseless queries to achieve accuracy comparable to the approximation error. Relaxing accuracy by a square-root dimension factor permits O(d log log d) queries. This result gives no lower bound with a fixed policy coverability coefficient.
- **Golowich & Moitra · Aug 2024** · [Theorem 4.1, p. 10](<https://rlj.cs.umass.edu/2024/papers/RLJ_RLC_2024_38.pdf#page=10>) — In offline linear reinforcement learning with a covered linear-policy comparator, expected suboptimality can have order √ε_BE even with horizon and dimension two. That result requires passive data and a different coverage criterion.

Providing samples from the covering distributions, changing to all-policy coverage, or replacing the coverage coefficient by a Bellman-rank assumption changes the problem.

## Source

Philip Amortila, Tongyi Cao, Akshay Krishnamurthy · [Mitigating Covariate Shift in Misspecified Regression with Applications to Reinforcement Learning](<https://proceedings.mlr.press/v247/amortila24a/amortila24a.pdf#page=13>) · COLT 2024 · Section 4.2, footnote 8, p. 13.

[Original formulation · January 2024 preprint, p. 11](<https://arxiv.org/pdf/2401.12216v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-389) · [All questions](../../../README.md)
