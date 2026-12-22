# How does replay change the data and update costs of rescaled Q-learning?

FRL-481 · Revision 1 · Open question · Posed 8 Dec 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-481.html)

Learning theory › Q-learning · Synchronous tabular Q-learning with a growing uniform replay history · Worst-case last-iterate Q sample complexity

Rescaled-linear step sizes can give substantially better horizon dependence in fresh-sample convergence bounds than reciprocal-update steps. What are the fresh-sample and total-update costs when each fresh round is followed by uniform replay?

## Formulation

Use a finite discounted tabular MDP with S states, a common set of A actions, deterministic rewards r(s,a) in [0,1], discount γ in [3/4,1), and Q₀=0. Start with an empty list for every state-action pair. Each block has one fresh round followed by M replay rounds, for a nonnegative integer M. In every fresh round draw a successor from the true transition law for each pair, independently across pairs and all fresh rounds and independently of the replay randomization. Append each fresh observation to that pair’s list. Each fresh observation also reveals r(s,a). In replay the stored reward has the same deterministic value. In a replay round, conditional on the previous algorithm history and current lists, independently select one index uniformly from each pair’s entire list, with replacement across draws and including the most recent observation. Repeated successor values are retained at their separate indices. No observation is appended in replay. Write Yₜ(s,a) for the successor selected in either type of round. Simultaneously update every pair from the previous table by Qₜ(s,a)=(1−ηₜ)Qₜ₋₁(s,a)+ηₜ[r(s,a)+γ max_b Qₜ₋₁(Yₜ(s,a),b)], with ηₜ=1/(1+c_η(1−γ)t), where t counts all rounds starting at one. The positive deterministic constant c_η is fixed for the run.

$$
T_*(S,A,\gamma,M,\varepsilon,\delta)=\inf\left\{T\in(M+1)\mathbb N_{>0}:\exists c_\eta>0,\ \sup_{P,r}\Pr_{P,r,c_\eta}\!\left(\|Q_T-Q^*\|_\infty>\varepsilon\right)\le\delta\right\}
$$

Determine the sharp order of T* uniformly up to universal constants and fixed powers of logarithms of S, A, 1/(1−γ), M+1, 1/ε and 1/δ. Use integers S≥4 and A≥2, ε in (0,1] and δ in (0,1/4). The supremum ranges over all fixed MDPs in the setup. One scalar c_η may depend on S,A,γ,M,ε,δ,T and is chosen before the run independently of P,r and all observed data. The probability includes both fresh and replay randomness. Evaluation is at the end of a complete block, and the infimum of the empty set is +∞. At any finite feasible T the fresh sample count is SA T/(M+1) and the sampled coordinate-update count is SA T. M=0 is the fresh-only benchmark. Szlak and Shamir explicitly conjecture similar replay effects for alternative step sizes, including rescaled-linear and constant steps. This version specializes their synchronous Algorithm 2 (p. 16) to a replay interval of one, the stated dimensions, deterministic rewards and zero initialization, and asks for a sharp quantitative last-iterate threshold across the listed public parameters with a single shared, tuned rescaled-linear coefficient. These choices specify the editorial version of their question.

## What the evidence establishes

- **Even-Dar & Mansour · Dec 2003** · [Theorems 2–3, Section 4, p. 5](<https://www.jmlr.org/papers/volume5/evendar03a/evendar03a.pdf#page=5>) — For ordinary synchronous Q-learning, the displayed high-probability sufficient bounds have exponential dependence on the effective horizon with reciprocal-update steps and polynomial dependence with slower power decay.
- **Wainwright · 24 Jun 2019** · [Corollary 3, Section 3.3.3 and Eq. (30) on p. 11, p. 9](<https://arxiv.org/pdf/1905.06265v2#page=9>) — An early analysis uses the shifted rescaled schedule 1/(1+(1−γ)t) for synchronous Q-learning with fresh samples. The expected sup-norm Q-error guarantee yields a sufficient worst-case iteration bound of order (1−γ)⁻⁵ ε⁻² up to logs for bounded rewards.
- **Li et al. · Jul 2021** · [Theorem 1 and learning-rate discussion on pp. 5–6, p. 5](<https://proceedings.mlr.press/v139/li21b/li21b.pdf#page=5>) — The earlier ICML analysis supplies a quartic effective-horizon high-probability sufficient sample bound for fresh synchronous Q-learning and includes appropriately rescaled-linear steps.
- **Szlak & Shamir · 8 Dec 2021** · [Theorem 1 and discussion on pp. 4–6, p. 4](<https://arxiv.org/pdf/2112.04213v1#page=4>) — For synchronous Q-learning with reciprocal-update steps and growing history, the authors give an all-later-iterates sufficient threshold depending on their covering parameter. Their assumption bounds that parameter in terms of the fresh and replay counts. This is a bound for a different step family.
- **Li et al. · 17 Mar 2023** · [Theorems 2–3 on pp. 9–11, p. 9](<https://arxiv.org/pdf/2102.06548v4#page=9>) — Theorem 2 gives a fresh-sample high-probability sup-norm Q-error upper bound of order SA/((1−γ)⁴ε²) samples up to logs using appropriately tuned rescaled-linear or constant steps. For γ≥3/4 and T≥C/(1−γ)² with a sufficiently large constant C, Theorem 3 supplies a lower bound for these two step families on the maximum statewise mean-square value error.
- **Agarwal et al. · 19 Oct 2021** · [Theorem 3 and Assumption 5, p. 9](<https://arxiv.org/pdf/2110.08440v2#page=9>) — Target Q-learning with reverse replay and data reuse attains improved horizon dependence in fresh sample complexity under the paper’s Markovian coverage and transition-support conditions. The method freezes targets and uses a different replay schedule.
- **Chen et al. · 30 Oct 2026** · [Section 4.3.3, Theorems 4.6–4.7, p. 79](<https://arxiv.org/pdf/2610.41903v1#page=79>) — The contemporary synthesis distinguishes the fresh-sample high-probability Q-error upper bound from the mean-square lower bound for the restricted step-size families. The distinction matters even for the M=0 benchmark.

Every replay round uses the current Q-table and resamples from growing per-pair histories without eviction. The threshold concerns the last iterate at a specified complete block. All-later-iterate guarantees, constant steps, arbitrary fresh/replay intervals, asynchronous trajectories, frozen targets, model-based full expectation backups and finite buffers are separate cases.

## Source

Liran Szlak, Ohad Shamir · [Convergence Results For Q-Learning With Experience Replay](<https://arxiv.org/pdf/2112.04213v1#page=6>) · arXiv 2112.04213v1 · Section 3, final paragraph immediately before Section 3.1, p. 6.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-481) · [All questions](../../../README.md)
