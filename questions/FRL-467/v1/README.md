# Can dueling posterior sampling achieve square-root regret at finite times?

FRL-467 · Revision 1 · Open question · Posed 22 Feb 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-467.html)

Learning theory › Preference-based learning · Episodic tabular MDP · Cumulative regret

The learner tries two policies and receives a single bit indicating which trajectory was better. Novoseller and colleagues ask for a finite-time regret analysis of their dueling posterior sampling rule when dynamics are unknown.

## Formulation

Take a finite episodic MDP with S states, A actions, horizon h, known reset law p₀, unknown stationary P, and hidden additive reward vector r ∈ ℝ^{SA} with known Euclidean norm bound Sᵣ. Each duel executes two independently reset episodes, observes their transitions and label yᵢ ∈ {−1/2,1/2}. Let xᵢ be the second minus first state-action count vector. Conditional on the true model, history and both trajectories, P(yᵢ=1/2)=1/2+rᵀxᵢ, feasible for every attainable pair; the centered noise is R-sub-Gaussian. DPS draws two independent model pairs given the past, each with independently sampled rowwise Dirichlet dynamics posterior and Gaussian utility N(μᵢ,βᵢ(δ)²Mᵢ⁻¹), where Mᵢ=λI+Σⱼxⱼxⱼᵀ, μᵢ=Mᵢ⁻¹Σⱼyⱼxⱼ, sums over earlier j, λ≥1. It executes a deterministic finite-horizon optimal policy for each model and updates from both trajectories.

$$
B_T=\mathbb E\sum_{i=1}^{T/(2h)}\!\bigl(2V^*-V^{\pi_{i,1}}-V^{\pi_{i,2}}\bigr)\ \le \widetilde O(\sqrt T)
$$

V is the expected h-step utility from p₀ under the true model. T counts individual environment actions. For the Bayesian regret convention, draw P from the same independent Dirichlet row priors used by the learner, with strictly positive parameters. Draw r independently from any prior supported on admissible bounded utility vectors. B_T averages over both model draws and all interaction randomness. The Section 4.1 DPS Gaussian sampler uses βᵢ(δ)=R√(2 log(det(Mᵢ)^{1/2}λ^{−SA/2}/δ))+√λ Sᵣ, irrespective of the evaluation reward prior. Use independent uniform tie-breaking among maximizing deterministic Markov policies and set δ=(1+T)⁻² for the entire T-budgeted run. Is B_T≤C√T(1+log T)^q for every positive multiple T of 2h, with explicit finite C and q≥0 depending only on S,A,h,p₀,the priors,Sᵣ,R,λ? The prior convention, tie rule, confidence schedule and square-root benchmark specify an editorial reading of the authors’ finite-time question. A conditional confidence-event expectation alone does not establish this unconditional bound.

## What the evidence establishes

- **Novoseller et al. · 29 Jun 2020** · [Theorem 3 and discussion; Appendix A.4, p. 37, p. 7](<https://arxiv.org/pdf/1908.01289v4#page=7>) — The paper reports the asymptotic expected-regret rate S√(2AT log A) under a confidence qualification and identifies a finite-time extension as future work.
- **Novoseller · 18 Dec 2020** · [Remark 6; Section 6.2, p. 149, p. 88](<https://thesis.caltech.edu/14021/3/Novoseller_Ellen_2020.pdf#page=88>) — The first author’s dissertation identifies the inflated Gaussian law as an approximate posterior, outside its exact-posterior information-ratio regret argument. Regret analysis of approximate sampling remains a research direction there.
- **Wu & Sun · 12 Mar 2024** · [Theorem 5.4; Algorithm 2, p. 8, p. 9](<https://arxiv.org/pdf/2310.14554v2#page=9>) — Preference-based Thompson sampling attains finite-time Bayesian cumulative-regret guarantees with complexity measures for rewards and transitions. It samples from the Bayesian posterior, uses the preceding round’s policy as its comparison policy, and has a feedback-query criterion.
- **Agnihotri et al. · 21 Apr 2026** · [Theorem 4.4 and Algorithm 1 on p. 4, p. 6](<https://arxiv.org/pdf/2501.18873v4#page=6>) — A two-model posterior-sampling method for trajectory preferences controls finite-time simple Bayesian regret for a final policy using an offline dataset and online comparisons. Its criterion and reward posterior differ from DPS.

The question concerns cumulative utility regret of the two-fresh-model DPS rule with Equation (5) Gaussian inflation. The simulation sampler in Appendix B.1 is a distinct algorithm.

## Source

Ellen R. Novoseller, Yibing Wei, Yanan Sui, Yisong Yue, Joel W. Burdick · [Dueling Posterior Sampling for Preference-Based Reinforcement Learning](<https://arxiv.org/pdf/1908.01289v4#page=7>) · arXiv 1908.01289v4 (UAI 2020 with appendix) · Section 5, discussion following Theorem 3, and Section 7 (p. 9), p. 7.

[Original linear-regression formulation · arXiv v2, pp. 7–8](<https://arxiv.org/pdf/1908.01289v2#page=7>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-467) · [All questions](../../../README.md)
