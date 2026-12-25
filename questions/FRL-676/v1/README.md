# What is the minimax regret of Markov persuasion processes when transitions, priors, and receiver utilities are jointly unknown?

FRL-676 · Revision 1 · Open question · Adapted from the formulation of 22 Feb 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-676.html)

Partial observability › Dynamic information design · Markov persuasion processes · Jointly unknown online regret

Markov persuasion processes achieve square-root regret when receiver utilities are known and achieve tight regret-persuasiveness trade-offs when transitions are learned under partial feedback. When transitions, priors, and receiver utilities are all jointly unknown—or receivers are farsighted—the sharp minimax regret and planning complexity remain open.

## Formulation

In a finite-horizon or discounted Markov persuasion process with states X, hidden nature outcomes Ω, receiver actions A, transition kernel P(x' | x, a), outcome priors μ(· | x), sender rewards u_S(x, ω, a), and receiver utilities u_R(x, ω, a), the sender observes ω_t and commits to a signaling scheme φ_t : Ω → Δ(Σ). A myopic (or farsighted) receiver updates posterior beliefs and plays an incentive-compatible best response a_t. Over T episodes with jointly unknown (P, μ, u_R), the sender observes only realized transitions, sender rewards, and receiver actions a_t, aiming to minimize cumulative sender regret R_T subject to sublinear persuasiveness violation.

$$
R_T := \sum_{t=1}^{T}\bigl(V^*_{\mathrm{pers}} - V^{\phi_t}\bigr) \le \widetilde{O}\bigl(\operatorname{poly}(|X|,|\Omega|,|A|,H)\sqrt{T}\bigr)\quad \text{vs.}\quad \Omega(T^{2/3}).
$$

Determine the exact minimax sender regret in tabular Markov persuasion processes when transitions P, priors μ, and receiver utilities u_R are jointly unknown (specifically whether Õ(√T) regret with sublinear persuasiveness violation is achievable or joint non-identifiability forces Ω(T^(2/3)) or worse). In known-model dynamic Markovian persuasion, determine the tight discounted value-convergence rate as λ → 0 and the complexity of computing ε-optimal signaling for farsighted receivers.

## What the evidence establishes

- **Wu et al. · 22 Feb 2022** · [Abstract, p. 2, and Section 3, pp. 9–10, p. 9](<https://arxiv.org/pdf/2202.10678v1#page=9>) — Introduces Markov persuasion processes and achieves Õ(√T) online regret when receiver utilities and priors are known to the receiver and accessible in the persuasiveness constraints.
- **Lehrer & Shaiderman · 19 Apr 2022** · [Section 1, pp. 2–4, p. 3](<https://arxiv.org/pdf/2204.08659v1#page=3>) — Analyzes discounted values and greedy-vs.-dynamic signaling trade-offs in Markovian persuasion with stochastic state revelations.
- **Bernasconi et al. · 8 Sept 2022** · [Section 4 and Conjecture, p. 9, p. 9](<https://arxiv.org/pdf/2209.03927v1#page=9>) — Studies sequential persuasion with unknown receiver types from action feedback alone, conjecturing tighter √N scaling in the regret-persuasiveness trade-off.
- **Bacchiocchi et al. · 5 Feb 2024** · [Theorem 3 and Open problem, p. 10, p. 10](<https://arxiv.org/pdf/2402.03077v1#page=10>) — Learns tabular Markov persuasion processes from scratch with optimal regret-persuasiveness trade-offs for α in [1/2, 2/3], leaving optimality outside that regime and jointly unknown utilities open.

Settings where receiver utilities u_R are known to the sender, or where transitions are static single-round Bayesian persuasion without Markov state coupling, do not settle the jointly unknown dynamic MPP frontier.

## Source

Jibang Wu, Zixuan Zhang, Zhe Feng, Zhaoran Wang, Zhuoran Yang, Michael I. Jordan, Haifeng Xu · [Sequential Information Design: Markov Persuasion Process and Its Efficient Reinforcement Learning](<https://arxiv.org/pdf/2202.10678v1#page=9>) · arXiv 2202.10678v1 · Abstract, p. 2, and Section 3, pp. 9–10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-676) · [All questions](../../../README.md)
