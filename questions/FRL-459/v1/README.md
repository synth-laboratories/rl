# Can a continuing average-reward learner attain minimax regret with linear memory?

FRL-459 · Revision 1 · Open question · Posed 28 Jun 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-459.html)

Learning theory › Continuing model-free RL · Weakly communicating MDP · Regret and space

An agent learning from one continuing trajectory can attain square-root regret using only a few value tables. The remaining question is whether this efficient use of memory can also yield the best dependence on the size of the environment and the difficulty of long-run control.

## Formulation

Consider a finite weakly communicating MDP with S states, A actions, known deterministic rewards r(s,a) in [0,1] and an unknown fixed transition kernel P. Its states form a communicating set and a possibly empty set transient under every stationary policy. The optimal average reward ρ* is constant. Let V*γ be the optimal γ-discounted value and h* the limit of V*γ−ρ*/(1−γ) as γ approaches one. Set B=max h*−min h*≥1. Give the learner B, the number T of interaction steps and confidence δ in (0,1). From any initial state it chooses actions and observes successors on one uninterrupted trajectory. Regret is R_T=Tρ*−Σₜr(sₜ,aₜ). Use at most O(SA) ordinary tabular memory words throughout.

$$
R_T\le\widetilde O\!\left(\sqrt{BSAT}+p(S,A,B)\right),\qquad M=O(SA)
$$

Can one algorithm with arithmetic time polynomial in S,A,B,T and log(1/δ) attain both guarantees with probability at least 1−δ, uniformly over the stated models, T and δ, for some fixed polynomial p independent of T? The regret permits only logarithmic factors in S,A,B,T and 1/δ. The known reward table, canonical Blackwell bias convention, B≥1 and polynomial additive term specify a conservative large-T version of the authors’ online question. The memory bound has a universal constant and includes the reward table, all working storage, retained observations and policy data. Each ordinary reward or value, count or index occupies one word. Arbitrary-precision encoding of an observation history is excluded.

## What the evidence establishes

- **Wei et al. · 15 Oct 2019** · [Theorem 1, p. 4](<https://arxiv.org/pdf/1910.07072v1#page=4>) — Optimistic Q-learning on the general weakly communicating class attains a bound growing as T^(2/3) up to logs. This leaves a gap even in the time dependence.
- **Zhang & Xie · 28 Jun 2023** · [Theorem 1, p. 11](<https://arxiv.org/pdf/2306.16394v1#page=11>) — UCB-AVG attains regret of order S⁵A²B√T up to logs with high probability in O(SA) space and polynomial time. It resolves the time exponent while leaving large polynomial factors in the other parameters.
- **Zamir et al. · Jun 2026** · [Corollary 6, with Algorithm 1 and Theorem 5, p. 9](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/zamir26a/zamir26a.pdf#page=9>) — Given the reward table and bias span, FOCUS attains regret of order √(BSAT)+BS²A up to logarithmic factors with high probability. The empirical transition kernel in its algorithm requires order S²A words when stored densely.
- **Boone & Zhang · Dec 2024** · [Theorem 5, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2024/file/2f0bb736ccc8551ef5bcc9165c2a4d9e-Paper-Conference.pdf#page=8>) — Under the prescribed confidence and planning conditions and for T≥B⁵, PMEVI-DT attains the leading √(BSAT) rate with a subleading term growing as T^(9/20), up to logs. Its model-based planning can operate without a supplied span.
- **Lu et al. · 12 Dec 2026** · [Theorem 2 and Section 6 on p. 17, p. 2](<https://arxiv.org/pdf/2612.20059v1#page=2>) — With a generative model, the authors obtain the optimal sample scale SA B/ε² up to logs using O(SA log(2B/ε)) memory. They explicitly leave an extension to online reinforcement learning and removal of the logarithmic memory factor for future research.

Access to independently sampled transitions at chosen state-action pairs changes the exploration problem and leads to a separate question about simulator sample complexity.

## Source

Zihan Zhang, Qiaomin Xie · [Sharper Model-free Reinforcement Learning for Average-reward Markov Decision Processes](<https://arxiv.org/pdf/2306.16394v1#page=2>) · arXiv 2306.16394v1 · Section 1, fundamental question, online case, with Theorem 1 on p. 11 and model on pp. 5–6, p. 2.

[Earlier broad model-free regret question · 2019 preprint, Section 6, p. 8](<https://arxiv.org/pdf/1910.07072v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-459) · [All questions](../../../README.md)
