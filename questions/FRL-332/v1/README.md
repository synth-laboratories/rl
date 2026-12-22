# Can linear-memory episodic learning attain optimal regret from the first episode?

FRL-332 · Revision 1 · Open question · Posed 9 Oct 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-332.html)

Exploration › Memory-efficient exploration · Online episodic MDP · High-probability regret

A model-based algorithm can achieve a minimax regret rate throughout the training range. Existing learning algorithms using memory proportional to the number of tabular state-action-time entries require many more samples before their guarantees become optimal.

## Formulation

Consider an unknown tabular Markov decision process with S states, A actions and H steps per episode. The transition kernel and deterministic rewards in [0,1] may depend on the step but are fixed across episodes. The start of each episode may be chosen adversarially from the earlier interaction history. From previous episodes the agent learns a deterministic time-dependent Markov policy, then executes it from the assigned initial state, observing rewards and successor states along its own trajectory. Write R_K for the sum, over K episodes, of the optimal expected return minus the chosen policy’s expected return from that episode’s initial state. The agent may know S, A, H, K and a confidence parameter δ. Use at most O(SAH) tabular memory words.

$$
R_K\le \widetilde O\!\left(\min\{HK,\sqrt{H^3SAK}\}\right)
$$

Can one algorithm guarantee the displayed bound with probability at least 1−δ for every instance, allowed initial-state sequence and positive integer K? Only logarithmic factors in S, A, H, K and the reciprocal confidence are concealed. The full-range rate and storage budget specify the authors’ desired reduction in burn-in. The conventional tabular word count includes all working memory, retained observations and the current policy. A reward or value, a count and an index each occupy one word. The word count is uniform in K, and it permits compressed models. Using one arbitrary-precision scalar as an encoded history falls outside this storage convention.

## What the evidence establishes

- **Li et al. · 17 Oct 2022** · [Theorem 2 and equation (15), p. 11](<https://arxiv.org/pdf/2110.04645v2#page=11>) — A memory-efficient Q-learning algorithm achieves the optimal square-root term plus an additive term of order SAH⁶, up to logarithms. Its leading rate is guaranteed when the episode count exceeds order SAH⁹.
- **Zhang et al. · 29 Apr 2025** · [Theorem 1, p. 5](<https://arxiv.org/pdf/2307.13586v4#page=5>) — Monotonic value propagation achieves the displayed statistical rate throughout the sample range for independently sampled initial states. It maintains an empirical transition model whose storage can be quadratic in S.
- **Zhang et al. · 10 Mar 2026** · [Theorem 4.1, p. 8](<https://arxiv.org/pdf/2506.04626v2#page=8>) — A later model-free algorithm lowers logarithmic and policy-switching costs. Its optimal-regret regime still has a horizon-dependent burn-in of order SAH⁹ episodes.
- **Chen et al. · 30 Oct 2026** · [Section 5.11, Notes, p. 187 in printed numbering, p. 191](<https://arxiv.org/pdf/2610.41903v1#page=191>) — The October 2026 synthesis identifies full-range minimax regret for model-based online episodic learning and a remaining polynomial horizon cost in state-of-the-art model-free guarantees.

The quantitative storage budget is stronger than the source’s general definition of model-free learning, which uses sublinear space relative to storing a full S²AH-entry model. The question concerns online trajectories and permits no external storage or simulator queries.

## Source

Gen Li, Laixi Shi, Yuxin Chen, Yuejie Chi · [Breaking the Sample Complexity Barrier to Regret-Optimal Model-Free Reinforcement Learning](<https://arxiv.org/pdf/2110.04645v2#page=18>) · arXiv 2110.04645v2 · Section 5, first future direction, p. 18.

[Original formulation · October 2021 preprint, p. 18](<https://arxiv.org/pdf/2110.04645v1#page=18>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-332) · [All questions](../../../README.md)
