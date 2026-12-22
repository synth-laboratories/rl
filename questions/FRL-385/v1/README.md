# Can conservative continuing learners use only the ordinary diameter?

FRL-385 · Revision 1 · Open question · Posed 8 Feb 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-385.html)

Exploration › Conservative exploration · Continuing tabular RL · Safe-prefix regret

A continuing learner may be required to keep the expected performance of its past policies close to a known baseline while it learns. Existing guarantees assume every stationary policy can efficiently reach every state.

## Formulation

An unknown finite communicating MDP has S states, at most A actions per state, rewards in [0,1], and finite diameter D=max_{s≠s′} min_π E[τ_π(s′|s)], with hitting time τ and stationary deterministic π. Start at s_1. A stationary baseline π_b, its positive state-independent gain g_b and a finite bias h_b satisfying its Poisson equation are given. Given α,δ in (0,1), the learner observes one continuous trajectory and selects a full Markov policy π_t from the observed history including the current state before sampling its action. Define V_t^{π_{1:t}} as the expected reward sum on a fresh trajectory from s_1 under the realized sequence held fixed, and V_t^{π_b} for the repeated baseline. Write g* for optimal gain.

$$
\forall t\le T:\ V_t^{\pi_{1:t}}\ge (1-\alpha)V_t^{\pi_b},\quad Tg^*-\sum_{t=1}^Tr_t\le\widetilde O(P\sqrt T)
$$

Does a single learner satisfy both conditions on the same event of probability at least 1−δ for every horizon T and such MDP, where P is a universal polynomial of S,A,D,1/α,1/g_b and 1+span(h_b)? The suppressed factors are logarithmic in these quantities, T and 1/δ. The question instantiates the authors’ open question about ergodicity and worst-policy diameter. The parameter dependence, positive baseline gain and permission to supply T and a diameter upper bound are explicit editorial conventions.

## What the evidence establishes

- **Garcelon et al. · Aug 2020** · [Lemmas 2–4, p. 8](<https://proceedings.mlr.press/v108/garcelon20a/garcelon20a.pdf#page=8>) — CUCRL2 gives conservative exploration with square-root time regret when all stationary policies are ergodic and the guarantee can depend on the worst-policy diameter.
- **Yang et al. · 16 Mar 2022** · [Table 1, p. 3](<https://arxiv.org/pdf/2106.11692v2#page=3>) — An improved budget-based reduction gives conservative tabular RL regret bounds for fixed-length episodes that restart from their initial state.
- **Xu et al. · Apr 2023** · [Assumptions 2.2 and 2.3, p. 3](<https://proceedings.mlr.press/v206/xu23j/xu23j.pdf#page=3>) — A stronger within-episode baseline performance constraint is handled under a finite worst-policy diameter and a restriction on single-action utility loss.

This comparator is defined by a fixed sequence of selected policies run from the start state. Constraint violation in a signed cumulative cost or safety checked after episodic resets uses a different criterion.

## Source

Evrard Garcelon, Mohammad Ghavamzadeh, Alessandro Lazaric, Matteo Pirotta · [Conservative Exploration in Reinforcement Learning](<https://proceedings.mlr.press/v108/garcelon20a/garcelon20a.pdf#page=8>) · AISTATS 2020 · Section 4.2, discussion after Lemma 4, p. 8.

[Original formulation · February 2020 preprint, p. 8](<https://arxiv.org/pdf/2002.03218v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-385) · [All questions](../../../README.md)
