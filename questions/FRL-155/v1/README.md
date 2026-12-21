# Can a learner ignore distractions that persist across steps?

FRL-155 · Revision 1 · Open question · Posed 23 Oct 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-155.html)

Representation learning › Learning under distractors · Exogenous block MDPs · PAC episode complexity

A small hidden state can control the task while a much larger process generates distractions that persist over time. Can a learner act well with a number of episodes independent of the size of that second process?

## Formulation

In an H-stage exogenous block MDP, each episode starts from a fixed product law on a controllable state s with S possible values and a distractor state ξ of unrestricted size. Given the current pair and action, the next controllable state has an unknown stochastic law depending only on the stage, s and the action, while the distractor evolves by its own unknown Markov law. The factors transition independently conditional on those inputs. Distinct latent pairs have disjoint observation supports. The law of the reward in [0,1] depends only on the stage, s and the action. A finite supplied decoder class Φ contains the map from observations to s. The learner sees only observations, actions and rewards from fresh episodes, with no intermediate resets or latent labels.

$$
V^*-V^{\hat\pi}\le\epsilon,\qquad N\le\operatorname{poly}(S,|A|,H,\log|\Phi|,1/\epsilon,\log(1/\delta))
$$

Does a single learner use the displayed number of episodes and achieve the value bound with probability at least 1−δ for every model and every ε,δ in (0,1)? Value is expected total reward and V* is the best value over policies using the observed history. Computation is unrestricted. The formulation combines the original block observation assumption with the later version in which reward depends only on the controllable state and action.

## What the evidence establishes

- **Mhammedi et al. · 26 Apr 2024** · [Section 3.3, Assumption 3.3 and Corollary 3.1, p. 7](<https://arxiv.org/pdf/2404.15417v2#page=7>) — SimGolf learns under stochastic controllable dynamics and general distractor dynamics using a polynomial number of training samples if it can restart from a previously visited state.
- **Efroni et al. · 6 Mar 2022** · [Theorem 1, with the near-deterministic condition on p. 7, p. 8](<https://arxiv.org/pdf/2110.08847v2#page=8>) — Predictive Path Elimination builds a policy cover from ordinary episodes under near-deterministic controllable dynamics and a realizable inverse path prediction class.
- **Efroni et al. · Jul 2022** · [Theorem 4.1, p. 12](<https://proceedings.mlr.press/v178/efroni22a/efroni22a.pdf#page=12>) — ExoRL permits stochastic dynamics and time-correlated distractions with a reachability parameter when the state factors are already observed as coordinates. The learner must identify which coordinates are controllable.
- **Levine et al. · Aug 2025** · [Theorem 3.1, p. 12](<https://rlj.cs.umass.edu/2025/papers/RLJ_RLC_2025_297.pdf#page=12>) — CRAFT learns an endogenous decoder with deterministic controllable dynamics from two supplied action-free datasets whose behavior policies meet separation and coverage assumptions.

Intermediate resets, hindsight state labels and observed state coordinates each change the learning protocol.

## Source

Philip Amortila, Dylan J. Foster, Nan Jiang, Akshay Krishnamurthy, Zakaria Mhammedi · [Reinforcement Learning under Latent Dynamics: Toward Statistical and Algorithmic Modularity](<https://arxiv.org/pdf/2410.17904v1#page=16>) · arXiv 2410.17904v1 · Section 5, Statistical modularity, question (ii), p. 16.

[Earlier stochastic-dynamics formulation · October 2021 preprint, p. 10](<https://arxiv.org/pdf/2110.08847v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-155) · [All questions](../../../README.md)
