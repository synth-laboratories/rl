# Do optimal action values suffice when a short history reveals the state?

FRL-087 · Revision 1 · Open question · Posed 8 Feb 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-087.html)

Partial observability › Rich observation learning · Short-window decodability · Near-optimal policy episodes

A short window of observations and actions can identify a hidden state. Is it enough to provide candidate action-value functions containing the optimal one?

## Formulation

Consider an episodic POMDP with horizon H, at most S latent states, A actions and a finite observation alphabet of unrestricted size. Each episode starts from the same unknown initial law. Transitions and emissions are unknown. At each step, the current observation and the previous m−1 observation–action pairs, or the whole shorter history, determine the latent state on each reachable trajectory through an unknown stage-specific decoder. Stage rewards are deterministic functions of the observation and sum to at most one per episode. The learner sees observations, actions and rewards in fresh episodes. It can evaluate a supplied finite class F of window-based action-value functions containing the optimal Q-function. The learner receives no additional model or decoder class.

$$
N_{\mathrm{episodes}}\le\operatorname{poly}(S,H,A^m,1/\varepsilon,\log(|\mathcal F|/\delta))
$$

Can a learner return a policy whose value is within ε of the best full-history policy with probability at least 1−δ, using the displayed episode bound uniformly over the observation alphabet size? The finite-class polynomial target is a statistical formulation of the authors’ question about removing generalized Bellman completeness.

## What the evidence establishes

- **Efroni et al. · Jul 2022** · [Theorem 4.1 and Proposition 5.1 on p. 7, p. 5](<https://proceedings.mlr.press/v162/efroni22a/efroni22a.pdf#page=5>) — The m-GOLF sample guarantee uses an auxiliary class containing the Bellman backups of the supplied value functions. A two-step decodable example gives an observation-dependent sample cost for OLIVE.
- **Chen et al. · 16 Dec 2022** · [Section 5, Decodable low-rank POMDPs, p. 12](<https://arxiv.org/pdf/2209.14990v2#page=12>) — Theorems 9 and 10 give polynomial episode complexity in Aᵐ, H, S and the observation count for tabular decodable POMDPs. With rich observations the bound uses the complexity of a supplied realizable model class.
- **Mhammedi et al. · 26 Apr 2024** · [Section 3.2, Theorem 3.1, p. 5](<https://arxiv.org/pdf/2404.15417v2#page=5>) — In an MDP with suitable coverability, optimal-Q realizability suffices for sample-efficient learning when the learner can resume from previously visited states.

A supplied decoder or model class and the ability to restart from an intermediate state each give the learner additional information or access.

## Source

Yonathan Efroni, Chi Jin, Akshay Krishnamurthy, Sobhan Miryoosefi · [Provable Reinforcement Learning with a Short-Term Memory](<https://proceedings.mlr.press/v162/efroni22a/efroni22a.pdf#page=8>) · ICML 2022 · Section 6, second open question, p. 8.

[Original formulation · February 2022 arXiv v1, p. 12](<https://arxiv.org/pdf/2202.03983v1#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-087) · [All questions](../../../README.md)
