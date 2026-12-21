# Can imitation avoid a horizon penalty if the model fits the expert’s values?

FRL-083 · Revision 1 · Open question · Posed 31 Jul 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-083.html)

Imitation learning › Value-based imitation · Interactive reward-free episodes · Episode complexity

A learner can ask an expert what it would do and has a class that can represent the expert’s action values. When the total reward stays bounded, do longer episodes still require many more training episodes?

## Formulation

Use an unknown H-stage Markov decision process with finite states, at least two actions and a fixed initial law. The hidden deterministic stage rewards are nonnegative and sum to at most one on every feasible trajectory. A supplied finite class Q of action-value sequences in [0,1] contains the values of a possibly stochastic, suboptimal nonstationary Markov expert. These are the expected returns from taking an action and then following the expert. Before each episode the learner chooses a rollout policy from past interaction. On its trajectory it may request at most one independent expert action draw per visited state and stage. The output policy acts without expert access.

$$
\Pr\{J(\pi^E)-J(\widehat\pi)\le\varepsilon\}\ge1-\delta,\quad N\le\operatorname{poly}(\log(eH),|A|,\log|\mathcal Q|,1/\varepsilon,\log(1/\delta))
$$

Can one learner attain this guarantee for every such process and expert with only the supplied value class and action annotations? J is expected total reward. Count every independently started rollout, including ones cut short or without annotations. A full episode may carry up to H annotations. The polylogarithmic horizon dependence is an editorial benchmark for nearly horizon-free. Allow unrestricted computation to isolate episode complexity.

## What the evidence establishes

- **Viano et al. · 13 Nov 2026** · [Theorem I.1 and Algorithm 4 on p. 63, p. 64](<https://arxiv.org/pdf/2607.29617v2#page=64>) — Q-OVI uses one rollout per expert query, with one group of rollouts per stage. Its bound on both counts has cubic horizon and inverse-square accuracy dependence, up to logarithms at bounded total reward.
- **Foster et al. · 30 Nov 2024** · [Corollary 3.1 and Proposition 3.1 on p. 11, p. 10](<https://arxiv.org/pdf/2407.15007v2#page=10>) — Log-loss behavior cloning has horizon-independent demonstration complexity at bounded total reward when the supplied class contains the expert’s policy, including stochastic experts.
- **Li et al. · 1 Feb 2026** · [Corollary 5.2 and Theorem 5.1 on p. 6, p. 7](<https://arxiv.org/pdf/2510.09487v3#page=7>) — Model-based adversarial imitation bounds expert demonstrations and environment episodes separately. The bounds have no explicit horizon factor and use transition class complexity plus transition, reward and optimal-policy realizability.
- **Amortila et al. · 18 Jul 2022** · [Theorem 3.1, p. 4](<https://arxiv.org/pdf/2207.08342v1#page=4>) — DELPHI’s expert-call bound is horizon independent. It observes rewards, uses local resets and assumes a deterministic expert with linear state values. Its environment sample bound is polynomial in the horizon.

A bound using rewards, resets or a class containing the expert’s policy changes the imitation problem.

## Source

Luca Viano, Antoine Moulin, Audrey Huang, Volkan Cevher, Philip Amortila, Dylan J. Foster · [When Does On-Policy Interaction Help? Representational Tradeoffs in Value-Based Imitation Learning](<https://arxiv.org/pdf/2607.29617v2#page=12>) · arXiv 2607.29617v2 · Section 6, second future direction, p. 12.

[Original formulation · 31 July 2026 preprint, p. 12](<https://arxiv.org/pdf/2607.29617v1#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-083) · [All questions](../../../README.md)
