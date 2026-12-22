# Can stationary transitions give log-free minimax episodic regret?

FRL-287 · Revision 1 · Open question · Posed 29 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-287.html)

Learning theory › Episodic regret · Stationary transitions · Expected regret

When a transition law is shared across the stages of an episode, samples from one stage can inform decisions at other stages. The remaining question is whether this sharing yields the exact minimax leading regret rate.

## Formulation

Consider online learning in a finite H-step episodic MDP with S states and A actions. The same unknown transition kernel P governs every stage. Known deterministic rewards rₕ(s,a) lie in [0,1] and may depend on the stage. Each episode starts with an independent draw from an unknown fixed distribution μ. The learner knows S, A, H, K and all reward tables. Based on past interaction it chooses a time-dependent Markov policy for each episode and observes states, actions and rewards while executing it. Let R_K sum the differences between optimal and played-policy values from the observed initial states over K episodes.

$$
\sup_M\mathbb E_M R_K=O(H\sqrt{SAK})
$$

Does there exist an algorithm, a universal constant C and a polynomial threshold p(S,A,H) such that the displayed expected-regret bound holds uniformly over these MDPs whenever K≥p(S,A,H)? The source calls for extending its log-free result to homogeneous dynamics. Using the stationary-transition lower bound and allowing a polynomial burn-in are the editorial formulation of that extension. No logarithmic factors multiply the leading term.

## What the evidence establishes

- **Domingues et al. · Mar 2021** · [Appendix C, adaptation of Theorem 9, p. 18](<https://proceedings.mlr.press/v132/domingues21a/domingues21a.pdf#page=18>) — Adapts the stage-dependent lower-bound proof to homogeneous transitions and rewards, establishing Ω(H√SAK) in the stated regimes of sufficiently large horizon and episode count.
- **Lee & Oh · 19 Jun 2026** · [Corollary 11, p. 10](<https://arxiv.org/pdf/2605.05102v3#page=10>) — For the homogeneous transition and mean-reward model with value bound H, gives a worst-case expected leading term O(H√(SAK log(KH) log(HSA))) when K is known.
- **Zamir et al. · 29 Oct 2026** · [Theorem 6.1, p. 7](<https://arxiv.org/pdf/2610.40165v1#page=7>) — For stage-dependent transitions, obtains expected regret O(√(H³SAK)+H³S²A(log K)²), removing logarithmic factors from the leading term in that model.
- **Chen · 15 Dec 2026** · [Section 8, Discussion, p. 20](<https://arxiv.org/pdf/2612.21737v2#page=20>) — Disproves the log-free √SAK leading rate when total episode reward is bounded by one, even beyond a parameter-dependent burn-in for sufficiently large K. The discussion identifies the per-step-normalized homogeneous-transition problem as a separate open question.

When total episode reward is capped at one, a newer lower bound rules out uniform O(√SAK) regret even beyond any burn-in depending only on the model dimensions. Here individual rewards are bounded by one and an episode can pay up to H.

## Source

Guy Zamir, Victor Boone, Matthew Zurek, Yudong Chen · [Closing the Log Gap: Minimax-Optimal Regret for Episodic RL](<https://arxiv.org/pdf/2610.40165v1#page=12>) · arXiv 2610.40165v1 · Section 8, Conclusion, p. 12.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-287) · [All questions](../../../README.md)
