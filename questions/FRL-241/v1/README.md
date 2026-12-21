# Does optimistic fictitious play keep total regret bounded in every finite zero-sum game?

FRL-241 · Revision 1 · Open question · Posed 20 Jun 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-241.html)

Learning theory › Learning in games · Simultaneous zero-sum self-play · Total external regret

Each player repeats the action favored by its payoff history, giving the most recent round extra weight. Can this small change keep the two players’ combined regret bounded indefinitely?

## Formulation

Let A be any finite two-player zero-sum payoff matrix, with row payoff xᵀAy and column payoff −xᵀAy. Start with zero scores and any mixed pair x₀, y₀. After each simultaneous round t the players see the exact vectors Ayₜ and −Aᵀxₜ. Each adds its vector to its score. For round t+1 it plays a pure action maximizing that score plus one extra copy of the latest vector. The extra copy affects only action choice. A tie may be resolved by any rule, including an adaptive or randomized one. Write Rᵢ(T) for player i’s external regret over rounds 1 through T against its best fixed action in hindsight.

$$
\sup_{T\ge1}\bigl(R_1(T)+R_2(T)\bigr)<\infty
$$

Is the sum bounded as T grows for every fixed finite game, any starting pair and any sequence of legal tie choices? The bound may depend on the game. Round zero seeds the update. The sum is T times the duality gap of the empirical pair from rounds 1 through T.

## What the evidence establishes

- **Lazarsfeld et al. · Dec 2025** · [Theorem 3.1, p. 4](<https://proceedings.neurips.cc/paper_files/paper/2025/file/b0323c5f6b91f1c4d3b03c578d560674-Paper-Conference.pdf#page=4>) — The total regret stays bounded in every two-by-two game with a unique interior Nash equilibrium, with arbitrary tie breaking. The larger games measured on p. 9 give empirical evidence.
- **Lazarsfeld et al. · Dec 2025** · [Theorem 3.2 and Appendix D, Definition D.2, p. 5](<https://proceedings.neurips.cc/paper_files/paper/2025/file/b0323c5f6b91f1c4d3b03c578d560674-Paper-Conference.pdf#page=5>) — Alternating fictitious play without the extra payoff vector incurs alternating regret of order at least √T in matching pennies for an irrational initial row probability between 3/4 and 1. Its payoff timing and regret definition differ from simultaneous play.
- **Abernethy et al. · 3 Nov 2026** · [Theorem 1.1, p. 4](<https://arxiv.org/pdf/2610.08768v2#page=4>) — For every integer k at least two, classical simultaneous fictitious play has a finite game with duality gap of order T to the power −1/k after a prescribed common first move and unique subsequent best responses. The authors formalized the construction in Lean.
- **Soleymani & Piliouras · 18 Sept 2026** · [Theorem 2.4, with Algorithm 1 on p. 10, p. 12](<https://arxiv.org/pdf/2609.21976v1#page=12>) — A multiplicative optimism rule attains bounded individual external regrets in all finite games with exact utility vectors under self-play. Its strategy is a smooth mixed response based on past centered utilities.

The guarantee concerns the empirical average of this simultaneous full-vector update, and every response after initialization is a pure maximizer.

## Source

John Lazarsfeld, Georgios Piliouras, Ryann Sim, Stratis Skoulakis · [Optimism Without Regularization: Constant Regret in Zero-Sum Games](<https://proceedings.neurips.cc/paper_files/paper/2025/file/b0323c5f6b91f1c4d3b03c578d560674-Paper-Conference.pdf#page=9>) · NeurIPS 2025 · Limitations, with Definition 2.3 and Remark 2.2 on p. 4, p. 9.

[June 2025 preprint, p. 12](<https://arxiv.org/pdf/2506.16736v1#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-241) · [All questions](../../../README.md)
