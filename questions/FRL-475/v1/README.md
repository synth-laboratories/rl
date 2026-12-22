# Can reward-only multiplayer bandits adapt to stochastic and adversarial rewards?

FRL-475 · Revision 1 · Open question · Posed 2 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-475.html)

Learning theory › Multiplayer bandits · Unknown reward regime · Simultaneous regret

A protocol that handles arbitrary reward sequences may incur far more regret on fixed stochastic instances. Can one locally informed strategy achieve the guarantees for both regimes?

## Formulation

There are m labeled players and K arms with 2≤m≤K−1, known m, K, T and a common clock. Each chooses one arm and sees only its own received reward, equal to the arm reward if alone on it and zero on collision. A fixed public protocol or table is known before the rewards are specified. Players have independent private randomness, no shared seed and no separate message channel. In one regime an oblivious adversary fixes the T-by-K reward matrix in [0,1]. In the other the arm rewards are independent across arms and rounds with fixed unknown laws ν on [0,1] and a positive top-m boundary gap. The regime is hidden. Let R_adv be expected team regret against the best fixed set in hindsight and R_sto be expected team regret against T times the sum of the m largest means.

$$
R_{\rm adv}=O(m^{3/2}\sqrt{KT}\log^2(2Km(T+1))),\quad R_{\rm sto}=O_{m,K,\nu}(\log(2T))
$$

For each m, K and T, the same local strategy profile, including its fixed public table if any, must attain both bounds. The adversarial constant is absolute, uniformly for matrices even when they depend on the public table. The logarithmic constant may depend on m, K and the fixed stochastic laws. Independent bounded arm draws and positivity of the boundary gap are explicit conventions for Gan's stochastic condition.

## What the evidence establishes

- **Zimmert & Seldin · 2 Mar 2022** · [Theorem 1, p. 9](<https://arxiv.org/pdf/1807.07623v6#page=9>) — A single-player Tsallis-INF policy achieves square-root worst-case regret and logarithmic gap-dependent pseudo-regret with a unique best arm.
- **Zimmert et al. · Jun 2019** · [Theorem 3, p. 5](<https://proceedings.mlr.press/v97/zimmert19a/zimmert19a.pdf#page=5>) — A single centralized multiple-play semi-bandit policy attains both logarithmic stochastic regret with a unique optimal arm set and square-root adversarial regret.
- **Huang et al. · Jul 2022** · [Theorem 5, p. 9](<https://proceedings.mlr.press/v178/huang22a/huang22a.pdf#page=9>) — A local-reward decentralized protocol attains logarithmic regret for Bernoulli arms with a positive boundary gap, without requiring the gap or the smallest arm mean.
- **Gan · 12 Nov 2026** · [Theorem 1, p. 4](<https://arxiv.org/pdf/2610.05688v3#page=4>) — Gan gives the adversarial bound without a shared random seed or direct message channel. The paper links a Lean development for that regret result.

A common random seed or an independent communication channel would enlarge the information available to the players.

## Source

Chenyu Gan · [Square-Root Regret for Adversarial Multiplayer Bandits without Collision Information or Shared Randomness](<https://arxiv.org/pdf/2610.05688v3#page=11>) · arXiv 2610.05688v3 · Section 2.6, Open problems, p. 11.

[Original formulation · November 2026 preprint, p. 11](<https://arxiv.org/pdf/2610.05688v2#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-475) · [All questions](../../../README.md)
