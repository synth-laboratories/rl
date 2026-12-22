# Can reward-only adversarial multiplayer bandits improve the player-count exponent?

FRL-474 · Revision 1 · Open question · Posed 2 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-474.html)

Learning theory › Multiplayer bandits · Adversarial, reward-only · Minimax regret

When each player observes only their own reward, collisions interfere with both learning and coordination. A recent square-root time bound pays an additional factor in the number of players relative to centralized play.

## Formulation

There are m labeled players and K arms, with K≥2m≥4 and integer horizon T≥1. All know their labels, m, K, T and the synchronous clock. An oblivious adversary fixes a T-by-K reward matrix r with entries in [0,1]. Each player chooses one arm and sees its reward if alone on it, or zero on collision. Each player observes only its own actions and received rewards. A fixed public protocol or table is chosen before the adversary fixes r and is known to it. Players have independent private randomness and no separate message channel or shared random seed. Let R_T(π,r) be the cumulative reward of the best fixed m-arm set in hindsight minus the expected total observed reward under local strategy profile π, conditional on the fixed table.

$$
\exists\delta\in(0,1]:\quad\inf_{\pi}\sup_r R_T(\pi,r)=\widetilde O(m^{3/2-\delta}\sqrt{KT})
$$

Does the player exponent admit a uniform polynomial saving of any fixed positive amount? Gan asks whether the additional factor m is necessary. The formula selects a polynomial improvement as the quantitative target, with fixed powers of logarithms of 2Km(T+1) allowed and constants uniform in m, K and T. The centralized scaling corresponds to δ=1. The restriction K≥2m isolates the sparse multiple-play regime.

## What the evidence establishes

- **Audibert et al. · 29 Mar 2013** · [Theorem 4 and preceding lower bound on p. 11, p. 12](<https://arxiv.org/pdf/1204.4710v2#page=12>) — The centralized combinatorial semi-bandit upper bound is at most a universal constant times the square root of mKT. The preceding lower-bound discussion establishes this scale for worst-case combinatorial action families.
- **Lattimore et al. · Dec 2018** · [Theorem 2, p. 7](<https://papers.nips.cc/paper_files/paper/2018/file/de03beffeed9da5f3639a621bcab5dd4-Paper.pdf#page=7>) — A matching centralized lower bound for the full family of m-element sets is shown when K is an integer multiple of m, K/m is at least eight, and T is at least both m and K/m.
- **Bubeck et al. · Jul 2020** · [Theorem 21, p. 23](<https://proceedings.mlr.press/v125/bubeck20c/bubeck20c.pdf#page=23>) — With private randomness and no collision reports, the earlier general multiplayer bound grows as T to the power 1 minus 1/(2m), up to logarithms and other parameters.
- **Gan · 12 Nov 2026** · [Theorem 1, p. 4](<https://arxiv.org/pdf/2610.05688v3#page=4>) — Gan's bound is m to the power 3/2 times the square root of KT times a squared logarithm, uniformly over fixed reward matrices. The paper links a Lean formalization of this regret guarantee.

An adaptive adversary or a real-time report of each collision would change the feedback or adversary assumptions.

## Source

Chenyu Gan · [Square-Root Regret for Adversarial Multiplayer Bandits without Collision Information or Shared Randomness](<https://arxiv.org/pdf/2610.05688v3#page=11>) · arXiv 2610.05688v3 · Section 2.6, Open problems, p. 11.

[Original formulation · November 2026 preprint, p. 11](<https://arxiv.org/pdf/2610.05688v2#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-474) · [All questions](../../../README.md)
