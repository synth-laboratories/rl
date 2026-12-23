# Can a bandit ration feedback slots without knowing the horizon or delays?

FRL-559 · Revision 1 · Open question · Adapted from the formulation of 25 Mar 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-559.html)

Exploration › Adversarial bandits with delayed feedback · Fixed capacity and irrevocable tracking with unknown delays · Expected regret against the best fixed arm

A late report occupies space that could have gone to a more useful one. How much does a learner lose when it must commit to tracking each report before it knows the wait?

## Formulation

An oblivious adversary fixes K-arm loss vectors ℓₜ in [0,1]ᴷ and nonnegative integer delays dₜ. A learner knows the arm count K≥2 and tracking capacity C≥1. It starts with an empty tracking set. At round t it chooses an arm and may admit index t if fewer than C slots are occupied. Every admitted index s remains in the set until the end of round s+dₛ, when its index and the loss of the arm played at s are revealed and its slot is freed. New admissions precede all same-round releases. The learner receives no signal for an untracked round and does not know individual delays before feedback arrives. It receives no horizon T, total delay D=Σₜ₌₁ᵀdₜ, maximum delay, or bound on the peak number of outstanding trials. The total D includes all trials in the evaluated prefix, even untracked trials and reports arriving after T.

$$
R_T\le\widetilde O\!\left(\left(\frac{T(D+T)K}{C}\right)^{1/3}+\sqrt{(D+T)\log K}\right)
$$

Can one algorithm with only K and C as inputs achieve this bound with universal constants and a fixed polylogarithmic factor in T and K, for each deterministic T≥3 and every prefix with dₜ≤T and C≤(D+T)/√(TK)? R_T is cumulative loss in expectation over all learner randomization, including admission, minus the loss of the best fixed arm in hindsight. This selects the finite-arm problem and the known-T,D rate and capacity range from the authors’ broader direction.

## What the evidence establishes

- **Ryabchenko et al. · 26 Jun 2025** · [Corollary H.2, with Theorem H.1 on pp. 39–40, p. 40](<https://arxiv.org/pdf/2503.19856v2#page=40>) — With known T and D, the authors bound regret by 4[T(D+T)K/C]^(1/3)+2√((D+T) log K) in the displayed capacity range. Both quantities enter the tuning. The proceedings version gives this as Corollary 33 on p. 39.
- **Ryabchenko et al. · 26 Jun 2025** · [Corollary H.3, pp. 40–41, p. 40](<https://arxiv.org/pdf/2503.19856v2#page=40>) — A batching scheduler can instead use an advance upper bound on the largest delay. It has a regret term depending on that bound and assumes at least two slots.
- **Zimmert & Seldin · Aug 2020** · [Theorems 1–2, pp. 4–5, p. 4](<https://proceedings.mlr.press/v108/zimmert20a/zimmert20a.pdf#page=4>) — An anytime adversarial bandit algorithm adapts to arbitrary delays with no hard tracking cap. Its delay statistics use the ordinary indexed-arrival feedback process.
- **Ryabchenko et al. · 9 Nov 2026** · [Appendices F–G, pp. 24–25, and Remark 4.2, p. 8, p. 24](<https://arxiv.org/pdf/2606.11711v2#page=24>) — The convex optimization procedure that adapts to an unknown peak backlog observes untracked arrivals and can clear pending rounds on restarts. A version retaining admitted rounds uses a supplied peak bound or the current delay.
- **Xiang et al. · 17 Aug 2026** · [Algorithm 1 and Theorem 6, with the protocol on p. 3, p. 6](<https://arxiv.org/pdf/2608.16216v1#page=6>) — An adaptive convex bandit algorithm for C≥ln T+1 can handle unknown total delay. It uses the horizon, a clock for all releases and the option of clearing pending rounds.

The hard cap applies on every run. Admitted rounds must stay until release, even if the learner changes its tuning. Untracked rounds send no completion notices. The instance conditions are used only to evaluate the regret bound.

## Source

Alexander Ryabchenko, Idan Attias, Daniel M. Roy · [Capacity-Constrained Online Learning with Delays: Scheduling Frameworks and Regret Trade-offs](<https://arxiv.org/pdf/2503.19856v2#page=15>) · arXiv 2503.19856v2 · Section 6, Discussion and Future Work, with Corollary H.2, p. 40, p. 15.

[Original direction · March 2025 preprint, p. 15](<https://arxiv.org/pdf/2503.19856v1#page=15>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-559) · [All questions](../../../README.md)
