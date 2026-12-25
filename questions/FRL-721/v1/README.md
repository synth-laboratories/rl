# Can a single best-of-both-worlds Bandits with Knapsacks algorithm attain O(log(T/B)) adversarial competitiveness when B = o(T), and does oracle-efficient best-of-both-worlds contextual BwK exist?

FRL-721 · Revision 1 · Open question · Adapted from the formulation of 28 Feb 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-721.html)

Exploration › Bandits with knapsacks · Sublinear-budget and contextual BwK across stochastic and adversarial inputs · Simultaneous stochastic regret and adversarial competitive ratio

Best-of-both-worlds algorithms for standard and replenishable Bandits with Knapsacks match optimal adversarial ratios only when budgets scale linearly (B = Ω(T)), degrading polynomially by T/B whenever B = o(T). Moreover, oracle-efficient best-of-both-worlds or approximately stationary contextual BwK over general policy classes remains open.

## Formulation

In contextual Bandits with Knapsacks over T rounds with K arms, d resources with initial budgets B_1 = ... = B_d = B in [√T, T], and policy class Π ⊆ [K]^X, at round t context x_t arrives, the learner picks arm a_t, observes reward r_t(a_t) in [0, 1] and resource consumption c_t(a_t) in [0, 1]^d (or [−1, 1]^d when replenishable), and stops upon exhausting any budget. Let OPT_FD be the best fixed distribution over Π (or [K]) in hindsight.

$$
\mathrm{Reg}_T^{\mathrm{stoch}}=\widetilde{O}\!\bigl(\mathrm{OPT}\sqrt{K/B}+\sqrt{KT}\bigr)\quad\wedge\quad \mathrm{CR}_T^{\mathrm{adv}}=O\!\bigl(\log(T/B)\bigr)\ \text{for }B=o(T).
$$

Across every budget regime B in [√T, T], does a single best-of-both-worlds algorithm (for standard and replenishable BwK) simultaneously achieve optimal stochastic regret and the optimal O(log(T/B)) or O(log T) adversarial competitive ratio without knowing B/T or the environment type? Over a general policy class Π accessed only via an offline ERM or cost-sensitive classification oracle, does an oracle-efficient best-of-both-worlds contextual BwK algorithm exist?

## What the evidence establishes

- **Badanidiyuru et al. · 27 Feb 2014** · [Section 1, Theorem 1, p. 3, and Section 8, pp. 14–15, p. 15](<https://arxiv.org/pdf/1402.6779v1#page=15>) — Introduces stochastic contextual bandits with resource constraints and poses combining provable regret bounds with computational efficiency as the main open question.
- **Agrawal et al. · 10 Jun 2015** · [Section 1, p. 2, and Section 2, Theorems 1–2, p. 4, p. 4](<https://arxiv.org/pdf/1506.03374v1#page=4>) — Achieves oracle-efficient stochastic contextual bandits with knapsacks via an optimization oracle, leaving adversarial and best-of-both-worlds contextual BwK open.
- **Immorlica et al. · 28 Nov 2018** · [Section 1, pp. 3–5, and Section 8, p. 36, p. 36](<https://arxiv.org/pdf/1811.11881v1#page=36>) — Pins down the tight Θ(log T) adversarial BwK competitive ratio via LagrangeBwK and poses best-of-both-worlds and contextual extensions as open questions.
- **Castiglioni et al. · 28 Feb 2022** · [Section 1, p. 1, Lemma 4.3, p. 4, and Section 8.1, p. 9, p. 9](<https://arxiv.org/pdf/2202.13710v1#page=9>) — Gives the first best-of-both-worlds primal-dual BwK framework with competitive ratio T/B, which is constant only when B = Ω(T) and degrades polynomially for B = o(T).
- **Fikioris & Tardos · 28 Feb 2023** · [Section 1, pp. 2–4, p. 3](<https://arxiv.org/pdf/2302.14686v1#page=3>) — Interpolates between stochastic and adversarial BwK under approximate stationarity while highlighting the sharp gap when per-round budget ρ = B/T is small.
- **Bernasconi et al. · 14 Jun 2023** · [Section 5, Corollary 5.6, p. 8, and Section 6, pp. 9–10, p. 9](<https://arxiv.org/pdf/2306.08470v1#page=9>) — Extends best-of-both-worlds BwK to replenishable resources under linear-budget scaling, leaving small-budget adversarial rates and negative-reward adversarial cases open.

Best-of-both-worlds algorithms whose adversarial competitive ratio degrades as O(T/B) when B = o(T), purely stochastic oracle-efficient contextual BwK, or exponential-time distributions over Π do not resolve the problem.

## Source

Giannis Fikioris, Éva Tardos · [Approximately Stationary Bandits with Knapsacks](<https://arxiv.org/pdf/2302.14686v1#page=3>) · arXiv 2302.14686v1 · Section 1, pp. 2–4, p. 3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-721) · [All questions](../../../README.md)
