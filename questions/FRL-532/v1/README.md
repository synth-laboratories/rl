# Do choices reveal both present bias and beliefs about future impatience?

FRL-532 · Revision 1 · Open question · Adapted from the formulation of 16 May 2019 · [FrontierRL](https://frontierrltheory.com/questions/frl-532.html)

Learning theory › Structural dynamic choice · Partially naive stationary logit choices · Generic global identification

A partially naive decision maker underestimates how strongly her future selves will favor immediate rewards. A pattern of choices can reflect her current preferences, her expectations or her rewards.

## Formulation

Consider a stationary infinite-horizon logit decision model with actions {0,…,I} and finite observed states Xᵣ×Xₑ, each factor of size at least two. Fix the reference payoff at zero. The other deterministic flow payoffs depend on xᵣ only. Payoff shocks are independent unit-scale type-I extreme values. All entries of the known action-specific transition matrices Q are strictly positive. At each xᵣ, any two distinct xₑ values give different next-state laws for at least one action. Each self discounts a payoff j periods ahead, j ≥ 1, by βδʲ. It believes its future selves will use β̃ instead of β and correctly predict that same bias for later selves. Use stationary perception-perfect behavior as in Fang and Wang. The perceived future profile must be optimal for the believed bias given that profile. Current choice uses the actual bias given the perceived future profile. All three true parameters lie strictly between zero and one, and β is strictly smaller than β̃. Observe exact conditional choice probabilities p and exact transitions.

$$
I(|X_e|-1)|X_r|\ge 4\quad\Longrightarrow\quad|\mathrm{ID}_{\beta,\widetilde\beta,\delta}(p,Q)|=1\quad\text{generically}
$$

For each fixed choice of cardinalities satisfying the displayed condition, does global identification hold for Lebesgue almost every admissible tuple of free payoff entries, free transition coordinates and true discount parameters? Use natural coordinates in the corresponding affine space. For each such tuple require the conclusion for every stationary perception-perfect choice law it generates, when one exists. The identified set comprises every triple for which some normalized payoffs with the same exclusion and some stationary perception-perfect behavior rationalize p at the same Q. Allow alternative triples with positive β ≤ β̃ ≤ 1 and δ strictly between zero and one.

## What the evidence establishes

- **Abbring & Daljord · 3 Jul 2019** · [Section 1 and footnote 7, followed by Section 2, p. 4](<https://arxiv.org/pdf/1905.07048v2#page=4>) — The comment counts the distinct exclusions after differencing and shows why the original argument over almost all unrestricted data vectors does not establish generic identification on model-generated data.
- **Fang & Wang · May 2015** · [Assumption 5 and Proposition 2, pp. 14–15, and Definitions 2–3 on pp. 5–6, p. 14](<https://bpb-us-w2.wpmucdn.com/web.sas.upenn.edu/dist/3/517/files/2018/11/Fang_et_al-2015-International_Economic_Review-27c2ltk.pdf#page=14>) — The original argument uses variation in transitions at common immediate payoffs. The later comment corrects the equation count and challenges the original genericity argument.
- **Abbring et al. · 9 Jul 2025** · [Section 4.3, Theorem 5, and p. 3 footnote 1, p. 19](<https://arxiv.org/pdf/2507.07286v1#page=19>) — For stationary sophisticated preferences with β̃=β, exclusion restrictions yield a finite polynomial-root bound under the stated conditions. The footnote distinguishes the unresolved partially naive model.
- **Tsubota · 31 Oct 2024** · [Theorem 1, and Theorem 2 on PDF p. 24, p. 15](<https://arxiv.org/pdf/2111.10721v4#page=15>) — Point identification uses a finite horizon, a terminal condition and variation across choice periods. The published result concerns a sophisticated agent.
- **Mahajan et al. · Feb 2026** · [Section 3.3, Proposition 4, p. 23](<https://www.restud.com/wp-content/uploads/2026/02/restud.pdf#page=23>) — A three-period model with its own exclusion restrictions and observations of subjective transition beliefs yields a sharp identified set for the three partially sophisticated discount parameters.

The authors ask about genericity in the model parameters. This version fixes Lebesgue measure, strictly positive transitions, a strict interior true bias triple and the conclusion for every induced stationary law. The condition on transition rows applies to every pair within each payoff group. Genericity in the larger space of unrestricted datasets would give a different statement.

## Source

Jaap H. Abbring, Øystein Daljord · [A Comment on “Estimating Dynamic Discrete Choice Models with Hyperbolic Discounting” by Hanming Fang and Yang Wang](<https://arxiv.org/pdf/1905.07048v2#page=9>) · arXiv 1905.07048v2 · International Economic Review 61(2), 2020 · Section 3, final paragraph, pp. 9–10, and International Economic Review p. 570, p. 9.

[Abbring and Daljord · final paragraph](<https://arxiv.org/pdf/1905.07048v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-532) · [All questions](../../../README.md)
