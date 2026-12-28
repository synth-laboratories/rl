# Can one learner adapt to both stable and adversarial action preferences?

FRL-849 · Revision 1 · Open question · Adapted from the formulation of 15 Jul 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-849.html)

Learning theory › Dueling actions · Statewise comparisons in an episodic MDP · Regret in two feedback regimes

The adversarial guarantee has the optimal episode exponent with known transitions. The authors ask for stochastic results and a single algorithm that can adapt to both regimes.

## Formulation

Use the known-transition version of a layered tabular episodic MDP with S states, K arms and H steps. The learner selects an ordered pair at each visited state, including self-pairs. The pair controls the transition. It observes the next state and one binary comparison, with no numerical loss. Loss is minus the mean of the chosen arms’ shifted Borda scores. Regret over T episodes compares to the best fixed pair policy in hindsight. In the stochastic case the preference kernel is fixed across episodes. Let Δ be the least positive optimal cost-to-go gap Q*(s,a)−V*(s) over reachable states and pairs in the fixed model, on instances with a positive gap.

$$
\mathbb E[R_T^{\rm adv}]\le\widetilde O(\min\{HT,(H^3SK)^{1/3}T^{2/3}\}),\qquad \mathbb E[R_T^{\rm stoch}]\le O(\operatorname{poly}(H,S,K,\Delta^{-1})\log^c(eT))
$$

Does one algorithm achieve both displayed bounds, for adversarial and stochastic sequences respectively, without being told the regime or Δ? The choice of known transitions, a fixed preference kernel and the gap-dependent polylogarithmic target specifies a first test of the author direction. The exponent c is universal. The source does not specify a gap exponent.

## What the evidence establishes

- **Tsuchiya et al. · 23 Oct 2026** · [Section 4.2, Theorem 1, PDF p. 7, and Section 6, Theorem 3, PDF p. 10, p. 7](<https://arxiv.org/pdf/2507.11706v2#page=7>) — Occupancy optimization attains the main adversarial rate, with a matching lower bound up to logarithms in the stated parameter range.
- **Akash et al. · 20 Mar 2026** · [Section 5.3, Theorems 5.3–5.4, pp. 9–10, p. 9](<https://arxiv.org/pdf/2603.18972v2#page=9>) — Gives simultaneous gap-dependent stochastic and sublinear adversarial bounds for a Borda objective in multi-dueling bandits with no transition process.
- **Dann et al. · 18 Feb 2023** · [Sections 2–4, feedback model and policy-optimization bounds, p. 2](<https://arxiv.org/pdf/2302.09408v1#page=2>) — Gives simultaneous stochastic and adversarial guarantees for finite-horizon tabular MDPs under scalar loss feedback.

One-step Borda duels omit pair-controlled transitions. Standard simultaneous stochastic and adversarial MDP results observe scalar costs. The unknown-transition overhead and policy-update questions impose different targets.

## Source

Taira Tsuchiya, Shinji Ito, Haipeng Luo · [From Dueling Bandits to Episodic MDPs: Learning with Adversarial Preference Feedback](<https://arxiv.org/pdf/2507.11706v2#page=11>) · arXiv 2507.11706v2 · Section 7, third direction, PDF and printed p. 11. known-transition benchmark in Theorem 1.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-849) · [All questions](../../../README.md)
