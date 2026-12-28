# Can preference learning match both the best query exponent and the smaller dimension?

FRL-848 · Revision 1 · Open question · Adapted from the formulation of 12 Mar 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-848.html)

Learning theory › Preference learning · Bayesian episodic control with optional queries · Regret and comparison count

Preference-based Thompson sampling gives two bounds on the query budget. One gives a better dependence on the number of rounds, and the other uses a smaller notion of eluder dimension. The authors ask whether these gains can be combined.

## Formulation

Use the finite-horizon Bayesian MDP of Section 5. Unknown dynamics and a bounded additive reward are drawn from known priors supported on the source classes. In each round the learner rolls out two policies from the fixed start, observes both trajectories and may then buy one comparison from the known regular link applied to their latent reward difference. The transition data are available even without a query. Let ℛ̃ be the class of trajectory-pair reward differences, and use the ℓ₁ eluder dimension of Definitions 5.1–5.2.

$$
\operatorname{BayesRegret}_T=\widetilde O(T^{1-\beta}),\qquad \operatorname{BayesQueries}_T=\widetilde O\!\left(T^{2\beta}\dim_1(\widetilde{\mathcal R},\varepsilon/2)\right),\qquad \varepsilon=T^{-\beta},\quad 0<\beta<1/2
$$

For each interior trade-off β strictly between 0 and 1/2, can one algorithm attain both bounds under the same priors, oracle and comparator? BayesRegret sums both policies’ expected value shortfalls. BayesQueries counts purchased judgments in expectation. The display singles out T and the eluder factors as in the source discussion. Retain the other regret terms from Theorem 5.4 and allow the source link and bracketing factors. The interior range and allowing algorithms beyond PbTS are editorial choices.

## What the evidence establishes

- **Wu & Sun · 12 Mar 2024** · [Theorem 5.4 and subsequent discussion; Theorem 4.3 supplies the contextual lower bound, p. 9](<https://arxiv.org/pdf/2310.14554v2#page=9>) — The episodic result gives the better of T^(β+1/2) with ℓ₁ dimension and T^(2β) with ℓ₂ dimension, after suppressing the other factors. The contextual lower bound identifies the T exponent alone.
- **Schlaginhaufen et al. · Dec 2025** · [Section 4.2, Theorem 4.1 and ensuing query discussion, p. 8](<https://papers.neurips.cc/paper_files/paper/2025/file/11f3fe998aed32d771dd4a4a25d3dd57-Paper-Conference.pdf#page=8>) — For linear trajectory rewards, a design method preserves a high-probability regret bound and selects comparisons in batches. Its theorem does not establish the general ℓ₁ query bound.
- **Yahmed et al. · 30 Sept 2026** · [Section 5, Theorem 5.1, p. 6](<https://arxiv.org/pdf/2609.39351v1#page=6>) — GINOP obtains first-order regret with a logistic-specific complexity in a one-step bandit model. It receives a comparison in each round.

The contextual query lower bound addresses the T exponent. Linear special cases and one-step bandits with feedback on every duel leave the class-general simultaneous upper bound open.

## Source

Runzhe Wu, Wen Sun · [Making RL with Preference-based Feedback Efficient via Randomization](<https://arxiv.org/pdf/2310.14554v2#page=9>) · arXiv 2310.14554v2 (ICLR 2024) · Section 5.2, discussion following Theorem 5.4, PDF and printed p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-848) · [All questions](../../../README.md)
