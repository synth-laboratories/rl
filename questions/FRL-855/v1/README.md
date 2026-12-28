# Can the same deployments achieve both stability guarantees?

FRL-855 · Revision 1 · Open question · Adapted from the formulation of 6 Sept 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-855.html)

Learning theory › Performative reinforcement learning · Policy-dependent dynamics · Simultaneous local and global stability

Weighted and unweighted per-state Hedge give separate guarantees for local and global stability. The question is whether one empirical mixture can satisfy both rates.

## Formulation

Consider a finite discounted Markov decision process with S states, A actions, a fixed initial law, discount γ, and rewards in [0,1]. Each deployment draws a stationary randomized policy π. An arbitrary measurable response sets its reward and transition kernel. Every induced transition row lies within ℓ₁ distance ε_P of one common reference row. The comparator is a single stationary randomized policy evaluated in the response to π. The global gap uses its value improvement. The local gap uses its action advantage under the deployed policy's discounted state occupancy, scaled by h = 1/(1−γ). The learner gets the exact action values and discounted state occupancy of each deployed policy in its induced model. The response map and reference kernel are unknown. The learner may know the radius ε_P. Let μ_T be uniform over the T realized deployments, counted with multiplicity.

$$
\mathrm{Gap}_{\mathrm{loc}}(\mu_T)\lesssim h^2\sqrt{S\ln A/T},\qquad \mathrm{Gap}_{\mathrm{glob}}(\mu_T)\lesssim h^2\sqrt{\ln A/T}+\gamma\epsilon_P h^3
$$

Prove that a single learner attains both displayed rates with universal constants for every admissible instance and deployment count, or give a lower bound that rules out such a guarantee. The test uses the pathwise rates of the two exact-feedback theorems. A lower bound in expectation also rules out the pathwise guarantee.

## What the evidence establishes

- **Mandal · 6 Sept 2026** · [Theorem 1, p. 7, and Theorem 3, p. 9, p. 7](<https://arxiv.org/pdf/2609.06467v1#page=7>) — Proves the two rates using different statewise Hedge updates.
- **Mandal · 6 Sept 2026** · [Lemmas 3–4, p. 7, p. 7](<https://arxiv.org/pdf/2609.06467v1#page=7>) — Exhibits local stability alongside a positive lower bound on every mixture's global gap on a survival chain.
- **Farina & Perdomo · 5 Nov 2026** · [Theorem 3, Section 3.1, pp. 8–10, p. 9](<https://arxiv.org/pdf/2602.24207v3#page=9>) — Derives mixture stability from online regret for performative prediction, where the frozen comparator is evaluated by a prediction loss.

Both inequalities concern the same μ_T. Separate output mixtures, exact global stability alone, and guarantees under further response regularity leave this test unresolved.

## Source

Debmalya Mandal · [Local and Global Stability in Performative Reinforcement Learning](<https://arxiv.org/pdf/2609.06467v1#page=13>) · arXiv 2609.06467v1 · Section 7, item (i), p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-855) · [All questions](../../../README.md)
