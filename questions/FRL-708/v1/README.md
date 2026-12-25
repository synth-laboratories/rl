# Under what conditions beyond strong monotonicity can uncoupled learning compute Performative Nash Equilibria, and what is the sharp multi-agent stability-versus-chaos boundary?

FRL-708 · Revision 1 · Open question · Adapted from the formulation of 10 Jan 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-708.html)

Planning › Multi-agent performative games · Competing learners over shared decision-dependent distributions · Performative Nash tractability and chaos threshold

Uncoupled randomized no-regret learners converge unconditionally to mixed performatively stable equilibria, yet computing true Performative Nash Equilibria currently requires strong monotonicity and parametric map knowledge, while multi-agent gradient dynamics can transition sharply into Li–Yorke chaos.

## Formulation

Consider an m-player multiplayer performative prediction game where each player i in [m] selects a model θ_i in Θ_i ⊂ ℝ^{d_i} (joint profile θ = (θ_1, …, θ_m)), inducing decision-dependent distributions D_i(θ) and performative risk PR_i(θ_i, θ_{−i}) = E_{z ~ D_i(θ)}[ℓ_i(θ_i; z)]. Contrast myopic performatively stable equilibria θ^{PS} (where θ_i^{PS} minimizes E_{D_i(θ^{PS})}[ℓ_i(·; z)]) with strategic Performative Nash Equilibria θ^{PNE} (where θ_i^{PNE} minimizes PR_i(·, θ_{−i}^{PNE}) accounting for player i's own performative power).

$$
\theta_i^{\mathrm{PNE}}\in\arg\min_{\theta_i\in\Theta_i}\mathbb{E}_{z\sim \mathcal{D}_i(\theta_i,\theta_{-i}^{\mathrm{PNE}})}[\ell_i(\theta_i;z)]\quad \forall\,i\in[m],\qquad \eta\lessgtr\eta^*(m,\varepsilon_{\mathrm{perf}}).
$$

Beyond strong monotonicity, under what minimal structural conditions (e.g. potential structure, weak Minty inequalities, or bounded performative power) do uncoupled sample-based dynamics converge in polynomial complexity to Performative Nash Equilibria or Performative CCE—or is approximate local Performative Nash computation PPAD-hard even for strongly convex quadratic losses with linear-Gaussian shifts? Moreover, what is the exact critical step-size/coupling threshold η*(m, ε_perf) separating global convergence from Li–Yorke chaos and the tight welfare gap between θ^{PS}, θ^{PNE}, and the social optimum?

## What the evidence establishes

- **Narang et al. · 10 Jan 2022** · [Section 2, Theorem 1 and Open Question, p. 7, Theorem 3, p. 10, and p. 29, p. 7](<https://arxiv.org/pdf/2201.03398v1#page=7>) — Formulates multiplayer performative prediction, proves convergence to Performative Nash Equilibria under strong monotonicity, and leaves efficiency comparisons and weaker game structures open.
- **Piliouras & Yu · 25 Jan 2022** · [Section 1, p. 2, and Section 4, Theorems 4.1–4.2 and 4.6, pp. 6–7, p. 7](<https://arxiv.org/pdf/2201.10483v1#page=7>) — Proves phase transitions in multi-agent performative learning from global stability and optimality to formal Li–Yorke chaos when collective influence crosses critical regimes.
- **Hardt et al. · 31 Mar 2022** · [Section 3, Theorem 1, p. 7, and Proposition 2, p. 8, p. 8](<https://arxiv.org/pdf/2203.17232v1#page=8>) — Defines firm-level performative power and connects strategic distribution steering in Nash equilibria to market competition.
- **Kim & Perdomo · 4 Oct 2022** · [Section 2, Theorem 1, p. 5, and Section 3, Future work, p. 18, p. 18](<https://arxiv.org/pdf/2210.01745v1#page=18>) — Introduces performative omniprediction for single-agent outcome performativity, leaving multi-agent competing performative learners open.
- **Farina & Perdomo · 27 Feb 2026** · [Section 1, Theorem 1, p. 3, and Section 5, p. 13, p. 3](<https://arxiv.org/pdf/2602.24207v1#page=3>) — Proves uncoupled randomized no-regret learners converge unconditionally to mixed performatively stable equilibria in multiplayer games, sharpening the boundary to strategic Performative Nash Equilibria.

Convergence proofs restricted to myopic performatively stable equilibria (pure or mixed), strongly monotone games with known parametric distribution maps, or single-agent outcome performativity do not settle strategic Performative Nash computation or sharp multi-agent chaos thresholds.

## Source

Adhyyan Narang, Evan Faulkner, Dmitriy Drusvyatskiy, Maryam Fazel, Lillian J. Ratliff · [Multi-player performative prediction: learning in decision-dependent games](<https://arxiv.org/pdf/2201.03398v1#page=7>) · arXiv 2201.03398v1 · Section 2, Theorem 1 and Open Question, p. 7, and Section 6, p. 29.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-708) · [All questions](../../../README.md)
