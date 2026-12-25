# Can an oracle-efficient planner implement factored-span-constrained learning in continuing Factored MDPs, and can the √(W Q) minimax regret gap be closed?

FRL-769 · Revision 1 · Open question · Adapted from the formulation of 6 Feb 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-769.html)

Exploration › Factored-span oracle-efficient planning in continuing Factored MDPs · Weakly communicating non-episodic Factored MDPs with finite factored bias span Q(h*) · Oracle-efficient factored-span planning and closing the √(W Q(h*)) minimax gap

In weakly communicating continuing Factored MDPs, the global diameter D can be infinite even when the factored bias span Q(h*) is small. Factored-span-constrained learning (FSRL) replaces D with Q(h*) at regret Õ(Q(h*)√(W L T)), but destroys standard factored planning oracles and leaves a √(W Q(h*)) multiplicative gap above the Ω(√(sp(h*) L T)) lower bound.

## Formulation

Consider a continuing (average-reward) Factored MDP with m state factors (|S_i| ≤ W), scope sizes bounded by |X[Z_i^P]|, |X[Z_i^R]| ≤ L, optimal bias vector h*, and factored span Q(h*) := Σ_{i=1}^m max_{s_{−i}} sp(h*(·, s_{−i})) in [sp(h*), m sp(h*)]. While DORL and PSRL are oracle-efficient, their bounds scale with global diameter D (which can be infinite). FSRL solves max_{M in M_k : Q(h(M)) ≤ Q} λ*(M), achieving regret Õ(Q(h*)√(W L T)) against the lower bound Ω(√(sp(h*) L T)) without a tractable factored planning oracle.

$$
\Omega\bigl(\sqrt{\mathrm{sp}(h^*)LT}\bigr)\le\mathrm{Reg}_T^{\mathrm{cont}}(\mathrm{FMDP})\le\widetilde{O}\bigl(Q(h^*)\sqrt{WLT}\bigr),\qquad\mathrm{gap}=O\bigl(\sqrt{W Q(h^*)}\bigr).
$$

First, does there exist an oracle-efficient (or approximately factored-plannable) algorithm achieving factored-span regret Õ(poly(Q(h*), W, L)√T) without global diameter D in continuing Factored MDPs? Second, can the remaining √(W Q(h*)) multiplicative gap between Õ(Q(h*)√(W L T)) and Ω(√(sp(h*) L T)) be closed?

## What the evidence establishes

- **Xu & Tewari · Dec 2020** · [Theorems 1–4, pp. 6–8, and Section 7, p. 9, p. 9](<https://proceedings.neurips.cc/paper/2020/file/d3b1fb02964aa64e257f9f26a31f72cf-Paper.pdf#page=9>) — Defines factored span Q(h), proves the Ω(√(sp(h*) L T)) lower bound and Õ(Q(h*)√(W L T)) FSRL upper bound, and explicitly poses oracle-efficient factored-span planning and closing the √(W Q) gap.
- **Osband & Van Roy · 31 Oct 2014** · [Section 5, Theorems 1–2, pp. 5–7, p. 6](<https://arxiv.org/pdf/1403.3741v3#page=6>) — Establishes the first factored-MDP regret bounds scaling with global diameter D rather than bias span.
- **Rosenberg & Mansour · Dec 2021** · [Theorems 1–2, pp. 7–8, p. 7](<https://proceedings.neurips.cc/paper_files/paper/2021/file/5c936263f3428a40227908d5a3847c0b-Paper.pdf#page=7>) — Extends oracle-efficient factored RL to unknown dependency structures while retaining linear dependence on global diameter D.

Diameter-dependent factored learners (which fail when D is infinite), flat non-factored bias-span planners (such as SCAL or flat minimax bias-evaluation algorithms), and computationally intractable factored-span oracles do not resolve these questions.

## Source

Ziping Xu, Ambuj Tewari · [Reinforcement Learning in Factored MDPs: Oracle-Efficient Algorithms and Tighter Regret Bounds for the Non-Episodic Setting](<https://proceedings.neurips.cc/paper/2020/file/d3b1fb02964aa64e257f9f26a31f72cf-Paper.pdf#page=9>) · NeurIPS 2020 · Section 5, Theorems 3–4, pp. 7–8, and Section 7, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-769) · [All questions](../../../README.md)
