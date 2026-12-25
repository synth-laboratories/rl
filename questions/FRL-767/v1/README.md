# Can an oracle-efficient algorithm achieve minimax-optimal regret in known-structure Factored MDPs, and what are the exact arbitrary-graph and unknown-structure lower bounds?

FRL-767 · Revision 1 · Open question · Adapted from the formulation of 13 Sept 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-767.html)

Exploration › Oracle-efficient minimax regret and lower bounds in Factored MDPs · Episodic and continuing Factored MDPs with known or unknown parent scopes · Oracle-efficient minimax rate Õ(√(d W^m |A| T)) and arbitrary-graph / unknown-scope lower bounds

In episodic Factored MDPs with known dependency graphs, exponential-time algorithms match the Ω(√((d/log d) W^m |A| T)) minimax rate up to logs, while every oracle-efficient algorithm incurs extra √d or √W factors. Whether oracle-efficient planning can reach minimax optimality—and what minimax lower bounds hold for arbitrary graphs without influence loops or unknown parent structures—remains open.

## Formulation

Consider a Factored MDP with state space S = S_1 × … × S_d (|S_i| ≤ W), state-action factors X = X_1 × … × X_n, and factored transitions P(s' | x) = ∏_{i=1}^d P_i(s'_i | x[Z_i^P]) where each parent scope Z_i^P ⊆ [n] has size |Z_i^P| ≤ m. For known graphs, variance-based exponential-time enumeration (FMDP-BF) attains Õ(√(Σ_{i=1}^d H^2 |X[Z_i^P]| K)), matching the known-structure lower bound Ω(√((d/log d) W^m |A| T)) up to logs, whereas oracle-efficient learners calling an FMDP planning oracle polynomially many times suffer multiplicative √d or √W overhead. Existing graph-specific lower bounds require an influence-loop property, and no minimax lower bound is known for unknown scopes {Z_i^P} or unknown scope size m without gap assumptions.

$$
\mathrm{Reg}_T^{\mathrm{oracle}}(M)=\widetilde{\Theta}\bigl(\sqrt{d W^m |A| T}\bigr),\qquad \mathrm{Reg}_T^{\mathrm{unknown}}(\mathcal{G})\ge\Omega\bigl(\text{graph/unknown-scope lower bound}\bigr).
$$

First, can an oracle-efficient algorithm calling an FMDP planning oracle polynomially many times per episode match the minimax-optimal known-structure regret rate without enumerating the exponential flat state space? Second, what are the sharp minimax regret lower bounds for arbitrary dependency graphs G without influence-loop conditions, and for unknown parent scopes {Z_i^P} and unknown scope size m without structural gap assumptions?

## What the evidence establishes

- **Rosenberg & Mansour · Dec 2021** · [Section 6, Theorem 3, p. 9, p. 9](<https://proceedings.neurips.cc/paper_files/paper/2021/file/5c936263f3428a40227908d5a3847c0b-Paper.pdf#page=9>) — Proves the Ω(√((d/log d) W^m |A| T)) known-structure lower bound for arbitrary scope size m and explicitly poses oracle-efficient minimax-optimal regret and unknown-structure lower bounds.
- **Tian et al. · 24 Jun 2020** · [Section 6, Theorems 6–7, p. 10, and Section 7, p. 11, p. 10](<https://arxiv.org/pdf/2006.13405v1#page=10>) — Introduces F-EULER with Õ(Σ_i √(H |X[I_i]| T)) regret and proves graph-dependent lower bounds under an influence-loop assumption, leaving arbitrary-graph lower bounds open.
- **Chen et al. · 10 Mar 2021** · [Theorem 1, p. 5, and Section 6, p. 9, p. 9](<https://arxiv.org/pdf/2008.13319v3#page=9>) — Eliminates a √d gap via factored variance decomposition in FMDP-BF to reach Õ(√(Σ_i H^2 |X[Z_i^P]| K)), but requires exponential flat-state enumeration.
- **Sun et al. · 30 May 2019** · [Theorem 8, p. 11, p. 11](<https://arxiv.org/pdf/1811.08540v3#page=11>) — Proves an Ω(2^H) separation between model-based witness-rank learners and Q*-realizable model-free learners on factored MDPs.

The separate upper-bound question of whether unknown-structure regret can grow sublinearly in the number of candidate dependency sets C(n, m) is distinct from the known-structure oracle-efficiency barrier and arbitrary-graph / unknown-structure minimax lower bounds asked here. Exponential-time flat-state planners or lower bounds restricted to influence-loop graphs or structural gap assumptions do not resolve these questions.

## Source

Aviv Rosenberg, Yishay Mansour · [Oracle-Efficient Regret Minimization in Factored MDPs with Unknown Structure](<https://proceedings.neurips.cc/paper_files/paper/2021/file/5c936263f3428a40227908d5a3847c0b-Paper.pdf#page=9>) · NeurIPS 2021 · Section 6, Theorem 3 and open questions, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-767) · [All questions](../../../README.md)
