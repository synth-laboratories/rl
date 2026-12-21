# Can a small change in dynamics and constraints expose a hidden reward difference?

FRL-148 · Revision 1 · Conjecture · Posed 1 Jun 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-148.html)

Imitation learning › Constrained reward transfer · Discounted constrained MDP · Exact optimal occupancy

Several rewards can explain the same expert in a constrained task. The conjecture asks whether some of those rewards prescribe different behavior after an arbitrarily small change to the transition law and the constraint limits.

## Formulation

Consider a finite discounted CMDP with at least two states and two actions. Fix a start law, γ in (0,1), and a cost matrix Ψ. F(P,b) contains the (1−γ)-normalized discounted occupancies μ under kernel P with Ψᵀμ≤b. Some source occupancy in F(P₀,b₀) is positive and satisfies all costs strictly. Let f be continuous and strictly convex on a closed convex domain containing the occupancy simplex, differentiable in its interior, with gradient norm diverging on approach from the interior to the relative boundary of the source unconstrained occupancy polytope. The expert occupancy μᴱ is given exactly. For nonempty F(P,b), let O(P,b;r) maximize rᵀμ−f(μ). The set C of real state-action reward tables r with O(P₀,b₀;r)=μᴱ is nonempty.

$$
\forall\epsilon>0\ \exists r,r'\in C,\ P,b:\quad \max(\|P-P_0\|,\|b-b_0\|)<\epsilon,\quad O(P,b;r)\ne O(P,b;r').
$$

Does the displayed statement hold for every source instance satisfying these assumptions? Both rewards explain the source expert and are compared in the same feasible target. The joint radius encodes the authors’ product of neighborhoods. The regularizer assumptions are those of the preceding transfer theorem.

## What the evidence establishes

- **Schlaginhaufen & Kamgarpour · Jul 2023** · [Theorem 4.12 and Corollary 4.13, p. 6](<https://proceedings.mlr.press/v202/schlaginhaufen23a/schlaginhaufen23a.pdf#page=6>) — With arbitrary target thresholds and dynamics in any neighborhood, exact transfer is equivalent to identifying the reward up to a constant. The unrestricted reward class fails this test.
- **Schlaginhaufen & Kamgarpour · Jul 2023** · [Theorem 4.5, p. 5](<https://proceedings.mlr.press/v202/schlaginhaufen23a/schlaginhaufen23a.pdf#page=5>) — The source reward set is characterized by the regularizer’s subgradients, potential shaping, and the normal directions from active safety and nonnegativity constraints.
- **Schlaginhaufen & Kamgarpour · Dec 2024** · [Theorem 3.11, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2024/file/2628d4d3b054c2d7ad33ab03435204f4-Paper-Conference.pdf#page=8>) — With one expert and a bounded reward class, the cost of transferring to nearby dynamics in an unconstrained MDP is small in objective value. This guarantee allows positive transfer error.
- **Lazzati & Metelli · May 2026** · [Proposition 4.5 and Theorems 4.6–4.8, p. 6](<https://raw.githubusercontent.com/mlresearch/v300/main/assets/lazzati26a/lazzati26a.pdf#page=6>) — With a bounded set of data-consistent rewards, planning with its centroid optimizes an average objective in a target environment that may impose new constraints.

The claim keeps the cost functions fixed and permits both the dynamics and thresholds to vary within each neighborhood.

## Source

Andreas Schlaginhaufen, Maryam Kamgarpour · [Identifiability and Generalizability in Constrained Inverse Reinforcement Learning](<https://proceedings.mlr.press/v202/schlaginhaufen23a/schlaginhaufen23a.pdf#page=6>) · ICML 2023 · Footnote 5 after Corollary 4.13, p. 6.

[Original formulation · June 2023 preprint, p. 6](<https://arxiv.org/pdf/2306.00629v1#page=6>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-148) · [All questions](../../../README.md)
