# What are the tight polynomial-time approximation ratio and adaptivity gap for Pandora's Box with general DAG precedence constraints?

FRL-660 · Revision 1 · Open question · Adapted from the formulation of 17 Feb 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-660.html)

Planning › Stochastic search · DAG-constrained Pandora's Box · Approximation and adaptivity gap

Pandora's Box is solved exactly by Weitzman's index rule on unconstrained boxes and by generalized greedy indices on tree precedence constraints, while correlated Pandora's Box was settled at optimal factor 4 in 2025. For general DAG precedence constraints, tight polynomial-time approximability and the adaptivity gap remain open.

## Formulation

We are given n independent boxes i in [n] with inspection costs c_i ≥ 0, known independent nonnegative reward distributions D_i, and a directed acyclic graph G = ([n], E) encoding precedence constraints (either AND-precedence requiring all in-neighbors to be inspected first, or OR-reachability requiring at least one). An adaptive policy π sequentially inspects available boxes or stops and claims max_{i in S(π)} X_i, maximizing expected net utility U(π) = E[max_{i in S(π)} X_i − ∑_{i in S(π)} c_i].

$$
\alpha_{\mathrm{DAG}}^* := \sup\bigl\{\alpha : \exists\,\text{poly-time }\alpha\text{-approx.}\bigr\},\qquad \mathrm{Gap}_{\mathrm{DAG}} := \sup_{\mathcal{I}}\frac{\mathrm{OPT}_{\mathrm{AD}}(\mathcal{I})}{\mathrm{OPT}_{\mathrm{NA}}(\mathcal{I})}.
$$

Determine the tight polynomial-time approximation ratio for Pandora's Box under general DAG precedence constraints (in particular whether AND-precedence DAGs admit a constant-factor approximation or incur super-constant hardness), and determine the exact adaptivity gap between fully adaptive and fixed-order policies on general DAGs.

## What the evidence establishes

- **Boodaghians et al. · 17 Feb 2020** · [Theorems 1–4, pp. 3–5, and Corollary 1, p. 18, p. 5](<https://arxiv.org/pdf/2002.06968v1#page=5>) — Solves tree-constrained Pandora's Box exactly in polynomial time while proving NP-hardness of general order and matroid constraints and leaving general DAG approximability and adaptivity gaps open.
- **Bansal et al. · 21 Sept 2025** · [Abstract, p. 1, and Section 1, p. 7, p. 7](<https://arxiv.org/pdf/2509.17029v1#page=7>) — Settles correlated Pandora's Box at an optimal 4-approximation via Min-Sum Set Cover while noting open constant-approximability connections to constrained search trees.

Tree and forest precedence constraints admit exact polynomial-time policies, and correlated unconstrained Pandora's Box is settled at optimal factor 4. The open gap concerns general shared-prerequisite DAGs.

## Source

Shant Boodaghians, Federico Fusco, Philip Lazos, Stefano Leonardi · [Pandora's Box Problem with Order Constraints](<https://arxiv.org/pdf/2002.06968v1#page=5>) · arXiv 2002.06968v1 · Section 1, Theorems 1–4, pp. 3–5, and Corollary 1, p. 18, p. 5.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-660) · [All questions](../../../README.md)
