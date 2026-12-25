# What graph invariant tightly characterizes design-based minimax risk under arbitrary network interference, and can optimal designs be computed efficiently?

FRL-685 · Revision 1 · Open question · Adapted from the formulation of 5 Aug 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-685.html)

Exploration › Causal experimental design · Arbitrary network interference · Minimax risk and optimal design

August–November 2026 papers initiated design-based minimax theory for network experiments via conflict graphs and sampling hypergraphs. Closing the gap between upper and lower minimax risk bounds on general graphs, computing minimax-optimal designs in polynomial time, and quantifying the gain from multi-wave adaptivity remain open.

## Formulation

Let G = (V, E) be a known n-vertex interference graph. A treatment assignment Z in {0, 1}^n is drawn from a design P in Δ({0, 1}^n), and each unit i has deterministic potential outcome Y_i(Z) in [−1, 1] depending only on its closed neighborhood exposure Z_{N_G[i]}. For a linear causal estimand τ(Y) such as the Global Average Treatment Effect (1/n) ∑_i (Y_i(1) − Y_i(0)) or Direct Treatment Effect, define static minimax risk R_stat^*(G, τ) = inf_P inf_{τ̂} sup_{Y in Y(G)} E_P[(τ̂(Z, Y(Z)) − τ(Y))^2], and let R_{adapt,K}^*(G, τ) denote the risk of K-wave sequential adaptive designs.

$$
\mathcal{R}_{\mathrm{stat}}^*(G,\tau) := \inf_{P\in\Delta(\{0,1\}^n)}\inf_{\widehat{\tau}}\sup_{Y\in\mathcal{Y}(G)}\mathbb{E}_{Z\sim P}\!\bigl[(\widehat{\tau}- \tau(Y))^2\bigr].
$$

First, identify a graph invariant characterizing R_stat^*(G, τ) up to universal constant factors across all interference graphs G (closing super-constant and degree-dependent gaps in current conflict-graph and hypergraph bounds), and determine whether an O(1)-minimax-optimal design P and estimator τ̂ can be computed in polynomial time or is computationally hard. Second, characterize the minimax risk separation between static designs and K-wave adaptive network experiments.

## What the evidence establishes

- **Kandiros et al. · 5 Aug 2026** · [Section 1, Corollary 1.1, p. 5, and Section 6, Conjectured Computational Hardness, pp. 24–26, p. 25](<https://arxiv.org/pdf/2608.04909v1#page=25>) — Develops a conflict-graph design-based minimax theory for network experiments, obtaining general upper and lower bounds and conjecturing computational hardness of sharply evaluating or optimizing the minimax rate.
- **Delarue & Lobel · 1 Nov 2026** · [Section 3, Theorem 3.5, p. 5, and Section 4, Theorem 4.1, p. 6, p. 6](<https://arxiv.org/pdf/2611.02048v1#page=6>) — Characterizes minimax-optimal static linear estimators under bounded adversarial interference, separating Horvitz–Thompson from shrinkage estimators.
- **Karwa & Airoldi · 5 Nov 2026** · [Section 6, Theorem 6.1.1, p. 21, Section 9, p. 31, and Section 10, Discussion, p. 34, p. 31](<https://arxiv.org/pdf/2611.08560v1#page=31>) — Formulates joint design-and-estimator minimax risk via weighted sampling hypergraphs and highlights remaining open gaps on general graph families and unbiasedness costs.

Tight rates restricted to regular, clustered, or sparse graph families, parametric exposure models, and fixed-design estimator optimization alone do not resolve general-graph joint minimax design risk, computational tractability, or adaptive separation.

## Source

Vardis Kandiros, Christopher Harshaw, Fredrik Sävje · [A Design-Based Minimax Theory for Network Experiments](<https://arxiv.org/pdf/2608.04909v1#page=25>) · arXiv 2608.04909v1 · Section 1, Corollary 1.1, p. 5, and Section 6, Conjectured Computational Hardness, pp. 24–26, p. 25.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-685) · [All questions](../../../README.md)
