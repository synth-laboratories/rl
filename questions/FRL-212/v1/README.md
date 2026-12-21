# With two suppliers, does the bias span grow at most linearly with delivery time?

FRL-212 · Revision 1 · Open question · Posed 5 Aug 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-212.html)

Markov chains › Transient policy evaluation · Two supply lead times · Bias span

A controller can order from a slow regular supplier or a fast expedited supplier and sees only fulfilled sales. How long can the initial inventory and order pipeline affect estimates of a fixed ordering policy?

## Formulation

Consider a periodic-review lost-sales inventory system with i.i.d. demand and zero-demand probability γ in (0, 1). Unfilled demand is lost, and only sales reveal demand. The regular and expedited delivery lead times are ordered with L_r longer than L_e. For each bounded pair of stock targets θ in the paper’s dual-index class Θ, the policy first tops up inventory due to arrive within L_e periods, including on-hand stock, then tops up the total inventory position via regular orders. Let S_θ be the states reachable from zero on-hand stock and empty pipelines under that fixed policy. Let v^θ(s) be the bias, the limiting expected cumulative cost in excess of the long-run average cost, using the observable pseudo-cost in Equation (12).

$$
\sup_{\theta\in\Theta}\sup_{s,s'\in S_\theta}|v^\theta(s)-v^\theta(s')|\le C L_r
$$

Does a constant C bound the bias span by C L_r for all sufficiently large regular lead times and all policies in the class? Hold L_e, the demand law, the cost coefficients and the stock-target bound fixed as L_r grows.

## What the evidence establishes

- **Zhang et al. · 16 Oct 2026** · [Lemma 3, with the state domain in Assumption 3 on p. 12, p. 24](<https://arxiv.org/pdf/2508.03904v2#page=24>) — The average cost is the same on each fixed policy’s reachable states. The upper bound on its bias span is 2 times the one-period cost bound divided by the product of 1−γ and γ to the power L_r.
- **Agrawal & Jia · 25 Mar 2022** · [Section 3.4, Lemma 9 (journal p. 1658), p. 14](<https://par.nsf.gov/servlets/purl/10374181#page=14>) — For one supplier and a fixed base-stock target x, the bias span is bounded by 36 max(h,p) L x, where h and p are the holding and lost-sales cost coefficients and L is the delivery lead time.
- **Veeraraghavan & Scheller-Wolf · Aug 2008** · [Sections 4.1–4.2, Eq. (5) and Lemma 4.1, p. 4](<https://faculty.wharton.upenn.edu/wp-content/uploads/2012/04/1-Now-or-Later-Dual-Index.pdf#page=4>) — For dual-index policies with a backlog, the average-cost formula uses regeneration and an overshoot recursion. The model retains unmet demand and the result concerns long-run average cost.
- **Zhang et al. · 16 Oct 2026** · [Corollary 2, with the information ratio in Lemma 2 on p. 24, p. 25](<https://arxiv.org/pdf/2508.03904v2#page=25>) — Given Lipschitz average cost, policy elimination has square-root regret in the number of periods. Its stated lead-time dependence comes from both the bias bound and the information ratio for counterfactual estimates.

The benchmark uses one fixed policy at a time and starts its state process with zero inventory and empty order pipelines.

## Source

Zhongjun Zhang, Shipra Agrawal, Ilan Lobel, Sean R. Sinclair, Christina Lee Yu · [Reinforcement Learning in MDPs with Information-Ordered Policies](<https://arxiv.org/pdf/2508.03904v2#page=25>) · arXiv 2508.03904v2 · Section 4.2.3, question following Lemma 3, p. 25.

[Original formulation · 2025 preprint, p. 18](<https://arxiv.org/pdf/2508.03904v1#page=18>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-212) · [All questions](../../../README.md)
