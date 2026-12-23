# Do forward–backward representations converge under exact refitting?

FRL-527 · Revision 1 · Open question · Adapted from the formulation of 8 Jul 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-527.html)

Successor representations › Representation learning · Finite forward–backward control · Convergence of the factor iterates

The same features predict which states a policy will visit and determine how it acts. Can the prediction and the policy settle together, even with an exact model and exact regression?

## Formulation

Let X be the state–action pairs of a finite discounted MDP with transition law P, discount γ in (0,1) and a fixed order on actions. Fix positive probability weights d and ρ on X, a positive dimension r smaller than |X|, and a finite nonempty set Z of r-dimensional task vectors with positive weights q summing to one. Starting from any admissible pair, maintain r-dimensional vectors F(x,z) and B(y) subject to Σᵧ ρ(y)B(y)B(y)ᵀ=I. At iteration k let πₖ(s,z) be the first action maximizing Fₖ((s,a),z)ᵀz. The current prediction is Gₖ(x,z,y)=Fₖ(x,z)ᵀBₖ(y). Set Hₖ(x,z,y)=(1−γ)1{x=y}/ρ(y)+γ E[Gₖ((s′,πₖ(s′,z)),z,y) | x], where s′ is sampled from P given x. Jointly refit F and B over all admissible tables to minimize the mean square of F(x,z)ᵀB(y)−Hₖ(x,z,y) under independent weights d(x), q(z), ρ(y). Among global minimizers choose one minimizing the sum of squared changes in all entries of F and B. Allow any remaining tie.

$$
(F_k,B_k)\longrightarrow(F_\infty,B_\infty)\quad\text{with}\quad(F_\infty,B_\infty)\in\mathcal{R}(F_\infty,B_\infty)
$$

For every such instance, initialization and sequence of allowed refits, do the factors converge to a pair fixed by the rule? Here ℛ(F,B) contains all next pairs permitted by that rule. A limit of the products alone would leave the action choice for a given task undetermined.

## What the evidence establishes

- **Zheng et al. · 8 Jul 2026** · [Proposition 3 and Appendix C.5, pp. 27–28, p. 6](<https://arxiv.org/pdf/2602.11399v2#page=6>) — For a fixed task vector, two factorizations of the same prediction can select different actions and yield different targets. A contraction argument based on the product alone cannot cover both.
- **Zheng et al. · 8 Jul 2026** · [Section 4.1, p. 6, and Appendix C.6, p. 28](<https://arxiv.org/pdf/2602.11399v2#page=28>) — One-step forward–backward learning uses a fixed behavior policy in the target. The prediction then has no effect on which policy supplies the next action.
- **Touati & Ollivier · 11 Oct 2021** · [Theorems 13–14, Appendix B.1–B.2, p. 22](<https://arxiv.org/pdf/2103.07945v3#page=22>) — The overparameterized stationary-point analysis gives consistency conditions and describes the case of a fixed backward feature map. These statements leave the convergence of the refit iterates open.
- **Blier et al. · 18 Jan 2021** · [Proposition 35, Appendix E, and Theorem 41 on p. 94, p. 89](<https://arxiv.org/pdf/2101.07123v1#page=89>) — For successor-state prediction under a fixed policy, Proposition 35 characterizes the tabular forward-on-F, backward-on-B stationary representations in terms of truncated SVDs. Theorem 41 relates a symmetric transition case to Bellman–Newton updates.

The July revision asks about stable convergence of the coupled update. This finite version specifies a discrete task set, normalized backward features, exact joint least squares and a preference for the closest minimizer. It leaves open how a sampled optimizer behaves and whether a limit would be optimal for every reward.

## Source

Chongyi Zheng, Royina Karegoudra Jayanth, Benjamin Eysenbach · [Can We Really Learn One Representation to Optimize All Rewards?](<https://arxiv.org/pdf/2602.11399v2#page=6>) · arXiv 2602.11399v2 · Section 3.3, Definition 1 and discussion after Proposition 3, with Equations (5)–(6) on pp. 4–5, p. 6.

[Earlier question on recovering the true representation · February 2026, p. 5](<https://arxiv.org/pdf/2602.11399v1#page=5>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-527) · [All questions](../../../README.md)
