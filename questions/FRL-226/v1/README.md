# Can recursive reweighting avoid a class-size penalty under adaptive logging?

FRL-226 · Revision 1 · Open question · Posed 7 May 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-226.html)

Learning theory › Off-policy evaluation · Adaptive episodic logging · Leading estimation error

A data collector may change its policy after each episode. Li and Jiang ask whether recursive reweighting can retain a leading error term without a penalty for the size or dimension of the value-function class.

## Formulation

Use a layered H-stage MDP with a fixed dummy start and stage rewards in [0,Rₘₐₓ] and Vₘₐₓ = H Rₘₐₓ. Fix a target policy π and finite classes Fₕ containing its action values before collecting data. After each episode the logger may use the entire history to choose the next policy. Given n trajectories without logging probabilities, run Q-MMR (Algorithm 1, p. 4). At each stage minimize the worst absolute empirical moment mismatch over Fₕ and break ties by minimum Euclidean norm. Start with unit weights. Sum the stagewise average weighted rewards to estimate π’s return. Write Bₙ for the sum of the minimized mismatches and Wₙ for the sum of the root-mean-square weights, including the dummy start.

$$
|\widehat J-J(\pi)|\ \lesssim\ B_n+V_{\max}W_n\sqrt{\log(2(H+1)/\delta)/n}
$$

Does a universal constant make this bound hold with probability at least 1−δ for every adaptive logger? Li and Jiang ask how to avoid explicit class complexity in the leading term. The display tests the stronger benchmark of retaining their independent-data guarantee, using exact minimization and their optional tie rule. The observed mismatch and norms may still depend on the classes.

## What the evidence establishes

- **Li & Jiang · 23 Oct 2026** · [Theorem 1, p. 5](<https://arxiv.org/pdf/2605.06474v3#page=5>) — When episodes are independent, prefix-dependent weights yield a return error certificate using their observed mismatch and empirical norms. Its leading statistical term has no explicit class complexity.
- **Madhow et al. · 1 May 2024** · [Theorems 3.1 and 3.3, p. 6](<https://arxiv.org/pdf/2306.14063v2#page=6>) — A tabular estimator gives high-probability fixed-policy bounds under adaptive logging. Its guarantee uses visits and uncertainty at particular state-action pairs.
- **Shen et al. · 25 Feb 2026** · [Theorem 2, p. 7](<https://arxiv.org/pdf/2602.21478v1#page=7>) — An adaptive scalar estimator has an asymptotically normal expansion under directional stability and convergence conditions, in a model with adaptive experiments and an outcome regression.
- **Gao et al. · 13 Dec 2026** · [Theorem 1 and Assumption 1 on p. 6, p. 7](<https://arxiv.org/pdf/2612.20518v1#page=7>) — A predictable doubly robust score gives an anytime-valid confidence sequence for a fixed policy under adaptive episodic logging. It uses the recorded logging probabilities and bounded overlap.

Giving the analyst the logger's action probabilities permits a different class of estimators.

## Source

Xiang Li, Nan Jiang · [Q-MMR: Off-Policy Evaluation via Recursive Reweighting and Moment Matching](<https://arxiv.org/pdf/2605.06474v3#page=10>) · arXiv 2605.06474v3 · Section 5, first paragraph, p. 10.

[Original formulation · 2026 preprint, p. 11](<https://arxiv.org/pdf/2605.06474v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-226) · [All questions](../../../README.md)
