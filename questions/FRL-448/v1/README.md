# Can slight changes in transition probabilities leave goal-reaching policy iteration superpolynomially slow?

FRL-448 · Revision 1 · Open question · Posed 30 Nov 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-448.html)

Planning › Policy iteration complexity · Reachability with perturbations · Worst-case update count

Howard policy iteration can take exponentially many updates to maximize the chance of reaching a target. Are very slow instances still possible when initially positive transition probabilities can be slightly perturbed?

## Formulation

Take a finite MDP M with N states, polynomially many available state-action pairs and a designated absorbing goal. For a deterministic stationary π, V^π(s) is its probability of ever reaching the goal from s. Howard’s iteration evaluates V^π exactly and simultaneously switches each state having a strict improvement to an action maximizing ∑_t P(t|s,a)V^π(t). Leave other states unchanged and fix the tie rule in advance. Write B_σ(M) for models on the same state-action sets and goal obtained by changing each originally positive transition probability by at most σ, keeping originally zero entries zero and every row a nonnegative probability vector. Let τ(M′,π_0) count strict-improvement rounds until termination from π_0.

$$
\inf_{M'\in B_{N^{-d}}(M_N)}\tau(M',\pi_{0,N})\ge\exp(cN^b)
$$

Do positive constants b,c,d and a family M_N with specified initial policies π_{0,N} exist for unbounded N, satisfying this inequality? The family has polynomially many state-action pairs and a common tie rule and start for each model and all its perturbations. This robust, stretched-exponential target is a quantitative formulation of the authors’ question about extending the reachability lower bound to inverse-polynomial perturbations.

## What the evidence establishes

- **Fearnley · 17 Mar 2010** · [Theorems 17 and 18, p. 12](<https://arxiv.org/pdf/1003.3418v1#page=12>) — Howard's greedy policy iteration has exponential iteration lower bounds for total and average reward, using general reward functions without a perturbation requirement.
- **Christ & Yannakakis · 30 Nov 2022** · [Theorem 3 and Corollary 3, p. 26](<https://arxiv.org/pdf/2212.00083v1#page=26>) — A total-reward and average-reward construction stays hard through every allowed perturbation of size 1/N and requires exp(Ω(N^{1/3})) iterations.
- **Christ & Yannakakis · 30 Nov 2022** · [Theorem 4, p. 30](<https://arxiv.org/pdf/2212.00083v1#page=30>) — For a pure reachability objective, Howard's method can require exp(Ω(N)) iterations in the worst case, with no perturbation guarantee.
- **Christ & Yannakakis · 30 Nov 2022** · [Theorem 7, p. 34](<https://arxiv.org/pdf/2212.00083v1#page=34>) — The single-switch rule that selects the largest improvement has a robust lower bound on reachability MDPs. It does not switch all improvable states at once.
- **Loff & Skomra · 15 Oct 2026** · [Section 9; Theorem 7.14 (p. 45), p. 52](<https://arxiv.org/pdf/2610.22149v1#page=52>) — Increasing-discount policy iteration has smoothed polynomial bounds for deterministic discounted and mean-payoff games under payoff perturbations. Its changing discount, deterministic game model and reward objective differ from Howard’s fixed reachability iteration.

The perturbation model keeps originally absent edges absent and requires valid stochastic rows. Requiring a lower bound on every allowed perturbation is stronger than asking for a lower bound in expectation.

## Source

Miranda Christ, Mihalis Yannakakis · [The Smoothed Complexity of Policy Iteration for Markov Decision Processes](<https://arxiv.org/pdf/2212.00083v1#page=37>) · arXiv 2212.00083v1 · Section 7, final paragraph, p. 37.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-448) · [All questions](../../../README.md)
