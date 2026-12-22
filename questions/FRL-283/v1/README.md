# Can a learner achieve square-root regret with unknown relevant state variables?

FRL-283 · Revision 1 · Open question · Posed 9 Jun 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-283.html)

Exploration › Exploration and representation · Factored stochastic MDP · Expected regret

A game may contain many changing details that have no effect on the score or on the variables a player can control. Can an agent attain the usual square-root cumulative regret rate without being told which information matters?

## Formulation

Consider an H-stage MDP with observed state in [S]^d and A actions. Its time-homogeneous dynamics factor across an unknown set I of at most k coordinates and its complement. The controllable part has an unknown stochastic kernel depending on its current state and the action, and an unknown deterministic reward in [0,1] depending only on its state and action. The remaining coordinates jointly follow an arbitrary unknown Markov kernel independent of the controllable state and action. The initial law factors across the two parts. The learner knows 1≤k≤d and η in (0,1] such that every positive maximal reach probability of a controllable state at any stage is at least η, with the maximum over stage-dependent Markov policies. The learner chooses a policy before drawing each fresh initial state, and observes states, actions and rewards. Write J(π) for expected total episode reward and J* for its maximum.

$$
\mathbb E\!\left[\sum_{t=1}^T(J^*-J(\pi_t))\right]\le\widetilde O\!\left(\operatorname{poly}(S^k,A,H,k,\eta^{-1},\log(d+1))\sqrt T\right)
$$

Does one algorithm satisfy this bound for every such model and training length T, with fixed polynomial powers? The source asks for square-root regret. Expected pseudo-regret with the same supplied reachability bound and polynomial parameter dependence gives an explicit reading. The learner may randomize its choice of stage-dependent policies acting on the full observed state. Every episode counts, computation is unrestricted and recovering an exact coordinate set is unnecessary.

## What the evidence establishes

- **Efroni et al. · Jul 2022** · [Theorem 4.1, Section 6, p. 14, p. 12](<https://proceedings.mlr.press/v178/efroni22a/efroni22a.pdf#page=12>) — ExoRL learns an ε-optimal policy with high probability using O(AS^(3k)H²(S^k+H²)k³ log(dSAH/δ)(ε⁻²+η⁻²)) episodes. The authors identify the T^(2/3) regret regime obtained by a naive conversion as the baseline to improve.
- **Xie et al. · 9 Oct 2022** · [Corollary 6 and Proposition 5 on p. 10, p. 11](<https://arxiv.org/pdf/2210.04157v1#page=11>) — With a supplied Bellman-complete class, GOLF gets square-root high-probability regret with the controllable state count and logarithmic dependence on class size in the bound. The authors leave construction of a suitable complete class for the general exogenous block model open.
- **Mhammedi et al. · 26 Apr 2024** · [Corollary 3.1, p. 7](<https://arxiv.org/pdf/2404.15417v2#page=7>) — SimGolf yields polynomial PAC sample complexity for general stochastic exogenous block MDPs using only decoder realizability, but it relies on access to intermediate resets and establishes a final-policy guarantee.
- **Maran et al. · 3 Mar 2026** · [Theorem 3 and Algorithm 2, Definition 1 on p. 3, p. 5](<https://arxiv.org/pdf/2603.02862v1#page=5>) — EXAQ provides square-root high-probability regret in a model with a known controllable transition kernel and factorization. The bound depends on the number of exogenous states, which may be enormous in the question.

Providing the true controllable coordinate set, intermediate resets or a small Bellman-complete function class would change the statistical problem.

## Source

Yonathan Efroni, Dylan J. Foster, Dipendra Misra, Akshay Krishnamurthy, John Langford · [Sample-Efficient Reinforcement Learning in the Presence of Exogenous Information](<https://proceedings.mlr.press/v178/efroni22a/efroni22a.pdf#page=14>) · COLT 2022 · Section 6, Regret, p. 14.

[Original formulation · June 2022, p. 12](<https://arxiv.org/pdf/2206.04282v1#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-283) · [All questions](../../../README.md)
