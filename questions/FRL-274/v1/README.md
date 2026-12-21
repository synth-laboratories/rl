# Can visitation entropy be learned with an inverse-linear accuracy cost?

FRL-274 · Revision 1 · Conjecture · Posed 14 Mar 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-274.html)

Exploration › Maximum entropy exploration · Reward-free episodic MDP · Episodes for entropy accuracy

A policy can encourage broad coverage by spreading visits across states and actions at each stage. Could the required exploration budget grow only inversely with the desired additive error?

## Formulation

Use a finite episodic Markov decision process with S states, A actions, H stages, a fixed start and unknown stage-dependent transitions. At each episode the learner chooses a policy from past data and observes its states and actions without rewards. Let d_h^π be the probability law of the state and action at stage h under policy π. The score of π is the sum of the H Shannon entropies of these marginal laws. For positive accuracy ε and failure probability δ∈(0,1), return a policy whose score falls at most ε below the maximum over policies. Count all completed training episodes.

$$
N=\widetilde O\!\left(\frac{\operatorname{poly}(H,S,A)}{\varepsilon}\right)
$$

Can the learner stop within this many episodes and satisfy the accuracy guarantee, jointly with probability at least 1−δ? The conjecture asks for inverse-linear dependence on the additive error up to logarithms and polynomial dependence on the environment size.

## What the evidence establishes

- **Tiapkin et al. · Jul 2023** · [Theorem F.2 and the sampling budget on pp. 51–52, p. 51](<https://proceedings.mlr.press/v202/tiapkin23a/tiapkin23a.pdf#page=51>) — Regularized EntGame gives a bound of order H²SA/ε² plus H⁸S⁴A/ε, up to logarithms, for the same objective.
- **Tiapkin et al. · Jul 2023** · [Theorem 4.2 and the resulting bound on p. 7, p. 6](<https://proceedings.mlr.press/v202/tiapkin23a/tiapkin23a.pdf#page=6>) — Gives inverse-linear accuracy for the Shannon entropy of the joint trajectory law, which includes both action randomness and transition randomness.
- **Hazan et al. · Jun 2019** · [Corollary 4.2 on p. 5 and Theorem 4.4 on p. 6, p. 6](<https://proceedings.mlr.press/v97/hazan19a/hazan19a.pdf#page=6>) — Combines planning and distribution estimation for entropy and other concave objectives of pooled discounted state visits. The finite-sample bound concerns pooled state entropy and uses truncated discounted rollouts.
- **Bolland et al. · Aug 2026** · [Theorem 3.2 and Section 4.1 on pp. 6–7, p. 6](<https://rlj.cs.umass.edu/2026/papers/Paper59.pdf#page=6>) — Relates conditional future visitation entropy to pooled discounted visitation entropy. A contraction characterizes the conditional measure for a fixed policy.

Using entropy of pooled visits, joint trajectory entropy, or expected entropy of a single realized histogram changes the objective.

## Source

Daniil Tiapkin, Denis Belomestny, Daniele Calandriello, Éric Moulines, Rémi Munos, Alexey Naumov, Pierre Perrault, Yunhao Tang, Michal Valko, Pierre Ménard · [Fast Rates for Maximum Entropy Exploration](<https://proceedings.mlr.press/v202/tiapkin23a/tiapkin23a.pdf#page=9>) · ICML 2023 · Section 7, Optimal rates for MVEE and MTEE. Section 3 and Definition 3.1 give the objective and PAC criterion., p. 9.

[Original formulation · March 2023 arXiv v1, p. 8](<https://arxiv.org/pdf/2303.08059v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-274) · [All questions](../../../README.md)
