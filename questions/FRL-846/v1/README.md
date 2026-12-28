# Do comparisons of sampled returns identify the best policies?

FRL-846 · Revision 1 · Open question · Adapted from the formulation of 14 Mar 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-846.html)

Learning theory › Reward identifiability · Comparisons of stochastic returns · Agreement of optimal policy sets

An evaluator compares two hidden sampled returns from known paths. Even with exact probabilities for every comparison, different reward laws could imply different expected returns.

## Formulation

Fix a known finite episodic MDP, initial law, horizon H at least two, discount γ in (0,1], known finite bounded reward alphabet with at least three distinct values, and fixed known positive inverse temperature β. Write Ξ for all feasible initial paths of H transitions, including actions and the final state. A reward kernel assigns a probability distribution on the alphabet to each transition triple, shared across visits. Conditional on the queried paths, rewards are resampled independently within each path and across both paths, including self-pairs. If Z_ξ is the resulting hidden sampled discounted return, the binary label for paths ξ and ζ has mean p_K(ξ,ζ) = E_K[σ(β(Z_ξ−Z_ζ))], where σ is logistic. The learner knows the exact table of these probabilities and observes no numeric reward draws. Let Opt(K) be the set of policies that maximize expected discounted return from the fixed initial law. Policies may randomize and use state-action histories, with no access to reward draws.

$$
\bigl[p_K(\xi,\zeta)=p_{K'}(\xi,\zeta)\quad\forall\,\xi,\zeta\in\Xi\bigr]\ \Longrightarrow\ \operatorname{Opt}(K)=\operatorname{Opt}(K')
$$

Give a necessary and sufficient structural criterion in the known model quantities for the implication to hold for all pairs of reward kernels K and K′. A restatement as membership in observational-equivalence classes leaves the structural question unanswered. A criterion may distinguish models without identifying every transition reward law.

## What the evidence establishes

- **Skalse et al. · Jul 2023** · [Section 3.3, Theorem 3.9, p. 7; Appendix E.2, pp. 25–26, p. 7](<https://proceedings.mlr.press/v202/skalse23a/skalse23a.pdf#page=7>) — Characterizes ambiguity for Boltzmann comparisons of deterministic trajectory returns. Appendix E.2 separately discusses invariance to preserving means when comparisons are based on expected returns.
- **Kausik et al. · 9 Nov 2024** · [Definitions 1–2, pp. 4–5; Assumption 1; Section 4.2, p. 12, p. 5](<https://arxiv.org/pdf/2402.03282v3#page=5>) — Allows hidden reward states and dueling feedback on sampled rewards. Its learning reduction uses a tractable reward-state model and value-error control.

Appendix E.3 proposes characterizing the ambiguity of comparisons based on sampled returns. The finite episodic model, known alphabet, fixed logistic link applied after sampling, conditional independence, all-pairs oracle and expected-return policy criterion are editorial choices. The question concerns exact agreement of the full optimizer sets, including ties.

## Source

Joar Skalse, Matthew Farrugia-Roberts, Stuart Russell, Alessandro Abate, Adam Gleave · [Invariance in Policy Optimisation and Partial Identifiability in Reward Learning](<https://proceedings.mlr.press/v202/skalse23a/skalse23a.pdf#page=26>) · ICML 2023 · PMLR 202 · Appendix E.3, Further Spaces and Future Work, PDF and printed p. 26.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-846) · [All questions](../../../README.md)
