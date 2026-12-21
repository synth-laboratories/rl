# Must the cost of sharing a policy grow linearly with the horizon?

FRL-268 · Revision 1 · Conjecture · Posed 1 Jan 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-268.html)

Learning theory › Cross-task generalization · Deterministic task families · Average return gap

One policy can come within α of the best return in every task and from every state. The known learning guarantee charges that tolerance at each step.

## Formulation

Training tasks are independent draws from an unknown distribution over undiscounted H-step MDPs with a common start, a common layered state space, a common finite action set and the same unknown deterministic transitions. State-action pairs have unit-norm features in d dimensions. Rewards are nonnegative and every trajectory from any state has total reward at most one. One unknown deterministic Markov policy is within α of optimal from every state in every supported task. Drawing a training task costs q_D ≥ 1 and each action in an episode from the common start costs one query. In a sampled task an oracle can be asked for the optimal remaining value from any state. Its answer underestimates that value by at most β, with β in [0,1/4), and its query cost is polynomial in d, H and the number of actions. Let F(π) be the expected start-state return of a single Markov policy on an independent task from the same distribution.

$$
\sup_\pi F(\pi)-F(\hat\pi)\le\varepsilon+C\beta H+g(H)\alpha H,\qquad g(H)\to0
$$

Do a universal constant C, a nonnegative function g and one learner give this bound at probability 3/4 or higher for every allowed task family, oracle and positive ε, with total training query cost polynomial in d, the action count, H, q_D and 1/ε? The authors expect a linear cost in H for α. The fixed confidence and vanishing-coefficient test make one way to improve that dependence explicit.

## What the evidence establishes

- **Malik et al. · Dec 2021** · [Theorem 2, p. 9](<https://proceedings.neurips.cc/paper_files/paper/2021/file/437d46a857214c997956eaf0e3b21a55-Supplemental.pdf#page=9>) — A polynomial-query learner achieves error at most ε plus 3(α+β)H by using the individual-task value estimates in greedy planning.
- **Malik et al. · Dec 2021** · [Proposition 1, p. 25](<https://proceedings.neurips.cc/paper_files/paper/2021/file/437d46a857214c997956eaf0e3b21a55-Supplemental.pdf#page=25>) — With α set to zero, Appendix C gives a βH/log(50n) lower bound at total budget n in the normalized small-error regime. The construction isolates the cost of oracle error.
- **Ye et al. · Jul 2023** · [Theorem 5.1, p. 8](<https://proceedings.mlr.press/v202/ye23a/ye23a.pdf#page=8>) — Optimistic planning over sampled task models can approach the best shared-policy return. Its training task count depends on a policy-class covering number and its per-task episode count depends polynomially on state cardinality.
- **Chapman et al. · Dec 2025** · [Theorem 2, p. 5](<https://papers.neurips.cc/paper_files/paper/2025/file/6f157df51ed25aa9c529288b0e8291cc-Paper-Conference.pdf#page=5>) — A first-order approximation from one training context gives quadratic error in context distance for a fixed policy under smoothness and discount assumptions. It uses local derivatives of dynamics and rewards.

All policies use the current state at deployment. The learner must commit to one policy before seeing the deployment task and cannot make additional simulator queries there. The query budget can depend on feature dimension, while the number of states can be much larger.

## Source

Dhruv Malik, Yuanzhi Li, Pradeep Ravikumar · [When Is Generalizable Reinforcement Learning Tractable?](<https://proceedings.neurips.cc/paper_files/paper/2021/file/437d46a857214c997956eaf0e3b21a55-Supplemental.pdf#page=25>) · NeurIPS 2021 (paper with supplement) · Appendix C, after Proposition 1, p. 25.

[Original formulation · January 2021 preprint, p. 13](<https://arxiv.org/pdf/2101.00300v1#page=13>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-268) · [All questions](../../../README.md)
