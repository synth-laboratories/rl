# Can log-log query batches estimate a policy’s action values?

FRL-248 · Revision 1 · Open question · Posed 2 Oct 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-248.html)

Learning theory › Batched policy evaluation · Discounted linear realizability · Adaptive query batches

Even exact feedback on many states at once can leave a policy’s value uncertain. How many times does the learner need to see the previous answers before choosing its next queries?

## Formulation

Consider a class of infinite-horizon MDPs with rewards in [−1,1], a fixed discount γ between √(3/4) and 1, and a known start state. The learner knows the MDP and policy classes and a feature map φ into the d-dimensional unit ball. The target deterministic policy satisfies Qπ(s,a)=φ(s,a)ᵀθ with ‖θ‖₂≤1. For every proper subspace the map attains a unit vector orthogonal to it. Each batch contains a finite set of state–action pairs chosen deterministically from earlier feedback. A query returns the exact reward, transition law and target action at every state with positive transition probability. The full target policy is revealed after all batches. The learner estimates the action values uniformly at the start.

$$
K=O(\log\log d),\qquad n=d^{O(1)},\qquad \Pr\!\left(\sup_a|\widehat Q(\bar s,a)-Q^\pi(\bar s,a)|<\tfrac12\right)\ge\tfrac34
$$

Can a learner meet the formula uniformly over the allowed classes and targets? This version selects deterministic policy-free queries and the fully adaptive benchmark’s feature condition within the authors’ question. The error and confidence are fixed conventions. The final estimate may be randomized.

## What the evidence establishes

- **Johnson et al. · May 2024** · [Theorem 4.4, proof in Appendix E.4, p. 6](<https://proceedings.iclr.cc/paper_files/paper/2024/file/b24708693c48d5ab30871e252b1b8781-Paper-Conference.pdf#page=6>) — With deterministic batch choices, polynomially many queries require at least order log log d batches. The hard family has known dynamics and the whole unit ball as its feature image.
- **Johnson et al. · May 2024** · [Theorem B.2, p. 13](<https://proceedings.iclr.cc/paper_files/paper/2024/file/b24708693c48d5ab30871e252b1b8781-Paper-Conference.pdf#page=13>) — Under the feature condition stated above, one fresh query per round suffices to recover the target action values exactly in at most d queries.
- **Zanette · Jul 2021** · [Theorem 1, p. 6](<https://proceedings.mlr.press/v139/zanette21a/zanette21a.pdf#page=6>) — One batch of exact, policy-induced queries can require exponentially many queries in the feature dimension on a family with shared known dynamics.

A simulator that gives one random next state per query changes the feedback model and its query cost.

## Source

Emmeran Johnson, Ciara Pike-Burke, Patrick Rebeschini · [Sample-Efficiency in Multi-Batch Reinforcement Learning: The Need for Dimension-Dependent Adaptivity](<https://proceedings.iclr.cc/paper_files/paper/2024/file/b24708693c48d5ab30871e252b1b8781-Paper-Conference.pdf#page=7>) · ICLR 2024 · Section 4.3, log-log batch upper bound for policy evaluation, p. 7.

[Original formulation · arXiv v1, p. 7](<https://arxiv.org/pdf/2310.01616v1#page=7>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-248) · [All questions](../../../README.md)
