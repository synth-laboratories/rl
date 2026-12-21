# Can solved searches teach where to restart Levin tree search?

FRL-255 · Revision 1 · Open question · Posed 16 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-255.html)

Planning › Policy-guided tree search · Solved deterministic searches · Best-decomposition search bound

Rerooted Levin search divides compute among searches that start at visited nodes. Can solved searches train that allocation by comparing every possible way to divide each solution path into subtasks?

## Formulation

Fix a policy that gives each action on every logged solution path positive probability. Log j lists its visited nodes Uⱼ strictly before the selected solution, including all its ancestors. Give the root weight one. At each other node z let rᵦ(z) be the raw sigmoid weight in Eq. (8) from its active contexts, depth and fixed training budget. The shared context and depth coefficients lie in the paper’s bounded box. A decomposition D is an ordered subsequence of the solution path containing its root and solution. For each consecutive pair (u,v), let dᵖ(u,v) be the segment length divided by its path probability under the fixed policy. Set Cⱼ(β) to the sum of weights of visited nodes times the minimum, over D, of the largest dᵖ(u,v)/rᵦ(u).

$$
F(\widehat\beta)\le\inf_\beta F(\beta)+\varepsilon,\qquad F(\beta)=\sum_j a_j\log C_j(\beta)
$$

Can one fit the shared parameters efficiently to any additive tolerance ε using these fixed logs? Freezing the policy and visited prefixes, using raw weights and taking fixed positive log-loss weights aⱼ specify an empirical version of the authors’ question. The paper’s surrogate uses weights based on observed expansion counts.

## What the evidence establishes

- **Orseau et al. · 16 Dec 2026** · [Eq. (11) and Remark 8, p. 7](<https://arxiv.org/pdf/2612.27053v1#page=7>) — On fixed search trees and paths, the published surrogate is convex. It first makes every ancestor a segment start, then uses log-sum-exp to upper-bound a maximum and replaces a sigmoid mass term by an exponential one.
- **Orseau et al. · 16 Dec 2026** · [Theorem 4, p. 4](<https://arxiv.org/pdf/2612.27053v1#page=4>) — The visited-node bound for a given rerooter holds for every decomposition of the solution path and hence for the one giving the smallest bound on that run.
- **Orseau et al. · 11 Mar 2025** · [Corollary 12, p. 11](<https://arxiv.org/pdf/2412.05196v2#page=11>) — The earlier rerooting analysis bounds visits by the cost of the hardest subtask times its inverse time share, for given weights and any chosen decomposition.
- **Orseau et al. · 19 Aug 2023** · [Section 5.1, Theorem 9, p. 4](<https://ijcai.org/proceedings/2023/0624.pdf#page=4>) — With one fixed root, the original Levin loss is convex in the context-model policy parameters on solved examples.

The frozen prefix fixes which nodes enter the total weight. Deploying a new rerooter can change that prefix, and the robust rerooting transform also changes the weights.

## Source

Laurent Orseau, Marcus Hutter, Levi H. S. Lelis · [Search-and-Learn Faster by Rerooting Levin Tree Search](<https://arxiv.org/pdf/2612.27053v1#page=15>) · arXiv 2612.27053v1 · Limitations, first paragraph, referring to Theorem 4 and Eq. (9), p. 15.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-255) · [All questions](../../../README.md)
