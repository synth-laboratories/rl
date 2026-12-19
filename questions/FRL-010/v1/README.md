# How much coverage do hybrid resets need?

FRL-010 · Revision 1 · Open question · [FrontierRL](https://frontierrl.vercel.app/questions/frl-010.html)

Exploration › Hybrid resets · Block MDPs · Episodes

Can an agent compete with the best policy in a supplied class using coverage of that class alone?

## Formulation

Keep the Block MDP, finite candidate class Π and emission-factorized reset law μ of Theorem 4. The learner can collect ordinary trajectories, reset using μ at a chosen stage, and revisit observations already encountered. A globally optimal policy need not belong to Π.

$$
C_{\rm conc}=\sup_{\pi\in\Pi,h}\left\|d_h^\pi/\mu_h\right\|_\infty
$$

Here d is state occupancy. Seek sample complexity polynomial in this coefficient, latent state count, action count, horizon, inverse accuracy and log class size over failure probability. The guarantee compares with the best policy in Π.

## What the evidence establishes

- **Krishnamurthy et al. · 7 Apr 2025** · [Definition 5 and Theorem 4, p. 9](<https://arxiv.org/pdf/2504.05405v1#page=9>) — Theorem 4 assumes the reset law dominates every one-step successor distribution up to a bounded factor, even from states rarely reached by Π.
- **Krishnamurthy et al. · 7 Apr 2025** · [Theorem 1, p. 7](<https://arxiv.org/pdf/2504.05405v1#page=7>) — PSDP achieves a bound under ordinary concentrability and distributional resets when Π satisfies policy completeness.

Replacing class-relative coverage by coverage of every policy can substantially enlarge the coefficient. Removing either reset capability also changes the problem.

## Source

Akshay Krishnamurthy, Gene Li, Ayush Sekhari · [The Role of Environment Access in Agnostic Reinforcement Learning](<https://arxiv.org/pdf/2504.05405v1#page=22>) · arXiv 2504.05405v1 · §7 · extending the positive result, p. 22.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrl.vercel.app/results#frl-010) · [All questions](../../../README.md)
