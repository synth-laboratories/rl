# How much coverage do hybrid resets need?

FRL-010 · Revision 2 · Open question · Posed 7 Apr 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-010.html)

Exploration › Hybrid resets · Block MDPs · Partial trajectories

Can an agent compete with the best policy in a supplied class using coverage of that class alone?

## Formulation

Use a layered Block MDP with S latent states, disjoint observation supports, a known fixed initial latent state and total reward in [0,1]. The learner receives a finite policy class Π. It can collect ordinary trajectories, start at stage h from a fresh observation drawn from μₕ, or reset to an observation it has seen. Each μₕ comes from a distribution over that layer’s latent states followed by emission. No decoder class or policy completeness is assumed.

$$
C_{\rm conc}=\sup_{\pi\in\Pi,h}\left\|d_h^\pi/\mu_h\right\|_\infty
$$

Here dₕ is the occupancy law on observations from an ordinary start. Can the learner, with probability at least 1 − δ, match the best value in Π to within ε using polynomially many partial trajectories in C_conc, S, A, H, 1/ε, log |Π| and log(1/δ)? The output policy may lie outside Π.

## What the evidence establishes

- **Krishnamurthy et al. · 7 Apr 2025** · [Definition 5 and Theorem 4, p. 9](<https://arxiv.org/pdf/2504.05405v1#page=9>) — The known guarantee requires μ to dominate one-step successor laws uniformly over every predecessor observation and action, even those rarely visited by Π.
- **Krishnamurthy et al. · 7 Apr 2025** · [Theorem 1, p. 7](<https://arxiv.org/pdf/2504.05405v1#page=7>) — PSDP achieves a bound under ordinary concentrability and distributional resets when Π satisfies policy completeness.
- **Li · 7 Aug 2026** · [Theorem 1 and proof sketch on p. 3, p. 2](<https://arxiv.org/pdf/2608.07772v1#page=2>) — Li reports an exponential lower bound with distributional resets alone for proper deterministic learners. The preprint sketches the information argument. Hybrid learners can also revisit observations.
- **Krishnamurthy et al. · 7 Apr 2025** · [Theorem 3, p. 8](<https://arxiv.org/pdf/2504.05405v1#page=8>) — With distributional resets alone, an agnostic family with C_conc = 6 requires exponentially many samples in H for a proper deterministic learner at error 1/16. Hybrid access includes a local simulator.

Replacing class-relative coverage by coverage of every policy can substantially enlarge the coefficient. Removing either reset capability also changes the problem.

## Source

Akshay Krishnamurthy, Gene Li, Ayush Sekhari · [The Role of Environment Access in Agnostic Reinforcement Learning](<https://arxiv.org/pdf/2504.05405v1#page=22>) · arXiv 2504.05405v1 · §7 · extending the positive result, p. 22.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-010) · [All questions](../../../README.md)
