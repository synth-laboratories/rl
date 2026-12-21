# Can an agent learn temporal goals with no fixed deadline?

FRL-045 · Revision 1 · Answered · Posed 30 Oct 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-045.html)

Planning › Temporal logic · Finite labeled MDP · Probability of success

A goal such as returning to a charging station infinitely often cannot be judged from a fixed length of play. Can a learner nevertheless approach the best possible chance of satisfying it?

## Formulation

The learner may step and reset an unknown finite Markov decision process with known states, actions, initial state and labels. A formula in linear temporal logic specifies which infinite sequences of labels count as success. Let J be the success probability under a policy started afresh in this process. After n interactions the learner can report a policy πₙ that may use memory.

$$
J(\pi_n)\longrightarrow\sup_\pi J(\pi)\quad\text{almost surely}
$$

Does one algorithm achieve this limit for every such process and formula? The randomness in convergence is over training. The learner need not recognize the last time it makes a suboptimal recommendation.

## What the evidence establishes

- **Alur et al. · 30 May 2022** · [Open Problem 4 and Theorem 10, p. 22](<https://arxiv.org/pdf/2111.00272v3#page=22>) — The revised paper renumbers the question. A uniform finite sample guarantee requires a more restrictive class of formulas.
- **Le et al. · 16 Oct 2024** · [Theorem 18, p. 9](<https://arxiv.org/pdf/2410.12175v1#page=9>) — Le and coauthors give an affirmative answer for temporal logic and the larger class of ω-regular objectives.
- **Le et al. · Dec 2024** · [Theorem 12, p. 7](<https://proceedings.neurips.cc/paper_files/paper/2024/file/d4857f724cc1af4c8f1e18032426aa2e-Paper-Conference.pdf#page=7>) — A finite reward machine tracks events and actions. A policy optimal for its limiting average reward also maximizes the original success probability.
- **Le et al. · Dec 2024** · [Algorithm 1 and Theorems 16 and 18, p. 9](<https://proceedings.neurips.cc/paper_files/paper/2024/file/d4857f724cc1af4c8f1e18032426aa2e-Paper-Conference.pdf#page=9>) — The learner solves increasingly accurate discounted problems with discounts tending to one and summable failure probabilities.
- **Le et al. · Dec 2024** · [Appendix D, Lemma 22, p. 18](<https://proceedings.neurips.cc/paper_files/paper/2024/file/d4857f724cc1af4c8f1e18032426aa2e-Paper-Conference.pdf#page=18>) — The proof uses a finite policy family. Deterministic stationary choices on the finite product of the process and reward machine make that step applicable.

The result concerns the existence of a learner. Use deterministic stationary outputs on the product in the finite-family argument. The wider class of randomized memoryless policies on page 2 need not be finite. There is no uniform bound here on the time to the last mistake.

## Source

Rajeev Alur, Suguman Bansal, Osbert Bastani, Kishor Jothimurugan · [A Framework for Transforming Specifications in Reinforcement Learning](<https://arxiv.org/pdf/2111.00272v1#page=22>) · arXiv 2111.00272v1 · Open Problem 3 in the first version, p. 22.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-045) · [All questions](../../../README.md)
