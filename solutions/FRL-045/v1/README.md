# Can an agent learn temporal goals with no fixed deadline?

FRL-045 · Published solution · NeurIPS 2024 · Archive revision 1

**Yes. A finite reward machine and a sequence of discounted problems suffice for convergence. The learner need not know when its recommendations have become optimal.**

## What the original question asked

[Rajeev Alur, Suguman Bansal, Osbert Bastani, Kishor Jothimurugan](<https://arxiv.org/pdf/2111.00272v1#page=22>) · Open Problem 3 in the first version

A goal such as returning to a charging station infinitely often cannot be judged from a fixed length of play. Can a learner nevertheless approach the best possible chance of satisfying it?

## How the question was answered

**Xuan-Bach Le, Dominik Wagner, Leon Witzman, Alexander Rabinovich, Luke Ong** · [Reinforcement Learning with LTL and ω-Regular Objectives via Optimality-Preserving Translation to Average Rewards](<https://proceedings.neurips.cc/paper_files/paper/2024/file/d4857f724cc1af4c8f1e18032426aa2e-Paper-Conference.pdf#page=9>) · Theorem 18, p. 9

Le and coauthors turn the temporal goal into an average reward problem. A finite machine tracks the relevant events and the actions that produced them. The learner solves discounted problems with increasing patience and accuracy. On the finite product, deterministic stationary outputs give the finite policy family used in Appendix D. The result guarantees convergence without telling the learner how many interactions will suffice.

[First version · 16 Oct 2024](<https://arxiv.org/pdf/2410.12175v1#page=9>)

## Scope

The result concerns the existence of a learner. Use deterministic stationary outputs on the product in the finite-family argument. The wider class of randomized memoryless policies on page 2 need not be finite. There is no uniform bound here on the time to the last mistake.

[Question](../../../questions/FRL-045/v1/) · [Source record](provenance.json) · [Review method](../../../VERIFICATION.md) · [FrontierRL](https://frontierrltheory.com/results#frl-045)
