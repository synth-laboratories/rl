# How often must a learner ask an expert what to do?

FRL-038 · Revision 2 · Preprint claim · Posed 18 Jul 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-038.html)

Imitation learning › Interactive advice · Linear expert value · Expert queries

An agent can retry the last move and see its reward. Asking a teacher for the right action costs extra. How does that cost grow with the number of features needed to describe the teacher’s value?

## Formulation

Consider an H-step Markov decision process with A actions and rewards in [0,1]. At the current state the agent can query the action of a deterministic expert. After each transition it can reset to the state just left. The expert’s value is linear in d known features with feature vector norm at most one and coefficient norm at most B. The agent must come within ε of the expert’s expected return from the start with high probability.

$$
\widetilde\Omega(\sqrt d)\ \le\ N_{\mathrm{expert}}\ \le\ \widetilde O(d)
$$

What is the sharp worst-case dimension dependence, up to logarithms, at constant accuracy and confidence? Count calls to the expert separately from ordinary interactions. Allow polynomially many interactions and make dependence on H, A and B explicit. The lower bound uses ε = 0.01.

## What the evidence establishes

- **Amortila et al. · Nov 2022** · [Theorem 3.1 and deployment discussion, p. 4](<https://proceedings.neurips.cc/paper_files/paper/2022/file/bef8e5620c699630405adafaa86cb038-Paper-Conference.pdf#page=4>) — DELPHI uses O(d log(B/ε)) expert queries and polynomially many environment samples. Its output can use resets to select actions.
- **Amortila et al. · Nov 2022** · [Theorems 4.1 and 4.3, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2022/file/bef8e5620c699630405adafaa86cb038-Paper-Conference.pdf#page=8>) — The lower bound for a linear expert value grows like √d up to logarithms. A separate linear lower bound uses a linear expert policy.
- **Amortila et al. · 18 Jul 2022** · [Appendix B, Lemmas B.1 and B.2, p. 18](<https://arxiv.org/pdf/2207.08342v1#page=18>) — On the same hard family, the displayed value features have quadratic dimension in the underlying number of bits. The policy features have linear dimension.
- **Anonymous · 28 Sept 2026** · [Theorem 2 and Corollary 3, with Section 3.3, p. 5](<https://zenodo.org/records/23013362/files/ALT2027_paper_v07.pdf#page=5>) — The preprint reports a worst-case expert cost linear in d up to logarithms at constant accuracy. Its hard family can use horizon of order √d, a logarithmically growing action count and B = 2 for each fixed polynomial interaction budget. The fixed-action case is separate.

The expert can be suboptimal. Its actions need not be linear in the given features. The question allows the horizon and action set to grow and does not grant arbitrary access to unseen states.

## Source

Philip Amortila, Nan Jiang, Dhruv Madeka, Dean P. Foster · [A Few Expert Queries Suffices for Sample-Efficient RL with Resets and Linear Value Approximation](<https://arxiv.org/pdf/2207.08342v1#page=8>) · arXiv 2207.08342v1 · Section 4, discussion of the dimension gap, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-038) · [All questions](../../../README.md)
