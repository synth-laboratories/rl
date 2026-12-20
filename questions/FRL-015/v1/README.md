# Can an observable POMDP be learned with fewer episodes?

FRL-015 · Revision 1 · Open question · Posed 7 Jun 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-015.html)

Partial observability › Statistical and computational cost · Unknown POMDP · Time and episodes

One method uses few samples. Another keeps planning time under control. Can the same learner do both?

## Formulation

A finite H-step process has S latent states, A actions, O observations and unknown time-dependent kernels. Rewards are unknown deterministic functions of observations. The first action precedes the first observation and reward. The learner sees only the usual action, observation and reward histories. For each step h the emission matrix Eₕ separates every pair of state distributions p and q at a fixed positive level γ.

$$
\|E_h p-E_h q\|_1\ge\gamma\|p-q\|_1
$$

Can one learner use polynomially many episodes and quasipolynomial total time in the tabular sizes, H and 1/ε, with logarithmic confidence costs? With probability at least 1 − δ its policy must be within ε of the best policy using observation histories. Include the cost of implementing any statistical or planning oracle.

## What the evidence establishes

- **Golowich et al. · 7 Jun 2022** · [Theorem 3.1, p. 7](<https://arxiv.org/pdf/2206.03446v1#page=7>) — For fixed γ the algorithm uses quasipolynomial time and quasipolynomially many trajectories. The target improves the second cost while keeping the first under control.
- **Golowich et al. · Nov 2022** · [§6 · first question, p. 10](<https://papers.nips.cc/paper_files/paper/2022/file/099607cd970f4e1ac2fdd30624dffff8-Paper-Conference.pdf#page=10>) — The conference version retains the joint resource question. An algorithm can achieve polynomial sample complexity with much more computation.
- **Cai et al. · Dec 2024** · [Theorem 5.3, p. 9](<https://proceedings.neurips.cc/paper_files/paper/2024/file/74d188c51d97fcfbc0269f584d6a53b7-Paper-Conference.pdf#page=9>) — Both resource targets are attained with privileged training information. In that protocol the learner can observe hidden states during training.
- **Song et al. · 22 Oct 2026** · [Appendix A · theoretical literature, p. 20](<https://arxiv.org/pdf/2510.03207v2#page=20>) — Song and coauthors revisit the distinction between ordinary and privileged training information and retain this question for ordinary access.

The separation inequality is a property of the unknown model. Observing the latent state during training changes the data available to the algorithm.

## Source

Noah Golowich, Ankur Moitra, Dhruv Rohatgi · [Learning in Observable POMDPs, without Computationally Intractable Oracles](<https://arxiv.org/pdf/2206.03446v1#page=7>) · arXiv 2206.03446v1 · After Theorem 3.1, p. 7.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-015) · [All questions](../../../README.md)
