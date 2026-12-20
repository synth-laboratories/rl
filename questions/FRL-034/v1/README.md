# When can prediction without action labels preserve optimal action values?

FRL-034 · Revision 1 · Open question · Posed 18 Dec 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-034.html)

Representation learning › Temporal prediction · Finite MDP · Value sufficiency

Some learners train on pairs of states separated by a time lag, with no action labels. Which environments force even this objective to preserve the distinctions needed for optimal action values?

## Formulation

Take a finite Markov decision process and a fixed lag k ≥ 1. Fix a stationary Markov behavior policy and an invariant state law for its dynamics, both with full support. Fix a discount γ strictly between zero and one and an alphabet with at least as many symbols as states. At the two times, the same encoder draws a code Z from the current state using independent randomness. Two states merge when their entire code distributions agree.

$$
J=I(Z_t;Z_{t+k})
$$

Give necessary and sufficient conditions on the controlled transitions and data law for every maximizer of J to merge only states with identical optimal action values for every action and every real state reward r. Count the reward at the next state with weight one. Multiply the weight by γ at each subsequent step forever. Fix the initial action and optimize the expected sum over future actions in the original process.

## What the evidence establishes

- **Rakelly et al. · Dec 2021** · [Proposition 2, p. 5](<https://proceedings.neurips.cc/paper_files/paper/2021/file/dd45045f8c68db9f54e70c67048d32e8-Paper.pdf#page=5>) — Even deterministic transitions allow a failure. The data-generating policy matters. The deterministic behavior example in Section 7 falls outside our full support assumption when there are multiple actions.
- **Rakelly et al. · Dec 2021** · [Appendix A.1, Equation 21, printed page 16, p. 3](<https://proceedings.neurips.cc/paper_files/paper/2021/file/dd45045f8c68db9f54e70c67048d32e8-Supplemental.pdf#page=3>) — The forward objective also observes the action. The proof uses full support and a return beginning at the next state.
- **Allen et al. · 15 Mar 2024** · [Theorem 1, p. 7](<https://arxiv.org/pdf/2106.04379v4#page=7>) — An inverse-model condition and a density-ratio condition together imply a Markov abstraction for a policy class. The theorem assumes more than maximizing information between two state codes.
- **Federici et al. · May 2024** · [Lemmas 1–3, p. 4](<https://proceedings.iclr.cc/paper_files/paper/2024/file/ed5854c456e136afa3faa5e41b1f3509-Paper-Conference.pdf#page=4>) — Preserving lagged information retains predictions of future targets under one Markov process. This result concerns the process generating the data. Here we need values under interventions on individual actions.

The thesis asks the broader question. Rakelly’s BAIR article of 19 November 2021 asks for a characterization. This version fixes the finite alphabet and lag, extends the full support conditions from the forward objective and uses an infinite discounted return. Only the timing of the first reward follows Equation 21 of the supplement. Section 3.1 of the paper also gives a current-state convention. Maximizing predictive information does not explicitly condition on actions. The control test still compares each action separately.

## Source

Kate Rakelly · [Learning and Analyzing Representations for Meta-Learning and Control](<https://www2.eecs.berkeley.edu/Pubs/TechRpts/2020/Archive/EECS-2020-224.pdf#page=25>) · UC Berkeley dissertation, 2020 · Section 2.6, printed page 16, p. 25.

[BAIR article · Conclusion](<https://bair.berkeley.edu/blog/2021/11/19/mi-sufficiency-analysis/#conclusion>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-034) · [All questions](../../../README.md)
