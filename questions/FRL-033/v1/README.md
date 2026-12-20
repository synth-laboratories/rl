# When does information about past actions preserve optimal action values?

FRL-033 · Revision 1 · Open question · Posed 18 Dec 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-033.html)

Representation learning › Inverse dynamics · Finite MDP · Value sufficiency

A learner infers which action preceded a change in what it sees. Under what conditions must a representation that maximizes this information preserve every distinction needed to evaluate optimal actions?

## Formulation

Take a finite Markov decision process and a fixed lag k ≥ 1. Fix a stationary Markov behavior policy and an invariant state law for its dynamics, both with full support. Fix a discount γ strictly between zero and one and an alphabet with at least as many symbols as states. At the two times, the same encoder draws a code Z from the current state using independent randomness. Two states merge when their entire code distributions agree.

$$
J=I(A_t;Z_{t+k}\mid Z_t)
$$

Give necessary and sufficient conditions on the controlled transitions and data law for every maximizer of J to merge only states with identical optimal action values for every action and every real state reward r. Count the reward at the next state with weight one. Multiply the weight by γ at each subsequent step forever. Fix the initial action and optimize the expected sum over future actions in the original process.

## What the evidence establishes

- **Rakelly et al. · Dec 2021** · [Proposition 3, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2021/file/dd45045f8c68db9f54e70c67048d32e8-Paper.pdf#page=6>) — A counterexample shows that this objective can merge states with different optimal values. Section 7 asks what restrictions would make it sufficient.
- **Rakelly et al. · Dec 2021** · [Appendix A.1, Equation 21, printed page 16, p. 3](<https://proceedings.neurips.cc/paper_files/paper/2021/file/dd45045f8c68db9f54e70c67048d32e8-Supplemental.pdf#page=3>) — The proof of the forward result uses a behavior law with full support and a return beginning at the next state.
- **Lamb et al. · 27 Dec 2022** · [Theorem 5.1, p. 12](<https://arxiv.org/pdf/2207.08229v2#page=12>) — The authors claim that inverse prediction up to the diameter recovers a latent partition under coverage assumptions. Later work challenges the diameter argument.
- **Levine et al. · 6 Sept 2024** · [Figure 3 and Section 3.1, p. 6](<https://arxiv.org/pdf/2403.11940v2#page=6>) — A counterexample shows why testing lags up to the diameter can fail to recover the latent dynamics. Here the test concerns optimal action values at one fixed prediction lag.

The thesis asks the broader question. Rakelly’s BAIR article of 19 November 2021 asks for a characterization. This version fixes the finite alphabet and lag, extends the full support conditions from the forward objective and uses an infinite discounted return. Only the timing of the first reward follows Equation 21 of the supplement. Section 3.1 of the paper also gives a current-state convention. A single bad maximizer invalidates the guarantee even when a good one exists. The test concerns whole code distributions. A single draw may still be ambiguous.

## Source

Kate Rakelly · [Learning and Analyzing Representations for Meta-Learning and Control](<https://www2.eecs.berkeley.edu/Pubs/TechRpts/2020/Archive/EECS-2020-224.pdf#page=25>) · UC Berkeley dissertation, 2020 · Section 2.6, printed page 16, p. 25.

[BAIR article · Conclusion](<https://bair.berkeley.edu/blog/2021/11/19/mi-sufficiency-analysis/#conclusion>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-033) · [All questions](../../../README.md)
