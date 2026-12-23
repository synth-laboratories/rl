# Can a learner choose batches as efficiently with many arms as with two?

FRL-568 · Revision 1 · Open question · Adapted from the formulation of 18 Feb 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-568.html)

Exploration › Stochastic bandits · Learner-chosen batches · Gap-dependent regret

For two arms, choosing when to see rewards can cut a regret bound by a factor of (log T) raised to the power 1/B. Can the same saving hold with more arms, while accounting for each arm’s gap?

## Formulation

There are K≥3 stochastic arms, each giving independent draws from its fixed unknown reward law supported on [0,1]. The learner knows K, the horizon T≥2 and the integer batch cap 1≤B≤T. It makes exactly T pulls in at most B batches. At the start of a batch it chooses its length and all pulls from prior observed rewards and private randomness. Individual rewards are revealed at the end of their batch. Write μᵢ for the mean of arm i, Δᵢ=maxⱼμⱼ−μᵢ and R_T for expected cumulative regret against always pulling a largest-mean arm.

$$
R_T \le C\left(\frac{T}{\log T}\right)^{1/B}\sum_{i:\Delta_i>0}\frac{\log T}{\Delta_i}.
$$

Is there a universal constant C and a family of policies indexed only by K, T and B that satisfy the displayed bound for every admissible tuple and every instance? A policy may adapt future batch lengths and actions to earlier rewards.

## What the evidence establishes

- **Esfandiari et al. · May 2021** · [AAAI 2021, Section 5, Theorem 1, PDF p. 4, printed p. 7343, p. 4](<https://cdn.aaai.org/ojs/16901/16901-13-20395-1-2-20210518.pdf#page=4>) — Algorithm 1 gives a bound of nine times T raised to the power 1/B, times ln(2KTB) and the sum of inverse positive gaps. Its allocation depends on which arms survive.
- **Perchet et al. · Apr 2016** · [Section 4.2, Theorem 2, PDF p. 11, printed p. 670, p. 11](<https://www.sylvainchassang.org/assets/papers/batched_bandits.pdf#page=11>) — A geometric grid for two arms achieves the horizon factor in the question under the theorem's batch range, with a sharper gap logarithm.

The target is a finite-horizon bound uniform over instances and batch caps. The learner controls release boundaries and may change arms within a batch. The formulation makes the universal constant implicit in the source's order notation explicit.

## Source

Hossein Esfandiari, Amin Karbasi, Abbas Mehrabian, Vahab Mirrokni · [Regret Bounds for Batched Bandits](<https://cdn.aaai.org/ojs/16901/16901-13-20395-1-2-20210518.pdf#page=7>) · AAAI 2021 · AAAI 2021, Section 8, PDF p. 7, printed p. 7346, final paragraph. The first located formulation is arXiv v2, Section 8, p. 12. The model is in Section 2, PDF p. 2., p. 7.

[First located formulation · arXiv v2, Section 8, p. 12](<https://arxiv.org/pdf/1910.04959v2#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-568) · [All questions](../../../README.md)
