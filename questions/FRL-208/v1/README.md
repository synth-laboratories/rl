# How hard is POMDP planning when the horizon is written in binary?

FRL-208 · Revision 1 · Open question · Posed 8 May 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-208.html)

Planning › Finite-horizon planning · Explicit POMDP tables · Threshold complexity

A finite horizon can be very long even when it takes only a few bits to specify. How hard is it to decide whether a partially observed controller can attain a given return in that many steps?

## Formulation

The input tabulates a finite POMDP with a single known initial state s₀, rational transition probabilities, a deterministic observation label for each state, and an integer reward for each state. These tables apply at every time. A policy chooses an action distribution from the history of actions and observations. The horizon k is the number of transitions and is encoded in binary. The payoff sums the rewards of all k+1 visited states, including both endpoints. The exact decision uses a rational threshold λ. Complexity is measured in the length of the complete input.

$$
\text{Decide whether }\quad \sup_\pi\mathbb E^\pi_{s_0}\!\left[\sum_{t=0}^{k}r(S_t)\right]\ge\lambda,\qquad k\text{ encoded in binary}.
$$

Determine the complexity of the exact threshold decision. The single known start retains the ordinary POMDP case singled out in the authors’ discussion of horizon encoding. A time bound stated only in the numerical value of k may be exponential in the length of its encoding.

## What the evidence establishes

- **Brice et al. · 13 Nov 2026** · [Theorem 1 and Lemma 4, p. 7](<https://arxiv.org/pdf/2605.07537v2#page=7>) — With a unary horizon the problem is PSPACE-complete, and their single-start hardness already holds with a promise gap. Applying their unary algorithm after expanding a binary horizon gives an EXPSPACE upper bound.
- **Chatterjee et al. · Oct 2013** · [Theorem 1 and belief-support construction on pp. 8–9, p. 9](<https://research-explorer.ista.ac.at/download/3128/4882/IST-2014-303-v1%2B1_Survey_Partial-Observation_Stochastic_Parity_Games.pdf#page=9>) — Sure safety in an explicit POMDP is EXPTIME-complete. Testing for zero total cost over 2 to the power of the number of states captures sure safety, so the binary-horizon threshold problem is EXPTIME-hard.
- **Mundhenk et al. · Jul 2000** · [Theorem 5.5(2), with the representation in Section 5 on p. 32, p. 34](<https://people.cs.rutgers.edu/~allender/papers/goldsmith.pdf#page=34>) — For circuits that encode the states and dynamics, deciding whether a history-dependent policy has positive expected payoff over a long horizon is EXPSPACE-complete. Those circuits can describe exponentially many states.
- **Balaji et al. · Jul 2019** · [Theorem 9 and §5, with the problem definitions on pp. 6–7, p. 12](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol132-icalp2019/LIPIcs.ICALP.2019.102/LIPIcs.ICALP.2019.102.pdf#page=12>) — With fully observed states and a binary horizon, deciding if a given first action is optimal is EXPTIME-complete. The authors separately ask for the complexity of comparing the optimal expected reward to a specified threshold.

Replacing the explicit tables by circuits, allowing an unbounded horizon, or fixing a numerical gap next to the threshold changes the decision problem.

## Source

Léonard Brice, Filip Cano, Krishnendu Chatterjee, Thomas A. Henzinger, Stefanie Muroya · [Multi-Environment POMDPs with Finite-Horizon Objectives](<https://arxiv.org/pdf/2605.07537v2#page=5>) · NeurIPS 2026 · arXiv 2605.07537v2 · Section 2.4, Problem 2 and Problem Encoding, p. 5.

[Original formulation · May 2026 preprint, p. 4](<https://arxiv.org/pdf/2605.07537v1#page=4>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-208) · [All questions](../../../README.md)
