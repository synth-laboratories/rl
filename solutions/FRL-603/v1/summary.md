# How hard is planning when an observation hides just one other state?

The proposed answer for discounted reward is **NP-hard even to obtain any fixed positive fraction of the best reactive policy's reward**. The reduction uses two actions, deterministic transitions and discount $1/2$. No observation stands for more than two states. If every observation identifies its state, ordinary finite MDP algorithms find an exact optimum.

A reactive policy draws afresh from its distribution at each visit. An observation repeated twice can therefore force a conflict. Ask for action zero at its first appearance and action one at its second. If the probability of one is $p$, the chance of meeting both demands is at most $p(1-p)\le1/4$.

## The gap

The construction gives a signal to each literal occurrence in a Boolean formula. A first scan chooses an assignment, then tests false literals. A second scan selects one literal in each clause. A satisfying assignment lets a deterministic policy pass every test. With an unsatisfiable formula, every choice of the selectors produces a conflict. Independent copies drive the upper bound down to $4^{-k}$. Every successful path has the same length, so discounting preserves the gap in ratios.

For a second family, small random restarts give every transition positive probability. Both the stationary average and the normalized discounted reward can be made close to one in the yes case and close to zero in the no case. This addresses the average-reward criterion of [the COLT problem](https://proceedings.mlr.press/v49/azizzadenesheli16b.pdf#page=3) as well as the catalogue's discounted version.

## Can a policy even be written down?

For discounted reward, the paper gives a polynomial bound on the number of bits needed for any requested relative accuracy. The same holds for average reward if every deterministic reactive policy has a single recurrent class. In these settings the paper proposes an equivalence between polynomial-time constant-factor approximation and $\mathrm{P}=\mathrm{NP}$.

For the long-run average from a specified start, allowing several recurrent classes changes the picture. A chain with $d$ pairs of states forces the first action probability to satisfy
\[
 0<p_1\le\epsilon^{\,2^{d-1}}
\]
to earn a fraction $1-\epsilon$ of the supremum. Even half the supremum can require exponentially many bits in a single ordinary fraction. The paper determines the exact endpoint of the feasible interval.

For arbitrary $n$-state models the matching upper order in the state count is singly exponential in $n$, times a polynomial in the table length and accuracy bits. A list of weights with binary exponents, normalized within each row, gives a short description. The paper shows how to evaluate it without writing every zero of a long binary expansion.

## Scope

Hardness for general randomized reachability and short numerical descriptions have important precedents. The [literature review](review/literature.md) separates those from the proposed two-state restriction and precision bounds. Lean checks components of the constructions and estimates. The complexity conclusions and the full proof of the upper bound depend on the manuscript. Human technical review and priority remain pending.
