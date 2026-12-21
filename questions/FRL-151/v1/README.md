# Can refining a bisimilarity explanation take exponentially many updates?

FRL-151 · Revision 1 · Conjecture · Posed 23 Jul 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-151.html)

Planning › Behavioral state distance · State-pair coupling · Policy iterations

A policy for matching two states’ random transitions can explain how alike they are. How many updates can it take to refine one of these policies to reach behaviorally equivalent pairs quickly?

## Formulation

Use a finite labelled Markov chain. In the pair-state control problem, stop at probabilistically bisimilar pairs and at pairs with different labels. At each other pair a vertex policy chooses an extreme coupling of the two successor laws. An optimal policy minimizes the probability of reaching a label mismatch from every pair. A 1-maximal optimal policy also maximizes the conditional time to reach a mismatch at every pair where that event has positive probability. Starting from such a vertex policy, Algorithm 2 updates one strictly improvable pair per round. It uses a vertex coupling that gives the best local improvement in the conditional time to a bisimilar pair while preserving the first two objectives. Then it recomputes the hitting-time values.

$$
\exists c>0,\ (M_n,P_n)_{n\ge1}:\quad |M_n|=O(n),\qquad N_2(M_n,P_n)=\Omega(2^{cn}).
$$

Does Algorithm 2 admit this worst-case lower bound on pair updates? Size counts states and nonzero transitions, as in the lower bound for Algorithm 1. N₂ is the maximum over permitted choices of the pair to update and of the locally minimizing coupling, with an eligible initial vertex policy Pₙ supplied along with each chain Mₙ.

## What the evidence establishes

- **Vlasman et al. · 18 Aug 2025** · [Theorem 5.7, p. 13](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol348-concur2025/LIPIcs.CONCUR.2025.36/LIPIcs.CONCUR.2025.36.pdf#page=13>) — The preceding stage of policy iteration can take exponentially many updates to obtain a 1-maximal policy. The lower bound uses an allowed order of single-pair updates.
- **Tang & Breugel · Aug 2016** · [Theorem 18, p. 13](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol059-concur2016/LIPIcs.CONCUR.2016.22/LIPIcs.CONCUR.2016.22.pdf#page=13>) — Simple policy iteration can take exponentially many iterations to compute the distance itself. That algorithm addresses the first objective, minimizing the probability of reaching a label mismatch.
- **Busatto-Gaston et al. · 22 Oct 2023** · [Theorem 1, p. 11](<https://debrajrc.github.io/files/papers/Bi-objective-optimization.pdf#page=11>) — A polynomial-time method with an explicit finite MDP and a single target maximizes the chance of reaching the target and then minimizes the expected length of a successful path.
- **Turkenburg et al. · 18 Feb 2026** · [Theorem 14, p. 10](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol363-csl2026/LIPIcs.CSL.2026.25/LIPIcs.CSL.2026.25.pdf#page=10>) — A derivation system can certify lower bounds arbitrarily close to the behavioral distance. Its output is a proof tree for a distance bound.

The conjecture concerns the pair-update count of Algorithm 2. The complexity of computing the distance or finding a witness by another method is a separate question.

## Source

Emily Vlasman, Anto Nanah Ji, James Worrell, Franck van Breugel · [Explainability is a Game for Probabilistic Bisimilarity Distances](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol348-concur2025/LIPIcs.CONCUR.2025.36/LIPIcs.CONCUR.2025.36.pdf#page=16>) · CONCUR 2025 · §9 Conclusion, with Algorithm 2 on p. 14, p. 16.

[Original formulation · Nanah Ji’s thesis, July 2025 repository release, PDF p. 127](<https://yorkspace.library.yorku.ca/server/api/core/bitstreams/ba23317b-1dbe-49cd-ad3d-11add2fa6c27/content#page=127>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-151) · [All questions](../../../README.md)
