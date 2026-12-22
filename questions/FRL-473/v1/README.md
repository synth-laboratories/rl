# Does randomized selfish KL-UCB achieve logarithmic regret with multiple players?

FRL-473 · Revision 1 · Conjecture · Posed 19 Feb 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-473.html)

Exploration › Multiplayer bandits · Stochastic, unknown players · Instance-dependent regret

When every player independently follows the same exploration rule, identical observations can lead to repeated collisions. A simple Gaussian perturbation breaks ties, but its long-term cost is hard to characterize.

## Formulation

There are M simultaneous players and K arms, with 2≤M≤K. Each arm has a fixed unknown Bernoulli mean μ_k in [0,1], with independent arm draws. All players on a collision arm receive zero. A player knows K but neither M nor an identifying rank, and sees only its actions and received rewards. For each arm at round t let N be this player's count of its selections before t and u the corresponding mean received reward, including collision zeros (zero if unpulled). Set b=max{q in [0,1] such that N d(u,q)≤log t}, with Bernoulli relative entropy d and b=1 if unpulled. Draw independent standard normals Z for every player, arm and round, independent of reward draws, and select the arm maximizing b+Z/t. Let R_μ(T) be T times the sum of the M largest means minus expected total received rewards.

$$
R_\mu(T)=O_{\mu,M,K}(\log(2T))
$$

For every fixed vector μ and counts M,K, can this rule have at most logarithmic expected regret in the horizon? The authors' customary choice c=0 of the exploration constant is used, with the standard unpulled-arm index and independent arm reward streams as explicit conventions. Ties among the means and endpoints zero and one are allowed.

## What the evidence establishes

- **Trinh & Combes · 19 Feb 2021** · [Proposition 1, p. 5](<https://arxiv.org/pdf/2102.10200v1#page=5>) — The earlier negative result for unperturbed selfish UCB1 is summarized as linear expected regret on some instances, in exact arithmetic.
- **Trinh & Combes · 19 Feb 2021** · [Proposition 2, p. 6](<https://arxiv.org/pdf/2102.10200v1#page=6>) — Proposition 2 states an asymptotically optimal suboptimal-arm sampling rate for the perturbed rule with one player. Its proof invokes a KL-UCB underestimation bound established with a larger exploration bonus than the c=0 choice here.
- **Huang et al. · Jul 2022** · [Theorem 5, p. 9](<https://proceedings.mlr.press/v178/huang22a/huang22a.pdf#page=9>) — A different, explicitly coordinated local-reward algorithm attains logarithmic regret for Bernoulli instances with a positive gap at the top-M boundary.
- **Hu & Pacchiano · 29 Mar 2026** · [Appendix C.1, experiments, p. 27](<https://arxiv.org/pdf/2506.10127v2#page=27>) — Later authors test this perturbation rule with another exploration constant in a model with shareable arms and report that the methods lack a theoretical regret upper bound.

Allowing a separate coordination protocol changes the algorithm-specific conjecture even if the local reward feedback stays the same.

## Source

Cindy Trinh, Richard Combes · [A High Performance, Low Complexity Algorithm for Multi-Player Bandits Without Collision Sensing Information](<https://arxiv.org/pdf/2102.10200v1#page=6>) · arXiv 2102.10200v1 · Section 2.5, p. 6.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-473) · [All questions](../../../README.md)
