# When do skill values converge if they also set switching costs?

FRL-159 · Revision 1 · Open question · Posed 10 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-159.html)

Optimization › Temporal abstraction · Discounted tabular options · Almost-sure convergence

An agent charges itself for ending a skill whose estimated value exceeds that of every alternative. That charge enters the next value update, making each estimate depend on the other.

## Formulation

Take a finite continuing MDP with bounded rewards, discount γ∈(0,1) and at least two Markov options available everywhere. Fix the internal policies, arrival termination probabilities β and reselection policy μ. Every option gives each primitive action positive probability, and the state–active-option chain is irreducible. Write Q(s,o) for the internal-policy average of q(s,o,a). Use a single trajectory. At each step from (s,o,a) to s′ with reward r, move q(s,o,a) toward r−βₒ(s′)C(s′,o)+γ[(1−βₒ(s′))Q(s′,o)+βₒ(s′)Σⱼ μ(j|s′)Q(s′,j)]. Move C(s′,o) toward max{0,Q(s′,o)−maxⱼ≠ₒ Q(s′,j)}. Evaluate both targets before either update. Continue with o unless it terminates, then draw the next option from μ(·|s′).

$$
(q_t,C_t)\longrightarrow(q_\infty,C_\infty),\qquad q_\infty=T_{C_\infty}q_\infty,\quad C_\infty=G(q_\infty)
$$

For which transition laws, fixed policies and discounts do both tables converge almost surely to a joint equilibrium from every starting state and option, for every bounded reward law and finite initialization with C₀≥0? T and G denote the conditional expected critic target and the value-gap target. The continuing fixed policies, direct cost table and common global step size 1/(t+1) from t=0 are editorial conventions that isolate the coupled updates.

## What the evidence establishes

- **Harb et al. · Feb 2018** · [The deliberation-cost objective, Equation (5), p. 4](<https://cdn.aaai.org/ojs/11831/11831-13-15359-1-2-20201228.pdf#page=4>) — Harb and colleagues model a fixed charge through an augmented Markov decision process and derive an option critic that accounts for the charge.
- **Leal et al. · May 2025** · [Section 4 and Algorithm 1, p. 4](<https://ala-workshop.github.io/papers/ALA2025_paper_28.pdf#page=4>) — Leal and colleagues adapt the charge using elapsed option duration.
- **Saha et al. · 15 Dec 2026** · [Theorem 5.2, p. 9](<https://arxiv.org/pdf/2610.20347v2#page=9>) — Saha and colleagues bound the mean-square span error for synchronous, multi-step intra-option Q-learning under an average-reward objective with fixed options.
- **Bellemare et al. · 15 Dec 2015** · [Corollary 2 and Persistent Advantage Learning, p. 6](<https://arxiv.org/pdf/1512.04860v1#page=6>) — Bellemare and colleagues give an optimal value limit for an advantage-learning operator and propose a persistence operator. Those operators use a value-gap term directly in the backup.

A separately learned reselection or termination policy changes the trajectory distribution during learning.

## Source

Khaled Ammoura, Aya Kayal, Naseem Daher · [Opportunity-Cost Option-Critic: Adaptive Switching Costs for Robust Hierarchical Reinforcement Learning](<https://arxiv.org/pdf/2611.14099v1#page=3>) · arXiv 2611.14099v1 · Section III-C, Equations (6), (7) and (10), and Algorithm 1 on p. 4, p. 3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-159) · [All questions](../../../README.md)
