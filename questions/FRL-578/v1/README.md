# What is the regret exponent of policy gradient with two draws per update?

FRL-578 · Revision 1 · Conjecture · Posed 14 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-578.html)

Optimization › Policy gradient · Stochastic bandits with paired rewards · Expected regret exponent

Two actions are sampled from the current policy before each update, and each sampled reward is compared with the reward of the other sample. Can the long-run expected regret above the conjectured transition be predicted by the reward distributions?

## Formulation

Use K≥3 arms with fixed reward laws on [−1,1] and strictly decreasing means μ₁ through μ_K. Start all logits at zero. At each round draw two arms I and J independently from the current softmax. Sample independent rewards X and Y from the corresponding laws even if the same arm is drawn twice. Add (ηd/2)(X−Y)(e_I−e_J) to the logits, with eᵢ the ith coordinate vector, a fixed positive step η and d=1 for leave-one-out REINFORCE or d=1/2 for group-mean centering. Let R_T be expected cumulative regret over T rounds, charging μ₁−(μ_I+μ_J)/2 per round. For each better arm i and worse arm j define λ(i,j) as the positive root in λ of E exp(−dλ(Xᵢ−Xⱼ)/2)=1 using independent draws from arms i and j. Use positive infinity when there is no positive root. For each j from 2 through K sum λ(i,j) over all i better than j. Let Λ be the smallest of these sums.

$$
\lim_{T\to\infty}\frac{\log R_T}{\log T}=1-\frac{\Lambda}{K\eta}\qquad\left(\eta>\frac{\Lambda}{K}\right).
$$

Agrawal conjectures this equality for each update on every fixed instance with finite Λ, at every fixed finite η strictly above Λ/K. The expectation is over all arm and reward draws. A long run favoring a suboptimal arm must keep every better arm sufficiently unlikely.

## What the evidence establishes

- **Agrawal · 14 Dec 2026** · [Theorem 13, Proposition K.1 and Theorem 14, Appendix K.1, together with Theorem 1(2)–(3), pp. 3–4, p. 72](<https://zenodo.org/records/25217284/files/bandit_sgb_28.pdf#page=72>) — The preprint reports the conjectured lower exponent and an upper exponent using the smallest λ(1,j) in place of Λ. They coincide when arm 2 minimizes λ(1,j). For K=3 it gives the transition threshold, leaving the general exponent above it unresolved.

This is the second assertion of Conjecture 5. It excludes the transition point and the regime below it. Neither update divides by the sample standard deviation. Each group supplies a single update with no replay or reference-policy penalty.

## Source

Siddharth Agrawal · [The Starvation Law for Softmax Stochastic Gradient Bandits](<https://zenodo.org/records/25217284/files/bandit_sgb_28.pdf#page=72>) · Preprint v2.8, Zenodo 25217284 · Appendix K.1, Conjecture 5, second assertion, p. 72, and Equation (15), p. 71, p. 72.

[First explicit exponent conjecture · v2.7 Appendix K.1, p. 76](<https://zenodo.org/records/25216467/files/bandit_sgb_v27_preprint.pdf#page=76>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-578) · [All questions](../../../README.md)
