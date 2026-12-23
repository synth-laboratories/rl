# Must rescaled softmax action probabilities fail to converge?

FRL-535 · Revision 1 · Conjecture · Posed 14 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-535.html)

Optimization › Policy gradient dynamics · Sampled softmax update with deterministic bandit rewards · Rescaled expected per-round selection probability

An arm can be drawn logarithmically often even when its chance of being picked in a particular round has no stable leading coefficient. Does this happen at every positive learning rate on deterministic rewards?

## Formulation

Take a finite K-armed bandit with K≥3. Arm 1 always pays zero and each other arm k always pays −Δₖ with Δₖ in (0,1]. Start all logits at zero. In round t let pₜ be their softmax, draw Aₜ from pₜ and observe the deterministic reward Yₜ of that arm. Update the logits by adding ηYₜ times the difference between the unit vector for Aₜ and pₜ. Use one fixed positive η throughout. Average over the action draws.

$$
\lim_{t\to\infty}t\,\mathbb E[p_{k,t}]\quad\text{fails to exist for every }k\ge2.
$$

Does the rescaled expected probability of each suboptimal action fail to converge for every positive step and every allowed gap vector? The unresolved part highlighted in the source is small η times the minimum gap.

## What the evidence establishes

- **Agrawal · 14 Dec 2026** · [Proposition H.1, p. 51](<https://zenodo.org/records/25217284/files/bandit_sgb_28.pdf#page=51>) — For two arms, the preprint reports persistent oscillation for every positive step on the deterministic zero-optimal-reward instance.
- **Agrawal · 14 Dec 2026** · [Theorem 12, p. 69](<https://zenodo.org/records/25217284/files/bandit_sgb_28.pdf#page=69>) — For general deterministic gaps the preprint reports nonconvergence for sufficiently large η times the minimum gap. The threshold depends on the number of arms and the gap ratio.
- **Agrawal · 14 Dec 2026** · [Proposition H.12 and Table 9 on p. 66, p. 63](<https://zenodo.org/records/25217284/files/bandit_sgb_28.pdf#page=63>) — For equal gaps and small ηΔ, the preprint bounds deviations of the scaled expected probability from its predicted constant. The bound leaves open whether the deviations persist.
- **Agrawal · 14 Dec 2026** · [Theorem 5, pp. 63–64, p. 63](<https://zenodo.org/records/25217284/files/bandit_sgb_28.pdf#page=63>) — For commensurable gaps and sufficiently small scaled steps, the sequence approaches a periodic function of log time. The result allows that function to be constant.
- **Baudry et al. · Dec 2025** · [Appendix G.3, Conjecture 3, p. 64](<https://papers.neurips.cc/paper_files/paper/2025/file/a4e683f0ce6b91e7fbdae9d32642d88f-Paper-Conference.pdf#page=64>) — An earlier conjecture predicts a fixed leading coefficient for reciprocal-time action probabilities after convergence and equal logarithmic regret contributions across suboptimal arms. A wrong coefficient would still leave open convergence to a different value.

The question concerns pointwise expected probabilities. Almost-sure pull counts, expected cumulative regret and deterministic full-gradient trajectories address different quantities.

## Source

Siddharth Agrawal · [The Starvation Law for Softmax Stochastic Gradient Bandits](<https://zenodo.org/records/25217284/files/bandit_sgb_28.pdf#page=66>) · Preprint v2.8, Zenodo 25217284 · Appendix H.5, Conjecture 4, p. 66.

[Original formulation · December 2026 preprint v2.7, p. 69](<https://zenodo.org/records/25216467/files/bandit_sgb_v27_preprint.pdf#page=69>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-535) · [All questions](../../../README.md)
