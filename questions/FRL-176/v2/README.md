# Can softmax policy gradient keep its regret coefficient at larger steps?

FRL-176 · Revision 2 · Preprint claim · Posed Sept 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-176.html)

Optimization › Stochastic policy gradient · Equal-gap signed rewards · Leading regret coefficient

One action always pays zero. Every other action pays either plus or minus one and has the same negative mean. How far can the fixed learning rate rise while expected regret keeps its predicted leading coefficient?

## Formulation

Fix K≥3 actions and a gap Δ in (0,1). Arm 1 always returns zero. Each of the other K−1 arms returns +1 with probability (1−Δ)/2 and −1 otherwise, independently on each pull. Start all logits at zero. In round t write pₜ for their softmax, draw Aₜ from pₜ, observe the chosen reward Yₜ, and update the logits by adding ηYₜ(e_{Aₜ}−pₜ), where e_a is the coordinate vector for arm a. Use the same positive step η at all times and a zero baseline. Write R_T for expected cumulative pseudo-regret, the gap Δ times the expected number of pulls of the noisy arms through round T.

$$
\exists\eta_0>2\Delta/K\ \ \forall\eta\in(0,\eta_0):\quad \limsup_{T\to\infty}\frac{\eta R_T}{\log T}\le\frac{K-1}{K}
$$

For each fixed K and Δ, must there be an interval of fixed learning rates extending strictly past 2Δ/K on this instance, throughout which the leading coefficient of expected regret is at most (K−1)/(Kη)? The upper limit permits a sublogarithmic remainder depending on the fixed instance and learning rate.

## What the evidence establishes

- **Baudry et al. · Dec 2025** · [Theorem 4, p. 9](<https://papers.neurips.cc/paper_files/paper/2025/file/a4e683f0ce6b91e7fbdae9d32642d88f-Paper-Conference.pdf#page=9>) — With identical suboptimal gaps, a stricter learning-rate condition gives logarithmic expected regret with leading upper bound 2(K−1)/η.
- **Jia & Ouyang · 31 Jul 2026** · [Theorem 3, p. 17](<https://arxiv.org/pdf/2607.29593v1#page=17>) — For the discrete update, a small fixed step gives logarithmic expected regret with leading upper bound (K−1)/η. The step must satisfy an exponential reward-moment condition.
- **Baudry · 16 Nov 2026** · [Lemma 3.1, using the condition (2.1) on p. 4, p. 17](<https://dbaudry.github.io/files/research/sgb-regret.pdf#page=17>) — For this reward law the note proves the exact expected coefficient when ηK exp(ηK) is strictly below 2Δ. This step interval ends below the conjectured threshold.
- **Agrawal · 14 Dec 2026** · [Theorem 3, part 1 and Proposition F.2 on p. 35, p. 5](<https://zenodo.org/records/25217284/files/bandit_sgb_28.pdf#page=5>) — Yes. Agrawal reports the exact leading coefficient (K−1)/(Kη) for every positive step below log((1+Δ)/(1−Δ))/K. This range extends beyond 2Δ/K. The accompanying Lean files cover auxiliary results.

The update uses one observed reward per round, a zero baseline, and a step size fixed independently of the horizon.

## Source

Dorian Baudry, Emmeran Johnson, Simon Vary, Ciara Pike-Burke, Patrick Rebeschini · [Does Stochastic Gradient really succeed for Bandits?](<https://papers.neurips.cc/paper_files/paper/2025/file/a4e683f0ce6b91e7fbdae9d32642d88f-Paper-Conference.pdf#page=45>) · NeurIPS 2025 · Appendix D.3, Conjecture 1, equation (20), p. 45.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-176) · [All questions](../../../README.md)
