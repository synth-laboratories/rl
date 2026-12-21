# How does the length of a preview change the cost of learning?

FRL-053 · Revision 1 · Open question · Posed 15 Jan 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-053.html)

Exploration › Lookahead · Adaptive batches · Regret over episodes

At each decision point a player chooses how many moves to preview. A longer preview shows more possible futures but also commits the player to a longer plan. What does that trade cost over many games?

## Formulation

Consider K episodes of H steps in an unknown tabular model with S states and A actions. Rewards lie in [0,1]. At each time, rewards and next states for different moves may be correlated. Draws at different times are independent. A batch policy chooses a length from one to ℓ, capped by the remaining time, using the current state and time. It then sees all reachable outcomes for exactly that many steps, chooses a plan and plays through the batch before the next preview.

$$
R_K=\sum_{k=1}^K\left(V_1^{*,\ell}(s_1^k)-V_1^{\pi_k}(s_1^k)\right)
$$

How does the sharp worst-case regret bound depend on ℓ, up to logarithmic factors? Compare the learner with the best policy using the same batch protocol and measure the difference in expected total rewards. Starting states may be chosen adversarially. Seek matching upper and lower bounds for the leading term as K grows, at fixed confidence.

## What the evidence establishes

- **Merlis · 25 Oct 2026** · [Section 3, values and performance criterion, p. 6](<https://arxiv.org/pdf/2601.10418v2#page=6>) — The best adaptive batching policy is the comparator. Each new batch starts with no overlapping observations from the previous batch.
- **Merlis · 25 Oct 2026** · [Theorem 4.1, p. 9](<https://arxiv.org/pdf/2601.10418v2#page=9>) — For large K the leading term is the square root of H³SKℓ, up to logarithms. The bound also has a term of order H³S²ℓ up to logarithms.
- **Merlis · 25 Oct 2026** · [Discussion after Theorem 4.1, p. 10](<https://arxiv.org/pdf/2601.10418v2#page=10>) — The proposed delayed construction suggests a lower bound with K divided by ℓ in place of K times ℓ. The authors describe a candidate argument for multiple steps.
- **Merlis · 25 Oct 2026** · [Appendix E.1, p. 32](<https://arxiv.org/pdf/2601.10418v2#page=32>) — Revealing the full window even when a shorter batch is chosen removes the square root of ℓ from the leading upper bound.
- **Pla et al. · 28 Sept 2026** · [Theorem 3, p. 8](<https://arxiv.org/pdf/2609.11807v2#page=8>) — The discounted transition-preview protocol updates the preview at every step. It has a different information structure and comparator.

The learner chooses the batch length before seeing its contents. A rolling preview refreshed after each move changes the problem. At the endpoint ℓ equal to H, seeing the whole episode at the start already permits an optimal plan.

## Source

Nadav Merlis · [Reinforcement Learning with Multi-Step Lookahead Information Via Adaptive Batching](<https://arxiv.org/pdf/2601.10418v1#page=8>) · arXiv 2601.10418v1 · Section 5, tightness for longer previews, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-053) · [All questions](../../../README.md)
