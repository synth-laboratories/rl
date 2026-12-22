# Can log-barrier policy gradient retain its regret bound without a known horizon?

FRL-446 · Revision 1 · Open question · Posed 16 Mar 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-446.html)

Exploration › Exploration and optimization · Stochastic bandits · Expected cumulative regret

A log-barrier discourages the policy from neglecting actions. The proven regret rate requires its strength and the learning rate to be set using the training horizon.

## Formulation

Consider K≥2 arms with unknown pairwise distinct means r(a). Each round has a fresh reward vector with a fixed joint law on [−1,1]ᴷ, and only the selected reward is observed. Let Δ be a supplied positive lower bound on the smallest pairwise mean difference. Start θ₁=0, draw Aₜ from πₜ=softmax(θₜ), observe Xₜ and update θₜ₊₁=θₜ+αₜ[Xₜ(e_{Aₜ}−πₜ)+ηₜ⁻¹(1−Kπₜ)], where e_a is a coordinate vector. The positive αₜ and ηₜ may be selected using K, Δ, the round number and observations before the round. No terminal round is supplied. Define expected cumulative regret against always selecting the arm of greatest mean.

$$
\mathbb E R_T=O(K^{11/10}\Delta^{-2/5}T^{4/5})\quad\text{for every }T\geq1
$$

Can one schedule of learning rates and barrier parameters maintain the displayed expected regret bound with a universal implied constant on every eligible bandit, at every deterministic horizon T, without reinitializing the policy? Retaining the fixed-horizon rate of Corollary C.10 from the revised paper is an editorial benchmark for the original v1 anytime question. The predictable schedules, supplied lower gap certificate Δ and uninterrupted recursion specify the interpretation.

## What the evidence establishes

- **Cesani et al. · 8 May 2026** · [Corollary C.10, p. 33](<https://arxiv.org/pdf/2603.15001v2#page=33>) — The revised log-barrier recursion attains expected regret of order K^(11/10) Δ^(−2/5) T^(4/5) for supplied horizon T. Both hyperparameters depend on T. The revised conclusion (p. 9) still proposes dynamically tuning the barrier, although it no longer explicitly uses the term anytime.
- **Cesani et al. · 8 May 2026** · [Theorem 6.3, p. 8](<https://arxiv.org/pdf/2603.15001v2#page=8>) — The worst-case average-iterate sample bound is proportional to ε^(−5). The faster last-iterate rate in Theorem 6.2 requires control of an inverse moment of the probability of the best arm.
- **Baudry et al. · Dec 2025** · [Theorem 2, p. 6](<https://papers.neurips.cc/paper_files/paper/2025/file/a4e683f0ce6b91e7fbdae9d32642d88f-Paper-Conference.pdf#page=6>) — Without the log-barrier, some bandit instances incur polynomial expected regret when a fixed learning rate exceeds a gap-dependent threshold. This lower bound allows tied suboptimal means.

A rule that changes the gradient estimate, adds forced exploration, or resets the logits between epochs changes the specified learning dynamics.

## Source

Leonardo Cesani, Matteo Papini, Marcello Restelli · [How Log-Barrier Helps Exploration in Policy Optimization](<https://arxiv.org/pdf/2603.15001v1#page=8>) · arXiv 2603.15001v1 · §8, conclusion, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-446) · [All questions](../../../README.md)
