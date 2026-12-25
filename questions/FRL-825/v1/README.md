# Does standard unregularized multi-epoch PPO-Clip with TD-bootstrapped critics and no explicit KL trust region converge globally, and what is its sharp closed-loop stability boundary?

FRL-825 · Revision 1 · Open question · Adapted from the formulation of 3 Feb 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-825.html)

Optimization › Global convergence and closed-loop stability of PPO-Clip · Unregularized multi-epoch PPO-Clip with TD-bootstrapped critics and no KL projection · Global optimality versus cycling and sharp closed-loop stability boundary

Every recent PPO-Clip convergence theorem removes a central mechanism of practical PPO: global linear rates assume deterministic actor-only updates with explicit KL penalties, random-reshuffling analyses give stationarity without a critic, and closed-loop bounds assume Monte Carlo critics plus an explicit population KL trust region. Global optimality and TD-bootstrapped closed-loop stability of standard multi-epoch PPO-Clip remain open.

## Formulation

Standard multi-epoch PPO-Clip collects B on-policy rollouts under π_{θ_old}, estimates advantages Â_t via GAE with a learned TD-bootstrapped critic V_w, and runs K ≥ 1 minibatch ascent epochs on the non-smooth clipped objective L_PPO(θ; θ_old, w) = Ê_t[min(r_t(θ) Â_t, clip(r_t(θ), 1 − ε_low, 1 + ε_high) Â_t)] with likelihood ratio r_t(θ) = π_θ(a_t | s_t) / π_{θ_old}(a_t | s_t) and no explicit KL penalty (λ = 0) or population trust-region projection.

$$
L_{\mathrm{PPO}}(\theta)=\hat{\mathbb{E}}_t\bigl[\min(r_t\hat{A}_t,\,\mathrm{clip}(r_t,1-\varepsilon_{\mathrm{low}},1+\varepsilon_{\mathrm{high}})\hat{A}_t)\bigr],\qquad \liminf_{n\to\infty}(V^*-V^{\pi_{\theta_n}})=0\ (\lambda=0,\ K\ge 2).
$$

For standard unregularized (λ = 0) multi-epoch (K ≥ 2) PPO-Clip with a learned TD-bootstrapped critic V_{w_n} and no explicit KL projection: (1) does tabular or softmax PPO-Clip converge globally to V*, or can the non-smooth clipping boundary induce cycling or stalling? (2) What are the necessary and sufficient closed-loop coupling conditions on (η_a, η_c, K, ε_low, ε_high) under TD/GAE critics, including asymmetric clip-higher thresholds, and can closed-loop stationarity sharpen from O(T^(−2/5)) to O(T^(−1/2)) with a provable multi-epoch speedup over single-epoch A2C?

## What the evidence establishes

- **Huang et al. · 25 Mar 2024** · [Theorem 2, p. 6, and Section 7, p. 7, p. 7](<https://arxiv.org/pdf/2312.12065v2#page=7>) — Proves O(1/√T) best-iterate global convergence for a modified hinge-like generalized PPO-Clip with discrete actions and decoupled wide-neural-network regression.
- **Lascu et al. · 5 Nov 2026** · [Section 4, p. 10, and Appendix F, p. 41, p. 10](<https://arxiv.org/pdf/2506.03757v3#page=10>) — Establishes monotonic policy improvement and sublinear global convergence by replacing Euclidean ratio clipping with a Fisher–Rao Bregman geometry surrogate.
- **Dai et al. · 12 Sept 2026** · [Section 1, pp. 2–3, and Theorem 4.7, p. 28, p. 28](<https://arxiv.org/pdf/2512.16565v2#page=28>) — Proves non-asymptotic linear global convergence only for deterministic actor-only tabular softmax PPO-Clip with strict explicit forward or reverse KL regularization (λ strictly positive).
- **Döring et al. · 3 Feb 2026** · [Theorem 6.2, p. 9, and Section 8, p. 13, p. 13](<https://arxiv.org/pdf/2602.03386v1#page=13>) — Proves stationarity for unregularized multi-epoch random-reshuffling PPO-Clip without a learned critic, explicitly leaving global optimality, learned critics, asymmetric clipping, and multi-epoch speedup open.
- **Su et al. · 7 Oct 2026** · [Section 1, p. 3, Theorem 3.1, p. 7, and Appendix M.1, pp. 80–81, p. 80](<https://arxiv.org/pdf/2610.10273v1#page=80>) — Proves closed-loop O(T^(−2/5)) stationarity and critic tracking only with Monte Carlo critics, local critic quadratic growth, and an assumed population KL trust-region budget, leaving TD critics and unregularized stability open.

Explicitly KL-regularized deterministic actor-only theorems, hinge-modified or Fisher–Rao surrogates, critic-free stationarity results, or closed-loop analyses restricted to Monte Carlo critics and assumed population KL budgets do not settle standard unregularized multi-epoch TD-critic PPO-Clip.

## Source

Leif Döring, Daniel Schmidt, Moritz Melcher, Sebastian Kassing, Benedikt Wille, Tilman Aach, Simon Weissmann · [An Approximate Ascent Approach To Prove Convergence of PPO](<https://arxiv.org/pdf/2602.03386v1#page=13>) · arXiv 2602.03386v1 · Theorem 6.2, p. 9, and Section 8, Conclusion and Future Work, p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-825) · [All questions](../../../README.md)
