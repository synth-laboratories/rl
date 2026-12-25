# Can a model-free online constrained MDP algorithm achieve hard zero constraint violation and square-root regret with unknown Slater margin?

FRL-632 · Revision 1 · Open question · Adapted from the formulation of 3 Jun 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-632.html)

Exploration › Constrained MDPs · Model-free online safety · No-cancellation violation and regret

Model-based optimistic-pessimistic algorithms achieve zero constraint violation and square-root regret in episodic constrained MDPs when the Slater safety margin is known. Model-free methods either allow violation cancellation or degrade to K^(4/5) regret. Can a model-free learner achieve both no-cancellation zero violation and square-root regret without knowing the margin?

## Formulation

Consider an episodic tabular constrained MDP with S states, A actions, horizon H, rewards r_h in [0, 1], costs c_h in [0, 1], and safety budget b in (0, H). The learner is given a strictly safe baseline policy π_0 with unknown positive Slater margin ζ = b − V_c^(π_0). Over K episodes, define reward regret Reg_R(K) = ∑_{k=1}^K (V_r^(π^*) − V_r^(π_k)) against the best feasible policy π^* and hard no-cancellation cumulative violation Viol_+(K) = ∑_{k=1}^K max(V_c^(π_k) − b, 0). A model-free algorithm uses O(SAH) memory without estimating an O(S²AH) transition kernel.

$$
\mathrm{Viol}_+(K) := \sum_{k=1}^{K}\max\bigl(V_c^{\pi_k} - b,\, 0\bigr) = 0,\qquad \mathrm{Reg}_R(K) \le \widetilde{O}\!\left(\operatorname{poly}(S, A, H, \zeta^{-1})\sqrt{K}\right).
$$

Without prior knowledge of the Slater margin ζ, does there exist a model-free online CMDP algorithm that with high probability simultaneously attains zero hard pathwise violation (Viol_+(K) = 0) and Õ(poly(S, A, H, 1/ζ) √K) reward regret, or does eliminating violation cancellation in model-free RL enforce a strictly worse regret exponent?

## What the evidence establishes

- **Liu et al. · 4 Jun 2021** · [Theorem 3.1, p. 5, and Theorem 4.1, p. 6, p. 5](<https://arxiv.org/pdf/2106.02684v1#page=5>) — Achieves Õ(√K) regret with zero constraint violation in episodic CMDPs using a model-based optimistic-pessimistic LP planner that requires knowing the Slater margin.
- **Wei et al. · 3 Jun 2021** · [Section 1, p. 2, p. 2](<https://arxiv.org/pdf/2106.01577v1#page=2>) — Introduces the model-free Triple-Q algorithm with weak zero violation and Õ(K^(4/5)) regret, explicitly leaving order-wise √K model-free CMDP regret open.
- **Müller et al. · 24 Feb 2024** · [Section 1, p. 1, and Section 7, Conclusion, p. 13, p. 13](<https://arxiv.org/pdf/2402.15776v1#page=13>) — Proves the first sublinear strong no-cancellation regret bounds for primal-dual CMDP methods, while leaving sharp √K model-free zero-violation guarantees with unknown margin open.

Model-based transition-estimation algorithms and weak violation metrics ∑_k (V_c^(π_k) − b) ≤ 0 that cancel positive violations against later conservative episodes are excluded. Knowing a lower bound on ζ a priori is also excluded.

## Source

Honghao Wei, Xin Liu, Lei Ying · [A Provably-Efficient Model-Free Algorithm for Constrained Markov Decision Processes](<https://arxiv.org/pdf/2106.01577v1#page=2>) · arXiv 2106.01577v1 · Section 1, p. 2.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-632) · [All questions](../../../README.md)
