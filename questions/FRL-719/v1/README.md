# Can single-agent reset-free online convex MDPs achieve Õ(√T) regret, what is the minimax rate for bandit-feedback episodic CURL, and when are single-trial GUMDPs tractable?

FRL-719 · Revision 1 · Open question · Adapted from the formulation of 12 Jan 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-719.html)

Exploration › Convex and general-utility MDPs · Reset-free single-trajectory, bandit-feedback, and single-trial convex MDPs · Single-trajectory and bandit regret; planning tractability

Reset-free online convex MDPs currently achieve only Õ(T^(3/4)) periodic regret and require multiple parallel agents, bandit-feedback episodic convex RL lacks matching minimax lower bounds, and single-trial general-utility MDPs are NP-hard in general with no complete tractability characterization.

## Formulation

Let M = (S, A, P) be an unknown finite communicating or episodic MDP and f : Δ(S × A) → ℝ be a Lipschitz convex cost (or concave utility) over state-action occupancy measures. In reset-free single-trajectory play over T steps, empirical visitation is d̂_T and regret is T(f(d̂_T) − inf_{d in K(P)} f(d)). In bandit episodic CURL over K episodes of horizon H, the learner observes only scalar feedback f_k(d^{π_k}). In single-trial GUMDPs, the objective is E_π[f(d̂_H)] with expectation outside f.

$$
R_T^{\mathrm{rf}}:=T\Bigl(f(\hat{d}_T)-\inf_{d\in\mathcal{K}(P)} f(d)\Bigr)=\widetilde{O}(\sqrt{T}),\qquad R_K^{\mathrm{bandit}}(K,S,A,H),\qquad \max_{\pi}\mathbb{E}_{\pi}[f(\hat{d}_H)].
$$

For a single agent (M = 1) interacting with an unknown communicating MDP without resets, can an algorithm attain optimal Õ(√T) single-trajectory or periodic convex-MDP regret? Under bandit scalar feedback in episodic CURL, is Õ(poly(S, A, H) √K) achievable in polynomial time or does unknown transition geometry force Ω(K^α) with α strictly above 1/2? For which nonlinear utility classes f is single-trial E_π[f(d̂_H)] optimization tractable?

## What the evidence establishes

- **Zahavy et al. · 1 Jun 2021** · [Section 3, Theorem 1, p. 4, and Section 5, p. 9, p. 4](<https://arxiv.org/pdf/2106.00661v1#page=4>) — Formulates convex MDPs via Fenchel duality as zero-sum games between policy optimization and reward players, establishing the infinite-trial occupancy-measure paradigm.
- **Mutti et al. · 3 Feb 2022** · [Section 4, Theorem 4.1, p. 4, Section 5, Theorem 5.1, p. 6, and Section 8, p. 8, p. 8](<https://arxiv.org/pdf/2202.01511v1#page=8>) — Demonstrates the statistical and algorithmic gap between finite-trial and infinite-trial convex RL and highlights approximate single-trial optimization as future work.
- **Moreno et al. · 12 May 2025** · [Section 3, Theorem 3.2, p. 5, Section 4, Theorems 4.3 & 4.5, p. 7, and Discussion, p. 8, p. 8](<https://arxiv.org/pdf/2505.07303v1#page=8>) — Achieves near-optimal full-information regret and the first sublinear bandit-feedback regret for episodic CURL, leaving optimal √T bandit rates and matching lower bounds open.
- **Santos et al. · 21 May 2025** · [Section 4, Theorems 1–3, pp. 5–7, and Section 6, p. 9, p. 7](<https://arxiv.org/pdf/2505.15782v1#page=7>) — Proves NP-hardness of general single-trial discounted GUMDPs and introduces online MCTS planning without polynomial-time approximation or minimax regret bounds.
- **Moreno et al. · 12 Jan 2026** · [Section 3, p. 6, and Section 4, Theorems 4 & 8, pp. 9–12, p. 11](<https://arxiv.org/pdf/2601.07492v1#page=11>) — Obtains Õ(T^(3/4)) regret in reset-free periodic MDPs with M ≥ 2 agents while explicitly leaving single-agent M = 1 learning and unknown-dynamics lower bounds open.

Full-information episodic convex RL with resets, multi-agent (M ≥ 2) reset-free algorithms with T^(3/4) regret, or infinite-trial objectives f(E_π[d̂_H]) do not resolve these gaps.

## Source

Bianca Marin Moreno, Margaux Brégère, Pierre Gaillard, Nadia Oudjane · [Online Markov Decision Processes with Terminal Law Constraints](<https://arxiv.org/pdf/2601.07492v1#page=11>) · arXiv 2601.07492v1 · Section 3, p. 6, and Section 4, pp. 11–12.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-719) · [All questions](../../../README.md)
