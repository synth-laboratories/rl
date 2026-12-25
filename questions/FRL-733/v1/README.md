# Can surrogate-IDS or any Information-Directed Sampling algorithm achieve the minimax-optimal Õ(√(S A H^3 L)) Bayesian regret bound in episodic tabular MDPs?

FRL-733 · Revision 1 · Conjecture · Adapted from the formulation of 9 Jun 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-733.html)

Exploration › Information-Directed Sampling in tabular MDPs · Bayesian episodic inhomogeneous tabular MDPs under IDS · Minimax Bayesian regret

Rate-distortion surrogate Information-Directed Sampling improves vanilla IDS in episodic tabular MDPs by a factor of √S to Õ(S A H^2 √L), yet still lags the minimax lower bound Ω(√(S A H^3 L)) by a full √(S A H) factor. Hao and Lattimore explicitly conjecture that surrogate-IDS or an IDS variant attains the minimax rate.

## Formulation

Consider a Bayesian episodic finite-horizon inhomogeneous tabular MDP environment E ~ ρ with S states, A actions, horizon H, and L episodes (total steps T = H L). Given a rate-distortion surrogate target E_ℓ* built from an ε-partition of the environment space with cluster index ζ, surrogate-IDS selects at episode ℓ the policy minimizing (E_ℓ[V_{1,π*}^E(s_1^ℓ) − V_{1,π}^E(s_1^ℓ)] − ε)_+^2 / I_ℓ^π(E_ℓ*; H_{ℓ,H}), balancing expected instantaneous regret against trajectory mutual information.

$$
\mathrm{BR}_L(\pi_{\mathrm{IDS}}):=\mathbb{E}\!\left[\sum_{\ell=1}^{L}\bigl(V_{1,\pi^*}^{\mathcal{E}}(s_1^{\ell})-V_{1,\pi_{\ell}}^{\mathcal{E}}(s_1^{\ell})\bigr)\right]\le \widetilde{O}\bigl(\sqrt{SAH^3L}\bigr)+o(\sqrt{L}).
$$

Can surrogate-IDS—or any Information-Directed Sampling algorithm based on the information-ratio principle—achieve the minimax-optimal Õ(√(S A H^3 L)) Bayesian regret bound (up to lower-order o(√L) terms) in episodic tabular MDPs, closing the √(S A H) gap from Theorem 4.5?

## What the evidence establishes

- **Russo & Van Roy · 21 Mar 2014** · [Section 3, Proposition 1, p. 3, and Section 4, pp. 4–6, p. 3](<https://arxiv.org/pdf/1403.5556v1#page=3>) — Introduces Information-Directed Sampling and the information-ratio proof method, achieving optimal Bayesian regret in multi-armed and linear bandits.
- **Arumugam & Van Roy · Jul 2021** · [Section 4.2, p. 4, p. 4](<https://proceedings.mlr.press/v139/arumugam21a/arumugam21a.pdf#page=4>) — Introduces rate-distortion learning targets to compress posterior entropy in information-theoretic RL analyses, motivating compressed surrogate targets in MDPs.
- **Hao & Lattimore · 24 Nov 2022** · [Section 4.2, Lemmas 4.3–4.4, Theorem 4.5 and Conjecture, p. 9, and Section 5, p. 10, p. 9](<https://arxiv.org/pdf/2206.04640v2#page=9>) — Proves Õ(S A H^2 √L) Bayesian regret for surrogate-IDS in tabular MDPs and explicitly conjectures that surrogate-IDS or an IDS variant attains the minimax Õ(√(S A H^3 L)) bound.

Minimax Bayesian regret bounds for non-IDS algorithms such as PSRL or UCB-VI, or IDS bounds restricted to bandits without state transitions, do not resolve whether IDS itself achieves Õ(√(S A H^3 L)) in episodic tabular MDPs.

## Source

Botao Hao, Tor Lattimore · [Regret Bounds for Information-Directed Reinforcement Learning](<https://arxiv.org/pdf/2206.04640v2#page=9>) · arXiv 2206.04640v2 · Section 4.2, Theorem 4.5 and Conjecture, p. 9, and Section 5, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-733) · [All questions](../../../README.md)
