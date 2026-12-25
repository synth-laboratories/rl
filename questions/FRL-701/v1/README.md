# Can joint differentially private linear MDPs achieve an additive poly(d, H)/ε privacy cost in regret, and what is the sharp minimax regret of ε-LDP episodic RL?

FRL-701 · Revision 1 · Open question · Adapted from the formulation of 12 Apr 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-701.html)

Exploration › Differentially private RL · Episodic linear and tabular MDPs under JDP and LDP · Minimax privacy-regret frontier

Tabular ε-JDP RL attains additive privacy cost Õ(√(S A H^2 T) + S^2 A H^3 / ε), yet state-of-the-art Bernstein-privatized linear-MDP JDP still incurs a multiplicative H^(15/4) d^(7/6) √K / ε penalty, and ε-LDP tabular and linear MDPs retain wide polynomial gaps in (S, A, H, d).

## Formulation

Consider an inhomogeneous episodic MDP with horizon H and K episodes (T = H K), where each episode k corresponds to one user's sensitive trajectory τ_k = (s_{k,1}, a_{k,1}, r_{k,1}, …, s_{k,H}, a_{k,H}, r_{k,H}). Under (ε, δ)-Joint Differential Privacy (JDP), replacing user k's trajectory changes the joint distribution of policies deployed to all other users by at most (ε, δ)-DP; under ε-Local Differential Privacy (LDP), each user locally privatizes τ_k before transmission. Study both tabular MDPs (|S| = S, |A| = A) and d-dimensional linear MDPs with known features φ(s, a) in ℝ^d.

$$
\mathrm{Reg}_{\mathrm{JDP}}^{\mathrm{lin}}(K)\le \widetilde{O}\!\left(d\sqrt{H^3 K}+\frac{\mathrm{poly}(d,H)}{\varepsilon}\right),\qquad \mathrm{Reg}_{\mathrm{LDP}}^{\mathrm{tab}}(K)=\Omega\!\left(\frac{\sqrt{SAH^3 K}}{\varepsilon}\right).
$$

Does a computationally efficient (ε, δ)-JDP algorithm for episodic linear MDPs achieve regret Õ(d √(H^3 K) + poly(d, H)/ε) with purely lower-order additive privacy cost, or does multi-stage linear function approximation force an Ω(poly(d, H) √K / ε) lower bound? In parallel, what are the tight minimax (S, A, H, K, ε) and (d, H, K, ε) regret rates under ε-LDP?

## What the evidence establishes

- **Vietri et al. · 18 Sept 2020** · [Section 4, Theorems 1 and 3, pp. 7–8, and p. 18, p. 8](<https://arxiv.org/pdf/2009.09052v1#page=8>) — Introduces JDP for episodic tabular RL with PUCB regret and PAC bounds plus initial privacy lower bounds.
- **Garcelon et al. · 15 Oct 2020** · [Section 3, Theorems 1–2, p. 6, and Open Question, p. 7, p. 7](<https://arxiv.org/pdf/2010.07778v1#page=7>) — Establishes the first multiplicative Ω(√K / ε) lower bound and optimistic upper bound for ε-LDP tabular RL, noting polynomial gaps in S, A, and H.
- **Chowdhury & Zhou · 20 Dec 2021** · [Section 4, Theorem, p. 7, p. 7](<https://arxiv.org/pdf/2112.10599v1#page=7>) — Provides unified JDP and LDP policy-optimization and value-iteration frameworks for episodic tabular MDPs with explicit privatizer error propagation.
- **Ngo et al. · 2 Feb 2022** · [Section 4, Theorems 10 and 14, pp. 9–11, p. 11](<https://arxiv.org/pdf/2202.01292v1#page=11>) — Achieves the first Õ(√K) JDP regret in linear MDPs using O(log K)-switching updates, still paying suboptimal (d, H) factors and a √K privacy penalty.
- **Qiao & Wang · 9 Dec 2022** · [Theorem 5.2, p. 10, Theorem 5.7, p. 12, and Discussion, p. 19, p. 19](<https://arxiv.org/pdf/2212.04680v1#page=19>) — Closes tabular ε-JDP to additive privacy cost Õ(√(S A H^2 T) + S^2 A H^3 / ε) via DP-UCBVI while highlighting open LDP gaps for tabular and linear MDPs.
- **Sahu · 12 Apr 2025** · [Section 3, Theorems 3.1–3.2, p. 7, and Section 5, p. 8, p. 8](<https://arxiv.org/pdf/2504.09339v1#page=8>) — Privatizes LSVI-UCB++ to match the optimal non-private leading term d √(H^3 K) in linear MDPs, yet retains a multiplicative H^(15/4) d^(7/6) √K / ε privacy term.

Private contextual bandit bounds (horizon H = 1), tabular JDP algorithms, or linear-MDP JDP bounds with a multiplicative √K / ε privacy term do not settle additive JDP privacy cost in linear MDPs or sharp LDP episodic RL rates.

## Source

Sharan Sahu · [Towards Optimal Differentially Private Regret Bounds in Linear MDPs](<https://arxiv.org/pdf/2504.09339v1#page=8>) · arXiv 2504.09339v1 · Section 3, Theorems 3.1–3.2, p. 7, and Section 5, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-701) · [All questions](../../../README.md)
