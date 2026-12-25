# Can a proper offline estimation oracle yield polynomial-time online estimation and DEC-optimal interactive decision making?

FRL-724 · Revision 1 · Open question · Adapted from the formulation of 15 Apr 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-724.html)

Learning theory › Interactive estimation and DEC computation · Sequential estimation and DMSO with proper offline oracles · Runtime and online estimation regret

Information-theoretically, any offline estimation oracle converts into an online estimator and drives Decision-Estimation Coefficient (DEC) interactive learning, yet improper offline oracles hit a cryptographic hardness barrier. Whether proper offline oracles unlock polynomial-time online estimation and oracle-efficient Estimation-to-Decisions remains open.

## Formulation

Consider a sequential estimation class F ⊆ (X → Z) with observation kernel K : Z → Δ(Y) and divergence D (in particular squared Hellinger distance for conditional density estimation and model-based Decision-Making with Structured Observations over model class M and decision space Π). At round t = 1, ..., T, an adversary picks x_t in X and the learner outputs μ_t in Δ(Z) using only black-box calls to a proper offline estimation oracle Alg_Off (returning f_t in F with cumulative offline error at most β_Off, including the exact realizable case β_Off = 0), incurring cumulative online error Est_D^On(T) = ∑_{t=1}^T E[D(z_t, f*(x_t))].

$$
\mathrm{Est}_{D}^{\mathrm{On}}(T)\le \mathrm{poly}(\log|\mathcal{F}|)\,o(T),\qquad \mathrm{Reg}_{\mathrm{DM}}(T)\lesssim \inf_{\gamma>0}\bigl\{T\,\mathrm{dec}_{\gamma}^{\mathrm{H}}(\mathcal{M})+\gamma\,\mathrm{Est}_{\mathrm{H}}^{\mathrm{Off}}(T)\bigr\}.
$$

Does black-box access to a proper offline estimation oracle (always returning f_t inside F, even with β_Off = 0) enable a polynomial-time online estimation algorithm achieving poly(log |F|) · o(T) error? More broadly, can general Estimation-to-Decisions achieve the DEC minimax rate in poly(log |M|, T) time with estimation and sampling oracles without enumerating M or Π?

## What the evidence establishes

- **Foster & Rakhlin · 12 Feb 2020** · [Section 2.3, p. 8, and Section 5, p. 15, p. 15](<https://arxiv.org/pdf/2002.04926v1#page=15>) — Proves SquareCB attains optimal contextual-bandit regret in O(A) time per round from an online square-loss regression oracle, establishing the canonical oracle-efficient special case of Estimation-to-Decisions.
- **Simchi-Levi & Xu · 28 Mar 2020** · [Section 1, pp. 1–3, and Section 2.3, p. 8, p. 8](<https://arxiv.org/pdf/2003.12699v1#page=8>) — Proves FALCON achieves optimal contextual-bandit regret from an offline regression oracle under i.i.d. stochastic contexts, without resolving adversarial online estimation or general RL.
- **Foster et al. · 15 Apr 2024** · [Theorems 3.1 and 4.1–4.2, pp. 8–17, Remark 4.1, p. 14, and Sections 6.1–6.2, pp. 20–21, p. 14](<https://arxiv.org/pdf/2404.10122v1#page=14>) — Proves information-theoretic offline-to-online estimation universally and cryptographic hardness for improper offline oracles, leaving proper offline oracles and polynomial-time E2D open.
- **Chen et al. · 22 Dec 2024** · [Section 7, p. 26, p. 26](<https://arxiv.org/pdf/2209.11745v4#page=26>) — Unifies PAC, reward-free, and preference-based RL under Generalized DEC while emphasizing that computationally efficient oracle implementations of DEC saddle-point solvers remain open.

Information-theoretic online-to-offline reductions requiring exponential computation, cryptographic hardness proofs that rely on improper offline oracles outputting outside F, or oracle-efficient algorithms restricted to i.i.d. contextual bandits do not settle proper-oracle OEOE or general polynomial-time E2D.

## Source

Dylan J. Foster, Yanjun Han, Jian Qian, Alexander Rakhlin · [Online Estimation via Offline Estimation: An Information-Theoretic Framework](<https://arxiv.org/pdf/2404.10122v1#page=14>) · arXiv 2404.10122v1 · Remark 4.1, p. 14, and Sections 6.1–6.2, pp. 20–21.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-724) · [All questions](../../../README.md)
