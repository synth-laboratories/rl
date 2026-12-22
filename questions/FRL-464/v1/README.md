# Can online learning with recursive optimized certainty equivalents achieve square-root state dependence?

FRL-464 · Revision 1 · Open question · Posed 30 Jan 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-464.html)

Learning theory › Risk-sensitive RL · Online finite horizon · Expected recursive-risk regret

Risk-sensitive planning can evaluate unknown future outcomes with a nonlinear utility at every decision. Could online learning pay only a square-root penalty for the size of the state space, just as in ordinary expected-reward reinforcement learning?

## Formulation

Take finite-horizon tabular MDPs with S states, A actions, H steps, known deterministic rewards r_h in [0,1], and unknown time-dependent transitions P_h. Start each episode at a fixed state s₁ and select its deterministic Markov policy π^k before the episode using earlier trajectories. Fix a known finite, closed, concave nondecreasing utility u with u(0)=0 and 1 in its superdifferential at zero. Write OCE_u(X)=sup_z (z+E[u(X−z)]). For a policy π, V_h^π(s)=r_h(s,a)+OCE_u(V_{h+1}^π(s′)), where a=π_h(s), s′~P_h(·|s,a), and V_{H+1}^π=0. Write V₁* for the pointwise maximum of V₁^π over Markov policies. Let R_K(M,alg)=E[Σ_{k=1}^K(V₁*(s₁)−V₁^{π^k}(s₁))].

$$
\inf_{\mathrm{alg}}\sup_M R_K(M,\mathrm{alg})\leq\widetilde O\left(C(u,H)\sqrt{SAK}\right)
$$

Can an online learner attain the displayed uniform expected-regret upper bound for each such utility, with C finite, depending only on u,H, and logarithms allowed in S,A,K? It may use the given parameters, and the bound should hold for all S,A,K in the same sense as the authors’ upper bound. This isolates the state-space component of the explicitly posed H,S gap and restricts to finite utilities, for which the utility-dependent factors are finite. The horizon and utility factors may be suboptimal. Only online trajectories are available.

## What the evidence establishes

- **Xu et al. · Jul 2023** · [Theorem 4.1 (p. 5), Assumption 4.2 and Theorem 4.3 (p. 6), p. 5](<https://proceedings.mlr.press/v202/xu23d/xu23d.pdf#page=5>) — At fixed horizon and utility, the OCE-VI upper rate scales as S√(AK). The stated lower bound has a √(SAHK) factor multiplied by a utility-dependent term, subject to a horizon condition linking H to S and A and a minimum episode count.
- **Liang & Luo · May 2024** · [Theorem 1 and comparison on p. 8, p. 7](<https://proceedings.mlr.press/v238/liang24a/liang24a.pdf#page=7>) — The broader Lipschitz dynamic-risk class has a high-probability S√(AK)-type upper bound. The comparison explicitly retains the √S gap.
- **Essakine & Vernade · Jul 2026** · [Theorem 5, p. 13](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/essakine26a/essakine26a.pdf#page=13>) — For the entropic specialization in finite-horizon trajectory learning, the leading regret term scales as √(SAK) at fixed horizon and risk attitude, with a separate additive term depending quadratically on S. This does not establish the general-utility bound.
- **Wang et al. · 15 Oct 2026** · [Theorem 8, and Theorem 6 on p. 9, p. 12](<https://arxiv.org/pdf/2610.21870v1#page=12>) — Offline dynamic-OCE learning reports matched square-root state-space dependence in suboptimality upper and lower rates, alongside dataset coverage and utility-dependent factors. Its fixed-data access and performance criterion differ.

Static risk of the entire episode return and generation of independent transition samples on demand are different learning models.

## Source

Wenhao Xu, Xuefeng Gao, Xuedong He · [Regret Bounds for Markov Decision Processes with Recursive Optimized Certainty Equivalents](<https://proceedings.mlr.press/v202/xu23d/xu23d.pdf#page=7>) · ICML 2023 · Section 4.2, first two paragraphs, state-space discussion (pp. 7–8), p. 7.

[Original formulation · January 2023 preprint, p. 11](<https://arxiv.org/pdf/2301.12601v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-464) · [All questions](../../../README.md)
