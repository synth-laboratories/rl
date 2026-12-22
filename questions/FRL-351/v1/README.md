# Can private quantile best-arm identification avoid linear privacy cost in the number of arms?

FRL-351 · Revision 1 · Open question · Posed 11 Jun 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-351.html)

Exploration › Private quantile bandits · Continual-observation pure privacy · High-probability pulls per arm

When selecting the arm with the highest reward quantile, numerical quantile estimates with uniform accuracy can be hard to release privately. The authors’ private comparison algorithm incurs an extra sample cost proportional to the number of arms. Can a learner avoid this dependence?

## Formulation

For K≥2 arms with mutually independent iid reward streams and unknown real-valued CDFs F_i, fix q∈(0,1), a positive ε and δ∈(0,1/2). Write Q_i(p)=inf{x:F_i(x)≥p}. Assume a unique best arm * by Q_i(q) and positive gaps Δ_i for every i≠*, where Δ_i is the supremum of η in [0,min(q,1−q)) satisfying Q_i(q+η)≤Q_*(q−η). Reward laws may be discrete or unbounded. The learner sees the next reward of the chosen arm. For any deterministic input reward arrays differing in one entry indexed by arm and sample number, the probabilities of every event in the public transcript of actions, stopping and recommendation must differ by at most a factor e^ε. Let τ be the stopping time and N_i(τ) the pulls of arm i.

$$
N_i(\tau)=O\!\left([\Delta_i^{-2}+(\epsilon\Delta_i)^{-1}]\log\left[\frac{K}{\delta}\log\frac1{\Delta_i}\right]\right)
$$

Can a single strategy, given K,q,ε,δ, stop with the correct recommendation and satisfy this bound simultaneously for every suboptimal arm, with probability at least 1−δ on each positive-gap instance? Is a linear arm-count factor in the privacy term instead unavoidable? The display formalizes the first part of the authors’ question by replacing K with 1 in the inverse εΔ_i term of equation (44).

## What the evidence establishes

- **Nikolakakis et al. · 4 Dec 2022** · [Theorems 7–8, equations (44)–(45), p. 11](<https://arxiv.org/pdf/2006.06792v4#page=11>) — The private elimination strategy has the stated bound with K multiplying the inverse εΔ term and retains the best arm with high probability. Its nonprivate analogue has only inverse-square gaps and logarithms.
- **Durfee · Dec 2023** · [Algorithm 2 and Lemma 4.1, Appendix C.1, p. 6](<https://papers.neurips.cc/paper_files/paper/2023/file/f4b6ef2a78684dca2fb3f1c09372e041-Paper-Conference.pdf#page=6>) — Private quantiles can be released through a geometric search without a known upper bound on the data, given a lower bound. The guarantee does not supply a distribution-free rank-accuracy bound depending only on sample size and privacy for arbitrary real-valued laws.
- **Cai et al. · 18 Sept 2026** · [Theorem 10, p. 14](<https://arxiv.org/pdf/2609.21338v1#page=14>) — For fixed K under local privacy and regularity assumptions, the quantile LUCB procedure returns a member of its target optimal or approximately optimal set with asymptotic validity as the initialization size tends to infinity.
- **Jourdan & Azize · Dec 2025** · [Theorem 7, p. 9](<https://papers.neurips.cc/paper_files/paper/2025/file/96cf59aa75ff4c283e698913e690e6ec-Paper-Conference.pdf#page=9>) — For private mean-based selection among Bernoulli arms, the DP-TT rule at a suitable tuning has an asymptotic expected sample cost within a factor smaller than eight of its lower bound.

Known finite reward supports, approximate differential privacy and local record randomization give different information or privacy models.

## Source

Konstantinos E. Nikolakakis, Dionysios S. Kalogerias, Or Sheffet, Anand D. Sarwate · [Quantile Multi-Armed Bandits: Optimal Best-Arm Identification and a Differentially Private Scheme](<https://arxiv.org/pdf/2006.06792v4#page=13>) · arXiv 2006.06792v4 · Section VII, Open Problem for Privacy, p. 13.

[Original formulation · 2020 preprint, p. 8](<https://arxiv.org/pdf/2006.06792v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-351) · [All questions](../../../README.md)
