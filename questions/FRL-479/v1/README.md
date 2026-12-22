# Can weak consistency queries make transductive prediction efficient in the VC dimension?

FRL-479 · Revision 1 · Open question · Posed 30 May 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-479.html)

Learning theory › Oracle-efficient online learning · Realizable transductive classification · Expected queries and mistakes

If the entire unlabeled input sequence is known, consistency queries can recover which labelings are possible. Can the number of such queries have a fixed polynomial dependence on the horizon even when the VC dimension grows?

## Formulation

Fix T≥2 and a known family F of nonempty binary concept classes on a domain X. Their VC and Littlestone dimensions are bounded by d_VC and d_LD, respectively. Before play an adversary fixes an unknown class H∈F, a target h∈H, and an ordered sequence x₁,…,x_T∈X. The learner sees this sequence in advance and predicts each yₜ=h(xₜ) before it is revealed. Its only access to H is a weak consistency oracle that tests whether any concept in H fits an arbitrary finite labeled sample. Let M be its worst-case expected total mistakes, and Q its worst-case expected number of oracle calls, both maximized over the hidden class, target and ordered sequence, averaging only its own randomness.

$$
Q\le T^c2^{O(d_{VC})},\qquad M=O(d_{LD})\ \text{or}\ O(d_{VC}\log T)
$$

Do there exist universal exponents c and a, and universal multiplicative constants, such that for every known family F with these dimension bounds a randomized learner meets the query bound with 2^{O(d_VC)} interpreted as at most a constant times 2^{a d_VC}, and also attains either displayed mistake target? The two targets are alternatives in the source. This version chooses the weak consistency interface from Definition 2.2 and Theorem 4.2. Both counts are worst-case expectations as defined in Appendix B. Computation between oracle calls is unrestricted.

## What the evidence establishes

- **Attias et al. · Dec 2025** · [Theorem 4.2, p. 7](<https://papers.neurips.cc/paper_files/paper/2025/file/6d8452744e2dd26f3dfcba34cff6e06e-Paper-Conference.pdf#page=7>) — A deterministic algorithm enumerating all realizable traces achieves optimal mistake bounds using O(T^(d_VC+1)) weak consistency queries.
- **Attias et al. · Dec 2025** · [Theorem 4.6, p. 9](<https://papers.neurips.cc/paper_files/paper/2025/file/6d8452744e2dd26f3dfcba34cff6e06e-Paper-Conference.pdf#page=9>) — For unions of k intervals in an unknown ordering, a randomized algorithm with this dimension-exponential form needs O(T³ 2^(2k)) expected weak consistency queries and makes O(k log T) mistakes.
- **Wu · 24 Nov 2026** · [Theorem 1.1, Remark 7.1 p. 15, §9 p. 17 and Remark 10.1 p. 18, p. 2](<https://arxiv.org/pdf/2611.28757v2#page=2>) — A November 2026 lower bound gives order √(T log N) mistakes for N=2^⌊T^β⌋ traces and any fixed polynomial query budget, with β fixed in (0,1), even for weighted ERM. Remark 7.1 extends the bound to budgets up to 2^(T^(β−ε)) for fixed ε strictly between zero and β. Remark 10.1 handles expected query budgets. The hard classes have VC dimension of order T^β, and §9 explains why the dimension-exponential budget remains open.
- **Li · 9 Sept 2026** · [Theorem 7.2, p. 11](<https://arxiv.org/pdf/2609.10196v1#page=11>) — For thresholds on an unknown order, linear-query deterministic learning with a weak consistency oracle achieves logarithmic mistakes. This specializes the family and does not establish dimension-sensitive bounds for arbitrary classes.

Giving the learner an explicit representation of the hidden class, rather than oracle access, is a different model.

## Source

Idan Attias, Steve Hanneke, Arvind Ramaswami · [Tradeoffs between Mistakes and ERM Oracle Calls in Online and Transductive Online Learning](<https://papers.neurips.cc/paper_files/paper/2025/file/6d8452744e2dd26f3dfcba34cff6e06e-Paper-Conference.pdf#page=9>) · NeurIPS 2025 · Section 5, first open problem, p. 9.

[Original formulation · May 2025 preprint, p. 10](<https://arxiv.org/pdf/2506.00135v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-479) · [All questions](../../../README.md)
