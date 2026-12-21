# Can easy examples teach long paths in a mixed curriculum?

FRL-175 · Revision 1 · Conjecture · Posed 21 Jan 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-175.html)

Optimization › Training difficulty · Terminal-reward chain traversal · Time to forward traversal

A Transformer sees two directed chains and a starting vertex. It earns a reward for reaching the right endpoint. Can easy training examples teach it to follow the chains when the training mixture also includes intermediate examples?

## Formulation

Each prompt lists the edges of two uniformly relabeled directed chains of n vertices each. Choose the start chain uniformly and the position i from a law Q on {1,…,n−1}. Generation stops at either endpoint and pays one for the endpoint of the start chain and zero otherwise. Use the single-layer linear Transformer in Section 5.2. It samples vertices by softmax, with the previous vertex masked. Values for edge tokens indicate both endpoints, and values for vertex tokens are zero. Initialize attention symmetrically with the fixed forward advantage and chain-switch floor in Assumption 2. Train attention alone by exact expected-reward gradient flow. Fix an integer s and a positive mass floor c independent of n. Suppose Q puts mass at least c within s steps of the endpoint.

$$
Q(\{n-s,\ldots,n-1\})\ge c\quad\Longrightarrow\quad \exists t\le\operatorname{poly}(n,\varepsilon^{-1}):\ p_{\min}(t)\ge 1-\varepsilon
$$

The question drops the restriction on where the remaining training mass lies. The polynomial may depend on s, c, and the fixed initialization margins. This states the nonvanishing easy-mass regime. Here pₘᵢₙ(t) is the least probability of generating the next vertex of the current chain over all test prompts of the same size and nonterminal rollout positions. One time t must work for all these tests at each requested accuracy ε.

## What the evidence establishes

- **Ran-Milo et al. · 6 Nov 2026** · [Theorem 2, p. 7](<https://arxiv.org/pdf/2601.15158v5#page=7>) — If the mass within constant distance s is the same as that within a larger fixed linear-distance cutoff, the per-step guarantee follows in time O(n²/(cε²)), where c is their common mass.
- **Ran-Milo et al. · 6 Nov 2026** · [Theorem 3, p. 8](<https://arxiv.org/pdf/2601.15158v5#page=8>) — If the training law puts no mass within a fixed linear distance of the endpoint, the rollout law stays close to initialization up to exponential training time.
- **Ran-Milo et al. · 6 Nov 2026** · [Appendix I.1.1, Table 2, p. 88](<https://arxiv.org/pdf/2601.15158v5#page=88>) — At sizes 4, 8 and 12, uniform training starts produced mostly forward traversals under sampled policy gradient with both attention and value matrices trained. Evaluation used greedy decoding.
- **Yang et al. · 29 May 2026** · [Appendix A.1, Theorem 5, continuing on p. 16, p. 15](<https://arxiv.org/pdf/2606.00183v1#page=15>) — A separate hidden-tree model learns depth-first search using stages on depth-one and depth-two trees, with selected weights frozen in the second stage.

The guarantee concerns the next-vertex probability within the same model and chain size, under one fixed training distribution and exact population gradients.

## Source

Yuval Ran-Milo, Yotam Alexander, Shahar Mendel, Nadav Cohen · [Outcome-Based RL Provably Leads Transformers to Reason, but Only With the Right Data](<https://arxiv.org/pdf/2601.15158v5#page=7>) · arXiv 2601.15158v5 · Section 5.3, paragraph before Theorem 2, and Section 7 on p. 10, p. 7.

[Original conjecture · January 2026 preprint, p. 7, footnote 4](<https://arxiv.org/pdf/2601.15158v1#page=7>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-175) · [All questions](../../../README.md)
