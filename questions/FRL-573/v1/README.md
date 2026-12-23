# Can a Transformer learn to follow a chain from polynomially many final rewards?

FRL-573 · Revision 1 · Open question · Adapted from the formulation of 3 Jun 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-573.html)

Optimization › Policy gradient · Two chains with a terminal reward · Number of rollouts

A Transformer receives a reward for reaching the correct endpoint of one of two chains. Can it learn to follow each edge when the policy gradient is estimated from a finite number of its own rollouts?

## Formulation

Each fresh prompt gives two disjoint directed chains of n vertices each. Randomly permute the 2n labels uniformly, list all edges in arbitrary order, choose a chain uniformly and draw a start index k from a fixed law Q on 1 through n−1. For d=n−k require equal probabilities c in (0,1] of d≤s and d≤⌈an⌉, for fixed positive integer s and fixed a in (0,1). Use the paper’s one-layer causal linear attention without positional encodings. Values are fixed endpoint indicators for edges and zero for vertices. Sample the next vertex by softmax excluding the current vertex. Stop at the first endpoint and reward one if it belongs to the starting chain, zero otherwise. The initial attention matrix is finite, deterministic and symmetric under relabeling. Use Assumptions 1, 2, 4 and 5 with positive α and γ. Initially, at each legal start the forward probability exceeds the backward probability by more than ζ and the switch probability exceeds υ, with feasible positive margins independent of n. Entries may depend on n. At update j, draw Bⱼ conditionally independent rollouts from the current policy with independent fresh prompts. Add a positive step times the batch average of return times the gradient of log path probability with respect to the full attention matrix. Sum token scores through the terminal token, holding the sampled path fixed. Use real arithmetic, no baseline, no clipping and no projection.

$$
\Pr_{\mathrm{train}}\!\left\{p_{\min}(A_T)\ge 1-\varepsilon\right\}\ge 1-\delta,\qquad \sum_{k=0}^{T-1}B_k\le\operatorname{poly}\!\left(n,1/c,1/\varepsilon,1/\delta\right).
$$

For ε and δ in (0,1/2), can one prescribe T, positive integer batch sizes and positive steps using only n, c, ε, δ, s, a, ζ and υ, so these inequalities hold uniformly over Q and all admitted initializations? The minimum is the smallest final probability of choosing the immediate successor across all legal prompts of size n and nonterminal current vertices, including starts absent in training. Probability is over training. The polynomial may depend on s, a and the margins. The threshold for sufficiently large n may also depend on c and ε.

## What the evidence establishes

- **Ran-Milo et al. · 6 Nov 2026** · [Theorem 2, pp. 7–8, p. 7](<https://arxiv.org/pdf/2601.15158v5#page=7>) — For this training law, exact expected-gradient flow reaches the forward-step criterion in time of order at most n² divided by cε². Flow time alone gives no sample count.
- **Ran-Milo et al. · 6 Nov 2026** · [Appendix F.10, pp. 70–71, p. 70](<https://arxiv.org/pdf/2601.15158v5#page=70>) — The authors extend the positive result to fixed-step updates with exact expected gradients. The expected-gradient sign argument works on the symmetry-reduced dynamics.
- **Ran-Milo et al. · 6 Nov 2026** · [Appendix I.1, pp. 87–89, p. 88](<https://arxiv.org/pdf/2601.15158v5#page=88>) — Finite experiments find traversal behavior with sampled REINFORCE, a baseline and Adam. They also train the value matrix, use Gaussian initialization and impose a generation cap.

The authors ask how far the exact-gradient analysis extends. Here the training distribution stays fixed and each complete rollout supplies one endpoint label. The algorithm receives neither intermediate labels nor exact gradients. This counts labels. The number of generated tokens is a separate question.

## Source

Yuval Ran-Milo, Yotam Alexander, Shahar Mendel, Nadav Cohen · [Outcome-Based RL Provably Leads Transformers to Reason, but Only With the Right Data](<https://arxiv.org/pdf/2601.15158v5#page=10>) · arXiv 2601.15158v5 · Section 5.2 after Assumption 5, p. 7, and Section 7, p. 10, p. 10.

[Ran-Milo et al., arXiv v4, Section 5.2, p. 6](<https://arxiv.org/pdf/2601.15158v4#page=6>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-573) · [All questions](../../../README.md)
