# Can a low-memory bandit get square-root regret with high probability?

FRL-179 · Revision 1 · Open question · Posed 1 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-179.html)

Learning theory › Memory-limited bandits · Adversarial bandits · High-probability regret

A learner gets one loss observation per round and can keep only a small state. Can it consistently match the best fixed arm at the square-root rate?

## Formulation

Fix n arms and T rounds with 2≤n≤T. Before play an oblivious adversary fixes a binary loss for every arm and round. The learner, which knows n and T, pulls one arm per round and observes its incurred loss. Its action rule uses its current state and fresh randomness. Its update rule may also use the chosen arm and observed loss. The same rules apply in every round. The full state carried between rounds, including any clock, fits in polylog(nT) bits on every run. Realized regret R_T is the learner’s total loss minus the smallest total loss of any single arm on the fixed loss table.

$$
\Pr\!\left(R_T\le C\sqrt{nT}\,[\log(nT)]^k\right)\ge 1-(nT)^{-c}
$$

Can a family of learners, one for each n and T, achieve this for every fixed loss table with universal positive constants C, k and c? The probability is over the learner’s randomness. The exponent c specifies the authors’ inverse-polynomial failure target.

## What the evidence establishes

- **Xing et al. · 1 Dec 2026** · [Theorem 2, p. 16](<https://arxiv.org/pdf/2612.00750v1#page=16>) — The released Lean proof gives the square-root rate up to logarithms for expected static regret on binary loss tables, using one observed loss per round and worst-case polylogarithmic memory.
- **Brukhim et al. · 28 Feb 2026** · [Theorem 17, p. 12](<https://arxiv.org/pdf/2603.00803v1#page=12>) — For sufficiently large arm counts and horizons, a single-query algorithm with polylogarithmic memory gives a high-probability bound of order n^(1/3)T^(2/3) up to logarithms.
- **Braverman et al. · 7 Jan 2026** · [Theorem 1, p. 4](<https://arxiv.org/pdf/2601.03533v1#page=4>) — With a second loss query each round, polylogarithmic space suffices for a high-probability square-root regret guarantee over intervals.
- **Neu · Dec 2015** · [Theorem 1, p. 5](<https://proceedings.neurips.cc/paper_files/paper/2015/file/e5a4d6bf330f23a8707bb0d6001dfbe8-Paper.pdf#page=5>) — EXP3-IX gives the high-probability square-root rate up to logarithms with one observed loss, using a weight per arm.

This is a tail guarantee on realized regret against the best fixed arm over the full horizon.

## Source

Sixue Xing, Kerui Wu, Haoyu He, Yipin Guo, Yiyu Shi · [Agentic Group Evolution For Frontier Scientific Discovery](<https://arxiv.org/pdf/2612.00750v1#page=16>) · arXiv 2612.00750v1 · Appendix D.2, Scope paragraph following Theorem 2, p. 16.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-179) · [All questions](../../../README.md)
