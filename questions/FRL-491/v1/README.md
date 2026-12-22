# Must multi-distribution learning pay a logarithmic VC-dimension penalty?

FRL-491 · Revision 1 · Open question · Posed 30 Nov 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-491.html)

Learning theory › Adaptive training data · Agnostic multi-distribution learning · Worst-case labeled sample complexity

When learning one model across many data distributions, the number of examples can be almost additive in model complexity and number of sources. Does the source count impose an unavoidable logarithmic multiplier on the model complexity?

## Formulation

Let H be a known nonempty binary classifier class of finite VC dimension d on an instance space X, with the usual measurability assumptions for PAC learning. There are k unknown probability distributions Dᵢ on X × {0,1}. A query to source i returns a fresh independent labeled draw from Dᵢ. The learner outputs one common prediction rule q that assigns a probability of label one to every x, without observing the source index at prediction time. The population risk Rᵢ(q) averages the zero-one loss under Dᵢ and the prediction randomness conditional on the returned rule. A deterministic classifier is allowed. The rule may be improper. The learner must attain maxᵢ Rᵢ(q) at most infimum over h in H of maxᵢ Rᵢ(h), plus ε, with probability at least 0.9 over its training data and training randomness. The distributions may have positive optimal error. Training samples may be allocated adaptively after each individual observation. Fix ε=1/20. Define m*(d,k) as the supremum over admissible classes of VC dimension exactly d of the smallest fixed total sample budget sufficient for the risk guarantee on every k-tuple of distributions, where the learner may depend on the known class.

$$
m^*(d,k)=\Omega(d\log k)
$$

Does a universal positive constant lower-bound the worst-case sample complexity by d log k for all integers d,k at least two? Haghtalab, Jordan and Zhao raised the possible necessity of this logarithm at NeurIPS 2022. Awasthi, Haghtalab and Zhao stated it as Problem 2 at COLT 2023. The present question fixes accuracy and confidence as an editorial specialization. The more general question also includes the dependence on accuracy.

## What the evidence establishes

- **Haghtalab et al. · 30 Nov 2022** · [Remark 4.1 (p. 8) and Remark 4.3 (p. 9), p. 8](<https://proceedings.neurips.cc/paper_files/paper/2022/file/02917acec264a52a729b99d9bc857909-Paper-Conference.pdf#page=8>) — The authors ask whether some general VC classes intrinsically require the multiplicative logarithm. They also report a proof error in the earlier proposed lower bound of Chen, Zhang and Zhou.
- **Haghtalab et al. · 2 Apr 2024** · [Theorems 5.1 and 5.3 (pp. 13–14) and Theorem 7.1 (p. 18), p. 14](<https://arxiv.org/pdf/2210.12529v3#page=14>) — In the fixed-accuracy and fixed-confidence regime the lower bound on worst-case expected samples is Ω(d + k log min(d,k)). The finite-cardinality and finite-Littlestone-dimension upper bounds avoid the disputed factor when expressed using their respective complexity measures.
- **Peng · 30 Jun 2024** · [Theorem 1, p. 2](<https://proceedings.mlr.press/v247/peng24b/peng24b.pdf#page=2>) — A general VC-class upper bound is near-linear in d+k up to logarithms and a subpolynomial factor.
- **Zhang et al. · 11 Aug 2025** · [Theorem 1 (p. 5), end of proof (p. 14), Theorem 2 (p. 19) and Section 9 (p. 23), p. 5](<https://arxiv.org/pdf/2312.05134v5#page=5>) — An oracle-efficient sample upper bound matches the known lower bound up to polylogarithmic factors. A separate lower bound constrains deterministic proper output. The authors report resolving Problems 1, 3 and 4 at the scales studied, and identify logarithmic sharpening as a direction for further work.

The benchmark is the best common classifier in H. Output may be improper and randomized. The deterministic proper-output and Littlestone-complexity models have different sample requirements. The target here concerns general VC classes at fixed accuracy and confidence.

## Source

Pranjal Awasthi, Nika Haghtalab, Eric Zhao · [Open Problem: The Sample Complexity of Multi-Distribution Learning for VC Classes](<https://proceedings.mlr.press/v195/awasthi23a/awasthi23a.pdf#page=4>) · COLT 2023 · Section 3, Problem 2, p. 4.

[Earlier formulation · Haghtalab, Jordan and Zhao, NeurIPS 2022, Remark 4.1](<https://proceedings.neurips.cc/paper_files/paper/2022/file/02917acec264a52a729b99d9bc857909-Paper-Conference.pdf#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-491) · [All questions](../../../README.md)
