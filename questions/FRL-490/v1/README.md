# Can optimal multi-source learning use only polylogarithmically many sampling rounds?

FRL-490 · Revision 1 · Open question · Posed 19 Nov 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-490.html)

Learning theory › Adaptive training data · Agnostic multi-distribution learning · Total samples and sampling rounds

Directing data collection toward the most useful sources can reduce the total number of examples required for learning. How often must the data collection rule react to the results of previous collections?

## Formulation

Let H be a known nonempty binary classifier class of finite VC dimension d on an instance space X, with the usual measurability assumptions for PAC learning. There are k unknown probability distributions Dᵢ on X × {0,1}. A query to source i returns a fresh independent labeled draw from Dᵢ. The learner outputs one common prediction rule q that assigns a probability of label one to every x, without observing the source index at prediction time. The population risk Rᵢ(q) averages the zero-one loss under Dᵢ and the prediction randomness conditional on the returned rule. A deterministic classifier is allowed. The rule may be improper. The learner must attain maxᵢ Rᵢ(q) at most infimum over h in H of maxᵢ Rᵢ(h), plus ε, with probability at least 0.9 over its training data and training randomness. The distributions may have positive optimal error. At each sampling round the learner chooses all k source sample counts before receiving any data from that round. Later counts can depend on all previous observations. Let N be the total sample budget and r the round budget, both fixed in advance and valid on all runs. Computation and use of the data are unrestricted.

$$
N=\widetilde O\!\left(\frac{d+k}{\varepsilon^2}\right),\qquad r=\operatorname{polylog}(k/\varepsilon).
$$

Is there a learning rule satisfying both bounds uniformly over all admissible finite-VC classes and all collections of k distributions, for k at least two and ε between zero and one? The sample bound hides only polylogarithms in d, k and inverse ε. The round bound hides only polylogarithms in k and inverse ε. In both bounds the constants and exponents are universal. Fixing confidence at 0.9 and using fixed resource budgets are editorial conventions. The guarantee permits randomized prediction.

## What the evidence establishes

- **Haghtalab et al. · 2 Apr 2024** · [Theorem 5.1 and Theorem 5.3 (pp. 13–14), p. 14](<https://arxiv.org/pdf/2210.12529v3#page=14>) — For finite classes the authors give a sample upper bound O((log |H| + k log(k/δ))/ε²) and an expected sample lower bound Ω((d + k log(min(d,k)/δ))/ε²) on a class of VC dimension d, in the stated accuracy and confidence range.
- **Peng · 30 Jun 2024** · [Theorem 1, p. 2](<https://proceedings.mlr.press/v247/peng24b/peng24b.pdf#page=2>) — A general VC-class upper bound matches the lower bound up to logarithms and an additional subpolynomial factor in k/ε. The number of adaptive rounds in this approach is not jointly polylogarithmic in k and inverse ε.
- **Zhang et al. · 11 Aug 2025** · [Theorem 1, p. 5](<https://arxiv.org/pdf/2312.05134v5#page=5>) — General VC classes admit near-optimal total sample complexity. A straightforward implementation uses a number of sampling rounds of order log(k)/ε², as discussed in the 2025 source.
- **Haghtalab et al. · Dec 2025** · [Proposition 1 and Section 5.3, Theorem 9 (p. 9), p. 6](<https://proceedings.neurips.cc/paper_files/paper/2025/file/f28bcb455746d2219c833d86e9443584-Paper-Conference.pdf#page=6>) — A sampler attains near-optimal total sample complexity using the better of roughly √k rounds up to logarithms and O(k log k) rounds. A polynomial round barrier at small ε is proved for a restricted optimization oracle abstraction.

Realizable learning has a separate sample-versus-round tradeoff. The optimization-via-on-demand-sampling lower bounds apply to restricted box and ellipsoid oracle access. The present question concerns the unrestricted agnostic learning protocol.

## Source

Nika Haghtalab, Omar Montasser, Mingda Qiao · [Sample-Adaptivity Tradeoff in On-Demand Sampling](<https://proceedings.neurips.cc/paper_files/paper/2025/file/f28bcb455746d2219c833d86e9443584-Paper-Conference.pdf#page=10>) · NeurIPS 2025 · Section 6, Open Question 1, p. 10.

[Initial preprint · November 2025, p. 12](<https://arxiv.org/pdf/2511.15507v1#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-490) · [All questions](../../../README.md)
