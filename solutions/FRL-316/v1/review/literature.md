# Did previous analyses settle the stopping tail of LUCB1?

**No.** The original estimates bound the tail from above. A related algorithm was already known to get stuck between two inferior arms. This submission analyzes how long that mechanism can last when the clock keeps widening an ignored arm’s confidence interval.

## Which rule is under discussion?

Kalyanakrishnan’s [2011 dissertation, PDF pp. 193–195](https://www.cs.utexas.edu/~shivaram/papers/k_diss_2011.pdf#page=193) gives a precursor with a different constant in its confidence radius. Kalyanakrishnan, Tewari, Auer and Stone’s [ICML 2012 paper, §3.3](https://www.cse.iitb.ac.in/~shivaram/papers/ktas_icml_2012.pdf#page=5) gives the rule used here. Its logarithm contains the fourth power of the **round** index. [Footnote 3](https://www.cse.iitb.ac.in/~shivaram/papers/ktas_icml_2012.pdf#page=4) places the first paired round at $K+1$. Sampling both arms advances the clock once. Lemma 5 gives a polynomial upper bound beyond an instance-dependent threshold. Theorem 6 bounds the expectation. Both conclusions are compatible with much faster decay.

The [archived question](../../../../questions/FRL-316/v1/) asks about a single winner, zero recommendation slack and no fallback. A tie among the inferior arms is legal. The 2012 paper permits weak ordering of the means. Balagopalan and coauthors [require a strict gap only at the top](https://arxiv.org/pdf/2411.01808v2#page=2). These conventions matter because a second inferior arm at the same positive mean can keep a contest going.

## How the question arose

Balagopalan, Nguyen, Zhao and Jun’s [first preprint, November 2024](https://arxiv.org/pdf/2411.01808v1#page=4) puts a polynomial upper bound beside a stronger proposed property. Their [2025 account, Table 1 and §2](https://arxiv.org/pdf/2411.01808v2#page=3) leaves the stronger property undecided for LUCB1. The [numerical comparison](https://arxiv.org/pdf/2411.01808v2#page=41) uses Gaussian rewards and a common stopping test across methods. The authors discuss two possible interpretations of the observed tails [on p. 42](https://arxiv.org/pdf/2411.01808v2#page=42). This passage is in Appendix D.3. The appendix letter in the initial question record was incorrect.

Balagopalan and six coauthors again list the issue under [Property 6 in Appendix E of the 2026 paper](https://arxiv.org/pdf/2602.03972v3#page=20). Counting observations instead of rounds changes the stopping time by an affine transformation for fixed $K$. That choice preserves the distinction between an exponential tail up to logarithms and a polynomial one.

## How much of the counterexample was already known?

The key warning comes from [Theorem 2.5 and its proof](https://arxiv.org/pdf/2411.01808v2#page=13) in the 2025 paper. Their [Algorithm 5](https://arxiv.org/pdf/2411.01808v2#page=12) simplifies the lil-KLUCB procedure of Tanczos and coauthors for sub-Gaussian arms. A Gaussian best arm has an unusually poor first observation. Two tied inferior arms then keep being selected. There the confidence radius depends on the arm’s own sample count. The excluded arm’s interval stays fixed, so the authors obtain a positive probability of running forever.

For LUCB1 a fixed string of bad observations eventually loses its effect. At a target round $T$, however, a string with length proportional to $\log T$ can still suffice. Bernoulli sampling assigns such a string a probability polynomial in $T$. The [manuscript](../manuscript.md) proves a finite lower bound, classifies which Bernoulli instances have exponential tails and gives a matching logarithmic exponent in the other cases. Only the negative answer to the universal question is claimed as a [Lean result](../lean/Solution.lean).

## Related tail exponents and tied arms

- [Audibert, Munos and Szepesvári, §5.2 and Theorem 10](https://chercheurs.lille.inria.fr/munos/papers/files/TCS09.pdf#page=21) show how a logarithmic number of bad observations can keep an optimal arm out of play for an exponentially longer period. Their analysis concerns cumulative regret under UCB-V and discusses UCB1.
- [Fan and Glynn, Proposition 4](https://arxiv.org/pdf/2109.13595v8#page=19) give an exact exponent for KL-UCB pull counts when the assumed and true reward laws can differ. Each better arm contributes an optimized ratio between a deviation cost and the divergence in the index. [Proposition 7](https://arxiv.org/pdf/2109.13595v8#page=30) treats more general exploration schedules in a correctly specified model. Equation (1) has a similar structure, with squared distance coming from the Hoeffding radius. [Panda and Agrawal](https://arxiv.org/abs/2604.14876v1) extend the regret analysis to more general rewards.
- [Jourdan and coauthors, Appendix D.3](https://arxiv.org/pdf/2206.05979v2#page=40) explain how an underestimated winner can leave two equal rivals competing under an empirical-best Top Two policy. Their [three-arm experiments](https://arxiv.org/pdf/2206.05979v2#page=75) include tied inferior means. The challenger selection rule differs from LUCB1.

For the original LUCB1 stopping time, survival requires two heavily sampled arms with overlapping intervals late in the run. This condition identifies the relevant tied mean and the simultaneous exclusions needed for that pair to persist.

## Nearby guarantees

Kaufmann and Kalyanakrishnan’s [KL-LUCB analysis, Theorem 3](https://proceedings.mlr.press/v30/Kaufmann13.pdf#page=8) uses KL confidence sets that evolve with the global round. The [2025 paper’s restart and voting construction](https://arxiv.org/pdf/2411.01808v2#page=7) also changes the procedure. Correctness, finite mean runtime and an exponential tail after such a modification can all coexist with this counterexample.

The review covered named algorithm variants, later papers on stopping times, public preprints and publicly indexed automated or formal proofs. It found no earlier resolution for this precise rule. The search can miss work under different names, unpublished results and unindexed proofs. Priority remains subject to human review.
