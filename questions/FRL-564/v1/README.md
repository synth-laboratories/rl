# What is the sharp cost ratio for finding one verified answer?

FRL-564 · Revision 1 · Open question · Posed 7 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-564.html)

Exploration › Cost-sensitive active search · One-prompt inference with an unknown monotone score-to-success relationship and a paid exact check · Worst-case ratio of expected cost to first verified success

A cheap score ranks candidate answers. A paid check reveals whether an answer passes. How much extra work can it take to find one passing answer without knowing how reliable each score is?

## Formulation

A search starts with an empty pool. At one fixed prompt, new candidates are independent draws from the same unknown law. Each has a real score R with law D and a hidden verifier bit V. The function h(r)=Pr(V=1 | R=r) is nondecreasing with positive mean. Generating and scoring a candidate costs g and reveals only its score. A policy can keep any number of candidates. For price v it can check a retained candidate once, immediately learn its bit and remove it from the pool. Both prices are fixed, positive and known. A policy may use the candidate indices, observed scores, past decisions, revealed bits and its own randomness. It returns the first verified positive. J is total spending including the last check, infinite if the search never succeeds. J★ is the smallest expected cost with the same access when D and h are known.

$$
C^\star=\inf_A\ \sup_{g,v>0}\ \sup_{D,h}\frac{\mathbb E_{D,h,A}[J(A(g,v))]}{J^\star(D,h;g,v)}
$$

Determine this universal constant. A ranges over randomized policies that receive the two prices before starting. The inner supremum covers every real score law and nondecreasing pass probability with positive mean. The expectation includes both sampling and policy randomness.

## What the evidence establishes

- **Dughmi et al. · 7 Nov 2026** · [Theorem 3.2, pp. 4–5, and Appendix C, Lemma C.2, pp. 20–21, p. 4](<https://arxiv.org/pdf/2605.17609v3#page=4>) — For known D and h the minimum expected cost is v/τ for the threshold solving v E[(h(R)−τ)₊]=gτ. Checking a candidate immediately when its pass probability reaches τ attains the optimum even against policies that store earlier candidates.
- **Dughmi et al. · 7 Nov 2026** · [Theorem 4.2, p. 5, p. 5](<https://arxiv.org/pdf/2605.17609v3#page=5>) — ADAP pays at most 154 times the distribution-aware optimum in expectation for every feasible nondecreasing h and every positive cost pair. The guarantee supplies a universal upper bound without identifying its sharp value.
- **Dughmi et al. · 7 Nov 2026** · [Theorems 6.2–6.3 and Remark 6.4, pp. 9–10, p. 9](<https://arxiv.org/pdf/2605.17609v3#page=9>) — For binary concept classes containing the all-zero function, centered star number gives bounds up to constant factors with the stated cost conditions. With unrestricted correctness functions the lower bound can scale with the verification-to-generation cost ratio. These results leave the sharp constant over nondecreasing probabilistic functions undetermined.
- **Iyengar · 16 Oct 2026** · [Proposition 4, p. 6, Appendix A.6, p. 21, and Limitations, p. 15, p. 6](<https://arxiv.org/pdf/2610.23255v1#page=6>) — Planner regret for selecting a fixed-budget configuration is bounded by differences in forecast errors, with a finite-sample version for exchangeable calibration and evaluation tasks. This benchmark compares terminal success probabilities across allocations when the verifier can itself err.

The check reveals the verifier’s exact label. Whether that label agrees with a separate human judgment is outside the model. Neither policy can change the generator or use a candidate’s content to decide what to check.

## Source

Shaddin Dughmi, Mahdi Haghifam, Yusuf Hakan Kalayci · [Adaptive Generate-Rank-Verify: Inference-Time Search with Costly Verification](<https://arxiv.org/pdf/2605.17609v3#page=10>) · arXiv 2605.17609v3 · Section 7, p. 10, final sentence. Definitions 2.1–2.2 on p. 4 and Assumption 4.1 on p. 5 specify the model class. Definition 3.1 and Theorem 3.2 on pp. 4–5 specify the benchmark., p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-564) · [All questions](../../../README.md)
