# Can adaptive preference queries make the confidence cost depend on shortlist size?

FRL-592 · Revision 1 · Open question · Adapted from the formulation of Jul 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-592.html)

Learning theory › Pairwise preference learning · Adaptive exact top-set identification with unknown comparison gaps · Expected comparison labels

A learner can ask for repeated noisy comparisons among candidate responses to find the exact top set. Can the confidence term grow logarithmically with the size of the shortlist instead of the whole pool?

## Formulation

There are n ≥ 2 labelled items in an unknown strict total order r₁ ≻ ⋯ ≻ rₙ. The learner knows n, the desired size k with 1 ≤ k ≤ ⌊n/2⌋, and the error tolerance δ in (0,1/2). At each round it chooses two distinct items, possibly repeating a pair. Given the history and the chosen pair i,j, the next binary label favors i with fixed probability pᵢⱼ, where pᵢⱼ + pⱼᵢ = 1 and pᵢⱼ exceeds 1/2 when i ≻ j. Let Δᵢⱼ = |pᵢⱼ − 1/2|. Strong stochastic transitivity requires pᵢₗ ≥ max(pᵢⱼ,pⱼₗ) when i ≻ j ≻ l. The stochastic triangle inequality requires Δᵢₗ ≤ Δᵢⱼ + Δⱼₗ for all distinct i,j,l. Define gᵢ as the gap Δ between item i and rank k + 1 if i is in the top k, and between item i and rank k otherwise. The learner has no access to the order, the comparison probabilities or a positive lower bound on the gaps.

$$
\Pr_P\left(\widehat U=\{r_1,\ldots,r_k\}\right)\ge1-\delta,\qquad \mathbb E_P[\tau]\le C\sum_{i=1}^n g_i^{-2}\left[\log(k/\delta)+\log\log(e^e/g_i)\right]
$$

Do a single sequential algorithm taking n, k and δ and a universal positive constant C satisfy both bounds for every admissible comparison matrix and all stated inputs? The output is the unordered set Û. The cost τ counts all queried labels until output and equals infinity on nontermination. Its expectation includes all comparison outcomes and learner randomization, including runs that return an incorrect set.

## What the evidence establishes

- **Ren et al. · Jul 2020** · [Theorems 5–8 on PDF pp. 5–7 and Appendices B.6–B.7 on PDF pp. 20–22, p. 7](<https://proceedings.mlr.press/v119/ren20a/ren20a.pdf#page=7>) — SEEKS uses log(n/δ) for exact selection. SEEBS has log(1/δ) for k = 1. The respective cost proofs proceed assuming the required subroutines succeed and that the winner is correct. Approximate selection with a supplied tolerance already obtains log(k/δ). The exact lower bound uses a bounded-score Thurstone model.
- **Goldberger & Rudi · 9 Jul 2026** · [Proposition 6.4 and Theorem 6.5 on p. 8 and Proposition G.1 on p. 25, p. 8](<https://arxiv.org/pdf/2607.08979v1#page=8>) — For a fixed bounded latent-utility instance, expected query cost divided by log(1/δ) converges to the optimal information constant as δ tends to zero. This leaves the finite-confidence bound uniform in n and the probability gaps under the broader transitivity and triangle assumptions open.
- **Wagde & Saha · 6 Dec 2025** · [Theorem 5, p. 6](<https://opt-ml.org/papers/2025/paper159.pdf#page=6>) — A variant of SEEKS uses aggregate observations in a combinatorial bandit and retains a log(n/δ) term. Its performance guarantee holds with high probability in that feedback model.

Only binary labels from adaptively chosen pairs are available. This adaptation takes the conjecture's upper-bound direction and specifies unconditional expected cost with a stabilized iterated logarithm in each probability gap.

## Source

Wenbo Ren, Jia Liu, Ness B. Shroff · [The Sample Complexity of Best-k Items Selection from Pairwise Comparisons](<https://proceedings.mlr.press/v119/ren20a/ren20a.pdf#page=7>) · ICML 2020, PMLR 119 · Section 4.3, Remark (i) after Theorem 8, PDF p. 7 and PMLR p. 8057. Assumptions A1–A5, Problem 2 and equation (1) are on PDF pp. 2–3. ArXiv v2 repeats the remark after Theorem 9 on PDF p. 7.

[Ren, Liu and Shroff · 6 July 2020, Section 4.3, Remark (i), p. 7](<https://arxiv.org/pdf/2007.03133v1#page=7>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-592) · [All questions](../../../README.md)
