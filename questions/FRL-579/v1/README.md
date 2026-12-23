# Does one label per item always pick the better binary classifier more often?

FRL-579 · Revision 1 · Conjecture · Posed 3 Feb 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-579.html)

Learning theory › Noisy evaluation · Binary classifiers · Chance of a correct decision

With a fixed annotation budget, an evaluator can gather one noisy judgment for each of many items or vote across several judgments for each of fewer items. Does the first design more often identify the more accurate binary classifier at every budget?

## Formulation

Compare two fixed binary classifiers on independent test items drawn from the same population. The weaker classifier is correct with probability p. The better classifier is correct with conditional probability u when the weaker one is wrong and v when it is right. Take p, u and v in [1/2, 1]. Write a=(1−p)u and b=p(1−v), the probabilities that only the better or only the weaker classifier is right. Assume a exceeds b. In those two cases an independent label is correct with probability q_b or q_w respectively, with q_b at least q_w and both strictly above 1/2. Use fresh independent labels given the item, with these accuracies fixed within each disagreement type. On agreements the shared label has no effect on the score gap. Let Gᵢ(x,y) be independent draws with mass ax+b(1−y) at 1, mass a(1−x)+by at −1 and the remaining mass at zero. Let Mₘ(q) be the probability of a correct majority of m independent votes of accuracy q.

$$
\Pr\!\left(\sum_{i=1}^nG_i(M_m(q_b),M_m(q_w))>0\right)<\Pr\!\left(\sum_{i=1}^{mn}G_i(q_b,q_w)>0\right).
$$

Does the inequality hold for every positive integer n, every odd m at least three, and every admitted parameter tuple? Each test uses mn labels. The two candidates are scored against the same label or majority vote on each item. Success requires a strictly higher measured accuracy for the truly better classifier. Ties count as failures.

## What the evidence establishes

- **Dorner & Hardt · 8 Apr 2026** · [Theorem 2, p. 9, and Appendix D, pp. 21–34, arXiv v3, p. 9](<https://arxiv.org/pdf/2402.02249v3#page=9>) — For each fixed odd m and fixed parameters in the model, the paper proves the strict comparison for all sufficiently large n. Its numerical checks in Appendix A use a finite parameter grid.
- **Dorner et al. · 11 Feb 2025** · [Theorems 5 and 6 and Corollary 7, arXiv v2, Sections 3.4–3.5, pp. 7–8, p. 7](<https://arxiv.org/pdf/2410.13341v2#page=7>) — With some true scores and many cheaper proxy scores, the best achievable variance savings for unbiased estimation are governed by their correlation. The result bounds the gain from proxy data under the paper's accuracy comparison. The label protocol and target differ from the two fixed-budget allocations here.
- **Cheng & Duchi · 22 May 2026** · [Theorem 2, p. 13, and discussion on p. 17, p. 13](<https://arxiv.org/pdf/2509.11379v3#page=13>) — The paper studies how repeated labels affect the accuracy of a predictor fitted by minimizing surrogate loss. Here the evaluator must choose between two classifiers that have already been trained.

The two classifiers are fixed. Both designs use the same accuracy comparison and count a tie as a failure. The conjecture is the strict inequality for the displayed two-channel law. The paper discusses heterogeneous item difficulties separately. The GameSetMatch statement on Prove2Me covers a special case with equal label accuracies and disagreement at most one half.

## Source

Florian E. Dorner, Moritz Hardt · [Don’t Label Twice: Quantity Beats Quality when Comparing Binary Classifiers on a Budget](<https://arxiv.org/pdf/2402.02249v3#page=11>) · arXiv 2402.02249v3 · Section 5, Conjecture 1, p. 11, with the score distribution in §3.2. See Proposition 2 on p. 6.

[Dorner and Hardt, §5, Conjecture 1, arXiv v1, p. 11](<https://arxiv.org/pdf/2402.02249v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-579) · [All questions](../../../README.md)
