# Can repeated votes reveal the better rater without any ground truth?

FRL-590 · Revision 1 · Conjecture · Adapted from the formulation of 18 Jun 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-590.html)

Learning theory › Rater reliability · Two raters and hidden item labels · Expected ranking loss

Two raters label many binary items whose correct answers are hidden. One rater is at least as accurate on every item, but individual item accuracies can vary. Can repeated judgments reveal which rater is better with sublinear worst-case loss?

## Formulation

There are d items with unknown true answers in {−1,1}. Rater i has an unknown ability Mᵢₖ in [0,1] on item k. Either the first row is at least the second in every coordinate, or the reverse. For every rater and item independently draw a Poisson number of reports with mean λ. Observe all counts and all reports with their rater and item identities. Conditional on the fixed truths, abilities and counts, each report independently equals the truth with probability (1+Mᵢₖ)/2. The learner has no access to the true labels. Choosing the weaker rater incurs loss twice the sum over items of (M₁ₖ−M₂ₖ)². This is the squared Frobenius loss of swapping the rows. Choosing the stronger rater, or either one in an exact tie, costs zero. Let R be the infimum over randomized rules of the worst expected loss over all admitted abilities and truth vectors.

$$
\text{For every fixed }\lambda\in(0,1),\qquad\lim_{d\to\infty}\frac{R_d(\lambda)}{d}=0.
$$

Is the displayed limit zero for every fixed intensity between zero and one? The guarantee must be uniform over all ability pairs and true answers at that intensity.

## What the evidence establishes

- **Pilliat · Jul 2025** · [§3.2, Theorem 3, pp. 8–9, and the comparison after Proposition 4, p. 9, p. 8](<https://raw.githubusercontent.com/mlresearch/v291/main/assets/pilliat25a/pilliat25a.pdf#page=8>) — With at most one binary report per cell the worst-case loss can be linear in d even for two raters. The discussion after Proposition 4 gives the trivial linear upper bound for two raters. It asks about improvement when cells can be sampled repeatedly.
- **Pilliat · Jul 2025** · [§3.1, Theorems 1–2, pp. 7–8, p. 7](<https://raw.githubusercontent.com/mlresearch/v291/main/assets/pilliat25a/pilliat25a.pdf#page=7>) — The paper gives nearly matching rates for recovering true item labels in its main regime. This loss counts mistakes about the items. Ranking instead charges mistakes about the raters.
- **Pilliat et al. · 2 Oct 2023** · [§2, observation model (2) and ranking results Theorems 2.1–2.2, p. 7, p. 7](<https://arxiv.org/pdf/2310.01133v1#page=7>) — Minimax rates up to logarithms are available when observations directly measure entries of the rater skill matrix with centered noise. Binary reports whose true item labels are unknown do not supply those measurements.

Pilliat conjectures an improvement over linear loss for two workers under Gaussian reports or repeated binary reports. This question isolates the Poisson binary branch and makes the sublinear target explicit. It leaves the true item answers hidden throughout.

## Source

Emmanuel Pilliat · [Recovering Labels from Crowdsourced Data — An Optimal and Polynomial-Time Method](<https://raw.githubusercontent.com/mlresearch/v291/main/assets/pilliat25a/pilliat25a.pdf#page=9>) · COLT 2025 · Section 3.2, conjecture following Proposition 4, p. 9. See also the ranking loss in Eq. (6).

[Earlier statement · HAL v1, p. 10](<https://hal.science/hal-05108113v1/document#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-590) · [All questions](../../../README.md)
