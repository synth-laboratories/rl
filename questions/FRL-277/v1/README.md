# Must ordinary equivariant learners mislearn sparsely labeled distances?

FRL-277 · Revision 1 · Open question · Posed Apr 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-277.html)

Representation learning › Asymmetric distance learning · Uniformly sampled distance pairs · Distortion and triangle violation

Distances to goals are often asymmetric. The authors prove that ordinary regressors can severely violate the triangle inequality or fit observed distances poorly, and ask about extending their lower bound to linear-sized training sets.

## Formulation

For n≥2, let Xₙ be an n-element subset of Euclidean n-space with a finite quasimetric dₙ, positive between distinct elements, zero on the diagonal and satisfying the triangle inequality. The training set S comprises exactly n ordered pairs drawn uniformly without replacement from Xₙ × Xₙ, including possible diagonal pairs, labeled by their true distances. A deterministic learner takes only the labeled concatenated vectors as training data and predicts a real scalar for each concatenated test input. It is orthogonally equivariant if applying any orthogonal transform on the full concatenated space to the training and test inputs leaves the predicted scalar unchanged. The class includes squared-loss neural tangent kernel regression and Euclidean nearest-neighbor regression with invariant tie-breaking.

$$
m=n,\qquad \Pr_S[\min_{x,y}\widehat d(x,y)<0\;\lor\;\max(\operatorname{dis}_S(\widehat d),\operatorname{vio}(\widehat d))\ge f_n]\ge 1/2-o(1)
$$

For every sequence fₙ tending to infinity, do there exist a sequence of spaces and a probability error o(1), independent of the chosen equivariant learner, with the displayed guarantee? For nonnegative predictions, dis is the ratio of the largest to smallest prediction-to-truth ratio over sampled distinct pairs. The editorial convention makes dis infinite if any distinct sampled pair has zero prediction and gives dis=1 if the sample contains no off-diagonal pair. The quantity vio is the largest predicted direct distance divided by the sum through any intermediate element, using 0/0=1 and infinity for a positive number divided by zero. The exact size m=n is one test of the authors’ requested improvement to linear-sized training sets.

## What the evidence establishes

- **Wang & Isola · 4 Oct 2022** · [Theorem 4.6, with Appendix B.3 on pp. 23–32, p. 5](<https://arxiv.org/pdf/2206.15478v4#page=5>) — Theorem 4.6 states the lower bound when m grows faster than n^(3/2) and the omitted pair count grows faster than n^(5/3). Its range excludes linear-sized data.
- **Wang & Isola · 5 Jan 2024** · [Theorem 2, p. 5](<https://arxiv.org/pdf/2211.15120v2#page=5>) — With a suitable encoder, an explicitly quasimetric model can represent any finite quasimetric exactly in the maxmean formulation. This is an expressivity result for a different model class.
- **Wang et al. · Jul 2023** · [Theorem 1, p. 3](<https://proceedings.mlr.press/v202/wang23al/wang23al.pdf#page=3>) — The negative optimal values for the specified undiscounted goal-reaching cost model form exactly the class of quasimetrics in the paper’s nonseparating convention. This links the geometric question to optimal control.

Training on consecutive trajectory observations, or imposing a quasimetric head on separate representations of the two states, changes the learning class or data model.

## Source

Tongzhou Wang, Phillip Isola · [On the Learning and Learnability of Quasimetrics](<https://arxiv.org/pdf/2206.15478v4#page=32>) · ICLR 2022 · arXiv 2206.15478v4 · Appendix B.3.2, Training set size dependency, extending Theorem 4.6 on p. 5, p. 32.

[Original formulation · ICLR 2022, p. 32](<https://openreview.net/pdf?id=y0VvIg25yk#page=32>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-277) · [All questions](../../../README.md)
