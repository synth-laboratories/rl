# The earlier results and the conjecture

**No.** A single bad update had been known. The [construction](../manuscript.md) supplies an infinite trajectory with three repeating exact evaluations.

## Origin and scope

Laroche and Tachet des Combes describe the ordinary cross-entropy update and conjecture convergence in [their February 2022 preprint](https://arxiv.org/pdf/2202.07496v1#page=3) and [AISTATS paper, Section 3.1](https://proceedings.mlr.press/v151/laroche22a/laroche22a.pdf#page=3). Equation 2 allows state weighting. The convergence conjecture is informal. [The archived question](../../../../questions/FRL-194/v1/) adopts the optimal-action uniqueness and cumulative coverage assumptions of the adjacent modified-update theorem. It permits varying state weights and finite positive steps with no small-step constraint.

Their [Proposition 1](https://proceedings.mlr.press/v151/laroche22a/laroche22a.pdf#page=13) gives a three-action value decrease after one ordinary update. Their [Theorem 3](https://proceedings.mlr.press/v151/laroche22a/laroche22a.pdf#page=4) proves convergence for a modified rule. That rule subtracts an equal amount from every nongreedy logit, preserving their relative odds. [With two legal actions](https://proceedings.mlr.press/v151/laroche22a/laroche22a.pdf#page=22) the rules coincide. The written argument here also allows other legal actions whose labels eventually stop receiving positive-weight updates.

## Earlier and related formulations

Chan, Silva, Lim, Kozuno, Mahmood and White give an earlier equivalent direction for a unique maximizing action in [Greedification Operators for Policy Optimization, July 2021](https://arxiv.org/pdf/2107.08285v1#page=16). With a point mass on that action, the forward KL loss is minus its log probability. Taking its negative gradient in tabular logits gives the ordinary step. Their [JMLR Proposition 12](https://www.jmlr.org/papers/volume23/21-054/21-054.pdf#page=23) concerns a failure of improvement. The [discussion on page 27](https://www.jmlr.org/papers/volume23/21-054/21-054.pdf#page=27) distinguishes this from long-run convergence.

[Dr Jekyll and Mr Hyde](https://proceedings.neurips.cc/paper/2021/file/ccb421d5f36c5a412816d494b15ca9f6-Paper.pdf#page=3) treats value-weighted or projected updates. [CAPO](https://proceedings.mlr.press/v206/su23a/su23a.pdf#page=5) uses advantage signs and coordinate-specific steps. [Greedy Actor-Critic](https://arxiv.org/pdf/1810.09103v4#page=17) uses action quantiles and multiple timescales. None of these recurrences is the exact one-hot label iteration tested here.

Oren and coauthors study [value-improving operators](https://arxiv.org/pdf/2406.01423v4#page=7). Their oscillation example in Appendix A.3 changes the operator and uses a finite horizon. The example here keeps the ordinary softmax cross-entropy step in a stationary discounted problem.

The review covered public papers, recent preprints, searchable model-generated work and public formalizations. It found no earlier resolution of this exact statement. Indexing gaps, inaccessible drafts and terminology differences limit that conclusion. No claim of priority is made.
