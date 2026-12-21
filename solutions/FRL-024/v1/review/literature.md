# Prior work · FRL-024

## What the original paper already gives

Laroche and Tachet des Combes [proposed the method in February 2022](https://arxiv.org/abs/2202.07496). Their [AISTATS paper, p. 3](https://proceedings.mlr.press/v151/laroche22a/laroche22a.pdf#page=3) explains the common logit shift and states monotonic improvement in Proposition 2. [Appendix A.2, equations (33)–(36)](https://proceedings.mlr.press/v151/laroche22a/laroche22a.pdf#page=13) gives the calculation. [Theorem 3 on p. 4](https://proceedings.mlr.press/v151/laroche22a/laroche22a.pdf#page=4) assumes a unique optimal policy. The authors conjecture that this restriction can be removed. The [appendix, p. 15](https://proceedings.mlr.press/v151/laroche22a/laroche22a.pdf#page=15) describes the issue with controlling the probability of a changing greedy choice. Their [duplicate-action experiment](https://proceedings.mlr.press/v151/laroche22a/laroche22a.pdf#page=9) explores this case.

This submission uses the common shift and controls the actions that eventually fall out of contention. It proves sufficiency for arbitrary switching among greedy ties.

## Close results and their assumptions

- In [Dr Jekyll and Mr Hyde, Theorem 2](https://proceedings.neurips.cc/paper_files/paper/2021/file/ccb421d5f36c5a412816d494b15ca9f6-Paper.pdf#page=3) the state-weight condition appears with direct and softmax policy-gradient updates. Their logit changes differ from the modified greedy update.
- [Su et al., Theorem 1](https://proceedings.mlr.press/v206/su23a/su23a.pdf#page=5) analyze coordinate ascent using advantage signs, repeated selection of every state-action pair and a bound on steps depending on the action probability.
- [Liu, Li and Wei, Theorems 4.4–4.5](https://arxiv.org/pdf/2404.03372#page=19) treat ties for softmax policy gradient. [Oren et al., Theorem 3](https://papers.neurips.cc/paper_files/paper/2025/file/4a2228d3db1135f13705b0b5844c6708-Paper-Conference.pdf#page=7) analyze greedification operators in finite-horizon problems.

## Search limits

On 21 December 2026 we checked the original paper and preprint, accessible citations, author and title searches, variants of the greedy and softmax update, and indexed public AI and Lean results. We found no matching resolution in those sources. Some citation indexes were rate-limited and direct searches of some problem repositories were unavailable. Priority is unestablished. The ordinary cross-entropy conjecture in the same paper is a separate question.
