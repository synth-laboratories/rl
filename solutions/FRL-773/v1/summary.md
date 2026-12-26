# Observation prediction can beat scalar value-targeted feedback

Full next-state prediction can achieve strictly lower minimax regret than value-targeted regression when policy selection uses the regression data and the current state. A realizable horizon-four block MDP gives a separation even with two candidate keys. This refutes the no-advantage claim under the information-discarding interpretation of FRL-773.

The first transition emits a vector that identifies, or gives evidence about, the best arm. A forced transition then takes every observation to the same decision state. Each admissible continuation-value target is constant on the observation layer, and every candidate predictor for the forced transition is independent of the observed vector. As a result, a learner whose policy and model choices use the regression data only learns from the arms it plays. A likelihood learner can use the first transition to learn about all the arms at once.

| Realizable family | Observation-predictive regret upper bound | Minimax regret lower bound under scalar value feedback |
| --- | --- | --- |
| Rank-at-most-two block MDP, deterministic key, $2^d$ arms | $1/4$ via full-trajectory optimistic maximum likelihood | $\min\{K/16,(\sqrt3/32)\sqrt{2^dK}\}$ |
| Same block family with independent bit flips of known probability $p<1/2$ | $O((d+\ln K)/(1-2p)^2)$ via full-trajectory optimistic maximum likelihood, or $O((1+\ln d)/(1-2p)^2)$ via marginal maximum likelihood | Same lower bound |
| Fixed $(d+1)$-basis linear mixture, $d$ arms | $O(\sqrt{K\ln(dK)})$ via moment estimation on the full simplex or full-trajectory optimistic maximum likelihood on the one-sparse subclass | $\min\{K/16,(\sqrt3/32)\sqrt{dK}\}$ on the subclass and full simplex |

In the linear mixture the lower bound also holds at order $\min\{K,\sqrt{dK/\ln m}\}$ when the learner can pick one arbitrary adaptive $m$-valued probe per first-transition sample. The bound follows by controlling the total KL information in the probe across sparse alternatives, then applying the same bandit change-of-measure argument. The deterministic lock gives a gap growing with $K$ at fixed $d$. The linear-mixture result gives a dimension-dependent separation while remaining consistent with global worst-case optimality over linear-mixture feature bases.

The correspondence covers Ayoub et al.'s UCRL-VTR Algorithms 1 and 3 when their target choices, model choices and tie rules use the regression data and the current state. A policy with access to raw observation history can remember the key across the forced transition. The original conjecture does not explicitly specify such policy access. [Ayoub et al., arXiv v1, §4 and Algorithms 1 and 3](https://arxiv.org/pdf/2006.01107v1)

[Full argument](manuscript.md) · [Verification scope](review/scope.md) · [Literature review](review/literature.md) · [Exercise](exercise.md)
