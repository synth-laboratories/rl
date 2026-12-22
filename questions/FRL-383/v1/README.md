# Can offline evaluation of goal-reaching policies attain the sharper variance rate?

FRL-383 · Revision 1 · Open question · Posed 10 Jun 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-383.html)

Learning theory › Off-policy evaluation · Offline stochastic shortest path · Instance-dependent value error

A learner can estimate how costly a fixed goal-reaching policy would be using trajectories collected by another policy. Existing bounds for tasks that end at a random hitting time sum per-state-action standard deviations, and the authors ask whether those contributions can be combined as variances.

## Formulation

Consider a finite stationary MDP with S nonterminal states, A actions, fixed nonterminal start s₀ and an absorbing zero-cost goal g. At every state-action pair x=(s,a), a fresh bounded cost C∈[0,1] and next state S′ are drawn from their respective kernels, conditionally independently given x. Both the supplied stationary target policy π and the unknown stationary logger μ reach g almost surely from every state. Observe n independent complete μ-trajectories, including the transitions into g. From each possible start, the support of visits under π lies in that under μ. For any x outside g, dᵇ(x) is the expected total number of visits per episode from s₀ under policy b and σ²(x)=Var(C+Vπ(S′)|x). Vπ is the expected total undiscounted cost until g. The model is unknown.

$$
|\widehat V(s_0)-V^\pi(s_0)|\le\widetilde O\!\left(\sqrt{\frac1n\sum_x\frac{d^\pi(x)^2\sigma^2(x)}{d^\mu(x)}}+\frac{\operatorname{poly}(S,A,T,1/d_{\min})}{n}\right)
$$

Can a single estimator, given π and δ∈(0,1), attain the displayed error with probability at least 1−δ on every model when n exceeds a fixed polynomial in S,A,T,1/d_min and log(1/δ)? Here T is the largest mean hitting time over both policies and all starts, d_min the least positive dμ(x), and the sum is over pairs with positive target visits. Hidden factors are universal constants and logarithms of the scales, n and 1/δ. The polynomial sample threshold and O(1/n) remainder specify a finite-sample version of the authors’ rate question. Instance scales need not be supplied. Conditional independence of the one-step cost and successor is an explicit convention fixing the conditional variance in the displayed rate.

## What the evidence establishes

- **Yin et al. · Aug 2022** · [Theorem 3.1, p. 5](<https://proceedings.mlr.press/v180/yin22b/yin22b.pdf#page=5>) — A fixed-point estimator with a small added goal-transition probability achieves a high-probability bound whose leading term is the sum of dπ(x)√(σ²(x)/(n dμ(x))) over state-action pairs, plus lower-order terms. The desired leading term combines their squares under one square root.
- **Yin & Wang · Aug 2020** · [Theorem 3.1 and Remark 3.2, p. 4](<https://proceedings.mlr.press/v108/yin20b/yin20b.pdf#page=4>) — For complete fixed-length episodes, tabular marginalized importance sampling attains the analogous summed-variance mean-square accuracy with time-indexed occupancy weights and a lower-order correction. The fixed horizon and its associated layer-specific weights differ from the stationary randomly terminated model.
- **Li et al. · 5 Sept 2023** · [Theorem 4.1 (continues on p. 11), p. 10](<https://arxiv.org/pdf/2301.03183v2#page=10>) — Minimax weight learning for absorbing MDPs gives a mean-square bound of order log³(m)/m when the truncation level is sufficiently large and the value and occupancy ratio are realizable. Its constants include function envelopes, coverage and episode-length tail parameters, without the requested local variance coefficient.
- **Mou & Qian · 26 Oct 2026** · [Theorem 1; equation (4), p. 5, p. 8](<https://arxiv.org/pdf/2411.09731v3#page=8>) — On independent complete trajectories of a single-policy Markov reward process, a finite-sample oracle inequality bounds mean-square TD error by the analogous occupancy-weighted efficient variance plus a higher-order error when enough states are covered. Off-policy data remain a separate extension.

The target is a finite-sample value-estimation bound for complete naturally stopped trajectories with access to the whole target policy. Fixed horizons, artificial discounting and asymptotic covariance limits use different statistical guarantees.

## Source

Ming Yin, Wenjing Chen, Mengdi Wang, Yu-Xiang Wang · [Offline Stochastic Shortest Path: Learning, Evaluation and Towards Optimality](<https://proceedings.mlr.press/v180/yin22b/yin22b.pdf#page=5>) · UAI 2022 · Section 3, On statistical efficiency (after Theorem 3.1; printed p. 2282), p. 5.

[Original formulation · 10 June 2022 preprint, p. 6](<https://arxiv.org/pdf/2206.04921v1#page=6>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-383) · [All questions](../../../README.md)
