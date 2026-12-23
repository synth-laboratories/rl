# Can weak coverage amplify corrupted comparisons by its inverse?

FRL-591 · Revision 1 · Conjecture · Adapted from the formulation of 21 May 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-591.html)

Learning theory › Preference learning · Offline comparisons · Policy value loss

An offline learner uses human comparisons to choose an action in each context. If only a fraction of comparison labels can be wrong, how much does weak coverage of some reward directions amplify their effect on the learned policy?

## Formulation

Use finite contextual bandits with known features and sampling distribution. A clean row draws a context, two independent actions a₀,a₁ from the known behavior policy there, and a binary comparison Y. Let X be the feature vector of a₁ minus that of a₀. The probability of Y=1 given the inputs is 1/(1+exp(−θᵀX)). Each feature vector in two dimensions has norm at most one and the distance between features of actions in the same context is at most one. The two coordinates of θ sum to zero and its norm is at most one. The smallest eigenvalue of E[XXᵀ] is at least ξ. After inspecting all n independent rows an adversary may change at most ⌊αn⌋ comparison bits. Contexts and actions stay fixed. The learner knows the design and may know α and ξ. It returns a possibly stochastic policy using any available actions. The reward is θ dotted with the feature vector. The loss is expected reward under an optimal policy minus expected reward under the returned policy, averaging over contexts and actions. Define Rₙ as the infimum over learning rules of the smallest r for which the probability of loss above r is at most 1/3 uniformly over all such instances and adversaries.

$$
\liminf_{n\to\infty} R_n(\alpha,\xi)\ \ge\ c\,\frac{\alpha}{\xi}\qquad(0<\xi\le1/16,\ \ 0<\alpha\le\xi/8).
$$

Does one positive constant c work for all the displayed pairs of parameters? The probability includes the sample, any randomization by the adversary and the learner’s choice of policy. Randomness in actions of a given policy is averaged inside its value.

## What the evidence establishes

- **Zhou et al. · 21 May 2025** · [§6.1, Theorem 6.2, p. 7, with the nonprivate discussion in §7, pp. 8–9, p. 7](<https://arxiv.org/pdf/2505.15694v1#page=7>) — The uniform-coverage policy bound has a corruption term of order α/ξ at fixed reward norm, and its sampling term vanishes in the large-sample regime. The paper states optimality of the additional inverse-coverage factor as a conjecture.
- **Zhang et al. · 11 Jun 2021** · [§3, Theorems 3.1–3.2, pp. 4–5 of arXiv v1, p. 5](<https://arxiv.org/pdf/2106.06630v1#page=5>) — A related minimax lower bound grows with dimension and corruption when the logged feedback is a numerical reward. It does not state the joint α,ξ lower bound for ordered Bradley–Terry pairs in this conjecture.
- **Mandal et al. · 29 Jun 2026** · [§3, Proposition 3.5, arXiv v2 p. 8, p. 8](<https://arxiv.org/pdf/2402.06734v2#page=8>) — A robust upper bound for offline trajectory preferences under uniform coverage allows replacement of trajectory features as well as labels. Its model and guarantee do not give a label-only inverse-coverage lower bound for contextual policies.
- **Weng et al. · 25 Jun 2026** · [Theorem 5.2, p. 8, p. 8](<https://arxiv.org/pdf/2512.23816v2#page=8>) — For a population mixture model of corruption the authors compare privatization before and after corruption. Their bounds depend on comparator coverage. Here the adversary has an exact count of replaceable labels.

The authors conjecture a matching lower bound for their corruption term. This version specializes to unregularized policy loss, known budget, two features, diameter one, and no privacy. Only labels may be replaced.

## Source

Xingyu Zhou, Yulian Wu, Francesco Orabona · [A Unified Theoretical Analysis of Private and Robust Offline Alignment: from RLHF to DPO](<https://arxiv.org/pdf/2505.15694v1#page=13>) · arXiv 2505.15694v1 · Appendix C, dependence on the corruption fraction, p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-591) · [All questions](../../../README.md)
