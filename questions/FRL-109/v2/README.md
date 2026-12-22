# Which feedback graphs keep early exploration costs low?

FRL-109 · Revision 2 · Preprint claim · Posed 20 Jun 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-109.html)

Exploration › Bandit feedback graphs · Fixed side observations · Early exploration cost

Playing an action can also reveal the rewards of its neighbors. Which patterns of side observations keep the cost of identifying good actions in line with the long-run exploration cost?

## Formulation

Take a known undirected graph G with at least two actions and a self-loop at every action. Playing an action reveals fresh Gaussian rewards of variance 1/√2 in its closed neighborhood. Means μ lie in [0,1] with a unique best action. Let Δᵢ be the gap from the best mean to action i’s mean and Δₘᵢₙ the smallest positive gap. In LP1, c* is the minimum gap-weighted cost of nonnegative play counts that observe each suboptimal action at least 1/Δᵢ² times. For q=2⁻ˢ, LP2 instead prices each play at max(Δᵢ,q) and requires 1/q² observations of each action with gap at most 2q. Let d* be the largest LP2 value over integers 0≤s≤log₂(1/Δₘᵢₙ).

$$
d^*(G,\mu)\le C\left(c^*(G,\mu)+\Delta_{\min}^{-1}\right)
$$

Which graph families obey this inequality for one constant C across every member graph and every admissible gap vector? The inverse minimum-gap term is an editorial normalization from Lemma 7.2. The authors ask for a structural characterization comparing the finite-time and asymptotic costs.

## What the evidence establishes

- **Marinov et al. · Nov 2022** · [Lemma 7.2 and Section 8 on p. 10, p. 9](<https://papers.nips.cc/paper_files/paper/2022/file/9e79aefb538d02a7c0610fa43bdb0d0f-Paper-Conference.pdf#page=9>) — The bound holds if merging vertices with identical closed neighborhoods leaves no simple path longer than two edges. The authors describe another example outside this sufficient condition.
- **Marinov et al. · Nov 2022** · [Theorem 4.1, p. 5](<https://papers.nips.cc/paper_files/paper/2022/file/9e79aefb538d02a7c0610fa43bdb0d0f-Paper-Conference.pdf#page=5>) — In one graph family, every algorithm can incur finite-time regret polynomially larger in the action count than the asymptotic coefficient plus the inverse minimum gap.
- **Kočák & Carpentier · 3 Jul 2023** · [Theorem 3.1 and Theorem 4.4 on p. 7, p. 5](<https://proceedings.mlr.press/v202/kocak23a/kocak23a.pdf#page=5>) — A different graph quantity characterizes worst-case regret over loss sequences up to logarithms at any horizon. This benchmark has no fixed mean-gap vector.
- **Atsidakou et al. · Jul 2022** · [Corollary 5.1 and Theorem 4.1, p. 8](<https://proceedings.mlr.press/v162/atsidakou22a/atsidakou22a.pdf#page=8>) — A more general Gaussian side-information model admits matching asymptotic allocation bounds up to constants. The optimization uses a long-run allocation.
- **Omar · 7 Dec 2026** · [Theorem 1, parts 1 and 4, p. 5](<https://raw.githubusercontent.com/omar7550/ml-optimization-frontiers/7dcb053aa51ffc665520b57da9a66e03147fdb98/feedback-graphs-sunburst-colt2022/proof.pdf#page=5>) — Omar reports that the comparison holds precisely for families with bounded sunburst number. This graph parameter measures how many suitably separated branches can extend two steps from a common vertex. The comparison includes the inverse minimum-gap term.
- **TP Lab · 18 Dec 2026** · [Continuous-scale criterion and proof on p. 2, p. 1](<https://zenodo.org/records/25394298/files/feedback-scales.pdf#page=1>) — TP Lab credits Omar for the criterion and reports an upper bound over a continuous range of exploration scales, including the dyadic scales in this question.

Worst-case regret over adversarial losses uses a different benchmark from regret for an instance with fixed means.

## Source

Teodor V. Marinov, Mehryar Mohri, Julian Zimmert · [Stochastic Online Learning with Feedback Graphs: Finite-Time and Asymptotic Optimality](<https://papers.nips.cc/paper_files/paper/2022/file/9e79aefb538d02a7c0610fa43bdb0d0f-Paper-Conference.pdf#page=10>) · NeurIPS 2022 · Section 8, first open direction, p. 10.

[Original formulation · June 2022 preprint, p. 9](<https://arxiv.org/pdf/2206.10022v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-109) · [All questions](../../../README.md)
