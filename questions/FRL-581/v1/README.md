# Are complete return cycles enough for optimal variance estimation?

FRL-581 · Revision 1 · Open question · Adapted from the formulation of 22 Sept 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-581.html)

Markov chains › Variance estimation · A fixed trajectory budget · Worst mean squared error

A single log may contain several complete trips from one state back to itself. Can those trips alone estimate the variability of long-run rewards as accurately as any method using the full log?

## Formulation

Observe an unknown finite irreducible aperiodic Markov chain with at least two states, from any starting state. See X₀ through Xₙ and rewards f(Xₜ) for t from 0 through n−1, where |f|≤1. Specify a state s before sampling. Start at its first visit and keep each complete trip back to s ending by n. For trip j write Lⱼ for its length in transitions and Yⱼ for its total reward, including the departure time and excluding the return time. Put W=∑Lⱼ. If W is positive, estimate the mean by μ̂=∑Yⱼ/W and the long-run variance by κ̂=∑(Yⱼ−μ̂Lⱼ)²/W. Otherwise return zero. The target κ is the limit of the stationary variance of the sum of m consecutive rewards divided by m. Fix h≥2. From every state the expected time of the first strictly positive visit to s is at most h. This includes a return when starting from s. Let Rₙ,ₕ be the worst expected squared error over all such chains, rewards, specified states and initial states.

$$
\inf_{\widetilde\kappa}R_{n,h}(\widetilde\kappa)\ \asymp\ R_{n,h}(\widehat\kappa_n)\ \asymp\ h^2\min\{1,h/n\}.
$$

Do these comparisons hold with positive universal constants for every n ≥ 1 and h ≥ 2? The upper bound must hold for the displayed estimator across all finite state spaces and initial states. The infimum ranges over all estimators given the state set, the specified return state, h and the observed record, with no additional samples or resets. A lower bound on a two-state subclass, even with the reward function known, would suffice.

## What the evidence establishes

- **Glynn & Iglehart · 1987** · [§3, pp. 47–50, and Theorem (2.8), p. 46, p. 8](<https://web.stanford.edu/~glynn/papers/1987/GI87a.pdf#page=8>) — Glynn and Iglehart specify the regenerative variance estimator and derive a fixed-budget joint asymptotic normal law for it and the mean estimator. This is a weak limit, without a finite-sample MSE constant.
- **Agrawal et al. · 22 Sept 2024** · [Theorem 2.1 and §6, arXiv v2, p. 9](<https://arxiv.org/pdf/2409.05733v2#page=9>) — The authors obtain all-n O(1/n) MSE for their tuned stochastic-approximation estimator. The guarantee uses other chain parameters and concerns a different statistic.
- **Banerjee & Alquier · 21 Oct 2026** · [§7, Theorem 7.1 and Eq. (7.2), p. 17, with §8.11. §6, Theorem 6.1, treats the mean., p. 17](<https://arxiv.org/pdf/2610.30119v1#page=17>) — The same complete-cycle variance statistic has an almost-sure rate for a fixed regenerative law started at regeneration. Their class-uniform minimax result is for the long-run mean.
- **Bertail & Clémençon · 2005** · [Working paper §4.1, Eq. (7) and Proposition 4.1, PDF pp. 20–21 (printed pp. 18–19)., p. 21](<https://crest.science/RePEc/wpstorage/2005-13.pdf#page=21>) — A related cycle estimator normalized by the full observation time has a pointwise bias bound and a central limit theorem under moment and Cramér conditions.
- **Douc et al. · 9 Dec 2025** · [§§4.2–4.3, pp. 15–20, arXiv v5, p. 16](<https://arxiv.org/pdf/2206.05691v5#page=16>) — Ergodic and unbiased Poisson estimators use coupled Markov chains. The variance rate upon averaging independent replicates has a different data-access model from a single observed log.

Agrawal, Prashanth and Maguluri ask for a finite-sample analysis of regenerative estimators. This version fixes the complete-cycle ratio, the return-time bound, and a proposed minimax comparison, including budgets too short to see a return.

## Source

Shubhada Agrawal, Prashanth L. A., Siva Theja Maguluri · [Markov Chain Variance Estimation: A Stochastic Approximation Approach](<https://arxiv.org/pdf/2409.05733v2#page=25>) · arXiv 2409.05733v2 · Section 1.2, regenerative simulation, p. 5, and §6, fourth direction, p. 25.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-581) · [All questions](../../../README.md)
