# Can a learner match the exact average-reward sample rate without knowing the bias span?

FRL-289 · Revision 1 · Open question · Posed 14 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-289.html)

Learning theory › Adaptive effective horizons · Fixed simulator dataset · Average-reward error

A discount factor can make learning long-run average rewards easier when the spread of optimal continuation values is known. The authors ask whether the extra logarithmic cost of automatic discount calibration can be improved.

## Formulation

Consider a finite weakly communicating time-homogeneous Markov decision process with S≥2 states, A actions, known deterministic rewards in [0,1] and unknown transitions. Its optimal average reward ρ* is constant. Let h* be the limit of the optimal discounted value vector after subtracting the constant ρ*/(1−γ) from each coordinate as γ approaches one. Set B=max h*−min h*≥1. The given dataset has n≥1 independent successor samples from each state-action pair, independent also across pairs. The learner receives δ in (0,1) without a bound on B and returns a stationary policy π̂, which may be randomized. Let ρ^π(s) be the long-run expected average reward of π from s.

$$
\Pr\!\left(\max_s(\rho^*-\rho^{\widehat\pi}(s))\le C\sqrt{\frac{B\log(8SA/\delta)}{n}}\right)\ge 1-\delta
$$

Can a single learner achieve the displayed probability bound with a universal C, uniformly over the stated class, sample sizes and confidence levels? The authors ask whether the additional log log n calibration cost can be improved. Complete removal of that overhead is the sharp editorial endpoint. Every stationary policy meets an error tolerance of one or more, since rewards are bounded by one. The restriction B≥1 follows the minimax regime of Theorem 4.4.

## What the evidence establishes

- **Zurek & Chen · 14 Nov 2026** · [Theorem 4.2, p. 7](<https://arxiv.org/pdf/2611.19566v1#page=7>) — Using a known upper bound H on B and the stated discount in (0,1), an approximately optimal discounted empirical policy has average-reward loss at most 802 times the square root of H log(8SA/δ)/n. The authors anticipate an extra log log n term from calibrating the discount over a grid.
- **Zurek & Chen · Jul 2025** · [Theorem 1 and Algorithm 1, p. 5](<https://raw.githubusercontent.com/mlresearch/v291/main/assets/zurek25a/zurek25a.pdf#page=5>) — A method for calibrating the discount from a fixed dataset achieves the desired polynomial dependence on bias span and sample size without prior span knowledge. Its policy-error bound includes additional logarithmic factors in n.
- **Zurek & Chen · 14 Nov 2026** · [Theorem 4.3 and discussion on p. 8, p. 7](<https://arxiv.org/pdf/2611.19566v1#page=7>) — When the true MDP is communicating, direct planning in the empirical model achieves error at most 54 times the square root of D log(24S³A/δ)/n without needing D as input. The diameter D can be much larger than the optimal bias span.

Providing the learner a tight upper bound on B would permit the sharp rate using the calibrated discount of Theorem 4.2.

## Source

Matthew Zurek, Yudong Chen · [Bellman Residual Bracketing: Resolving the Sample Complexity of Discounted and Average-Reward RL](<https://arxiv.org/pdf/2611.19566v1#page=7>) · arXiv 2611.19566v1 · Section 4.2, paragraph following Theorem 4.2, with the discount-limit bias definition on p. 3, p. 7.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-289) · [All questions](../../../README.md)
