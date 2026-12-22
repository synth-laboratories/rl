# Does ordinary Thompson sampling split identical Bernoulli arms randomly in the limit?

FRL-337 · Revision 1 · Open question · Posed 3 Jun 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-337.html)

Exploration › Bandit sampling dynamics · Bernoulli rewards · Limiting pull fractions

When two actions are equally rewarding, the learning rule can still cause very different allocations of experience. Does ordinary Thompson sampling retain genuinely random long-run pull fractions for interior Bernoulli means?

## Formulation

There are two independent arms. Each pull of either arm gives a fresh independent Bernoulli(q) draw with the same unknown fixed q strictly between zero and one. Begin with independent uniform Beta(1,1) priors and no initial observations. At every round, let S_i and F_i be the counts of successes and failures previously seen on arm i. Draw independent samples θ_i from Beta(1+S_i,1+F_i), play the arm having the larger draw, observe its reward and update only that arm's counts. The draws tie with probability zero. Let N_1(n) count how many times arm 1 was selected in the first n rounds. Probabilities and convergence refer to the actual reward draws and algorithm randomness at the fixed q.

$$
\frac{N_1(n)}{n}\ \overset{d}{\to}\ Z_q,\qquad\operatorname{Var}(Z_q)>0
$$

For every fixed interior q, does this sequence converge in distribution to a random variable Z_q with strictly positive variance? This selects the interior Bernoulli case of the numerical behavior and open extension identified by the authors. It retains Algorithm 2 from an empty history and asks for a full limiting law to exist, even if its exact form is unknown.

## What the evidence establishes

- **Kalvit & Zeevi · Dec 2021** · [Theorem 2 and Algorithm 2, p. 7](<https://papers.nips.cc/paper_files/paper/2021/file/49ef08ad6e7f26d7f200e1b2b9e6e4ac-Paper.pdf#page=7>) — At q=0 the pull fraction converges in probability to one half. At q=1 its asymptotic law is uniform on the unit interval. These describe the two deterministic reward endpoints of the exact algorithm.
- **Han · 29 Jan 2026** · [Theorem 2.7, Corollary 2.9 on PDF page 11, p. 10](<https://arxiv.org/pdf/2601.21131v1#page=10>) — For a generalized Thompson rule with additive location-scale score perturbations under Assumptions A and B, tied best arms yield nonconstant limiting fractions described by an invariant diffusion law. Gaussian score sampling is included.
- **Fan & Glynn · 21 Apr 2026** · [Theorem 5, p. 23](<https://arxiv.org/pdf/2105.09232v6#page=23>) — An invariance theorem gives exponential-family posterior sampling the same diffusion limit as Gaussian score sampling after a fixed positive fraction of nonadaptive exploration. Its prior support is strictly inside the mean-parameter space.
- **Cuonzo et al. · 19 Dec 2026** · [Theorem 1, p. 7](<https://arxiv.org/pdf/2612.26596v2#page=7>) — For the different predictive rule PTS(h), empirical allocation fractions converge almost surely to deterministic limits under Assumptions 1–3 for each fixed finite number h of simulated future observations.

The question fixes the genuine Beta posterior, independent rewards and the initial empty history.

## Source

Anand Kalvit, Assaf Zeevi · [A Closer Look at the Worst-case Behavior of Multi-armed Bandit Algorithms](<https://papers.nips.cc/paper_files/paper/2021/file/49ef08ad6e7f26d7f200e1b2b9e6e4ac-Paper.pdf#page=10>) · NeurIPS 2021 · Section 4, Concluding remarks and open problems, p. 10.

[Original formulation · June 2021 preprint, p. 16](<https://arxiv.org/pdf/2106.02126v1#page=16>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-337) · [All questions](../../../README.md)
