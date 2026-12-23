# Prior work check · FRL-520

The primary source is [Baudry et al., §5.3](https://arxiv.org/pdf/2510.07424v3#page=16). See the setting on pp. 5–8, Theorems 4.1–4.2, §5.1 and Lemma C.11. The aggregate matching algorithm reaches logarithmic stochastic dependence with minimum-mass penalties. The context-local algorithm improves that distribution dependence and retains additional logarithms. The negative example concerns a prescribed update at zero price. Here both the observation schedule and the regularization updates change.

[Corollary 17 for noncontextual paid observations](https://arxiv.org/pdf/2405.20028v2#page=29) establishes the pair of horizon exponents in the absence of contexts. [Gong and Zhang](https://proceedings.mlr.press/v306/gong26i.html) study different regimes for paid-observation contextual bandits. The existence of prior charge-balancing rules, gap-dependent regret bounds and inverse-covariance estimation informs this construction. None of those ingredients individually is claimed as new.

The candidate contribution is a bounded calibration scheme, a finite collection of off-support linear evaluations and an adaptive coefficient based on the minimum score gap. The sum of the virtual-context inequalities eliminates the worst-context conversion. The local probabilities use a shared coefficient and exact covariance expectations. Requiring fully separate clocks for each context would be a stronger restriction.

The searches on 23 December 2026 included the source title and identifier, paid observations, global and local matching, half-Tsallis entropy, stochastic gap, minimum context probability, geometric witnesses, recent versions and public proof results. No examined source supplied the precise combined conclusion. This is a limited prior-art assessment.

### Second pass on the polynomial construction

[Section 3.3](https://arxiv.org/pdf/2510.07424v3#page=8) explains that context-local probabilities and a covariance expectation can coexist. The new comparison-based analysis uses their cancellation principle at real contexts. Its extra observation term buys the two-arm comparison guarantees. [Seldin et al.](https://proceedings.mlr.press/v32/seldin14.html) treat limited advice and paid observations and are a relevant predecessor for the horizon comparison. The lower bounds in §11 are included to pin down quantifiers under the specified protocol. Earlier results in the cited papers may already imply these exponents.

Additional searches on the source identifier, paid feedback, projected contexts, half-space comparisons, stochastic gap costs and local matching found no verified exact prior answer. Search results also included irrelevant and unreliable mirrors and were screened accordingly.
