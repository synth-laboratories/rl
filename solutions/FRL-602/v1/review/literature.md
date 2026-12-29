# Literature and attribution

Checked on 29 December 2026. Human technical review is pending. Priority remains unestablished.

## Which question is being answered?

The [frozen algorithm paper by Oliu-Barton, pp. 2–3](https://arxiv.org/pdf/1810.13019v2#page=2) studies computation with a fixed number of states and variable action counts. Its discussion of the dependence on the number of states motivates this question. The sharp two-parameter extremum is the catalogue's formulation. I did not locate that exact question as a numbered theorem or conjecture in the cited introduction.

[Attia and Oliu-Barton, Proposition 4.2.1 and Remark 4.2.2](https://arxiv.org/pdf/1810.08798v2#page=22) give the more direct starting point. Their discussion of tightness in [§5.1, pp. 23–24](https://arxiv.org/pdf/1810.08798v2#page=23) distinguishes the algebraic-degree results from the convergence problem. They provide an example attributed to Kohlberg with one nonabsorbing state and many actions. Such examples can have more than two states after the absorbing states are counted. Their rank-dependent power estimate and expectation of tightness should be read with their own parameters. Our two-state comparison concerns the cap on actions and the total number of states.

## Three different quantities

* **Degree of an algebraic number.** [Hansen, Koucký, Lauritzen, Miltersen and Tsigaridas, p. 4 and §6](https://arxiv.org/pdf/1202.3898v1#page=4) give exponential degree bounds and a lower construction for values of Shapley games. An algebraic value at a fixed parameter can have a large degree even on a branch with an ordinary Taylor expansion. The catalogue's progress note compresses this distinction.
* **Minimal denominator.** Puiseux expansions are classical. See [Szczechla, Connell, Filar and Vrieze](https://epubs.siam.org/doi/10.1137/S0363012995284138) for another existence argument and [Attia and Oliu-Barton, §4.2](https://arxiv.org/pdf/1810.08798v2#page=22) for a finite family of coordinate equations. A bound on the index of each coordinate in isolation need not give the same bound on the least common denominator. We count conjugate vectors of one system.
* **Power of convergence.** The error depends on the first nonconstant term. Coefficients farther along the series may force a much larger denominator. Section 7 of the paper considers both finite and unbounded limits of the scaled value difference, which gives the proposed separation already at two states.

## Ingredients and scope of the proposed advance

[Attia and Oliu-Barton, §§2.3–2.4](https://arxiv.org/pdf/1810.08798v2#page=10) supply the kernel results. The sparse root count is a standard application of [Kushnirenko's theorem](https://homepages.math.uic.edu/~jan/mcs563s14/kushnirenko.pdf#page=62). The proposed upper argument uses a common value coordinate whose contribution has rank at most one. The lower argument connects two chains across a single gap and uses two changes in the payoff matrices to recover the denominator from a specified coordinate. It gives a uniform constant fraction of the upper bound even when both parameters grow.

I searched for finite stochastic games with Puiseux series, ramification indices, discount exponents, Shapley–Snow kernels, algebraic-degree lower bounds, absorbing-game examples and the speed of convergence. I also looked for later work citing the rank and tightness discussion, and for slow convergence in concurrent reachability games. A lower bound on a particular numerical iteration requires a further argument to identify the local analytic index. I did not find a matching joint extremal estimate or a conflicting example. The search cannot exclude uncatalogued or differently framed results.

The submission claims a sharp order. It does not establish the general exact integer extremum, the sharp power for arbitrary numbers of states, or a runtime bound for an algorithm.
