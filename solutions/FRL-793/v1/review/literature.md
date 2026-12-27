# Literature review · FRL-793

Kumar et al. define effective rank through the cumulative singular-value sum and analyze kernel and deep-linear comparators. Sokar et al. document dormancy and high replay ratios and propose neuron recycling. These works set the rank diagnostic and empirical context for Section 3. [Kumar et al.](https://arxiv.org/abs/2010.14498) · [Sokar et al.](https://proceedings.mlr.press/v202/sokar23a.html)

Chen and Bruna prove period-two behavior for fixed-label large-step scalar and two-factor gradient descent. Ghosh et al. give periodic singular-value dynamics for matrix factorization. The key extra operation in Section 4.1 is the copy-dependent max target, which turns the regression orbit into an outer control map. Tabular target-schedule work analyzes finite-time convergence and target-period bias and variance. [Chen and Bruna](https://proceedings.mlr.press/v202/chen23b.html) · [Ghosh et al.](https://arxiv.org/abs/2502.20531) · [Wille et al.](https://arxiv.org/abs/2612.27450) · [Weissmann et al.](https://arxiv.org/abs/2602.03911)

Type-II saddle analysis gives a precedent for logarithmic growth exponents near vanishing-noise saddles. The Section 3 comparison retains the discrete nonlinear update and uses its dependence on replay order. The positive Section 6 result is related to sufficiently wide neural Q-learning and ReLU fitted Q-iteration with a convex subproblem. Its initialization and row-exposure conditions apply to the stated direct two-layer updates. [Ziyin et al.](https://arxiv.org/abs/2303.13093) · [Xu and Gu](https://arxiv.org/abs/1912.04511) · [Gaur et al.](https://proceedings.mlr.press/v202/gaur23a.html)

Fresh searches covered replay-induced rank loss and dormancy, oscillations at large steps, target refresh schedules, stochastic saddle attraction and prior nonlinear Q-learning convergence guarantees. Human technical review is pending. Research priority remains unestablished.

[Original question](../../../../questions/FRL-793/v1/question.json)
