# Can harmonic stochastic approximation match the iterated-logarithm rate?

**Yes.** For every admissible contractive stochastic approximation rule under [FRL-455 v1](statement.md) — in any dimension, any vector norm, any measurable Markov state space, and any harmonic gain $a > 0$ with strict margin $2a(1-\kappa) > 1$ — the unaveraged iterate $\theta_{n+1} = \theta_n + \frac{a}{n+1}F(\theta_n, Y_n)$ obeys
$$
\limsup_{n\to\infty}\frac{n\|\theta_n - \theta_*\|^2}{\log\log n} \le C_* < \infty \qquad \text{almost surely,}
$$
for a finite **deterministic** constant $C_*$ independent of the initialization $\theta_0$, the initial Markov law, and the sample path. Neither linearity, differentiability of the contraction operator, Euclidean geometry, nor a geometric mixing rate is needed beyond the uniform Poisson solution.

## Why the rate survives nonsmooth norms and Markovian noise

Three obstacles separated earlier fluctuation theorems from the general setting of Liu, Xie, and Zhang (2026): arbitrary nonsmooth contraction norms (such as the $\ell_\infty$ norm in Q-learning), general Markovian bias without mixing-rate assumptions, and state-dependent noise growth ($L_H > 0$). Three matched reductions clear all three together:

1. **Tuned Moreau smoothing preserves the gain margin.** Replacing $\frac{1}{2}\|\cdot\|^2$ with its Euclidean Moreau envelope $M$ of parameter $\mu > 0$ creates a globally $C^{1,1}$, $2$-homogeneous convex Lyapunov function equivalent to $\|\cdot\|^2$. Choosing $\mu$ small enough that $q = \sqrt{1+u^2\mu}$ keeps $\kappa_\mu = \kappa q < 1 - \frac{1}{2a}$ preserves the strict supercritical contraction rate $c = 2a(1-\kappa_\mu) > 1$ for any nonlinear, nonsmooth contraction.
2. **Perturbed iterates eliminate Markovian bias algebraically.** Setting $z_n = (\theta_n - \theta_*) + \alpha_n H_{\theta_n}(Y_n)$ cancels the Poisson residual identically, leaving an exact martingale difference plus an $O(\alpha_n^2(1+\|z_n\|))$ remainder. Applying smoothness of $M$ to $V_n = M(z_n)$ yields a scalar supermartingale recursion and immediately forces $V_n \to 0$ almost surely.
3. **Zero-absorbing localization makes the exponential variance linear.** State-dependent Lipschitz noise scales like $\frac{B}{n+1}\sqrt{V_n}(1+\sqrt{V_n})$, whose $V_n^2$ tail would break a global exponential moment bound. Localizing via the zero-absorbing process $\widetilde{V}_n = V_n \mathbf{1}_{\{\tau_m > n\}}$ ($\tau_m = \inf\{n \ge m : V_n > 1\}$) enforces $|\widetilde{\xi}_{n+1}| \le \frac{B}{n+1}\sqrt{\widetilde{V}_n}$ everywhere while preserving the upper-bound recursion across exits. In the conditional MGF of $\gamma(n+1)\widetilde{V}_{n+1}$, the factor $(n+1)$ cancels identically inside Hoeffding's lemma, converting the strict margin $c' - 1 > 0$ into a uniform exponential moment bound $\sup_{n\ge m}\mathbb{E}[e^{\gamma n \widetilde{V}_n}] < \infty$. On each dyadic block $[2^k, 2^{k+1}]$, Ville's maximal inequality yields $O(k^{-2})$ block failure probabilities, Borel–Cantelli yields the $\log\log n / n$ threshold, and $V_n \to 0$ delocalizes the bound back to $V_n$ and $\|\theta_n - \theta_*\|^2$.

## Regime comparison and sharpness

In the benchmark 1D linear update $\theta_{n+1} = \theta_n + \frac{a}{n+1}(-(1-\kappa)\theta_n + Y_n)$ driven by a symmetric 2-state Markov chain $Y_n \in \{\pm 1\}$ with stay probability $p \in [0, 1)$, the strict threshold $2a(1-\kappa) = 1$ separates three distinct almost-sure regimes:

| Gain regime | Almost-sure squared error $\|\theta_n - \theta_*\|^2$ | Mechanism |
| --- | --- | --- |
| $2a(1-\kappa) > 1$ (**this result**) | $O\!\left(\frac{\log\log n}{n}\right)$ a.s. (exact constant $\frac{2a^2 p}{(1-p)(2a(1-\kappa)-1)}$ in 1D) | Supercritical contraction cancels martingale variance; both Moreau smoothing and exponential moments succeed |
| $2a(1-\kappa) = 1$ (critical) | $\Theta\!\left(\frac{\log n \cdot \log\log\log n}{n}\right)$ a.s. for $p > 0$ | Marginal contraction lets martingale variance accumulate logarithmically; LIL rate fails |
| $0 < 2a(1-\kappa) < 1$ (subcritical) | $\Theta\!\left(n^{-2a(1-\kappa)}\right)$ even with zero noise ($\theta_0 \neq 0$) | Even the deterministic initial-error transient decays slower than $n^{-1}$ |

Earlier work under these general Poisson-Moreau assumptions reached $o(n^{-\zeta})$ for every $\zeta < 1$ (Liu, Xie, and Zhang 2026) or $O(\log n / n)$ under finite-state Markovian noise with an auxiliary projected scheme (Agrawal, Maguluri, and Zubeldia 2026). The general proof closes the gap to $O(\log\log n / n)$, and in the 1D i.i.d. Rademacher benchmark ($p = 1/2$) its sharpened limit recovers the exact classical LIL constant $2a^2/(2a(1-\kappa)-1)$.

## Verification and limits

[Lean 4](Solution.lean) checks the complete end-to-end theorem in `FrontierRL.HarmonicSA455.Certificate.checkedHarmonicSALIL` with zero prose bridge and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`); see [review/scope.md](review/scope.md) for the line-by-line correspondence and independent compilation replay. The [prior-work audit](review/literature.md) documents closest results through December 22, 2026 and records coverage limits for two concurrent preprints. The [manuscript](manuscript.md) gives the full self-contained proof, and the [worked exercise](exercise.md) derives the exact 1D Markov phase transition and common proof pitfalls. Finding a matching lower LIL law or limiting covariance for general nonlinear nonsmooth contractions remains open, and independent human review and priority confirmation remain pending.
