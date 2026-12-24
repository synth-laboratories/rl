# Gain Thresholds, Markov Persistence, and the Iterated-Logarithm Constant

Consider the one-dimensional harmonic stochastic approximation recursion with contraction factor $\kappa = \frac{1}{2}$, deterministic start $\theta_0 \in \mathbb{R}$, and gain $a > 0$:
$$
\theta_{n+1} = \theta_n + \frac{a}{n + 1}\!\left(-\frac{1}{2}\theta_n + Y_n\right) \qquad (n \ge 0).
$$
Here $(Y_n)_{n \ge 0}$ is a symmetric two-state Markov chain on $\{-1, +1\}$ with stay probability $p \in [0, 1)$ and flip probability $1 - p$:
$$
P = \begin{pmatrix} p & 1 - p \\ 1 - p & p \end{pmatrix}.
$$
Its unique invariant law is $\pi = (\frac{1}{2}, \frac{1}{2})$, so the mean field is $f(\theta) = -\frac{1}{2}\theta$, $T(\theta) = \theta + f(\theta) = \frac{1}{2}\theta$ is $\frac{1}{2}$-contractive with fixed point $\theta_* = 0$, and the critical harmonic threshold $2a(1 - \kappa) = 1$ occurs at $a_{\mathrm{crit}} = 1$.

## Falsifiable predictions across regimes

Because the model is explicit, every regime makes a concrete prediction testable along a single long trajectory ($n = 10^5$–$10^7$):

| Gain $a$ | Margin $2a(1-\kappa)$ | Stay prob. $p$ | Predicted behavior of $\frac{n\theta_n^2}{\log\log n}$ as $n \to \infty$ |
| --- | --- | --- | --- |
| $a = 1.5$ | $1.5 > 1$ (supercritical) | $p = 0.5$ (i.i.d.) | Almost-sure $\limsup = 9$ |
| $a = 2.0$ | $2.0 > 1$ (supercritical, optimal) | $p = 0.5$ (i.i.d.) | Almost-sure $\limsup = 8$ (global minimum over $a > 1$) |
| $a = 1.5$ | $1.5 > 1$ (supercritical) | $p = 0.8$ (persistent) | Almost-sure $\limsup = 36$ (quadruples relative to $p = 0.5$) |
| $a = 1.5$ | $1.5 > 1$ (supercritical) | $p = 0$ (period-2, non-mixing) | Converges to $0$ (in fact $n\theta_n^2 = O(1/n)$) |
| $a = 1.0$ | $1.0$ (critical) | $p = 0.5$ | Diverges a.s.; $\limsup \frac{n\theta_n^2}{\log n \cdot \log\log\log n} = 2$ |
| $a = 0.5$ | $0.5 < 1$ (subcritical) | any $p$ (even $Y_n \equiv 0$, $\theta_0 = 1$) | Diverges like $\frac{\sqrt{n}}{\Gamma(3/4)^2 \log\log n} \to \infty$ |

## Common mistakes

1. **Freezing instead of zero-absorbing at the localization exit time.** In the general nonlinear proof with state-dependent Lipschitz noise ($L_H > 0$), stopping at $\tau_m = \inf\{n \ge m : V_n > 1\}$ via the *frozen* process $V_{n \wedge \tau_m}$ breaks the exponential contraction: once $\tau_m$ hits, $V_{n \wedge \tau_m} > 1$ stays constant forever and $\gamma n V_{n \wedge \tau_m}$ blows up linearly in $n$. Using the *zero-absorbing* process $\widetilde{V}_n = V_n \mathbf{1}_{\{\tau_m > n\}}$ keeps $\widetilde{V}_{n+1} = 0 \le V_{n+1}$ at exit (preserving the upper-bound recursion) and $\widetilde{V}_n = 0$ thereafter, while $\widetilde{\xi}_{n+1} = \xi_{n+1}\mathbf{1}_{\{\tau_m > n\}}$ remains an exact martingale difference.
2. **Applying a naive union bound over a dyadic block instead of Ville's maximal inequality.** On $[2^k, 2^{k+1}]$ there are $2^k$ time indices. Taking a union bound over pointwise exponential tails pays a factor $2^k$ inside the logarithm, inflating the almost-sure bound from $\log k \asymp \log\log n$ to $k \asymp \log n$. Forming the block supermartingale $S_n = \exp\bigl(\gamma n \widetilde{V}_n - \gamma K \sum_{j=2^k}^{n-1} \frac{1}{j+1}\bigr)$ and using Ville's inequality removes the factor $2^k$ completely because the harmonic drift across the entire dyadic block is strictly below $1$.
3. **Treating $2a(1 - \kappa) = 1$ as sufficient, or assuming expected MSE $O(1/n)$ implies almost-sure $O(\log\log n / n)$.** At $2a(1-\kappa) = 1$ the deterministic transient decays as $O(n^{-1})$, yet the stochastic variance accumulates as $\Theta(\log n / n)$, defeating the LIL benchmark. Moreover, even when $2a(1-\kappa) > 1$ gives $\mathbb{E}[\|\theta_n - \theta_*\|^2] = O(1/n)$, Markov's inequality on a second moment alone gives only $O(n^{-\zeta})$ a.s. for $\zeta < 1$; exponential tails are needed to obtain the iterated logarithm.
4. **Assuming the Markov chain must mix geometrically.** In this model at $p = 0$, $Y_{n+1} = -Y_n$ is deterministic period-$2$ and never mixes in total variation ($\|P^n(1, \cdot) - \pi\|_{\mathrm{TV}} = 1$ for all $n$), yet it satisfies the Poisson equation with $H(y) = \frac{1}{2}y$ and achieves $n\theta_n^2 = O(1/n) \to 0$.

## Questions

1. **Exact Poisson solution and martingale variance.** For general $p \in [0, 1)$, solve $H(y) - (PH)(y) = y$ explicitly on $\{-1, +1\}$. Compute the martingale difference $M_{n+1} = H(Y_{n+1}) - (PH)(Y_n)$ and its conditional variance $\sigma_M^2 = \mathbb{E}[M_{n+1}^2 \mid Y_n]$. What happens at $p = 0$, $p = \frac{1}{2}$, and $p = 0.8$?
2. **Supercritical LIL constant and optimal gain.** For $2a(1-\kappa) > 1$ (here $a > 1$), the perturbed iterate satisfies $z_{n+1} = (1 - \frac{a/2}{n+1}) z_n + \frac{a}{n+1} M_{n+1} + O(n^{-2})$, yielding $\limsup_{n\to\infty} \frac{n\theta_n^2}{\log\log n} = \frac{2a^2\sigma_M^2}{2a(1-\kappa) - 1}$ a.s. Evaluate this constant at $(a, p) \in \{(1.5, 0.5), (2.0, 0.5), (1.5, 0.8)\}$, and find the gain $a > \frac{1}{2(1-\kappa)}$ that minimizes it for general $\kappa \in (0, 1)$.
3. **Subcritical deterministic failure.** Set $a = 0.5$ ($\kappa = 0.5$, so $2a(1-\kappa) = 0.5 < 1$), turn off the noise completely ($Y_n \equiv 0$), and start at $\theta_0 = 1$. Express $\theta_n$ in closed form using the Gamma function and determine the asymptotic growth of $n\theta_n^2$.
4. **Critical boundary failure.** Set $a = 1$ ($\kappa = 0.5$, so $2a(1-\kappa) = 1$) with $p = 0.5$ and $\theta_0 = 0$. Explain why $n\theta_n^2$ has expected value growing as $\log n$, and state the exact almost-sure scaling of $n\theta_n^2$.
5. **Moreau parameter tuning in $\ell_\infty(\mathbb{R}^d)$.** Now move to $\mathbb{R}^d$ with the nonsmooth contraction norm $\|\cdot\|_\infty$ (for which $u = 1$ in $\|x\|_\infty \le u\|x\|_2$, while $\ell = d^{-1/2}$). With $\kappa = 0.5$ and $a = 1.5$, compute the proof's Moreau parameters $\kappa_*$, $\mu$, $q$, and effective contraction $c = 2a(1-\kappa q)$ from Section 3 of [manuscript.md](manuscript.md). Why does $C_* = 8q^2/\gamma$ not grow with $d$, and where does the dimension $d$ enter instead?

## Worked answers

**1.** Seek $H(y) = \alpha y$. Since $(PH)(y) = p H(y) + (1 - p)H(-y) = (2p - 1)\alpha y$, the Poisson equation $H(y) - (PH)(y) = y$ becomes $2(1 - p)\alpha y = y$, giving
$$
H(y) = \frac{y}{2(1 - p)}, \qquad B_H = \frac{1}{2(1 - p)}.
$$
Conditional on $Y_n = y$, we have $Y_{n+1} = y$ with probability $p$ and $Y_{n+1} = -y$ with probability $1 - p$. Hence
$$
M_{n+1} = H(Y_{n+1}) - (PH)(Y_n) = \begin{cases} y & \text{with probability } p, \\ -\dfrac{p}{1 - p} y & \text{with probability } 1 - p. \end{cases}
$$
Its conditional mean is $p y - (1-p)\frac{p}{1-p}y = 0$, and its conditional variance is
$$
\sigma_M^2 = p \cdot 1^2 + (1 - p)\left(\frac{p}{1 - p}\right)^2 = \frac{p}{1 - p}.
$$
- At $p = 0$ (period-2 chain): $B_H = \frac{1}{2}$, $M_{n+1} \equiv 0$, $\sigma_M^2 = 0$; the noise cancels completely in the perturbed iterate $z_n$, leaving $n\theta_n^2 = O(1/n) \to 0$.
- At $p = \frac{1}{2}$ (i.i.d. Rademacher): $B_H = 1$, $M_{n+1} = Y_{n+1} \in \{\pm 1\}$, $\sigma_M^2 = 1$.
- At $p = 0.8$ (persistent chain): $B_H = 2.5$, $\sigma_M^2 = 4$ (four times the i.i.d. variance, matching the Green–Kubo formula $1 + 2\sum_{k=1}^\infty (2p-1)^k = \frac{p}{1-p}$).

**2.** Substituting $\sigma_M^2 = \frac{p}{1-p}$ and $\kappa = \frac{1}{2}$ gives $L(a, p) := \frac{2a^2 p}{(1-p)(a - 1)}$:
- At $(a, p) = (1.5, 0.5)$: $L(1.5, 0.5) = \frac{2(2.25)(1)}{0.5} = 9$.
- At $(a, p) = (2.0, 0.5)$: $L(2.0, 0.5) = \frac{2(4)(1)}{1} = 8$.
- At $(a, p) = (1.5, 0.8)$: $L(1.5, 0.8) = \frac{2(2.25)(4)}{0.5} = 36$.

For general $\kappa \in (0, 1)$, differentiating $g(a) = \frac{a^2}{2a(1-\kappa) - 1}$ yields
$$
g'(a) = \frac{2a\bigl(a(1 - \kappa) - 1\bigr)}{(2a(1-\kappa) - 1)^2} = 0 \iff a_{\mathrm{opt}} = \frac{1}{1 - \kappa},
$$
where $2a_{\mathrm{opt}}(1 - \kappa) = 2$ (exactly twice the critical threshold $a_{\mathrm{crit}} = \frac{1}{2(1-\kappa)}$) and the minimum LIL constant is $\frac{2p}{(1-p)(1-\kappa)^2}$ (giving $8$ at $\kappa = 0.5, p = 0.5$).

**3.** With $Y_n \equiv 0$, $\beta = a(1 - \kappa) = 0.25$, and $\theta_0 = 1$,
$$
\theta_n = \prod_{j=0}^{n-1}\!\left(1 - \frac{\beta}{j + 1}\right)
= \prod_{j=0}^{n-1}\frac{j + 1 - \beta}{j + 1}
= \frac{\Gamma(n + 1 - \beta)}{\Gamma(1 - \beta)\,\Gamma(n + 1)}
\sim \frac{n^{-\beta}}{\Gamma(1 - \beta)} = \frac{n^{-1/4}}{\Gamma(3/4)}
$$
by Stirling's formula. Hence $n\theta_n^2 \sim \frac{\sqrt{n}}{\Gamma(3/4)^2} \approx 0.666\,\sqrt{n} \to \infty$, so even without stochastic noise the ratio $n\theta_n^2/\log\log n$ diverges.

**4.** At $a = 1$, $\beta = a(1-\kappa) = \frac{1}{2}$, so $\prod_{j=k+1}^{n-1}(1 - \frac{1/2}{j+1}) \sim \sqrt{\frac{k+1}{n}}$. With $\theta_0 = 0$ and i.i.d. Rademacher $Y_k$ ($p = 0.5$, $\sigma_M^2 = 1$),
$$
\theta_n = \sum_{k=0}^{n-1}\frac{1}{k + 1}\!\left(\prod_{j=k+1}^{n-1}\left(1 - \frac{1/2}{j + 1}\right)\right) Y_k \approx \frac{1}{\sqrt{n}}\sum_{k=1}^{n}\frac{Y_{k-1}}{\sqrt{k}}.
$$
Because the summands are independent with variance $\frac{1}{k}$, $\mathbb{E}[n\theta_n^2] \sim \sum_{k=1}^n \frac{1}{k} \sim \log n$. Applying the martingale LIL to $S_n = \sum_{k=1}^n \frac{Y_{k-1}}{\sqrt{k}}$ (with $\langle S \rangle_n \sim \log n$) gives
$$
\limsup_{n\to\infty}\frac{n\theta_n^2}{\log n \cdot \log\log\log n} = 2 \qquad \text{a.s.},
$$
so $n\theta_n^2 / \log\log n \to \infty$ along a subsequence almost surely.

**5.** For $\|\cdot\|_\infty$ on $\mathbb{R}^d$, $\|x\|_\infty \le \|x\|_2 \le \sqrt{d}\,\|x\|_\infty$, so $u = 1$ and $\ell = d^{-1/2}$. With $\kappa = 0.5$ and $a = 1.5$, $1 - \frac{1}{2a} = \frac{2}{3}$, so Section 3 of [manuscript.md](manuscript.md) sets:
$$
\kappa_* = \frac{1}{2}\!\left(\frac{1}{2} + \frac{2}{3}\right) = \frac{7}{12},
\qquad q = \frac{\kappa_*}{\kappa} = \frac{7}{6},
\qquad \mu = \frac{q^2 - 1}{u^2} = \frac{13}{36},
\qquad c = 2a(1 - \kappa_*) = \frac{5}{4} > 1.
$$
None of $q$, $c$, $c' = \frac{9}{8}$, $B$, or $\gamma = (c'-1)/B^2$ depends on $\ell = d^{-1/2}$; hence the asymptotic LIL constant $C_* = 8q^2/\gamma$ is independent of $d$ (consistent with the exact $\ell_\infty$ benchmark of $d$ independent coordinates, where $\limsup_n \max_{i \le d} \frac{n(\theta_n^{(i)})^2}{\log\log n} = \max_{i \le d}\limsup_n \frac{n(\theta_n^{(i)})^2}{\log\log n}$ is independent of $d$). Instead, $\ell = d^{-1/2}$ enters the smoothness curvature term $\frac{1}{\mu\ell^2} = \frac{36 d}{13}$ inside $K$, lengthening the finite-time burn-in index $N_1 = O(d)$ and increasing the finite-time exponential-moment constant $e^{M_m}$ before the asymptotic LIL regime takes over.
