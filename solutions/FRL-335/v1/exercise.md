# Worked Examples: Prophet Bounds, Two-Stage Stopping Times, and the Three-Regime Event A Analysis

To make the mechanism behind Theorems 1–3 concrete, we trace explicit numerical calculations for the prophet upper bound (Lemma 3), the two-stage stopping-time lower bound (Lemma 4), the role of proper prior precision $\lambda_0 > 0$ in Regime 1 and the cross-term $a\sqrt{\log x}$ in Regime 2 of Event A (Lemma 6), and the trajectory change-of-measure lower bound (Lemma 7 & Theorem 2).

### Reference Benchmark Instance

Consider a $2$-arm unit-variance Gaussian bandit ($d = 2$) with true means $\mu_1 = 1$, $\mu_2 = 0$ (so $i^* = 1$, $\mu^* = 1$, $\Delta_1 = 0$, $\Delta_2 = 1$, and optimal leading coefficient $\sum_{i:\Delta_i>0} 2/\Delta_i = 2$). Equip both arms with an adversarial pessimistic proper Gaussian prior $\mu_{1,0} = \mu_{2,0} = -5$ and variance $v_{1,0} = v_{2,0} = 2$ (precision $\lambda_0 = \frac{1}{2}$), and fix margin $\varepsilon = \frac{1}{4} \in (0, \Delta_2/2)$.

## Common Mistakes

1. **Setting the split margin $\varepsilon = 0$ in Event A:** If one splits $\{A_t = i\}$ at the unshifted optimal mean $\mu^*$ (as in Lattimore's zero-margin analysis), then for large $s$, the optimal-arm index deficiency $-\frac{5}{2}\log\log x_h$ in Lemma 4(3) leaves a per-round failure probability of order $(\log x_h)^{5/2} / x_h$, whose integral $\int_{e^{18}}^{n} \frac{(\log x)^{5/2}}{x}\,dx = \Theta((\log n)^{7/2})$ diverges with $n$! Introducing a fixed margin $\varepsilon \in (0, \Delta_{\min}/2)$ adds $+\frac{\varepsilon}{2}\sqrt{s}$ to the Gaussian $z$-score in Regime 2, creating the cross-term $a\sqrt{\log x_h}$ that turns $x^{-1}(\log x)^{5/2}$ into the integrable function $x^{-1}(\log x)^{5/2} e^{-a\sqrt{\log x}}$.
2. **Overlooking why proper priors ($\lambda_0 > 0$) are essential in Regime 1 ($1 \le s < S_0$):** When the prior mean $\mu_{1,0} = -5 \ll \mu_1 = 1$ is strongly pessimistic, for small pull counts $s \ge 1$ the negative prior bias $\lambda_0(\mu_0 - \mu_1)/\sqrt{s}$ exceeds the positive margin $(\lambda_0 + s)\varepsilon/\sqrt{s}$, so the linear shift in $(\ast)$ is *negative* rather than positive! If the prior were improper ($\lambda_0 = 0$), $\beta_s = \sqrt{1 + \lambda_0/s}$ would equal $1$, and one could not rescue small-$s$ terms using variance shrinkage. Because the prior is proper ($\lambda_0 > 0$), the frequentist variance of $m_s$ is $\frac{s}{(\lambda_0+s)^2} = \frac{s}{\lambda_0+s} v_s < v_s$, multiplying the Gittins exploration bonus by $\beta_s = \sqrt{1 + \lambda_0/s} > 1$ and producing summable decay $x_h^{-(1 + \lambda_0/(2s))}$.
3. **Forgetting that $v_0$ may exceed $1$ at $s = 0$:** Lemma 4(3) requires $v \in (0, 1]$ (equivalently $t_0 = v^{-1} \ge 1$) so that $k = \lceil z^2 t_0/2 \rceil \ge 3$ and $k < \frac{2}{3} z^2 t_0$. At $s \ge 1$, $v_s = (\lambda_0 + s)^{-1} < 1$ holds automatically regardless of $v_0$, whereas at $s = 0$ we can have $v_0 = 2 > 1$! This is why Regime 0 ($s = 0$) is handled separately by Lemma 4(2) (using $k = 1$, valid for *every* $v_0 \in (0, \infty)$).
4. **Assuming the Lai–Robbins lower bound requires a single horizon-independent policy:** In FRL-335, the learner knows $n$, so each horizon $n$ defines a different policy $\pi_n$. Standard anytime-consistency formulations do not automatically apply without checking that uniform $o(n^\alpha)$ regret holds across all instances $\mu'$. Theorem 1 proves $R_{\mu'}(n) = O_{\mu'}(\log n)$ for every $\mu' \in \mathbb{R}^d$, and Theorem 2 uses the explicit finite-horizon density on $\mathbb{R}^n$ directly at each $n$.

## Questions

1. **Prophet upper bound at the tightest boundary $h = 2$ (Lemma 3):** Let $v = 1$, $h = 2$, and $z = \sqrt{2\log 2}$. Verify numerically that $z > 1$, compute $-z + (h - 1)\frac{\phi(z)}{z^2}$, and confirm it is strictly negative, thereby certifying $\alpha(1, 2) \le \sqrt{2\log 2}$.
2. **Two-stage stopping time at the boundary $x = e^{18}$ (Lemma 4(3)):** Set $v = \frac{1}{2}$ ($t_0 = 2$) and $h = \lceil 2 e^{18} \rceil$ so $u = \log(v h) \approx 18$. Compute $z = \sqrt{2u - 5\log u - 11}$, the stage-one sample size $k = \lceil z^2 t_0 / 2 \rceil$, $\sigma_k^2 = k/(t_0 + k)$, and the universal ratio $\frac{9\sqrt{3}\,e^{9/2}}{512\sqrt{\pi}}$. Verify that $1 \le k < h/2$ and $\sigma_k^2 \ge 3/4$.
3. **Computing the three-regime thresholds on the Reference Instance (Lemma 6):** For $\mu_1 = 1$, $\mu_0 = -5$, $\lambda_0 = \frac{1}{2}$, and $\varepsilon = \frac{1}{4}$:
   (a) Compute the regime cutoff $S_0 = \lceil 2\lambda_0|\mu_0 - \mu_1|/\varepsilon \rceil + 1$.
   (b) For $s = 1 \in \text{Regime 1}$, compute $\delta_1 = \lambda_0/s$, $\beta_1 = \sqrt{1 + \delta_1}$, the bias term $B_1$, and the decay exponent $1 + \delta_1/2$ in $x_h^{-(1 + \delta_1/2)}$. Confirm that the linear term in $(\ast)$ is negative at $s = 1$ yet the sum over $h \ge 1$ converges.
   (c) For $s = S_0 \in \text{Regime 2}$, compute $a = \varepsilon/(2\sqrt{2})$ and evaluate the integral upper bound $1440/a^7$ on $\int_{e^{18}}^\infty x^{-1}(\log x)^{5/2} e^{-a\sqrt{\log x}}\,dx$.
4. **Why the Regime 2 substitution $w = \sqrt{\log x}$ works:** Verify step by step that substituting $w = \sqrt{\log x}$ transforms $\int_{e^{18}}^\infty x^{-1}(\log x)^{5/2} e^{-a\sqrt{\log x}}\,dx$ into $2\int_{\sqrt{18}}^\infty w^6 e^{-a w}\,dw$, and evaluate $2\int_0^\infty w^6 e^{-a w}\,dw$ explicitly via integration by parts.
5. **Change-of-measure perturbation on the Reference Instance (Lemma 7 & Theorem 2):** For arm $i = 2$ ($\Delta_2 = 1$) and perturbation $\delta = \frac{1}{10}$, write the perturbed mean vector $\mu'$, compute the per-pull KL divergence $\frac{1}{2}(\mu_2 - \mu'_2)^2$, and verify the convexity bound $\mathbb{E}_{\mu'}[e^{\theta_n W}] < 2$ for $\theta_n = \log(\frac{\delta n}{R_{\mu'}(n) + 1})$.

## Worked answers

**1.** At $h = 2$, $\log 2 \approx 0.693147 > 0.5$, so $z = \sqrt{2\log 2} \approx 1.177410 > 1$. Since $e^{-z^2/2} = e^{-\log 2} = \frac{1}{2}$, we have
$$\phi(z) = \frac{1}{2\sqrt{2\pi}} \approx 0.199471, \qquad -z + (2 - 1)\frac{\phi(z)}{z^2} \approx -1.177410 + \frac{0.199471}{1.386294} \approx -1.03352 < 0.$$
Thus $\tilde{\mathbb{E}}[(\tilde{Z} - z)\tau] < 0$ for every random variable $1 \le \tau \le 2$, proving $\alpha(1, 2) \le \sqrt{2\log 2} \approx 1.17741$.

**2.** At $u = 18$, $\log 18 \approx 2.890372 < 3$, so
$$z^2 = 2(18) - 5\log 18 - 11 \approx 36 - 14.451859 - 11 = 10.548141 > 9 = \frac{u}{2} > 6, \qquad z \approx 3.247790.$$
With $t_0 = 2$:
- $z^2 t_0 / 2 = z^2 \approx 10.548141$, so $k = \lceil 10.548141 \rceil = 11$.
- $h = \lceil 2 e^{18} \rceil = 131{,}319{,}939$, so $1 \le 11 \ll h/2 \approx 6.57 \times 10^7$.
- $\sigma_{11}^2 = \frac{11}{2 + 11} = \frac{11}{13} \approx 0.846154 \ge \frac{3}{4} = 0.75$.
- The universal constant is $\frac{9\sqrt{3}\,e^{9/2}}{512\sqrt{\pi}} \approx \frac{9(1.732051)(90.017131)}{512(1.772454)} \approx \frac{1403.226}{907.496} \approx 1.546263 > 1$, confirming $(h - k)\mathbb{E}[(\tilde{M}_k - z)_+] > k z$ with over $54\%$ margin.

**3.** On the Reference Instance ($\mu_1 = 1$, $\mu_0 = -5$, $\lambda_0 = \frac{1}{2}$, $\varepsilon = \frac{1}{4}$):
- **(a)** $2\lambda_0|\mu_0 - \mu_1|/\varepsilon = 2(\frac{1}{2})(6)/(\frac{1}{4}) = 24$, so $S_0 = 24 + 1 = 25$. Thus Regime 1 covers $s \in \{1, \dots, 24\}$ and Regime 2 covers $s \ge 25$.
- **(b)** At $s = 1$: $\delta_1 = \frac{1/2}{1} = \frac{1}{2}$, $\beta_1 = \sqrt{3/2} \approx 1.224745 > 1$, and $B_1 = \frac{1}{2}|-5 - 1|/\sqrt{1} = 3$. The linear shift in $(\ast)$ is $\frac{3/2}{1}\cdot\frac{1}{4} + \frac{1}{2}(-6) = \frac{3}{8} - 3 = -\frac{21}{8} < 0$ (negative!). Nevertheless, because $\beta_1 > 1$, for large $h$ the tail decays at rate $x_h^{-(1 + \delta_1/2)} = x_h^{-5/4}$, which is integrable over $[X_1, \infty)$ ($\int_{X_1}^\infty x^{-5/4}\,dx = 4 X_1^{-1/4} < \infty$).
- **(c)** In Regime 2, $a = \frac{1/4}{2\sqrt{2}} = \frac{1}{8\sqrt{2}} \approx 0.088388$, so $a^{-7} = (8\sqrt{2})^7 = 2^{21}\cdot 2^{7/2} = 2^{24}\sqrt{2} \approx 2.37266 \times 10^7$ and $1440/a^7 \approx 3.4166 \times 10^{10}$—large, completely explicit, and strictly independent of $n$.

**4.** Let $w = \sqrt{\log x}$ on $[e^{18}, \infty)$. Then $\log x = w^2$, $x = e^{w^2}$, $dx = 2 w e^{w^2}\,dw = 2 w x\,dw$, so $\frac{dx}{x} = 2 w\,dw$, $(\log x)^{5/2} = w^5$, and the lower limit transforms from $x = e^{18}$ to $w = \sqrt{18}$. Hence
$$\int_{e^{18}}^\infty \frac{(\log x)^{5/2}}{x} e^{-a\sqrt{\log x}}\,dx = \int_{\sqrt{18}}^\infty w^5 e^{-a w}\cdot (2 w\,dw) = 2\int_{\sqrt{18}}^\infty w^6 e^{-a w}\,dw.$$
Since $w^6 e^{-a w} \ge 0$, this is bounded above by $2\int_0^\infty w^6 e^{-a w}\,dw$. Integrating by parts inductively ($\int_0^\infty w^m e^{-a w}\,dw = \frac{m}{a}\int_0^\infty w^{m-1} e^{-a w}\,dw$ with base case $\int_0^\infty e^{-a w}\,dw = \frac{1}{a}$) yields $2\cdot \frac{6!}{a^7} = \frac{2 \cdot 720}{a^7} = \frac{1440}{a^7}$.

**5.** With $\mu = (1, 0)$, $i = 2$, $\Delta_2 = 1$, and $\delta = \frac{1}{10}$:
- The perturbed instance is $\mu' = (1, 1.1)$, where arm $2$ is uniquely optimal with $\Delta'_1 = 0.1 = \delta$ and $\Delta'_2 = 0$.
- The per-pull Gaussian KL divergence is $\frac{1}{2}(\mu_2 - \mu'_2)^2 = \frac{1}{2}(1.1)^2 = 0.605$.
- For $W = 1 - N_2(n)/n \in [0, 1]$, we have $\mathbb{E}_{\mu'}[W] = \mathbb{E}_{\mu'}[N_1(n)]/n = R_{\mu'}(n)/(\delta n)$. Convexity of $u \mapsto e^{\theta_n u}$ on $[0, 1]$ gives $e^{\theta_n u} \le (1 - u)e^0 + u e^{\theta_n} = 1 + (e^{\theta_n} - 1)u$, so
  $$\mathbb{E}_{\mu'}[e^{\theta_n W}] \le 1 + (e^{\theta_n} - 1)\frac{R_{\mu'}(n)}{\delta n} \le 1 + \frac{\delta n}{R_{\mu'}(n) + 1}\cdot\frac{R_{\mu'}(n)}{\delta n} = 1 + \frac{R_{\mu'}(n)}{R_{\mu'}(n) + 1} < 2.$$
  Taking $\log$ gives $\log \mathbb{E}_{\mu'}[e^{\theta_n W}] < \log 2$, so Lemma 7(2) yields $\mathbb{E}_\mu[N_2(n)]/\log n \ge \frac{2}{(1.1)^2} - o(1) \approx 1.6529 - o(1)$, and sending $\delta \downarrow 0$ recovers the exact lower bound $2/\Delta_2^2 = 2$.
