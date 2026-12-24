# Worked Example & Regime Predictions — FRL-500 v1

## 1. Worked 3-Action Forward-KL Water-Filling Example

Take $S = 1$ context, $A = 3$ actions ($m = 1$ active pair $\{1, 2\}$ plus $d = 1$ dummy action $3$), inverse regularization strength $\eta = 100$, and coverage budget $C = 100$.

For any reward gap $\Delta \in (0, 1/4)$, our hard-instance construction chooses:
$$
\alpha = \frac{C}{2} + \frac{1}{2(2\eta\Delta + C^{-1})}, \qquad
\beta = \frac{1}{\eta(\frac{1}{2} + \Delta) + C^{-1}}, \qquad
p = \frac{1 - \beta}{\alpha - \beta},
$$
logging/reference policy $b = (\frac{p}{2},\, \frac{p}{2},\, 1 - p)$, and reward vector $r^{(+)} = (\frac{1}{2} + \Delta,\, \frac{1}{2} - \Delta,\, 0)$ (compared against the symmetric prior mean $r^{(0)} = (\frac{1}{2},\, \frac{1}{2},\, 0)$).

### Why coordinate-wise Assouad collapses below $n \asymp \eta^2 C^3 S A$

Compare two quantities at $\eta = 100$, $C = 100$ (where $\frac{1}{\eta C} = 10^{-4}$ and $\frac{1}{\eta} = 10^{-2}$) across three values of $\Delta$:

| Regime & gap $\Delta$ | $2\eta C \Delta$ | $\eta \Delta$ | $\pi^* = (M_+, M_-, M_0)$ | Unconstrained harmonic mass $2 x^*$ | Global-simplex mass $M$ of $\pi^{(0)}$ | Decoupled Assouad pair gap | True global gap $v(1) - v(0)$ | Ratio True / Assouad |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| **Fast** ($\Delta = 2.5 \times 10^{-5}$) | $0.5$ | $0.0025$ | $(0.5881, 0.3921, 0.0198)$ | $0.9410$ | $0.9802$ | $2.40 \times 10^{-6}$ | $2.50 \times 10^{-6}$ | **$1.04\times$** |
| **Intermediate window** ($\Delta = 10^{-3}$) | $20$ | $0.1$ | $(0.9359, 0.0446, 0.0196)$ | $0.1702$ | $0.9804$ | $1.64 \times 10^{-4}$ | $7.27 \times 10^{-4}$ | **$4.44\times$** |
| **Deep slow** ($\Delta = 10^{-2}$) | $200$ | $1.0$ | $(0.9759, 0.0049, 0.0192)$ | $0.0193$ | $0.9804$ | $3.83 \times 10^{-4}$ | $9.33 \times 10^{-3}$ | **$24.33\times$** |

Look closely at what happens as $2\eta C \Delta$ crosses $1$:
1. **In the fast regime** ($2\eta C \Delta = 0.5$), $M_+ = 0.5881$ and $M_- = 0.3921$ are comparable, so the unconstrained harmonic-mean minimizer $x^* = \frac{2 M_+ M_-}{M_+ + M_-} = 0.4705$ keeps active mass $2 x^* = 0.9410$, nearly matching $\pi^{(0)}$'s true active mass $M = 0.9802$. Coordinate-wise Assouad is virtually sharp ($1.04\times$).
2. **In the intermediate window** ($\Delta = 10^{-3}$, where $\frac{1}{\eta C} \ll \Delta \ll \frac{1}{\eta}$ so $2\eta C \Delta = 20 \gg 1$ even though $\eta \Delta = 0.1 \ll 1$), $M_-$ drops to $0.0446$, dragging the unconstrained harmonic mass down to $2 x^* = 0.1702$. Yet under the **global simplex constraint**, $\pi^{(0)}$ cannot dump mass onto the reward-$0$ dummy action and retains $M = 0.9804$, so $v(1) - v(0) = 7.27 \times 10^{-4} \approx 0.727\Delta$ is already linear in $\Delta$—confirming **no fourth intermediate regime exists**.
3. **In the deep slow regime** ($\Delta = 10^{-2}$, $2\eta C \Delta = 200$), the unconstrained harmonic mass collapses $50\times$ to $2 x^* = 0.0193$, capping decoupled Assouad at $\approx \frac{\log(200)}{2\eta C} = 3.83 \times 10^{-4}$. Meanwhile, in the exact Bregman decomposition of $v(1) - v(0)$, the bad-arm term $\frac{p}{2\eta}\phi(\frac{M}{2 M_-}) = 9.305 \times 10^{-3}$ carries **99.8%** of the true gap $9.326 \times 10^{-3}$ because $\frac{p}{2\eta}\cdot\frac{M(2\eta\Delta + C^{-1})}{p} = M\Delta + \frac{M}{2\eta C}$ cancels both $p$ and $\eta$ identically!

---

## 2. Falsifiable Sample-Size Transition Prediction

Consider an offline tabular forward-KL benchmark with $S = 1$, $A = 21$ actions, $\eta = 100$, and coverage $C = 10$ (so $n_1 = C S A = 210$ and $n_2 = \eta^2 C^3 S A = 2.1 \times 10^8$).

- **Prediction 1 (Three slopes in $n$):** Sweeping $n$ across $10^1 \to 10^{11}$ on the hard family using the coverage-capped Laplace plug-in estimator exhibits three distinct log-log risk regimes: flat slope $0$ below $n \sim 2 \times 10^2$, slope $-1/2$ across $10^3 \lesssim n \lesssim 10^7$, and steepening to slope $-1$ once $n \gtrsim 2 \times 10^8$.
- **Prediction 2 (Cubic coverage shift vs. quadratic regularization shift):**
  - **Doubling the coverage budget $C \mapsto 2 C$** (e.g., making rare good actions half as likely under $b$) shifts the fast-to-slow crossover sample size $n_2 \asymp \eta^2 C^3 S A$ upward by a factor of **$8\times$** (whereas under reverse KL it shifts by only $2\times$), increases the fast-regime risk by **$4\times$**, and increases the slow-regime risk by only **$\sqrt{2}\times$**.
  - **Doubling inverse regularization $\eta \mapsto 2\eta$** (halving the KL penalty weight) shifts the fast-to-slow crossover upward by **$4\times$**, doubles the fast-regime risk, and leaves the slow-regime risk unchanged.

---

## 3. Common Mistakes

1. **Importing the reverse-KL crossover $n \asymp \eta^2 C S A$:** Under reverse KL, the fast rate is $\widetilde{\Theta}(\eta S A C / n)$, which meets $\sqrt{C S A / n}$ at $n \asymp \eta^2 C S A$. Under forward KL, the fast rate carries a $C^2$ penalty ($\eta S A C^2 / n$), shifting the crossover by an extra factor of $C^2$ to $n \asymp \eta^2 C^3 S A$.
2. **Dropping the global simplex constraint in an Assouad lower bound:** Treating each pair's Bregman loss independently allows $\hat\pi$ to pick the unconstrained harmonic mean $x^* \approx 2 M_-$, destroying the $\Omega(\Delta)$ lower bound whenever $2\eta C \Delta \gg 1$.
3. **Assuming the learner's policy $\hat\pi$ is constrained to $\max_{s, a} \hat\pi(a \mid s)/b(a \mid s) \le C$:** Coverage constrains only $\pi^*_I$. In the lower bound, allowing unconstrained $\hat\pi$ is crucial: an estimator could place mass $1 - \frac{1}{\eta}$ on the empirical winner arm, which would break a naive $\Delta \asymp \sqrt{CSA/n}$ construction via $\sqrt{\log A}$ extreme-value amplification across $A$ arms. Scaling $\Delta \asymp (L_m\sqrt{1 + n/(CSA)})^{-1}$ neutralizes all $m$ arms simultaneously.

---

## Worked answers
### Questions

1. For $S = 1, A = 3, \eta = 100, C = 100$, verify that $\lambda^* = \frac{1}{2} + \Delta + (\eta C)^{-1}$ makes $\pi^*_\sigma$ sum to $1$ and attain exact coverage $C^* = C$ for every $\Delta \in (0, 1/4)$.
2. At $\Delta = 10^{-3}$ ($\eta = 100, C = 100$), compute $\lambda^*, M_+, M_-, M_0$, and explain why $2\eta C \Delta = 20 \gg 1$ while $\eta \Delta = 0.1 \ll 1$ still produces a linear-in-$\Delta$ value gap $v(1) - v(0)$.
3. For the Laplace-smoothed reward estimator $\hat{r}(s, a) = \frac{1/2 + \sum R_i}{N(s, a) + 1}$, why does the conditional MSE bound $\mathbb{E}[(\hat{r} - r)^2 \mid N = k] \le \frac{1}{4(k+1)}$ hold for *arbitrary* $[0, 1]$ reward laws and all $k \ge 0$ (including $k = 0$)?
4. If an engineer weakens forward-KL regularization by doubling $\eta$ while also moving to a behavior policy with $2\times$ worse coverage $C$, by what factor does the minimum sample size needed to enter the fast $1/n$ regime increase?
5. Why can no algorithm avoid a $\mathrm{polylog}(A)$ discrepancy against the constant bound $1$ at $n = 2 A$ when $S = 1, C = 4$, and $\eta \to \infty$?

### Worked Answers

**1.** With $m = 1, d = 1$, $b = (\frac{p}{2}, \frac{p}{2}, 1 - p)$, and rewards $(\frac{1}{2} + \Delta, \frac{1}{2} - \Delta, 0)$:
- Good arm: $\eta(\lambda^* - r_1) = C^{-1}$, so $\pi^*_1 / b_1 = C$ and $\pi^*_1 = \frac{p C}{2}$.
- Bad arm: $\eta(\lambda^* - r_2) = 2\eta\Delta + C^{-1} > C^{-1}$, so $\pi^*_2 / b_2 = (2\eta\Delta + C^{-1})^{-1} < C$ and $\pi^*_2 = \frac{p}{2(2\eta\Delta + C^{-1})}$.
- Dummy arm: $\eta(\lambda^* - 0) = \eta(\frac{1}{2} + \Delta) + C^{-1} = \beta^{-1} > 2$, so $\pi^*_3 / b_3 = \beta < \frac{1}{2} < C$ and $\pi^*_3 = (1 - p)\beta$.

Summing gives $\pi^*_1 + \pi^*_2 + \pi^*_3 = p\alpha + (1 - p)\beta = \frac{1 - \beta}{\alpha - \beta}\alpha + \frac{\alpha - 1}{\alpha - \beta}\beta = 1$, and $\max_a \pi^*_a / b_a = C$.

**2.** Substituting $\eta = 100, C = 100, \Delta = 10^{-3}$ gives $\lambda^* = 0.5011$, $\alpha = 50 + \frac{1}{2(0.21)} \approx 52.3810$, $\beta = \frac{1}{50.11} \approx 0.019956$, and $p \approx 0.018717$, yielding $\pi^* \approx (0.9359, 0.0446, 0.0196)$. Meanwhile $\pi^{(0)}$ solves $\frac{p}{100(\lambda_0 - 0.5)} + \frac{1-p}{100\lambda_0} = 1$, giving $\lambda_0 \approx 0.500191$ and active mass $M \approx 0.9804$. Thus $x_- = \frac{M}{2 M_-} \approx 10.999 > 4$, so $\phi(x_-) \ge \frac{x_-}{4}$ and the single bad-arm term contributes $\frac{p}{2\eta}\phi(x_-) \approx 7.11 \times 10^{-4}$ (out of $v(1) - v(0) \approx 7.27 \times 10^{-4}$), canceling both $p$ and $\eta$ to yield $\Omega(\Delta)$.

**3.** For any random variable $R \in [0, 1]$ with mean $r$, $R^2 \le R$ implies $\mathrm{Var}(R) = \mathbb{E}[R^2] - r^2 \le r(1 - r) \le \frac{1}{4}$. Also $(\frac{1}{2} - r)^2 \le \frac{1}{4}$ for every $r \in [0, 1]$. Therefore, for every $k \ge 0$,
$$
\mathbb{E}\!\left[(\hat{r} - r)^2 \,\middle|\, N = k\right]
= \frac{(\frac{1}{2} - r)^2 + k\,\mathrm{Var}(R)}{(k + 1)^2}
\le \frac{\frac{1}{4} + k \cdot \frac{1}{4}}{(k + 1)^2}
= \frac{1}{4(k + 1)}.
$$
Equality holds at $k = 0$ and $r \in \{0, 1\}$.

**4.** The fast-to-slow crossover scales as $n_2 \asymp \eta^2 C^3 S A$. Doubling $\eta$ multiplies $n_2$ by $2^2 = 4$, and doubling $C$ multiplies $n_2$ by $2^3 = 8$, for a combined increase of **$32\times$** in the sample size required to reach the fast $1/n$ regime.

**5.** Because the good-action set $G = \{a : \pi^*_I(a) \ge \frac{1}{2} b(a)\}$ carries $b$-mass at least $\frac{1}{2C} = \frac{1}{8}$, a balls-into-bins maximum-load effect at $n = 2 A$ produces $\Theta(\mathrm{polylog}(A))$ arms in a shared $b$-bucket that are visited $k = \Theta(\frac{\log A}{\log\log A})$ times. Selecting the LCB winner among $\widetilde{O}(C)$ such high-count arms (chosen by counts alone, before inspecting rewards) and mixing $(1 - \frac{1}{\eta})\delta_{\hat{a}} + \frac{1}{\eta} b$ attains excess risk $O(\frac{\log\log A}{\sqrt{\log A}} + \frac{\log\eta}{\eta}) = o(1)$, proving that the $\mathrm{polylog}(A)$ separation from constant risk at $n \asymp C A$ is genuinely unavoidable.
