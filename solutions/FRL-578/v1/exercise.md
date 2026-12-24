# Worked Examples: Exact Cramér Exponents and the Linear-Supermartingale Obstruction

This exercise works through two concrete instances of two-draw softmax policy gradient: a $K = 3$ bandit where all Cramér exponents have exact closed forms and $\Lambda > \min_{j \ge 2}\lambda(1, j)$, and a $K = 4$ bandit showing why no global linear-in-$\theta$ exponential supermartingale can prove the sharp upper exponent even along a single starvation ray.

---

## Part A: A Closed-Form $K = 3$ Instance Separating $\Lambda$ from $\min_{j \ge 2}\lambda(1, j)$

Consider $K = 3$ arms with reward laws on $[-1, 1]$:
- Arm $1$: deterministic $X_1 \equiv 0$ ($\mu_1 = 0$);
- Arm $2$: deterministic $X_2 \equiv -\frac{1}{3}$ ($\mu_2 = -\frac{1}{3}$);
- Arm $3$: $X_3 = +1$ with probability $\frac{1}{7}$ and $X_3 = -1$ with probability $\frac{6}{7}$ ($\mu_3 = -\frac{5}{7}$).

Use two-draw leave-one-out REINFORCE ($d = 1$) or group-mean centering ($d = 1/2$), starting from $\theta_0 = (0, 0, 0)$.

### Common Mistake

A tempting shortcut for bounding the probability that arm $3$ starves arm $1$ is to monitor only the single exponential supermartingale $U_n = \exp\!\big(-\frac{\lambda(1,3)}{\eta}\hat{\theta}_n(1)\big)$, which treats arm $2$ as irrelevant once arm $3$ takes the lead. That yields the upper bound $1 - \frac{\lambda(1, 3)}{3\eta}$—which is strictly too large! Why? Because the logits satisfy $\theta_t(1) + \theta_t(2) + \theta_t(3) = 0$. To drive the gap $\theta_t(3) - \theta_t(1)$ up to $3u$ (making the holding time between non-diagonal draws scale as $e^{3u}$), arm $3$ cannot merely push arm $1$ down to $-u$; it must **also** push arm $2$ down to $-u$, since if arm $2$ stayed near $0$, pairs $\{2, 3\}$ would keep firing at rate $O(1)$ and drag arm $3$ back down. Pushing arm $2$ down incurs an additional independent large-deviation cost $\lambda(2, 3) u / \eta$, raising the total ruin exponent from $\frac{\lambda(1, 3)}{3\eta}$ to $\frac{\lambda(1, 3) + \lambda(2, 3)}{3\eta} = \frac{\Lambda}{3\eta}$.

### Questions

1. Verify that the means are strictly decreasing and compute $\lambda(1, 2)$, $\lambda(1, 3)$, and $\lambda(2, 3)$ in closed form as functions of $d \in \{1, 1/2\}$.
2. Verify the Cauchy–Schwarz ultrametric inequality $\lambda(1, 3) \ge \min(\lambda(1, 2), \lambda(2, 3))$ and the optimal-arm bottleneck bound $\Lambda \le (K - 1)\min_{j \ge 2}\lambda(1, j)$ on this instance.
3. Compute $\Lambda$, the transition threshold $\Lambda / K$, and the exact regret exponent $1 - \Lambda / (3\eta)$ at $\eta = 3$ for $d = 1$. How does this compare with the prior upper bound $1 - \frac{\min_{j \ge 2}\lambda(1,j)}{3\eta}$? What happens at $\eta = 3$ if we switch from RLOO ($d = 1$) to group-mean centering ($d = 1/2$)?
4. Compute the tilted reward distribution $\tilde{\nu}_{2, 3}$ for pair $(2, 3)$ used in the lower bound, and verify directly that arm $3$ has strictly positive tilted drift $\tilde{\delta}_2 = \mathbb{E}_{\tilde{\nu}_{2,3}}[X_3 - X_2] > 0$.

---

## Part B: A $K = 4$ Obstruction to Global Linear Supermartingales

5. Suppose $M_n = \exp(c \cdot \hat{\theta}_n)$ with $c = (c_1, \dots, c_K) \in \mathbb{R}^K$ is a supermartingale for the embedded jump chain $\{\hat{\theta}_n\}$ at **every** state $\theta \in H = \{x \in \mathbb{R}^K : \sum_a x(a) = 0\}$. Show that $c$ must satisfy
   $$0 \le c_b - c_a \le \frac{\lambda(a, b)}{\eta} \qquad \text{for every } 1 \le a < b \le K.$$
6. Consider the $K = 4$, $d = 1$ instance with:
   - Arm $1$: $X_1 \equiv 0.75$ ($\mu_1 = 0.75$);
   - Arm $2$: $X_2 = +0.70$ w.p. $0.85$, $X_2 = -1.0$ w.p. $0.15$ ($\mu_2 = 0.445$);
   - Arm $3$: $X_3 \equiv 0.40$ ($\mu_3 = 0.40$);
   - Arm $4$: $X_4 = +1.0$ w.p. $0.45$, $X_4 = -0.8$ w.p. $0.55$ ($\mu_4 = 0.01$).
   Using the numerical Cramér roots $\lambda(1, 2) = \lambda(1, 3) = \infty$, $\lambda(2, 3) \approx 0.4477$, $\lambda(1, 4) \approx 6.3561$, $\lambda(2, 4) \approx 1.3820$, and $\lambda(3, 4) \approx 2.0941$, show that $\Lambda = \sum_{i=1}^3 \lambda(i, 4) \approx 9.8322$, yet **no** global linear supermartingale $\exp(c \cdot \hat{\theta}_n)$ achieves rate greater than $\frac{\lambda(1, 4) + 2\lambda(2, 4)}{4\eta} \approx \frac{9.1201}{4\eta} < \frac{\Lambda}{4\eta}$ along the arm-$4$ starvation ray $P_4 = (-1/4, -1/4, -1/4, 3/4)$. Explain how the proof of FRL-578 bypasses this obstruction.

---

## Worked answers
**1.** Clearly $\mu_1 = 0 > \mu_2 = -\frac{1}{3} > \mu_3 = \frac{1}{7} - \frac{6}{7} = -\frac{5}{7}$. Let $u := d\lambda / 2 > 0$.
- **Pair $(1, 2)$:** $X_1 - X_2 \equiv \frac{1}{3} > 0$ a.s., so $\phi_{1, 2}(u) = e^{-u/3} < 1$ for all $u > 0$. No positive root exists, so $\lambda(1, 2) = +\infty$.
- **Pair $(1, 3)$:** $X_1 - X_3$ equals $-1$ w.p. $\frac{1}{7}$ and $+1$ w.p. $\frac{6}{7}$, so
  $$\phi_{1, 3}(u) = \frac{1}{7} e^u + \frac{6}{7} e^{-u} = 1 \iff (e^u - 1)\!\left(\frac{1}{7} e^u - \frac{6}{7}\right) = 0 \iff e^u = 6.$$
  Thus $u_{1, 3} = \ln 6$ and $\lambda(1, 3) = \frac{2}{d}\ln 6$.
- **Pair $(2, 3)$:** $X_2 - X_3$ equals $-\frac{4}{3}$ w.p. $\frac{1}{7}$ and $+\frac{2}{3}$ w.p. $\frac{6}{7}$. Setting $w := e^{2u/3} > 1$:
  $$\phi_{2, 3}(u) = \frac{1}{7} w^2 + \frac{6}{7} w^{-1} = 1 \iff w^3 - 7w + 6 = 0 \iff (w - 1)(w - 2)(w + 3) = 0.$$
  The unique root $w > 1$ is $w = 2$, so $u_{2, 3} = \frac{3}{2}\ln 2$ and $\lambda(2, 3) = \frac{3}{d}\ln 2$.

**2.** For the triple $1 < 2 < 3$,
$$\min\!\big(\lambda(1, 2), \, \lambda(2, 3)\big) = \min\!\left(+\infty, \, \frac{3}{d}\ln 2\right) = \frac{\ln 8}{d} < \frac{\ln 36}{d} = \frac{2}{d}\ln 6 = \lambda(1, 3),$$
confirming the Cauchy–Schwarz ultrametric inequality. Moreover, $\lambda_{\min} = \min(\lambda(1, 2), \lambda(1, 3)) = \frac{\ln 36}{d}$ and
$$\Lambda = \min\!\big(\lambda(1, 2), \, \lambda(1, 3) + \lambda(2, 3)\big) = \frac{\ln 36 + \ln 8}{d} = \frac{\ln 288}{d} \le \frac{2\ln 36}{d} = (3 - 1)\lambda_{\min},$$
confirming Corollary 1.3 (since $288 < 36^2 = 1296$).

**3.** For $d = 1$:
- $\Lambda = \ln 288 \approx 5.66296$, and the transition threshold is $\Lambda / 3 = \frac{\ln 288}{3} \approx 1.88765$.
- At $\eta = 3 > \Lambda / 3$, the exact regret exponent is
  $$1 - \frac{\Lambda}{3\eta} = 1 - \frac{\ln 288}{9} \approx 0.37078.$$
- By contrast, the prior upper bound using $\lambda_{\min} = \lambda(1, 3) = \ln 36 \approx 3.58352$ gives $1 - \frac{\ln 36}{9} \approx 0.60183$, which is off by $+0.23105$.
- Switching to group-mean centering ($d = 1/2$) halves every step size ($\frac{\eta d}{2} = \frac{\eta}{4}$) and doubles every $\lambda(i, j)$, yielding $\Lambda = 2\ln 288 \approx 11.32592$ and threshold $\Lambda / 3 \approx 3.77531$. Hence $\eta = 3$ now lies **below** the transition threshold (outside the regime $\eta > \Lambda / K$ covered by FRL-578).

**4.** Under $\tilde{\nu}_{2, 3}$ (with $u_{2, 3} = \frac{3}{2}\ln 2$ and $w = e^{2u_{2,3}/3} = 2$), the probability weights of $X_3 = +1$ (where $X_2 - X_3 = -4/3$) and $X_3 = -1$ (where $X_2 - X_3 = +2/3$) are multiplied by $e^{4 u_{2,3}/3} = w^2 = 4$ and $e^{-2 u_{2,3}/3} = w^{-1} = 1/2$, respectively:
$$\tilde{\nu}_{2, 3}(X_3 = +1) = \frac{1}{7} \cdot 4 = \frac{4}{7}, \qquad \tilde{\nu}_{2, 3}(X_3 = -1) = \frac{6}{7} \cdot \frac{1}{2} = \frac{3}{7}.$$
Check normalization: $\frac{4}{7} + \frac{3}{7} = 1$. The tilted mean of $X_3 - X_2$ is
$$\tilde{\delta}_2 = \frac{4}{7}\!\left(1 - \left(-\frac{1}{3}\right)\right) + \frac{3}{7}\!\left(-1 - \left(-\frac{1}{3}\right)\right) = \frac{4}{7}\cdot\frac{4}{3} - \frac{3}{7}\cdot\frac{2}{3} = \frac{10}{21} > 0,$$
so under the tilted measure arm $3$ strictly outperforms arm $2$ in expectation!

**5.** At any state $\theta \in H$, the one-step conditional expectation of $M_{n+1}/M_n$ given $\{\hat{\theta}_n = \theta\}$ is
$$\sum_{1 \le a < b \le K} q_\theta(\{a, b\})\,\phi_{a, b}\!\left(\frac{d\eta}{2}(c_b - c_a)\right).$$
For any fixed pair $a < b$, by sending $\theta(a), \theta(b) \to +\infty$ while sending all other coordinates to $-\infty$ (maintaining $\sum_r \theta(r) = 0$), we can make $q_\theta(\{a, b\}) \to 1$. Hence the supermartingale property at every $\theta \in H$ requires $\phi_{a, b}\!\big(\frac{d\eta}{2}(c_b - c_a)\big) \le 1$ for every $a < b$.
- If $c_b - c_a < 0$, then $u := \frac{d\eta}{2}(c_b - c_a) < 0$, and Jensen's inequality gives $\phi_{a, b}(u) = \mathbb{E}[e^{|u|(X_a - X_b)}] \ge e^{|u|(\mu_a - \mu_b)} > 1$, impossible. Thus $c_b - c_a \ge 0$.
- For $c_b - c_a \ge 0$, Lemma 1.1(4) gives $\phi_{a, b}\!\big(\frac{d\eta}{2}(c_b - c_a)\big) \le 1 \iff \eta(c_b - c_a) \le \lambda(a, b) \iff c_b - c_a \le \lambda(a, b)/\eta$.

**6.** Since $\lambda(1, 2) = \lambda(1, 3) = \infty$, the sums for arms $j = 2$ and $j = 3$ are $+\infty$, while for $j = 4$ the sum is $\lambda(1, 4) + \lambda(2, 4) + \lambda(3, 4) \approx 9.8322 = \Lambda$. Along $P_4 = (-1/4, -1/4, -1/4, 3/4)$, any global linear supermartingale vector $c$ satisfies $c_1 \le c_2 \le c_3 \le c_4$ and $c_4 - c_i \le \lambda(i, 4)/\eta$. Because $c_2 \le c_3$ is forced by pair $\{2, 3\}$, we have $c_4 - c_3 \le c_4 - c_2 \le \lambda(2, 4)/\eta < \lambda(3, 4)/\eta$, so
$$c \cdot P_4 = \frac{(c_4 - c_1) + (c_4 - c_2) + (c_4 - c_3)}{4} \le \frac{\lambda(1, 4) + 2\lambda(2, 4)}{4\eta} \approx \frac{9.1201}{4\eta} < \frac{9.8322}{4\eta} = \frac{\Lambda}{4\eta}.$$
The proof of FRL-578 eliminates this spurious constraint by **filtering** the martingale: on any record interval where arm $4$ holds the lead, the pair $\{2, 3\}$ is $\delta_0 M$-inactive and contributes negligible displacement outside an event of probability $e^{-\Omega(\delta_0^2 M^2)}$. The filtered martingale $Q_{\text{stay}}^{(4)}$ ignores all increments from pairs not containing arm $4$—so pair $\{2, 3\}$ imposes **no** constraint on the weights $(\lambda(1, 4), \lambda(2, 4), \lambda(3, 4))$—recovering the exact rate $\frac{\lambda(1,4) + \lambda(2,4) + \lambda(3,4)}{4\eta} = \frac{\Lambda}{4\eta}$.
