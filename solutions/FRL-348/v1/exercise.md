# Worked Example: Adaptive Sign Certification vs. Hypercube Trade-Off for Two Arms

Take $K = 2$ unit-variance Gaussian arms with unknown means $\mu = (\mu_1, \mu_2) \in (\mathbb{R}\setminus\{0\})^2$ and threshold $0$. Focus on the four vertices of the unit hypercube
$$\mathcal{H}_2 := \{(+1, +1),\; (+1, -1),\; (-1, +1),\; (-1, -1)\} \subset (\mathbb{R}\setminus\{0\})^2.$$
On every vertex $s \in \mathcal{H}_2$, each arm has squared mean $s_i^2 = 1$, so:
- the **static oracle** allocates $T/2$ pulls to each arm and achieves error exponent $\Gamma_{\mathrm{sp}}(s) = \frac{1}{2(1^{-2} + 1^{-2})} = \frac{1}{4}$;
- the **pointwise supremum over consistent learners** is $\sup_{A \text{ consistent}} \Gamma_A(s) = \frac{1}{2}\min(s_1^2, s_2^2) = \frac{1}{2}$;
- the **uniform hypercube minimax ceiling** is $\frac{2K}{(K+1)^2}\big|_{K=2} = \frac{4}{9} < \frac{1}{2}$.

## Common Mistake

A natural misconception borrowed from fixed-confidence bandits—and from the local hyperplane argument of Degenne (2023)—is to think that **no** consistent fixed-budget learner can beat the static oracle rate $\Gamma_{\mathrm{sp}}(\mu) = (2\sum_{i=1}^K \mu_i^{-2})^{-1}$, or conversely that an adaptive learner tracking empirical variances/gaps (like APT or a Track-and-Stop variant) can match the best consistent exponent everywhere. Both intuitions fail in Gaussian thresholding:

1. **Adaptivity beats the static oracle everywhere pointwise.** Even at $K = 2$, the static oracle on $(+1, +1)$ splits the budget $50/50$, wasting half its pulls on an arm that already looks overwhelmingly positive; hence its exponent is only $1/4$. In contrast, an adaptive learner can certify arm $1$ as positive in $O(T^{3/4})$ pulls and devote nearly all $T$ pulls to arm $2$, boosting the exponent on $(+1, +1)$ all the way from $1/4$ to $1/2$ while remaining globally consistent on all of $(\mathbb{R}\setminus\{0\})^2$.
2. **Yet no single learner can reach $1/2$ on all four vertices of $\mathcal{H}_2$.** Because the learner does not know which orthant it is in before sampling, whichever arm $J \in \{1, 2\}$ receives at most $T/3$ pulls during the first $t_1 = \lfloor 2T/3 \rfloor$ rounds can suffer a concealed sign reversal during the remaining $t_2 = T - t_1 \approx T/3$ rounds under an adversarial tilted measure $\mathbb{Q}$, capping $\min_{s \in \mathcal{H}_2} \Gamma_A(s)$ at $4/9$.

## Questions

1. **Static oracle vs. pointwise supremum.** For $K = 2$ and $\mu = (1, \varepsilon)$ with $\varepsilon > 0$, compute $\Gamma_{\mathrm{sp}}(\mu)$, the pointwise supremum $\frac{1}{2}\min(\mu_1^2, \mu_2^2)$, and their ratio as $\varepsilon \to 0^+$ and as $\varepsilon = 1$. Why does the limit $\varepsilon \to 0^+$ show that Degenne's local bound $\inf_\mu \Gamma_A(\mu)/\Gamma_{\mathrm{sp}}(\mu) \le 1$ cannot by itself refute $\Gamma_{A^\star}(\mu) = \frac{1}{2}\min_i \mu_i^2$?
2. **Tracing the sequential certification family $A^{(+1,+1)}$.** For $K = 2$, target sign $s = (+1, +1)$, and budget $T = 10{,}000$, compute $r_T = \lfloor\sqrt{T}\rfloor$, $B_T = T - 2r_T$, and $\Delta_T = T^{3/4}$. Explain why $A^{(+1,+1)}$ still has error probability tending to $0$ on the **opposite** instance $\mu = (-1, -1)$, and compute the upper bound on $p_{A^{(+1,+1)}, T}(-1, -1)$ given by Proposition 4.2.
3. **Why the combinatorial lower bound holds for every recommender.** For $K = 2$, any observed arm sums $y = (y_1, y_2) \in \mathbb{R}^2$, any recommendation $\hat{s} \in \{-1, +1\}^2$, and $j = 2$, verify directly that
   $$\sum_{s \in \{-1,+1\}^2 \setminus \{\hat{s}\}} \exp(s_1 y_1 + s_2 y_2) \ge \exp(y_1 - |y_2|).$$
4. **Checking the two-phase deterministic drift balance for $K = 2$.** Set $t_1 = \lfloor 2T/3 \rfloor$, $t_2 = T - t_1$, and $\alpha = \frac{K-1}{K+1} = \frac{1}{3}$. Let $J \in \{1, 2\}$ be the arm with fewer pulls in rounds $1, \dots, t_1$, and write $m^{(1)}, m^{(2)}$ for its Phase 1 and Phase 2 pull counts and $S^{(1)} = t_1 - m^{(1)}$, $S^{(2)} = t_2 - m^{(2)}$ for the other arm's pull counts. Prove both cases ($m^{(1)} \ge m^{(2)}$ and $m^{(1)} < m^{(2)}$) of
   $$S^{(1)} + S^{(2)} - |m^{(1)} - m^{(2)}| \ge \frac{1}{3} T - 2,$$
   and verify how combining this with $-\frac{1}{2} T$ and $-\frac{\alpha^2}{2} T$ produces the exact exponent $\frac{4}{9}$.
5. **Tightness intuition for $4/9$ at $K = 2$.** Consider the greedy "pull the smaller $|Y_i|$" policy at $K = 2$ on $\mu = (+1, +1)$: suppose on a rare trajectory the two sums equalize at $Y_1(T) = Y_2(T) = 0$, or one sum stays at $0$ while the other drifts positively. Compute the Gaussian rate cost of keeping $Y_1(t) = Y_2(t) \approx \beta t$ until time $t_1 = \gamma T$ and then holding $Y_2(T) = 0$ (while $Y_1$ continues at drift $+1$ or $+\beta$). What choice of $(\gamma, \beta)$ minimizes the total quadratic action $\frac{1}{2}\int_0^T (d_t - 1)^2\,dt$ subject to forcing a tie at time $T$?

## Worked answers

**1.** For $\mu = (1, \varepsilon)$ with $\varepsilon \in (0, 1]$:
- $\Gamma_{\mathrm{sp}}(1, \varepsilon) = \frac{1}{2(1 + \varepsilon^{-2})} = \frac{\varepsilon^2}{2(1 + \varepsilon^2)}$, while $\sup_{A \text{ consistent}} \Gamma_A(1, \varepsilon) = \frac{1}{2}\min(1, \varepsilon^2) = \frac{\varepsilon^2}{2}$.
- Their ratio is
  $$\frac{\frac{1}{2}\min(\mu_1^2, \mu_2^2)}{\Gamma_{\mathrm{sp}}(\mu)} = 1 + \varepsilon^2.$$
  At $\varepsilon = 1$ (equal magnitudes), the ratio is $2$ ($\frac{1}{2}$ vs. $\frac{1}{4}$). As $\varepsilon \to 0^+$, the ratio converges to $1$.
- Consequently, even if a hypothetical algorithm $A^\star$ achieved $\Gamma_{A^\star}(\mu) = \frac{1}{2}\min(\mu_1^2, \mu_2^2)$ everywhere, its infimum ratio $\inf_\mu \Gamma_{A^\star}(\mu)/\Gamma_{\mathrm{sp}}(\mu)$ would still equal $1$. Thus Degenne's local hyperplane bound ($\inf_\mu \Gamma_A(\mu)/\Gamma_{\mathrm{sp}}(\mu) \le 1$) is already satisfied by $\frac{1}{2}\min_i \mu_i^2$ and cannot rule out universal optimality—one needs a separate global obstruction such as the hypercube ceiling $\frac{4}{9} < \frac{1}{2}$.

**2.** At $K = 2$ and $T = 10{,}000 \ge (2+1)^2 = 9$:
- $r_T = \lfloor \sqrt{10{,}000} \rfloor = 100$,
- $B_T = 10{,}000 - 2 \cdot 100 = 9{,}800$,
- $\Delta_T = 10{,}000^{3/4} = 1{,}000$.

On $\mu = (-1, -1)$, the true sign is $(-1, -1) \neq (+1, +1)$. Arm $1$ has negative drift $-1$, so to be falsely certified ($Y_1 \ge 1{,}000$ at some $n \in \{1, \dots, 10{,}000\}$), a mean-$-n$ Gaussian must exceed $+1{,}000$; for every $n \ge 1$, the Chernoff probability is at most $\exp(-(1000 + n)^2/(2n)) \le \exp(-1000^2 / (2 \cdot 10000)) = e^{-50}$. If arm $1$ is not falsely certified, then both arms remain uncertified and Phase 2 allocates at least $r_T = 100$ pulls to each arm, so each arm's empirical sign errs at any $n \in \{100, \dots, 10000\}$ with probability at most $\exp(-n/2) \le e^{-50}$. Proposition 4.2's union bound gives
$$p_{A^{(+1,+1)}, 10000}(-1, -1) \le 2 \cdot 10{,}000 \cdot e^{-50} + 2 \cdot 10{,}000 \cdot e^{-50} = 40{,}000\, e^{-50} \approx 7.7 \times 10^{-18}.$$
More generally, for every $\mu \in (\mathbb{R}\setminus\{0\})^2$, $p_{A^{(+1,+1)}, T}(\mu) \le 2T e^{-\sqrt{T}/2} + 2T e^{-\lfloor\sqrt{T}\rfloor \mu_{\min}^2 / 2} \to 0$, proving global consistency.

**3.** The two vertices $s^{(+)} = (+1, +1)$ and $s^{(-)} = (+1, -1)$ are distinct elements of $\{-1, +1\}^2$. Hence regardless of which vertex $\hat{s} \in \{-1, +1\}^2$ the learner recommends, at least one of $s^{(+)}, s^{(-)}$ belongs to $\{-1, +1\}^2 \setminus \{\hat{s}\}$. Call that element $s^\star$. Since every term $\exp(s_1 y_1 + s_2 y_2)$ is positive and $s^\star_1 = +1$ while $s^\star_2 \in \{-1, +1\}$,
$$\sum_{s \neq \hat{s}} \exp(s_1 y_1 + s_2 y_2) \ge \exp(y_1 + s^\star_2 y_2) \ge \exp(y_1 - |y_2|).$$

**4.** We have $S^{(1)} + m^{(1)} = t_1$, $S^{(2)} + m^{(2)} = t_2 = T - t_1$, $m^{(1)} \le t_1 / 2 \le T / 3$ (since $J$ is the least-pulled of the $2$ arms in Phase 1 and $t_1 = \lfloor 2T/3 \rfloor \le 2T/3$), and $t_1 > 2T/3 - 1$.
- *Case 1 ($m^{(1)} \ge m^{(2)}$):*
  $$S^{(1)} + S^{(2)} - (m^{(1)} - m^{(2)}) = (t_1 - m^{(1)}) + (t_2 - m^{(2)}) - m^{(1)} + m^{(2)} = T - 2m^{(1)} \ge T - \frac{2}{3} T = \frac{1}{3} T > \frac{1}{3} T - 2.$$
- *Case 2 ($m^{(1)} < m^{(2)}$):* Since $m^{(2)} \le t_2 = T - t_1$,
  $$S^{(1)} + S^{(2)} - (m^{(2)} - m^{(1)}) = (t_1 - m^{(1)}) + (t_2 - m^{(2)}) - m^{(2)} + m^{(1)} = T - 2m^{(2)} \ge T - 2(T - t_1) = 2t_1 - T > \frac{4}{3} T - 2 - T = \frac{1}{3} T - 2.$$

Multiplying by $\alpha = 1/3 \in (0, 1)$, subtracting $\frac{\alpha^2}{2} T = \frac{1}{18} T$, and adding the prefactor $-\frac{1}{2} T$ gives
$$-\frac{1}{2} T + \frac{1}{3}\!\left(\frac{1}{3} T - 2\right) - \frac{1}{18} T = \left(-\frac{1}{2} + \frac{1}{9} - \frac{1}{18}\right) T - \frac{2}{3} = -\frac{4}{9} T - \frac{2}{3} \ge -\frac{4}{9} T - 2.$$
Together with the $-3\sqrt{T}$ Cauchy–Schwarz noise penalty and the $2^{-2} = 1/4$ prior weight, this yields $\bar{p}_T(A_T) \ge \frac{1}{4}\exp(-\frac{4}{9} T - 3\sqrt{T} - 2)$ for every budget $T \ge 2$ and every adaptive randomized policy $A_T$.

**5.** Under $\mu = (+1, +1)$, suppose during the first $\gamma T$ rounds both arms are pulled equally ($\frac{\gamma}{2} T$ times each) and experience identical tilted empirical drift $\beta \in [0, 1]$ (so $Y_1(\gamma T) = Y_2(\gamma T) = \frac{\gamma \beta}{2} T$), and during the remaining $(1 - \gamma) T$ rounds the greedy learner pulls arm $2$ exclusively while arm $2$ drifts down from $\frac{\gamma \beta}{2} T$ to $0$, requiring Phase-2 drift $-\frac{\gamma \beta}{2(1-\gamma)}$ on arm $2$. The quadratic large-deviation action (KL divergence cost from $\mu = (+1, +1)$) per unit time is
$$I(\gamma, \beta) = \frac{\gamma}{2}(1 - \beta)^2 + \frac{1 - \gamma}{2}\!\left(1 + \frac{\gamma \beta}{2(1 - \gamma)}\right)^2.$$
Minimizing $I(\gamma, \beta)$ over $\beta$ for fixed $\gamma \in (0, 1)$ gives the stationarity condition
$$\frac{\partial I}{\partial \beta} = -\gamma(1 - \beta) + \frac{\gamma}{2}\!\left(1 + \frac{\gamma\beta}{2(1-\gamma)}\right) = \gamma\!\left(-\frac{1}{2} + \beta\,\frac{4 - 3\gamma}{4(1-\gamma)}\right) = 0,$$
whose unique solution is $\beta^\star(\gamma) = \frac{2(1-\gamma)}{4 - 3\gamma}$. Substituting $\beta^\star(\gamma)$ back into $I$ yields
$$I(\gamma, \beta^\star(\gamma)) = \frac{\gamma}{2}\left(\frac{2 - \gamma}{4 - 3\gamma}\right)^2 + \frac{1 - \gamma}{2}\left(\frac{4 - 2\gamma}{4 - 3\gamma}\right)^2 = \frac{(2 - \gamma)^2(\gamma + 4(1 - \gamma))}{2(4 - 3\gamma)^2} = \frac{(2 - \gamma)^2}{2(4 - 3\gamma)}.$$
Differentiating with respect to $\gamma$ gives
$$\frac{d}{d\gamma}\frac{(2 - \gamma)^2}{2(4 - 3\gamma)} = \frac{(2 - \gamma)(3\gamma - 2)}{2(4 - 3\gamma)^2} = 0,$$
whose unique minimum on $(0, 1)$ occurs at $\gamma^\star = \frac{2}{3}$, with $\beta^\star(\frac{2}{3}) = \frac{1}{3}$, Phase-2 drift $-\frac{\gamma^\star \beta^\star}{2(1 - \gamma^\star)} = -\frac{1}{3}$, and optimal action
$$I\!\left(\frac{2}{3}, \frac{1}{3}\right) = \frac{1}{2}\cdot\frac{2}{3}\left(\frac{2}{3}\right)^2 + \frac{1}{2}\cdot\frac{1}{3}\left(\frac{4}{3}\right)^2 = \frac{4}{27} + \frac{8}{27} = \frac{4}{9}.$$
Thus the two-phase change-of-measure parameters $t_1 = \lfloor \frac{K}{K+1} T \rfloor$ and $\alpha = \frac{K-1}{K+1}$ in Theorem 2 arise directly from the exact large-deviation saddle point forcing a tie against the greedy learner.
