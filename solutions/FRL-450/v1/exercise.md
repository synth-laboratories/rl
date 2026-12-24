# Worked Example: Count-Cap Bounds and the Two-Arm Bellman Sandwich

Consider the three-arm Gaussian instance $\mu = (2, 1, 0)$ (so arm $X = 1$ has mean $2$, arm $Y = 2$ has mean $1$, and arm $Z = 3$ has mean $0$, with $\Delta_{\min} = 1$ and $\Delta_{\max} = 2$). Suppose at some intermediate time in an exact finite-horizon Bayes optimal run we reach the posterior state
$$m = (m_X, m_Y, m_Z) = (2, 1, 0), \qquad N = (N_X, N_Y, N_Z) = (200, 200, 4)$$
with $r = 4$ pulls remaining (horizon $T = 200 + 200 + 4 + 4 = 408$).

## Common Mistake

A tempting heuristic is that once arm $Z$ has empirical mean $0$—a full $2$ units behind the leader $X$—pulling $Z$ should be dominated by pulling $X$ or $Y$ because $Y$ is closer to $X$ ($m_X - m_Y = 1 < 2 = m_X - m_Z$). Why does exact Bayesian lookahead disagree? Because both $X$ and $Y$ already have $200$ observations, their posterior difference $\theta_Y - \theta_X \sim \mathcal{N}(-1, 0.01)$ is $10$ standard deviations below zero, so arm $Y$ has posterior expected overshoot $\varepsilon_{Y, X} < 10^{-23}$ and is nearly irrelevant to the terminal maximum. By contrast, arm $Z$ has only $4$ observations (posterior variance $0.25$), so its upper tail is far heavier than $Y$'s: the $4$ remaining pulls reduce $Z$'s variance from $1/4$ to $1/8$ (a variance drop of $0.125$), giving $Z$ a much larger value of information than either $X$ or $Y$.

The same mechanism explains why **tied suboptimal arms** break the proof: if instead $m = (0, 0, 2)$ had two heavily pulled arms with equal means $m_X = m_Y = 0$ and $N_X = N_Y = 200$, then $\theta_Y - \theta_X \sim \mathcal{N}(0, 0.01)$ has overshoot $\varepsilon_{Y, X} = \frac{0.1}{\sqrt{2\pi}} \approx 0.04$, which is orders of magnitude larger than the $2$-arm signal for a starved third arm.

## Questions

1. **Deterministic Count-Cap check:** Suppose at some state with $r = 10$ pulls remaining, the pull counts are $N_X = 60$, $N_Y = 15$, $N_Z = 15$ (so $T = 100$). Use the Universal Count-Cap Theorem (Theorem 2.6 of [the manuscript](manuscript.md)) to prove that arm $X$ is strictly suboptimal—regardless of the empirical means $(m_X, m_Y, m_Z)$. What deterministic upper bound on $N_{(1)}(100)$ and lower bound on $N_{(2)}(100)$ does Corollary 2.7 give for $T = 100$?
2. **Dominance error $\varepsilon_{Y, X}$:** At the state $m = (2, 1, 0)$, $N = (200, 200, 4)$, compute $\sigma_{XY} = \sqrt{1/N_X + 1/N_Y}$, the standardized gap $(m_X - m_Y)/\sigma_{XY}$, the exact dominance error $\varepsilon_{Y, X}(m, N) = \sigma_{XY}\psi((m_X - m_Y)/\sigma_{XY})$, and the elementary upper bound from Lemma 3.1(3).
3. **Auxiliary two-arm closed form:** At the same state with $r = 4$ remaining pulls, verify the hypothesis $N_Z + r \le \frac{1}{2} N_X$ of Lemma 3.3, compute the three effective variances $v_Z, v_X, v_Y$ in Lemma 3.2, and verify that $v_Z - v_X > \frac{3}{4(N_Z + r)^2}$.
4. **Certifying the exact 3-arm optimal pull without solving the 3-arm DP:** Evaluate Lemma 3.3's explicit lower bound on $W_4^{\{X, Z\}, (Z)} - W_4^{\{X, Z\}, (a)}$ ($a \in \{X, Y\}$) at this state, compare it against the upper bound on $\varepsilon_{Y, X}(m, N)$ from Question 2, and apply the one-sided Bellman sandwich (Lemma 3.1(2)) to deduce the unique exact $3$-arm Bayes optimal action.
5. **Contrast with the tied-suboptimal hyperplane:** At $\mu = (0, 0, 1)$, explain why Part I (the deterministic count cap $N_{(2)}(T) > T/6$) still holds verbatim for every $T \ge 3$, yet Part II's late-window contradiction cannot be carried out.

## Worked answers
**1.** For $N_X = 60$, $N_Y = 15$, $N_Z = 15$, and $r = 10$,
$$\sqrt{N_X(N_X + 1)} = \sqrt{60 \cdot 61} = \sqrt{3660} \approx 60.4979,$$
whereas
$$\sqrt{(N_Y + r - 1)(N_Y + r)} + \sqrt{(N_Z + r - 1)(N_Z + r)} = 2\sqrt{24 \cdot 25} = 20\sqrt{6} \approx 48.9898.$$
Because $60.4979 > 48.9898$, Theorem 2.6 immediately yields $W_{10}^{(X)}(m, N) < \max(W_{10}^{(Y)}(m, N), W_{10}^{(Z)}(m, N))$ for **every** $m \in \mathbb{R}^3$, so arm $X$ is strictly suboptimal. For $T = 100$, Corollary 2.7 yields $3 N_i(100) < 200$, hence $N_{(1)}(100) \le 66$, and $N_{(2)}(100) > 100/6$, hence $N_{(2)}(100) \ge 17$ deterministically on every realization.

**2.** With $N_X = N_Y = 200$ and $m_X - m_Y = 1$,
$$\sigma_{XY}^2 = \frac{1}{200} + \frac{1}{200} = 0.01, \qquad \sigma_{XY} = 0.1, \qquad \frac{m_X - m_Y}{\sigma_{XY}} = 10.$$
Therefore
$$\varepsilon_{Y, X}(m, N) = 0.1 \, \psi(10) \approx 7.69 \times 10^{-24},$$
and Lemma 3.1(3) with $d = 1$ gives the clean analytic upper bound
$$\varepsilon_{Y, X}(m, N) \le \frac{1}{\sqrt{\pi}} \exp\!\left(-\frac{1^2}{2 \cdot 0.01}\right) = \frac{1}{\sqrt{\pi}} e^{-50} \approx 1.09 \times 10^{-22}.$$

**3.** Here $N_Z + r = 4 + 4 = 8 \le 100 = \frac{1}{2} N_X$, so all three subproblems in Lemma 3.3 allocate every remaining pull in the $\{X, Z\}$ subproblem to $Z$. Thus
$$\begin{aligned}
v_Z &= \frac{1}{4} - \frac{1}{8} = \frac{1}{8} = 0.125, \\
v_X &= \left(\frac{1}{4} - \frac{1}{7}\right) + \left(\frac{1}{200} - \frac{1}{201}\right) = \frac{3}{28} + \frac{1}{40200} \approx 0.107168, \\
v_Y &= \frac{1}{4} - \frac{1}{7} = \frac{3}{28} \approx 0.107143.
\end{aligned}$$
Hence $v_Y < v_X < v_Z$ and
$$v_Z - v_X = \frac{1}{56} - \frac{1}{40200} \approx 0.017832 > \frac{3}{4 \cdot 8^2} = \frac{3}{256} \approx 0.011719.$$

**4.** With $\delta = |m_X - m_Z| = 2$, $N_Z = 4$, and $r = 4$, the exponent in Lemma 3.3 is $\delta^2 N_Z (N_Z + r) / r = 4 \cdot 4 \cdot 8 / 4 = 32$. Hence for both $a \in \{X, Y\}$,
$$W_4^{\{X, Z\}, (Z)}(m, N) - W_4^{\{X, Z\}, (a)}(m, N) \ge \frac{1}{4\sqrt{2\pi} \cdot 8^2} e^{-32} = \frac{1}{256\sqrt{2\pi}} e^{-32} \approx 1.97 \times 10^{-17}$$
(the exact $2$-arm gap $h(2, v_Z) - h(2, v_X)$ is even larger, $\approx 4.30 \times 10^{-10}$). By Lemma 3.1(2), $W_4^{(Z)} \ge W_4^{\{X, Z\}, (Z)}$ and $W_4^{(a)} \le W_4^{\{X, Z\}, (a)} + \varepsilon_{Y, X}$, so for both $a \in \{X, Y\}$,
$$W_4^{(Z)}(m, N) - W_4^{(a)}(m, N) \ge 1.97 \times 10^{-17} - 1.09 \times 10^{-22} > 0,$$
with the lower bound exceeding the dominance error by a factor of $1.81 \times 10^5$. Thus arm $Z$ is **provably the unique exact $3$-arm Bayes optimal action** at $(m, N)$ with $r = 4$ pulls remaining, without ever evaluating the $3$-arm Bellman integral.

**5.** Part I (Theorem 2.6 and Corollary 2.7) makes **no assumption** on the true means $\mu$ or empirical means $m$—it is a pure deterministic property of the $3$-arm Gaussian Bellman operator. Thus even at $\mu = (0, 0, 1)$, every realization satisfies $N_i(T) < \frac{2}{3} T$ and $N_{(2)}(T) > \frac{1}{6} T$. What fails at $\mu = (0, 0, 1)$ is Step 3 of Section 4: if the optimal arm $Z$ (mean $1$) suffers an early downward fluctuation and becomes the starved arm while the two tied suboptimal arms $X, Y$ (both mean $0$) each accumulate $> \frac{1}{6} T$ pulls, then $\mu_X - \mu_Y = 0$ (so $\Delta_{\min} = 0$). Without a strictly positive gap between the two heavily pulled arms, $\hat{\mu}_X(t) - \hat{\mu}_Y(t)$ stays $O(T^{-1/2})$ and $\varepsilon_{Y, X}(s_t) = \Theta(T^{-1/2})$ completely swamps the exponentially small $2$-arm margin for pulling $Z$. That is precisely the regime exploited by Komiyama & Gharat's Theorem 2 to prove a polynomial lower bound on $R_{(0, 0, \Delta)}(T)$ along odd horizons.
