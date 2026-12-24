# Worked Example: Balancing Generation and Verification at $g = 2, v = 1$

Fix generation-and-scoring cost $g = 2$ and verification cost $v = 1$, so the price ratio is $v / g = 1/2$ and the optimal competitive ratio predicted by our main theorem is
$$C^\star(2, 1) = 1 + \frac{1}{2 + 1} = \frac{4}{3}.$$
The mean optimal batch size is $\mu = 1 + v/g = 3/2$ ($k = 1$, $\theta = 1/2$), so **Randomized Best-of-$M$** ($\mathcal{A}^\star(2, 1)$) flips a fair coin in each independent round:
- with probability $1/2$, generate $M_t = 1$ candidate and verify it immediately (round cost $2 \cdot 1 + 1 = 3$);
- with probability $1/2$, generate $M_t = 2$ candidates, verify the higher-scoring one, and discard the other if it fails (round cost $2 \cdot 2 + 1 = 5$).

## Common Mistakes

1. **Expecting deterministic Best-of-$m$ to achieve $C^\star(2, 1)$:** Because $\mu = 3/2$ is not an integer, neither deterministic $\mathrm{BoN}(1)$ nor deterministic $\mathrm{BoN}(2)$ can match $4/3$. Every deterministic $\mathrm{BoN}(m)$ has worst-case competitive ratio at least $3/2$ at $(g, v) = (2, 1)$: $\mathrm{BoN}(1)$ is optimal on $E_B(p)$ but pays $3/2$ times $J^\star$ on rare positives $E_C(q)$ as $q \to 0^+$, while $\mathrm{BoN}(2)$ improves on $E_C(q)$ as $q \to 0^+$ (ratio $5/4$) but pays $5/3$ times $J^\star$ on $E_B(p)$. Randomizing 50/50 between $M = 1$ and $M = 2$ cuts the worst-case ratio cleanly to $4/3$.
2. **Worrying about within-round correlation between cost and success:** In $\mathcal{A}^\star(2, 1)$, a round with $M_t = 2$ is both more expensive ($C_t = 5$ vs. $3$) and more likely to succeed ($p_2 \ge p_1$) than a round with $M_t = 1$. One might fear that conditioning on stopping makes $\mathbb{E}[J] \ne \mathbb{E}[C_1] / \Pr(\text{success in round } 1)$. In fact, $\mathbb{E}[J] = \mathbb{E}[C_1] / p$ is **exact**: round $t$'s cost $C_t$ is paid before observing round $t$'s verifier bit, so the indicator $\mathbf{1}_{K \ge t}$ of reaching round $t$ depends only on rounds $1, \dots, t - 1$ and is strictly independent of $C_t$.

## Questions

1. Compute the informed benchmark $J^\star(D, h; 2, 1)$ and the exact expected cost $\mathbb{E}[J(\mathcal{A}^\star(2, 1))]$ on both extremal families:
   - $E_B(p)$: $D = \delta_0$, $h(r) \equiv p \in (0, 1]$;
   - $E_C(q)$: $D = (1 - q)\delta_0 + q\delta_1$, $h(r) = \mathbf{1}_{r \ge 1}$ for $q \in (0, 1]$.
   Compare the resulting ratios against deterministic $\mathrm{BoN}(1)$ and $\mathrm{BoN}(2)$.
2. Verify the three-factor exponential inequality (Lemma 3) directly by elementary algebra for $k = 1, \theta = 1/2$, and find all $r \in (0, 1]$ where equality holds.
3. Now take a continuous score law $R \sim \mathrm{Unif}[0, 1]$ with linear pass probability $h(r) = r$ at $(g, v) = (2, 1)$. Compute the exact break-even threshold $\tau^\star$, the informed optimum $J^\star$, and the exact expected cost of $\mathcal{A}^\star(2, 1)$, $\mathrm{BoN}(1)$, and $\mathrm{BoN}(2)$. Check the Lemma 2–3 lower-bound chain explicitly on this instance.
4. Suppose a policy at $(g, v) = (2, 1)$ is **deterministic and stationary** in the null environment: it generates exactly $N_k = \alpha k$ candidates before its $k$-th verification for some fixed slope $\alpha \ge 1$. Using the lower-bound inequalities (6) and (8) from Part III, compute the exact minimum competitive ratio $\max\big(\sup_p \text{ratio on } E_B(p),\; \sup_q \text{ratio on } E_C(q)\big)$ over all slopes $\alpha \ge 1$, and verify where it equals $4/3$.
5. Now scale verification cost to $v \gg g$ (say $g = 1, v = 100$). Compare $C^\star(1, 100)$, the optimal deterministic policy $\mathcal{A}^\star(1, 100) = \mathrm{BoN}(101)$, and deterministic $\mathrm{BoN}(\lceil v/g \rceil) = \mathrm{BoN}(100)$ on $E_B(p)$ and $E_C(q)$.

## Worked answers
**1.** For $\mathcal{A}^\star(2, 1)$, the expected cost per round is $\mathbb{E}[C_t] = 2 \cdot \frac{3}{2} + 1 = 4$, and the round success probability is $p = \frac{1}{2} p_1 + \frac{1}{2} p_2$.
- **On $E_B(p_0)$ ($h \equiv p_0 \in (0, 1]$):** Solving $1 \cdot (p_0 - \tau^\star) = 2\tau^\star$ gives $\tau^\star = p_0 / 3$ and $J^\star = 3 / p_0$. Since $p_1 = p_2 = p_0$, we get $p = p_0$, so $\mathbb{E}[J(\mathcal{A}^\star)] = 4 / p_0$, achieving the **exact** competitive ratio $4/3$ for every $p_0 \in (0, 1]$. By contrast, $\mathrm{BoN}(1)$ pays $3 / p_0$ (ratio $1$) and $\mathrm{BoN}(2)$ pays $5 / p_0$ (ratio $5/3 > 4/3$).
- **On $E_C(q)$ ($q \in (0, 1]$):** Solving $1 \cdot q(1 - \tau^\star) = 2\tau^\star$ gives $\tau^\star = q / (2 + q)$ and $J^\star = (2 + q)/q = 2/q + 1$. Since $p_1 = q$ and $p_2 = 1 - (1 - q)^2 = 2q - q^2$, we have
  $$p = \frac{1}{2} q + \frac{1}{2}(2q - q^2) = \frac{q(3 - q)}{2}, \qquad \mathbb{E}[J(\mathcal{A}^\star)] = \frac{4}{p} = \frac{8}{q(3 - q)}.$$
  The ratio is
  $$\frac{\mathbb{E}[J(\mathcal{A}^\star)]}{J^\star} = \frac{8}{(3 - q)(2 + q)} = \frac{8}{6 + q(1 - q)} \le \frac{4}{3},$$
  equaling $4/3$ at both endpoints $q \to 0^+$ and $q = 1$. Meanwhile, $\mathrm{BoN}(1)$ has ratio $\frac{3}{2 + q} \to \frac{3}{2} > \frac{4}{3}$ as $q \to 0^+$, and $\mathrm{BoN}(2)$ has ratio $\frac{5}{(2 - q)(2 + q)} = \frac{5}{4 - q^2}$, approaching $5/4$ as $q \to 0^+$ and $5/3 > 4/3$ as $q \to 1^-$.

**2.** For $k = 1$ and $\theta = 1/2$, we have $\mu = 3/2$ and $\Phi_{1, 1/2}(r) = \frac{1}{2} r + \frac{1}{2}(2r - r^2) = \frac{3}{2} r - \frac{1}{2} r^2$. Lemma 3 asserts
$$\frac{\Phi_{1, 1/2}(r)}{r} = \frac{3 - r}{2} \ge \frac{3/2}{1 + r/2} = \frac{3}{2 + r}.$$
Cross-multiplying (since $2 + r > 0$) gives $(3 - r)(2 + r) \ge 6 \iff 6 + r - r^2 \ge 6 \iff r(1 - r) \ge 0$, which holds for all $r \in (0, 1]$ with equality at $r = 1$ (and asymptotically as $r \to 0^+$).

**3.** For $R \sim \mathrm{Unif}[0, 1]$ and $h(r) = r$, we have $\mathbb{E}[(R - \tau)_+] = \int_\tau^1 (r - \tau)\,dr = \frac{1}{2}(1 - \tau)^2$. The threshold equation $\frac{1}{2}(1 - \tau^\star)^2 = 2\tau^\star$ simplifies to $(\tau^\star)^2 - 6\tau^\star + 1 = 0$, whose unique root in $(0, 1)$ is
$$\tau^\star = 3 - 2\sqrt{2} \approx 0.171573, \qquad J^\star = \frac{1}{\tau^\star} = 3 + 2\sqrt{2} \approx 5.828427.$$
For $\mathrm{BoN}(1)$, $p_1 = \mathbb{E}[R] = 1/2$, so $\mathbb{E}[J(\mathrm{BoN}(1))] = 3 / (1/2) = 6$ (ratio $6 / (3 + 2\sqrt{2}) \approx 1.0294$). For $\mathrm{BoN}(2)$, $p_2 = \mathbb{E}[\max(R_1, R_2)] = 2/3$, so $\mathbb{E}[J(\mathrm{BoN}(2))] = 5 / (2/3) = 15/2 = 7.5$ (ratio $\approx 1.2868$). For $\mathcal{A}^\star(2, 1)$:
$$p = \frac{1}{2}\cdot\frac{1}{2} + \frac{1}{2}\cdot\frac{2}{3} = \frac{7}{12}, \qquad \mathbb{E}[J(\mathcal{A}^\star)] = \frac{4}{7/12} = \frac{48}{7} \approx 6.857143, \qquad \frac{\mathbb{E}[J(\mathcal{A}^\star)]}{J^\star} \approx 1.1765 \le \frac{4}{3}.$$
Checking Lemmas 2–3 with $r_0 = F(\tau^\star) = 1 - \tau^\star = 2\sqrt{2} - 2 \approx 0.828427$:
$$p = \frac{7}{12} \approx 0.583333 \;\ge\; \tau^\star \frac{\Phi_{1, 1/2}(r_0)}{r_0}(2 + r_0) \approx 0.526912 \;\ge\; \tau^\star \frac{3}{2 + r_0}(2 + r_0) = 3\tau^\star \approx 0.514719,$$
immediately confirming $\mathbb{E}[J(\mathcal{A}^\star)] = 4/p \le 4/(3\tau^\star) = \frac{4}{3} J^\star$.

**4.** With $c = g/v = 2$ and $s_k = c N_k = 2\alpha k$:
- In (6), as $p \to 0^+$, $p^2 \sum_{k=1}^\infty (1 - p)^{k-1} (2\alpha k) = 2\alpha$, so $C(1 + c) - 1 = 3C - 1 \ge 2\alpha \implies C \ge \frac{2\alpha + 1}{3}$.
- In (8), as $\lambda \to 0^+$, $\lambda \sum_{k=1}^\infty e^{-2\alpha\lambda k} = \frac{\lambda e^{-2\alpha\lambda}}{1 - e^{-2\alpha\lambda}} \to \frac{1}{2\alpha}$, so $C - 1 \ge \frac{1}{2\alpha} \implies C \ge 1 + \frac{1}{2\alpha}$.

Balancing $\frac{2\alpha + 1}{3} = 1 + \frac{1}{2\alpha}$ gives $4\alpha^2 - 4\alpha - 3 = (2\alpha - 3)(2\alpha + 1) = 0$, uniquely solved for $\alpha > 0$ by $\alpha = 3/2$ (matching $\mu = 1 + v/g = 3/2$!) with minimum value $C = 4/3$.

**5.** At $g = 1, v = 100$:
- $C^\star(1, 100) = 1 + \frac{100}{101} = \frac{201}{101} \approx 1.990099$.
- Because $v / g = 100$ is an integer, $\mu = 101$ and $\theta = 0$: the price-optimal policy $\mathcal{A}^\star(1, 100)$ is **completely deterministic** $\mathrm{BoN}(101)$, with ratio $\frac{201}{101} \approx 1.9901$ on $E_B(p)$ and limit ratio $\frac{201}{101} \approx 1.9901$ as $q \to 0^+$ on $E_C(q)$.
- Meanwhile, deterministic $\mathrm{BoN}(\lceil v/g \rceil) = \mathrm{BoN}(100)$ has slightly lower ratio $\frac{200}{101} \approx 1.9802$ on $E_B(p)$, and ratio $\frac{200}{100(1 + 100q)} \to 2$ as $q \to 0^+$ on $E_C(q)$ (strictly $< 2$ for every positive $q > 0$, illustrating Theorem 4(2)).
