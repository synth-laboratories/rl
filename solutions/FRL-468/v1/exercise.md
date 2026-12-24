# How a vanishing MOSS bonus traps the best arm in KL-UCB-Switch

Consider fixed-horizon **KL-UCB-Switch** on $K = 4$ arms over horizon $T = K^3 = 64$ rounds, with bounded reward distributions on $[0, 1]$:
$$\nu_1 = \mathrm{Bernoulli}(1/2), \qquad \nu_2 = \delta_{7/16}, \qquad \nu_3 = \delta_0, \qquad \nu_4 = \delta_0.$$
Every arm is pulled once in label order ($t = 1, 2, 3, 4$). Thereafter, at each round $t \in \{5, \dots, 64\}$, arm $a$ with $n = N_a(t - 1)$ pulls, empirical law $Q$, and empirical mean $m$ receives confidence level $h(n) = \max(0, \log(T / (K n))) / n$ and index
$$U_a(t - 1) = \begin{cases}
\sup\{x \in [0, 1] : K_{\inf}(Q, x) \le h(n)\} & \text{if } n \le \lfloor (T / K)^{1/5} \rfloor, \\
m + \sqrt{h(n) / 2} & \text{otherwise},
\end{cases}$$
breaking ties by smallest arm label.

## Questions

1. **Threshold and indices at $K = 4, T = 64$.** Compute the switch threshold $\lfloor (T/K)^{1/5} \rfloor$, arm 2's exact index $U_2$ after its first pull ($n = 1$) using $K_{\inf}(\delta_c, x) = \log\bigl(\frac{1 - c}{1 - x}\bigr)$ for $x \in (c, 1)$, and arm 1's index $U_1$ when $N_1(t - 1) = 16$.
2. **Strict inequality in $K_{\inf}$.** Why can we **not** plug $P = \delta_{7/16}$ directly into the definition of $K_{\inf}(\delta_{7/16}, 7/16)$? Show that $K_{\inf}(\delta_{7/16}, 7/16) = 0$ anyway, and deduce $U_2(t - 1) \ge 7/16$ at every round $t \ge 5$ regardless of which branch arm 2 is in.
3. **Exact trapping probability and the tie-breaking pitfall.** Let $S_{16} = \sum_{i=1}^{16} X_{1, i} \sim \mathrm{Binomial}(16, 1/2)$. Compute the exact probability of the strict trapping event $E = \{S_{16} / 16 < 7/16\} = \{S_{16} \le 6\}$. What can go wrong on the exact equality boundary $S_{16} = 7$ (where $S_{16} / 16 = 7/16 = m_2$)?
4. **Pointwise regret and scaling to general even $K \ge 4$.** On $E$, prove that $N_1(64) \le 16$ and the realized pseudo-regret is at least $3$. Then generalize to even $K \ge 4$ with $T = K^3$ and $\nu_2 = \delta_{1/2 - 1/(4K)}$: how does the ratio $R_T(\nu^{(K)}) / \sum_{a : \Delta_a > 0} (\log T)/\Delta_a$ scale with $K$?
5. **Falsifiable prediction (changing $K$ vs. fixing $K = 2$).** Suppose instead we hold $K = 2$ fixed, keep $\nu_1 = \mathrm{Bernoulli}(1/2)$, and vary $T \to \infty$ with $\nu_2 = \delta_{1/2 - \Delta_T}$ for $\Delta_T = 1/\sqrt{T}$ (matching the fluctuation scale at $n_0 = T / 2$). Does the ratio $R_T / ((\log T)/\Delta_T)$ diverge to $\infty$, or vanish? What if we restore $K \to \infty$ with $T = K^3$ but replace the MOSS numerator $\max(0, \log(T / (K n)))$ by $\log T$?

## Common mistakes to avoid

- **Non-strict trapping event ($S_{K^2} \le K^2/2 - K/4$):** When $4 \mid K$ and $S_{K^2} = K^2/2 - K/4$, arm 1 hits $U_1 = m_2$ at $n = K^2$. Once arm 2 also hits $n = K^2$, both indices tie at $m_2$, and smallest-label tie-breaking pulls arm 1 a $(K^2 + 1)$-st time (breaking trapping on $8{,}364$ of the $11{,}440$ boundary prefixes at $K = 4, T = 64$). The strict inequality $S_{K^2} < K^2/2 - K/4$ is essential.
- **Plugging $P = Q$ into $K_{\inf}(Q, m)$:** The frozen definition requires $\mathbb{E}_P[Y] > x$ *strictly*, so $P = Q$ is inadmissible at $x = m$. You must take the limit of strictly shifted laws $P_\varepsilon = (1 - \varepsilon) Q + \varepsilon \delta_1$ as $\varepsilon \downarrow 0$ (which requires $m < 1$).
- **Confusing fixed-instance asymptotics with uniform finite-time sub-UCB:** Garivier et al.'s Theorem 2 guarantees $\limsup_{T \to \infty} R_T(\nu) / \log T \le \sum_{a : \Delta_a > 0} \Delta_a / K_{\inf}(\nu_a, \mu^*)$ for each *fixed* $(K, \nu)$, which allows instance-dependent additive terms and burn-in horizons. In FRL-468, $K$ and $\nu$ vary jointly with $T$, so fixed-instance asymptotics do not prevent the uniform ratio from diverging.

## Worked answers

**1.** Since $T / K = 64 / 4 = 16$ and $1^5 = 1 \le 16 < 32 = 2^5$, the switch threshold is $\lfloor 16^{1/5} \rfloor = 1$.
- After initialization ($n = 1$), arm 2 is in the $K_{\inf}$ branch with $Q = \delta_{7/16}$ and $h(1) = \log(16 / 1) = \log 16$. Solving $\log\bigl(\frac{9/16}{1 - x}\bigr) \le \log 16$ gives $1 - x \ge \frac{9}{256}$, so
  $$U_2(n = 1) = 1 - \frac{9}{256} = \frac{247}{256} \approx 0.964844.$$
- At $n = 16 > 1$, arm 1 is in the MOSS branch, and $T / (K n) = 64 / (4 \cdot 16) = 1$, so $h(16) = \max(0, \log 1) / 16 = 0$ and
  $$U_1(n = 16) = m_1 + \sqrt{0 / 2} = \frac{S_{16}}{16}.$$

**2.** Because $K_{\inf}(Q, x)$ takes the infimum over laws $P$ on $[0, 1]$ with mean **strictly** above $x$, $P = \delta_{7/16}$ has mean $7/16 \not> 7/16$ and is inadmissible at $x = 7/16$. Instead, for any $\varepsilon \in (0, 1)$, let $P_\varepsilon = (1 - \varepsilon)\delta_{7/16} + \varepsilon \delta_1$. Its mean is $\frac{7}{16} + \frac{9}{16}\varepsilon > \frac{7}{16}$, and $\mathrm{KL}(\delta_{7/16} \| P_\varepsilon) = -\log(1 - \varepsilon)$. Letting $\varepsilon \downarrow 0$ yields $K_{\inf}(\delta_{7/16}, 7/16) = 0 \le h(n)$ for every $h(n) \ge 0$, so $U_2 \ge 7/16$ in the $K_{\inf}$ branch. In the MOSS branch ($n \ge 2$), $U_2 = 7/16 + \sqrt{h(n) / 2} \ge 7/16$ trivially.

**3.** The event $E = \{S_{16} \le 6\}$ has exact probability
$$\mathbb{P}(E) = \frac{1}{2^{16}} \sum_{k=0}^{6} \binom{16}{k} = \frac{1 + 16 + 120 + 560 + 1820 + 4368 + 8008}{65536} = \frac{14893}{65536} \approx 0.227249 > \frac{1}{8}.$$
On the boundary $S_{16} = 7$ (which has probability $\binom{16}{7} / 2^{16} = 11440 / 65536 = 715 / 4096 \approx 0.174561$), arm 1 has $U_1(16) = 7/16$. As soon as arm 2 also reaches $N_2 = 16$ pulls (before $t = 64$), arm 2's bonus also vanishes ($h(16) = 0$), giving $U_2(16) = 7/16 = U_1(16)$. Smallest-label tie-breaking then chooses arm 1 for pull $17$, escaping the trap (which occurs on $8{,}364$ of the $11{,}440$ boundary sequences).

**4.** On $E$ ($S_{16} \le 6$), if arm 1 ever reaches $N_1(t - 1) = 16$, then $t - 1 \ge 16 \ge 4$, so arm 2 has $N_2(t - 1) \ge 1$ and $U_1(t - 1) = S_{16} / 16 \le 6/16 < 7/16 \le U_2(t - 1)$ strictly; thus arm 1 is never chosen again, proving $N_1(64) \le 16$. The remaining $64 - N_1(64) \ge 48$ pulls fall on arms $2, 3, 4$, each having gap $\Delta_a \ge 1/16$, so realized regret is at least $48 \cdot (1/16) = 3 = K(K - 1)/4$.
For general even $K \ge 4$ with $T = K^3$, the central-binomial bound $\binom{2s}{s} 2^{-2s} \le 1 / \sqrt{2s + 1}$ gives $\mathbb{P}(E) > 1/8$, hence $R_{K^3}(\nu^{(K)}) > \frac{1}{8} \cdot \frac{K(K - 1)}{4} \ge \frac{3 K^2}{128}$, while the sub-UCB denominator is $(6K - 4)(3 \log K) < 18 K \log K$. The ratio therefore grows at least as $K / (768 \log K) > \sqrt{K} / 1536 \to \infty$ (our certified bound $K / (768 \log K)$ already exceeds $1$ by $K = 10{,}000$, and exceeds $11$ by $K = 100{,}000$).

**5.**
- **Holding $K = 2$ fixed with $\Delta_T = 1/\sqrt{T}$:** The ratio **vanishes** as $O(1 / \log T)$. By Garivier et al.'s Theorem 1, $R_T(\nu) \le 1 + 23\sqrt{2T}$, while the sub-UCB denominator is $(\log T)/\Delta_T = \sqrt{T} \log T$, so the ratio is at most $(1 + 23\sqrt{2}) / \log T \to 0$. Growing $K$ jointly with $T$ is essential so that the $K - 2$ large-gap arms ($O(K \log K)$) match the small-gap arm ($\Delta_2^{-1} \log T = \Theta(K \log K)$) in the denominator while total regret scales as $\Omega(K^2)$.
- **Replacing $\max(0, \log(T / (K n)))$ by $\log T$:** Then $h(n) = (\log T) / n$ never vanishes at $n_0 = K^2$ (its bonus is $\sqrt{(\log T)/(2 K^2)} = \sqrt{(3 \log K) / 2} / K \gg 1/(4K)$), so arm 1 is no longer trapped and standard UCB analysis restores a $O(\sum_{a : \Delta_a > 0} (\log T) / \Delta_a)$ uniform upper bound (at the cost of losing the $\sqrt{KT}$ minimax bound by a $\sqrt{\log K}$ factor).
