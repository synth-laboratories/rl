# Worked Example: Damped-Coverage Exploration and Dual-Bound Empirical-Bernstein Planning

Fix an episodic tabular MDP parameter tuple sitting simultaneously on **three** of FRL-588's exact boundary constraints:
$$S = 8, \qquad A = 2, \qquad H = 5 = 2 + \lceil \log_2 8 \rceil, \qquad \rho = \frac{1}{40} = \frac{1}{H S}, \qquad \varepsilon = \frac{1}{80} < \rho, \qquad \delta = \frac{1}{4}.$$
Comparing the non-logarithmic episode scales on this boundary instance illustrates the gain over Wu, Braverman, and Yang (AISTATS 2022):
- Quadratic-horizon target scale (Algorithm 1): $\dfrac{H^2 S A}{\rho \varepsilon} = \dfrac{25 \cdot 8 \cdot 2}{(1/40)(1/80)} = 1{,}280{,}000$.
- Wu–Braverman–Yang leading scale: $\dfrac{H^3 S A}{\rho \varepsilon} = 6{,}400{,}000$ ($5\times$ larger, growing as $H\times$ for general $H$).
- Wu–Braverman–Yang additive lower-order scale: $\dfrac{H^4 S^2 A}{\varepsilon} = 6{,}400{,}000$ (also $5\times$ larger at $\rho = 1/(HS)$).

With Algorithm 1's universal constants $C = 10^6$ and $b = 3$, the explicit public parameters are:
$$X = \frac{e S A H}{\rho \varepsilon \delta} = 1{,}024{,}000\,e \approx 2.783521 \times 10^6, \qquad \Lambda = \log X \approx 14.839227 > 11,$$
$$K = \left\lceil 10^6 \cdot 1{,}280{,}000 \cdot \Lambda^3 \right\rceil = 4{,}182{,}575{,}722{,}637{,}313 \approx 4.1826 \times 10^{15},$$
$$\ell = \log\!\left(\frac{16 S^2 A H^2 K}{\delta}\right) \approx 48.199493, \qquad 1 + \log(K + 1) \approx 36.969704,$$
$$N_0 = 8 H S \ell \approx 15{,}423.84, \qquad N_{\mathrm{thr}} = 32 H^2 S \ell\big(1 + \log(K + 1)\big) \approx 11{,}404{,}294.18, \qquad V_{\max} = \frac{H - 1}{N_{\mathrm{thr}}} \approx 3.507451 \times 10^{-7}.$$

To visualize Lemma 10 concretely on an admissible MDP with $(S, A, H, \rho) = (8, 2, 5, 1/40)$, consider states $\mathcal{S} = \{0, 1, \dots, 7\}$, start state $x_1 = 0$, actions $\mathcal{A} = \{\text{stay}, \text{gamble}\}$, and time-homogeneous transitions:
- From state $0$: action `stay` stays at $0$ with probability $1$ and earns $r_h(0, \text{stay}) = 1$ at all $h \in \{1, \dots, 5\}$; action `gamble` transitions to $0$ with probability $1/2$ and to $1$ with probability $1/2$ and earns $r_h(0, \text{gamble}) = 0$.
- Every state $s \in \{1, \dots, 7\}$ is absorbing ($P(s \mid s, a) = 1$) with zero reward $r_h(s, a) = 0$ for all $h, a$.

Then $V_h^*(0) = 6 - h$ ($V_1^*(0) = 5, V_2^*(0) = 4, V_3^*(0) = 3, V_4^*(0) = 2, V_5^*(0) = 1$), $V_h^*(s) = 0$ for $s \ge 1$, every gap in states $1, \dots, 7$ is $0$, and in state $0$ the suboptimal action `gamble` has gap $\Delta_5(0, \text{gamble}) = 1$ and $\Delta_h(0, \text{gamble}) = (6 - h) - \frac{5 - h}{2} = \frac{7 - h}{2} \ge \frac{3}{2} > \frac{1}{40}$ for $h \in \{1, 2, 3, 4\}$.

## Common Mistakes

1. **Clipping per-step Phase 2 bonuses at $\rho / (2H)$:** A natural attempt to exploit a known gap $\rho$ is to truncate each single-step exploration bonus at $\rho / (2H)$, as in `UCB-Clip`. However, summing per-step clipped errors across $H$ stages forces the threshold at each step to scale as $\rho / H$ rather than $\rho$, throwing away a full factor of $H$ and reverting to $H^3 S A / (\rho \varepsilon)$. Proposition 2 avoids this by delaying the gap comparison until the *entire* cumulative width $W_h(s)$ is bounded, squaring the whole Bernstein sum $A_h(s)$ at once.
2. **Assuming the Law of Total Variance only holds for optimal policies:** Standard textbook statements of the Law of Total Variance bound $\sum_{t=1}^{H-1} \mathbb{E}_{\pi^*}[\mathrm{Var}_P(V_{t+1}^*)] \le H^2$ along the *optimal* policy $\pi^*$, where $V_t^*(s_t)$ is a martingale minus rewards. In Phase 2, however, the confidence width $W_h(s)$ unrolls along the data-dependent *optimistic* policy $\overline{\pi}$, which can play arbitrarily suboptimal actions! Trying to replace $\overline{\pi}$ with $\pi^*$ breaks Lemma 11; instead, Lemma 10 proves $\sum_{t=h}^{H-1} \mathbb{E}_\pi[\mathrm{Var}_P(V_{t+1}^*) \mid s_h = s] \le H^2$ for **every** Markov policy $\pi$ because $V_t^*(s_t)$ is always a nonnegative supermartingale in $[0, H]$.
3. **Forgetting why $\rho \le 1/(HS)$ is needed in Phase 2:** In Proposition 2, the under-visited penalty coefficient is $4 e^2 H N_{\mathrm{thr}} = \widetilde{\Theta}(H^3 S)$. Without $\rho \le 1/(HS)$, this term is larger than $\widetilde{\Theta}(H^2 / \rho)$; with $\rho \le 1/(HS)$, $H^3 S \le H^2 / \rho$ absorbs the entire under-visited cost into the quadratic-horizon rate.

## Questions

1. **Checking the exact Phase 1 bonus cancellation (Proposition 1):** For our boundary instance ($S = 8, A = 2, H = 5, \rho = 1/40, \varepsilon = 1/80, \delta = 1/4$), verify the self-loop absorption inequalities $2(H-1)\ell + (H-1) < N_{\mathrm{thr}}$ and $2(H-1)\ell + 2(H-1) \le N_0$, and evaluate the exact per-$(s, a)$ bonus sum ceiling $3 N_0 V_{\max}(1 + \log(K + 1))$.
2. **Checking the union-bound margin (Lemma 4):** Evaluate the exact upper bound on $\Pr(\mathcal{E}^c) / \delta$ for $S = 8, H = 5$ from Lemma 4's formula $\frac{1}{8H} + \frac{1}{4S} + \frac{1}{16 S H^2}$, and compare it against the universal worst-case fraction $\frac{67}{720}$ achieved at $S = 5, H = 3$.
3. **Verifying Lemma 10 on a strictly suboptimal policy:** On the 8-state MDP above, consider the strictly suboptimal policy $\pi$ that chooses `gamble` at every stage $h = 1, \dots, 5$ in state $0$. Compute the exact cumulative variance $\sum_{t=1}^4 \mathbb{E}_\pi[\mathrm{Var}_P(V_{t+1}^*)(s_t, a_t) \mid s_1 = 0]$ directly from the transition probabilities, and separately compute the telescoping potential difference $\mathbb{E}_\pi[\Phi_5(s_5) \mid s_1 = 0] - \Phi_1(0)$ where $\Phi_t(s) := V_t^*(s)^2 - 2 H V_t^*(s)$. Verify that each step satisfies $\mathrm{Var}_P(V_{t+1}^*)(0, \text{gamble}) \le (P \Phi_{t+1})(0, \text{gamble}) - \Phi_t(0)$ and that both totals are at most $H^2 = 25$.
4. **Testing the gap-squaring inequality in Proposition 2:** Verify the elementary inequality $x + y \le \frac{4 x^2}{\rho} + 2 y$ for $x, y \ge 0$ with $x + y \ge \rho = \frac{1}{40} = 0.025$ at two points: (a) $(x, y) = (0.02, 0.01)$ (variance-dominated) and (b) $(x, y) = (0.01, 0.02)$ (lower-order-dominated). Explain why this single split avoids introducing an $H$ factor when combined with Cauchy–Schwarz on $A_h(s)^2$.
5. **Verifying numerical closure (Section 6):** For our instance, verify that $\ell < 7 \Lambda$ and $1 + \log(K + 1) < 5 \Lambda$, compute the exact value of Proposition 2's multiplier $M$ and Proposition 1's coverage bound on $J_1^*(x_1)$, and check the resulting concrete suboptimality bound $M \cdot J_1^*(x_1)$ against $\varepsilon = 0.0125$ and against the universal closure $0.98\,\varepsilon$.

## Worked answers

**1.** With $H = 5$, $H' = H - 1 = 4$, $S = 8$, $\ell \approx 48.199493$, $1 + \log(K + 1) \approx 36.969704$:
- $2 H' \ell + H' = 8 \ell + 4 \approx 389.60 \ll 11{,}404{,}294.18 = N_{\mathrm{thr}}$.
- $2 H' \ell + 2 H' = 8 \ell + 8 \approx 393.60 \ll 15{,}423.84 = N_0$.
- Because $N_0 = 8 H S \ell$ and $V_{\max} = \frac{H - 1}{32 H^2 S \ell (1 + \log(K+1))}$, the factors $S$, $\ell$, and $1 + \log(K+1)$ cancel identically:
  $$3 N_0 V_{\max}\big(1 + \log(K + 1)\big) = \frac{3 \cdot 8 H S \ell \cdot (H - 1)}{32 H^2 S \ell} = \frac{3(H - 1)}{4 H} = \frac{3 \cdot 4}{20} = 0.6 < \frac{3}{4}.$$
  Crucially, this per-$(s, a)$ bonus sum is $O(1)$—completely independent of $H$, $S$, and $\ell$—so summing over all $(s, a)$ gives $O(SA)$ with zero extra $H$ factor.

**2.** Substituting $S = 8$ and $H = 5$ into Lemma 4's union bound gives
$$\frac{\Pr(\mathcal{E}^c)}{\delta} \le \frac{1}{8 \cdot 5} + \frac{1}{4 \cdot 8} + \frac{1}{16 \cdot 8 \cdot 25} = \frac{1}{40} + \frac{1}{32} + \frac{1}{3200} = \frac{80 + 100 + 1}{3200} = \frac{181}{3200} = 0.0565625,$$
well below the universal worst-case bound at $S = 5, H = 3$:
$$\frac{1}{24} + \frac{1}{20} + \frac{1}{720} = \frac{30 + 36 + 1}{720} = \frac{67}{720} \approx 0.093056 < 1.$$
Hence $\Pr(\mathcal{E}) \ge 1 - \frac{181}{3200}\delta > 1 - \delta = 0.75$.

**3.** Under $\pi \equiv \text{gamble}$, starting from $s_1 = 0$, the chain stays in state $0$ at stage $t$ with probability $2^{-(t-1)}$ and otherwise lies in the absorbing zero-variance state $1$. At state $0$, $V_{t+1}^*(s')$ takes values $5 - t$ and $0$ with probability $1/2$ each, so $\mathrm{Var}_P(V_{t+1}^*)(0, \text{gamble}) = \frac{1}{4}(5 - t)^2$:
- $t = 1$: prob $1$, $\mathrm{Var} = \frac{1}{4}\cdot 4^2 = 4$, contribution $4$.
- $t = 2$: prob $\frac{1}{2}$, $\mathrm{Var} = \frac{1}{4}\cdot 3^2 = \frac{9}{4}$, contribution $\frac{9}{8}$.
- $t = 3$: prob $\frac{1}{4}$, $\mathrm{Var} = \frac{1}{4}\cdot 2^2 = 1$, contribution $\frac{1}{4}$.
- $t = 4$: prob $\frac{1}{8}$, $\mathrm{Var} = \frac{1}{4}\cdot 1^2 = \frac{1}{4}$, contribution $\frac{1}{32}$.

Summing gives $\sum_{t=1}^4 \mathbb{E}_\pi[\mathrm{Var}_P(V_{t+1}^*)] = 4 + \frac{9}{8} + \frac{1}{4} + \frac{1}{32} = \frac{173}{32} = 5.40625 \le 25 = H^2$.

Now check the potential $\Phi_t(s) = V_t^*(s)^2 - 10 V_t^*(s)$ (since $2H = 10$):
- At state $0$, $\Phi_t(0) = (6 - t)^2 - 10(6 - t)$, giving $\Phi_1(0) = -25$, $\Phi_2(0) = -24$, $\Phi_3(0) = -21$, $\Phi_4(0) = -16$, $\Phi_5(0) = -9$, and $\Phi_t(1) = 0$.
- For $t = 1, 2, 3, 4$, $(P \Phi_{t+1})(0, \text{gamble}) - \Phi_t(0) = \frac{1}{2}\Phi_{t+1}(0) - \Phi_t(0)$ equals $13, 13.5, 13, 11.5$, strictly dominating $\mathrm{Var}_P(V_{t+1}^*)(0, \text{gamble}) = 4, 2.25, 1, 0.25$ at every step.
- The telescoping sum equals $\mathbb{E}_\pi[\Phi_5(s_5) \mid s_1 = 0] - \Phi_1(0) = \frac{1}{16}(-9) - (-25) = 25 - \frac{9}{16} = \frac{391}{16} = 24.4375 \le 25 = H^2$.

**4.** Both points satisfy $x + y = 0.03 \ge 0.025 = \rho$:
- (a) At $(x, y) = (0.02, 0.01)$: $\frac{4 x^2}{\rho} + 2 y = \frac{4(0.0004)}{0.025} + 0.02 = 0.064 + 0.02 = 0.084 \ge 0.03$.
- (b) At $(x, y) = (0.01, 0.02)$: $\frac{4 x^2}{\rho} + 2 y = \frac{4(0.0001)}{0.025} + 0.04 = 0.016 + 0.04 = 0.056 \ge 0.03$.

Because $A_h(s)$ is the *sum* over stages $t = h, \dots, H-1$ of square-root variance terms, squaring the entire sum $A_h(s)$ at once and applying Cauchy–Schwarz splits $A_h(s)^2$ into the product of the cumulative variance $\sum_{t, s', a'} d_{h \to t}^{\overline{\pi}} \mathrm{Var}_P(V_{t+1}^*) \le H^2$ (Lemma 10) and the single inverse-count sum $\sum_{t, s', a'} d_{h \to t}^{\overline{\pi}} / N(s', a') \le 2 J_h^{\overline{\pi}}(s)$, producing $O(H^2 \ell / \rho) \cdot J_h^*(s)$ instead of $O(H^3 \ell / \rho) \cdot J_h^*(s)$.

**5.** Comparing the linear-in-$\Lambda$ bounds ($\Lambda \approx 14.839227$):
- $\ell \approx 48.199493 < 103.874590 \approx 7 \Lambda$,
- $1 + \log(K + 1) \approx 36.969704 < 74.196135 \approx 5 \Lambda$.

Evaluating Proposition 2's three components of $M$:
$$\frac{64 e^4 H^2 \ell}{\rho} \approx 1.6842 \times 10^8, \qquad 160 e^2 H^2 S \ell \approx 1.1397 \times 10^7, \qquad 4 e^2 H N_{\mathrm{thr}} \approx 1.6853 \times 10^9,$$
giving $M \approx 1.8652 \times 10^9$. Proposition 1 yields
$$J_1^*(x_1) \le \frac{2 e S A (\log(K + 1) + 1)}{K} \approx 7.6886 \times 10^{-13}.$$
Multiplying gives $V_1^*(x_1) - V_1^{\widehat{\pi}}(x_1) \le M \cdot J_1^*(x_1) \approx 1.4340 \times 10^{-3}$, which is only $11.47\%$ of $\varepsilon = 0.0125$ (and well below Section 6's uniform worst-case closure $0.98\,\varepsilon = 0.01225$).
