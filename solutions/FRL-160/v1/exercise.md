# Worked Example: Dyadic Scale Cancellation and Monotone Bernstein VI-LCB in the Burn-In Regime

Fix an episodic tabular MDP instance in the **moderate-accuracy burn-in regime** ($\varepsilon > 1/H$):
$$S = 20, \qquad A = 4, \qquad H = 16, \qquad M = 100, \qquad \varepsilon = \frac{1}{2}, \qquad \delta = \frac{1}{10}.$$
Because $\varepsilon H = 8 > 1$, prior reward-agnostic bounds are dominated by burn-in terms rather than the single-task minimax rate:
- Leading minimax scale (ignoring logs): $\frac{S A H^3}{\varepsilon^2} = \frac{20 \cdot 4 \cdot 4096}{1/4} = 1{,}310{,}720$.
- Ridel–Cohen (ICML 2026) additive burn-in scale: $\frac{S^2 A H^4}{\varepsilon} = \frac{400 \cdot 4 \cdot 65{,}536}{1/2} = 209{,}715{,}200$ (**$160\times$ larger** than the main rate!).
- Unclipped Q-learning tail scale (without clipped $0$–$1$ hitting-probability runs): $\frac{S A H^4}{\varepsilon} = 10{,}485{,}760$ (**$8\times$ larger** than the main rate).

In Algorithm 2, $J = \lceil \log_2(\varepsilon H) \rceil = \lceil \log_2 8 \rceil = 3$ and $L_0 = J + 2 = 5$, so Phase 1 executes five $K_0$-episode runs of Algorithm 1 (Run $\star$ plus indicator runs $j = 0, 1, 2, 3$), with closed-form parameters
$$P_{\mathrm{param}} = 2.62144 \times 10^{13}, \qquad Q_{\mathrm{param}} = 3.072 \times 10^7, \qquad R_{\mathrm{param}} = 1.28849 \times 10^{22}, \qquad \ln R_{\mathrm{param}} \approx 50.910343,$$
$$K_0 = 1{,}087{,}106{,}152{,}854{,}534{,}912, \qquad \iota = \iota_1 \approx 59.810681, \qquad \iota_2 \approx 17.240424,$$
$$\Lambda_0 = \frac{100 H \iota}{\varepsilon} \approx 191{,}394.18, \qquad \lambda_2 = 100 H^2 \iota \approx 1{,}531{,}153.44 = 2^3 \Lambda_0.$$

## Common Mistakes

1. **Using an unregularized empirical Bernstein operator in VI-LCB:** A tempting shortcut in Phase 3 is to drop the $a^2 H^2$ term inside the square root and use the plain Bernstein backup $p^\top V - \sqrt{a\,\mathrm{Var}_p(V)}$. However, that operator is **not monotone** in $V$: increasing a single coordinate of $V$ can increase $\mathrm{Var}_p(V)$ faster than $p^\top V$, causing the backup value to *drop*! Without exact monotonicity on $[0, H]^{\mathcal{S}}$, the backward-induction sandwich $\underline{V}_h^{\pi^*} \le \widehat{V}_h$ in Lemma 4.2 breaks immediately.
2. **Bounding intermediate shells $\mathcal{M}_j$ via the global variance bound $2 H^2$ instead of stopping-time LTV:** If one replaces the stopping-time variance bound $\sum_{\mathcal{M}_j} d_h^{\pi^*}\mathrm{Var}_{P_h}(\underline{V}_{h+1}) \le 2 H^2 p_j$ with the global bound $2 H^2$, then on $\mathcal{M}_0$ (where $m_h \approx \Lambda_0 = 100 H \iota / \varepsilon$), Cauchy–Schwarz produces $\sqrt{\frac{\iota}{\Lambda_0} \cdot \frac{SAH^3\iota}{K_0} \cdot H^2} = \sqrt{\varepsilon \cdot \frac{SAH^4 \iota}{K_0}}$, which re-introduces a burn-in dependence on $H^4$! The stopping-time Law of Total Variance is essential to bring in $p_j \propto \Lambda_j / K_0$ and cancel $\Lambda_j$ identically.

## Questions

1. **Why unregularized Bernstein breaks monotonicity (and how Lemma 2.4 fixes it):** Take $S = 2$, $H = 4$, $p = (0.9, 0.1)$, and $a = 2$. Compare the plain operator $f(V) := p^\top V - \sqrt{a\,\mathrm{Var}_p(V)}$ against the regularized operator $g_a(p, V) := p^\top V - \sqrt{a\,\mathrm{Var}_p(V) + a^2 H^2}$ on $V = (0, 0)$ and $W = (0, 1) \ge V$. Compute $\frac{\partial g_a}{\partial V(2)}(p, W)$ explicitly and verify it is strictly positive.
2. **Q-learning weights and the $(1 + 1/H)$ column-sum bound:** For $H = 4$ and $t = 3$, compute the exact weights $\alpha_3^1, \alpha_3^2, \alpha_3^3$ from Lemma 2.1, verify $\sum_{i=1}^3 \alpha_3^i = 1$, and compute the partial column sums $\sum_{t=1}^N \alpha_t^1$ for $N = 1, 2, 3, 4, 5$, verifying convergence from below to $1 + 1/H = 1.25$.
3. **Why clipping in Algorithm 1 recovers hitting probabilities:** Let $\mathcal{S}_{K_0+1} \subseteq [H-1] \times \mathcal{S} \times \mathcal{A}$ be any set of under-explored triples and set $\tilde{r}_h(s, a) = \mathbb{I}((h, s, a) \in \mathcal{S}_{K_0+1})$. Show that for a single deterministic Markov policy $\pi$, the clipped Bellman value $W_h^\pi(s) := \min\{1, \tilde{r}_h(s, \pi_h(s)) + P_h W_{h+1}^\pi(s, \pi_h(s))\}$ ($W_H^\pi \equiv 0$) equals $\mathbb{P}_\pi(\exists h' \in \{h, \dots, H-1\} : (h', s_{h'}, a_{h'}) \in \mathcal{S}_{K_0+1} \mid s_h = s)$ **identically**—and explain why omitting $\min\{1, \cdot\}$ would instead yield the expected number of visits (up to $H$ times larger).
4. **Exact scale cancellation on $\mathcal{M}_0, \mathcal{M}_1, \mathcal{M}_2$:** For our concrete instance ($S = 20, A = 4, H = 16, \varepsilon = 1/2, J = 3, L_0 = 5$), write down the exact intervals of $\bar{N}_h(s, a)$ defining $\mathcal{U}_0, \mathcal{M}_0, \mathcal{M}_1, \mathcal{M}_2, \mathcal{G}$. Show algebraically how the dyadic threshold $\Lambda_j = 2^j \Lambda_0$ cancels completely in the Cauchy–Schwarz variance bound on $\mathcal{M}_j$ for each $j \in \{0, 1, 2\}$, and evaluate the numerical upper bound $250{,}811\, Z$ per shell using $Z \approx 7.667 \times 10^{-10}$.
5. **Checking the closed-form parameter budget and edge cases:** Verify that for our instance, $P_{\mathrm{param}}\,\iota\,(1 + \ln(1 + K_0)) \le K_0$ holds with a wide margin and that the total episode count $N = 3 L_0 K_0 \approx 1.631 \times 10^{19}$ lies well below Theorem 1.1's uniform bound $1.5 \times 10^{12} \frac{SAH^3}{\varepsilon^2} \ln^2(e H) \ln^2(\frac{SAHM}{\varepsilon\delta}) \approx 6.092 \times 10^{21}$. What happens instead if we set $H = 1$ (keeping $S = 20, A = 4, M = 100, \varepsilon = 1/2, \delta = 1/10$)?

## Worked answers

**1.** At $p = (0.9, 0.1)$, $a = 2$, $H = 4$:
- For $V = (0, 0)$: $p^\top V = 0$ and $\mathrm{Var}_p(V) = 0$, so $f(V) = 0$ and $g_a(p, V) = -\sqrt{0 + 64} = -8$.
- For $W = (0, 1) \ge V$: $p^\top W = 0.1$ and $\mathrm{Var}_p(W) = 0.9 \cdot 0.1 = 0.09$. Thus
  $$f(W) = 0.1 - \sqrt{2 \cdot 0.09} = 0.1 - \sqrt{0.18} \approx -0.324264 < 0 = f(V),$$
  confirming that the unregularized operator $f$ is **not monotone**.
- By contrast, the regularized operator gives
  $$g_a(p, W) = 0.1 - \sqrt{0.18 + 64} = 0.1 - \sqrt{64.18} \approx -7.911242 > -8 = g_a(p, V),$$
  and its partial derivative with respect to $W(2)$ is
  $$\frac{\partial g_a}{\partial V(2)}(p, W) = 0.1 \left(1 - \frac{2 (1 - 0.1)}{\sqrt{64.18}}\right) = 0.1 \left(1 - \frac{1.8}{8.011242}\right) \approx 0.077532 > 0.$$
  Because $V(s') - p^\top V \le H$ everywhere on $[0, H]^{\mathcal{S}}$, $a(V(s') - p^\top V) \le a H \le \sqrt{a\,\mathrm{Var}_p(V) + a^2 H^2}$, guaranteeing $\frac{\partial g_a}{\partial V(s')} \ge 0$ globally.

**2.** For $H = 4$, $\alpha_t = \frac{5}{4 + t}$, so $\alpha_1 = 1$, $\alpha_2 = \frac{5}{6}$, $\alpha_3 = \frac{5}{7}$, $\alpha_4 = \frac{5}{8}$, $\alpha_5 = \frac{5}{9}$, and $1 - \alpha_j = \frac{j - 1}{4 + j}$. At $t = 3$:
$$\alpha_3^1 = 1 \cdot \frac{1}{6} \cdot \frac{2}{7} = \frac{1}{21} \approx 0.047619, \qquad \alpha_3^2 = \frac{5}{6} \cdot \frac{2}{7} = \frac{5}{21} \approx 0.238095, \qquad \alpha_3^3 = \frac{5}{7} = \frac{15}{21} \approx 0.714286.$$
Their sum is $\frac{1 + 5 + 15}{21} = 1$, and $\alpha_3^1 < \alpha_3^2 < \alpha_3^3 = \alpha_3 = 5/7 \le 8/3$. For column $i = 1$, $\alpha_1^1 = 1$, $\alpha_2^1 = \frac{1}{6}$, $\alpha_3^1 = \frac{1}{21}$, $\alpha_4^1 = \frac{1}{21}\cdot\frac{3}{8} = \frac{1}{56}$, $\alpha_5^1 = \frac{1}{56}\cdot\frac{4}{9} = \frac{1}{126}$, giving partial sums
$$N = 1: \; 1.000000, \quad N = 2: \; 1.166667, \quad N = 3: \; 1.214286, \quad N = 4: \; 1.232143, \quad N = 5: \; 1.240079,$$
monotonically approaching $1 + 1/H = 1.25$ via the telescoping identity $4 c_{t+1} = t c_t - (t + 1) c_{t+1}$ from Lemma 2.1(3).

**3.** Let $p_h^\pi(s) := \mathbb{P}_\pi(\exists h' \in \{h, \dots, H-1\} : (h', s_{h'}, a_{h'}) \in \mathcal{S}_{K_0+1} \mid s_h = s) \in [0, 1]$. At $h = H$, $p_H^\pi(s) = 0 = W_H^\pi(s)$. For $h \in [H-1]$ with $a = \pi_h(s)$:
- If $(h, s, a) \in \mathcal{S}_{K_0+1}$, then $\tilde{r}_h(s, a) = 1$, so the event already occurs at step $h$: $p_h^\pi(s) = 1 = \min\{1, 1 + P_h p_{h+1}^\pi(s, a)\}$.
- If $(h, s, a) \notin \mathcal{S}_{K_0+1}$, then $\tilde{r}_h(s, a) = 0$ and $P_h p_{h+1}^\pi(s, a) \le 1$, so $p_h^\pi(s) = P_h p_{h+1}^\pi(s, a) = \min\{1, 0 + P_h p_{h+1}^\pi(s, a)\}$.
By backward induction, $W_h^\pi = p_h^\pi$ identically, and maximizing over $a$ gives $W_h^* \ge p_h^\pi$ for every policy $\pi$. Without clipping $\min\{1, \cdot\}$, the Bellman value would equal $\mathbb{E}_\pi[\sum_{h=1}^{H-1} \mathbb{I}((h, s_h, a_h) \in \mathcal{S}_{K_0+1})]$, which can be up to $H - 1$ times larger than the hitting probability—and in Algorithm 1 would inflate value ranges from $[0, 1]$ to $[0, H]$, losing the factor of $H$ needed to eliminate the $H^4/\varepsilon$ burn-in.

**4.** With $\Lambda_0 \approx 191{,}394.18$ and $\lambda_2 = 8 \Lambda_0 \approx 1{,}531{,}153.44$, the five disjoint regions are:
- $\mathcal{U}_0 = \{\bar{N}_h < 191{,}394.18\}$,
- $\mathcal{M}_0 = \{191{,}394.18 \le \bar{N}_h < 382{,}788.36\}$ ($\Lambda_0$),
- $\mathcal{M}_1 = \{382{,}788.36 \le \bar{N}_h < 765{,}576.72\}$ ($\Lambda_1 = 2 \Lambda_0$),
- $\mathcal{M}_2 = \{765{,}576.72 \le \bar{N}_h < 1{,}531{,}153.44\}$ ($\Lambda_2 = 4 \Lambda_0$),
- $\mathcal{G} = \{\bar{N}_h \ge 1{,}531{,}153.44\}$.

On any shell $\mathcal{M}_j$ ($j \in \{0, 1, 2\}$): (i) $m_h \ge \Lambda_j / 4$ puts $\Lambda_j^{-1/2}$ outside the first square root; (ii) Corollary 3.5 (Run $\star$) bounds $\sum_{\mathcal{M}_j} d_h^{\pi^*} \le 143{,}700\, Z$ independently of $j$; and (iii) Corollary 3.6 (Run $j$) plus Lemma 2.5 bounds $\sum_{\mathcal{M}_j} d_h^{\pi^*} \mathrm{Var}_{P_h}(\underline{V}_{h+1}) \le 2280\,\Lambda_j\, SAH^3\,\mathrm{LogK}/K_0$, putting $\Lambda_j^{+1/2}$ inside the second square root. Multiplying the two square roots cancels $\Lambda_j^{-1/2} \cdot \Lambda_j^{+1/2} = 1$ identically, leaving at most $250{,}811\, Z \approx 250{,}811 \times 7.667 \times 10^{-10} \approx 1.923 \times 10^{-4} \ll \varepsilon = 0.5$ per shell!

**5.** In our instance, $\mathrm{LogK} = 1 + \ln(1 + K_0) \approx 42.530051$, so
$$P_{\mathrm{param}} \cdot \iota \cdot \mathrm{LogK} \approx 6.668 \times 10^{16} \ll 1.087 \times 10^{18} = K_0,$$
confirming Eq. (5.1) by more than a $16\times$ safety factor, and $Z \approx 7.667 \times 10^{-10} \ll 1.25 \times 10^{-8} = \frac{\varepsilon^2}{4 \times 10^6 L_0}$ (Eq. (5.2)). The actual budget $N = 3 L_0 K_0 \approx 1.631 \times 10^{19}$ is only $0.268\%$ of Theorem 1.1's uniform closed-form upper bound $6.092 \times 10^{21}$. If instead $H = 1$, Algorithm 2 takes the edge-case branch, collects $N = 0$ episodes, and returns the exact greedy policy $\widehat{\pi}_{r, 1}(s) \in \arg\max_{a \in \mathcal{A}} r_1(s, a)$ with $V_r^* - V_r^{\widehat{\pi}_r} = 0$ deterministically.
