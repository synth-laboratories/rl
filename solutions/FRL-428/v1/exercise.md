# Worked Examples: Hybrid Clock-Count Indices, Peeling, Last-Pull Integrals, and 2-Step Domino Reduction

To make the mechanisms behind Theorem 1 transparent in concrete arithmetic, we trace explicit numerical calculations for the sparse-hard instance that breaks pure count-based indices, the sharpened dyadic peeling lemma (Lemma 3.4), the deterministic last-pull integral bound (Step 4.3(c)), the 2-step domino reduction and 1-dimensional group martingale (Section 5), and the asymptotic peeling split (Section 6.1).

*Human technical review is pending; no priority claim is made.*

### Reference Sparse-Hard Instance

Consider a unit-variance Gaussian bandit with horizon $T = 10^9$ and $K = T^{1/3} = 1000$ arms, where arm $1$ is optimal ($\mu_1 = 0$), arm $2$ has small gap $\Delta_2 = \sqrt{K/T} = 10^{-3}$ ($\mu_2 = -10^{-3}$), and the remaining $K - 2 = 998$ arms are easy suboptimal arms with gap $\Delta_i = 1$ ($\mu_i = -1$). Recall $\psi = e^2$, $\log_+(x) = \max(1, \log x)$, $g(x) = \log_+(x) + 4\log(1 + \log_+(x))$, and
$$f_{K, T}(t, s) := g\!\left(\frac{\psi T}{\min(t, K s)}\right) = \max\!\left\{g\!\left(\frac{\psi T}{t}\right),\; g\!\left(\frac{\psi T}{K s}\right)\right\}.$$

## Common Mistakes

1. **Confusing "hybrid clock-and-count index" with a non-index policy:** The name `hybridScore` refers solely to taking the maximum of a clock-based argument $\psi T / t$ and an own-count argument $\psi T / (K s)$ inside arm $i$'s own score $I_i(t)$. Both $t$ (the public round counter) and $s = N_i(t - 1)$ (arm $i$'s own pull count) are strictly allowed in the true-index class. By contrast, `ADA-UCB` replaces $s$ by a sum over *all* arms' pull counts $\sum_{j=1}^K \min(N_j(t - 1), \dots)$, which couples arms together and leaves the true-index class.
2. **Assuming $g(\psi T / (K s))$ alone satisfies uniform Sub-UCB:** On the Reference Sparse-Hard Instance, the $998$ bad arms ($\Delta_i = 1$) stop being pulled after $O(\log T)$ pulls each, so by round $t = 2 \times 10^6 \ll T = 10^9$, arm $1$ has already accumulated $s = T/K = 10^6$ pulls. At that moment $T/(K s) = 1$, so a count-only index like `MOSS` or `KL-UCB++` collapses arm $1$'s exploration bonus to $O(\sqrt{1/s}) = O(\Delta_2)$, allowing arm $1$ to be underestimated with $\Omega(1)$ probability and forcing $\Omega(T \Delta_2) = \Omega(\sqrt{KT}) = \Omega(T^{2/3})$ regret, whereas the Sub-UCB target is only $O(\frac{\log T}{\Delta_2} + K\log T) = O(T^{1/3}\log T)$! Adding the clock branch $g(\psi T / t)$ keeps $f_{K, T}(t, s) = g(500 e^2) \approx 17.10$ large throughout $t \ll T$.
3. **Dropping the $+4\log(1 + \log_+ x)$ term in $g(x)$:** Replacing $g(x)$ by bare $\log_+(x)$ while keeping the sharp factor $2$ (required for exact asymptotic optimality) loses the $(1 + \log_+(\cdot))^{-3}$ summable decay after dyadic peeling. In Lemma 5.4, the peeled block probability scales as $(1 + L) e^{-L}$, which for bare $L = \log_+ x$ becomes $(1 + \log x)/x$—failing to sum over dyadic shells $q \ge 0$. Adding $+4\log(1 + \log_+ x)$ multiplies $e^{-L}$ by $(1 + \log_+ x)^{-4}$, converting $(1 + L)e^{-L}$ into $\le 5 / (x(1 + \log_+ x)^3)$ while still satisfying $g(\psi T)/\log T \to 1$.
4. **Using a union bound over tied optimal arms in Sub-UCB:** When $m$ arms tie for optimal ($\Delta_1 = \dots = \Delta_m = 0$) or lie in $G_q$, union-bounding each arm's individual pull count $N_g(\sigma_q - 1)$ introduces a spurious factor of $|G_q|$ (potentially $\Theta(K)$) that destroys uniform Sub-UCB! Lemma 5.3 avoids $|G_q|$ completely by summing $-(\hat{\mu}_{g, N_g} - \mu_g) N_g > (2^q\Delta_0) N_g$ over all $g \in G_q$ into a *single* 1-dimensional martingale $M_t = \sum_{u=1}^t \mathbf{1}\{A_u \in G_q\}(-\xi_u)$ with quadratic variation $V_t = S_{G_q}(t)$.
5. **Forgetting arbitrarily large gaps $\Delta_{\min} \gg 1$ in the asymptotic peeling split (Section 6.1):** In Step 6.1, if one only requires $u \ge e^{10}$ without also requiring $u \ge e^{\varepsilon^2/4}$, then for very large $\varepsilon = \lambda \Delta_{\min}$ one could have $s_1 = \frac{4\log u}{\varepsilon^2} < 1$, breaking the $a \ge 1$ hypothesis of Lemma 3.4. Requiring $u \ge \max(e^{10}, e^{\varepsilon^2/4})$ guarantees $s_1 \ge 1$ and $j_1 = \lfloor \log_2 s_1 \rfloor + 1 \ge 1$ unconditionally for every $\mu \in \mathbb{R}^K$.

## Questions

1. **Clock branch rescue on the Reference Sparse-Hard Instance:** At $T = 10^9$, $K = 1000$, round $t = 2 \times 10^6$, and arm-$1$ pull count $s = 10^6$:
   (a) Compute $\frac{T}{K s}$, $\frac{T}{t}$, $g(\frac{\psi T}{K s})$, $g(\frac{\psi T}{t})$, and $f_{K, T}(t, s)$.
   (b) Compare the pure count-based bonus $\sqrt{\frac{2}{s} g(\frac{\psi T}{K s})}$ against the hybrid clock-based bonus $\sqrt{\frac{2}{s} f_{K, T}(t, s)}$ and the suboptimal gap $\Delta_2 = 10^{-3}$.
2. **Checking the doubling inequality $g(14.5 u) \le 2 g(u)$ at the boundary $u = e^2$ (Lemma 3.1(5)):** Why does Lemma 5.1(3) need the exact ratio $14.5 = \frac{29}{2}$ between $L(B_q^*) = g(\frac{\psi T}{2 B_q^*})$ and $\tilde{L}_q = g(\frac{\psi T}{29 B_q^*})$? Evaluate $g(e^2)$, $2 g(e^2)$, and $g(14.5 e^2)$ numerically and verify the slack.
3. **Sharpened dyadic peeling parameters (Lemma 3.4):** Take $a = 1$, $L = 10$, and $x = \frac{1}{2}$. Compute the subdivision count $m = \lceil L \rceil$, the geometric step $\beta = 2^{1/m}$, check $\frac{1}{\beta} \ge \max(\frac{1}{2}, 1 - \frac{1}{L})$, and evaluate the peeling upper bound $e(1 + L) e^{-L} \exp(-\frac{a x^2}{4} - x\sqrt{\frac{a L}{2}})$.
4. **Verifying the universal minimax constant budget (Section 4):** Starting from $C_5 = \frac{80}{e} + 2$, verify numerically the six terms in the minimax constant tally: initialization ($1$), small-gap threshold ($2$), arm-$i^*$ underestimation ($4 C_5$), empirical deviations ($16$), count-bonus pulls ($128 e$), and last-pull clock-bonus integral ($64 \cdot 5(4 + 6\log 2)$). Confirm that their sum is strictly below $C_1 = 3120$.
5. **Tracing the 2-step domino inclusion (Step 5.4):** Fix $q \ge \max(4, r_0 + 2)$. Suppose $\sigma_q \le T$ and $\omega \notin E_q^{\mathrm{base}} = E_{q, 1} \cup E_{q, 2} \cup E_{q, 3}$. Explain step by step why:
   (a) necessarily $S_{M_q}(\sigma_q - 1) > 7 B_q^*$;
   (b) if $\omega \notin E_{q, 4} = \{S_{M_q}(\sigma_{q-2} - 1) > 7 B_q^*\}$, then $\sigma_{q-2} < \sigma_q \le T$;
   (c) why stepping back by *two* levels ($q \to q - 2$) instead of *one* level ($q \to q - 1$) is what ensures both $M_q \subseteq B_{q-2}$ and $M_{q-2} \subseteq G_q$.
6. **Asymptotic peeling split threshold (Step 6.1):** For $K = 3$, $\mu = (0, -0.5, -1)$, and $\lambda = 0.1$ (so $\varepsilon = 0.05$), compute $u_{\mathrm{req}} = \max(e^{10}, e^{\varepsilon^2/4})$, the corresponding horizon $T_{\mathrm{req}} = K u_{\mathrm{req}} / (\psi \varepsilon^2)$, $s_1 = \frac{4\log u_{\mathrm{req}}}{\varepsilon^2}$, and $j_1 = \lfloor \log_2 s_1 \rfloor + 1$. Verify that $1 \le 2^{j_1 - 1} \le s_1 < 2^{j_1} < T_{\mathrm{req}} / K$.

## Worked answers
**1.** With $T = 10^9$, $K = 1000$, $t = 2 \times 10^6$, and $s = 10^6$:
- **(a)** $\frac{T}{K s} = \frac{10^9}{10^9} = 1$, while $\frac{T}{t} = \frac{10^9}{2 \times 10^6} = 500$. Hence $\min(t, K s) = \min(2 \times 10^6, 10^9) = 2 \times 10^6 = t$. Evaluating $g$:
  $$g\!\left(\frac{\psi T}{K s}\right) = g(e^2) = 2 + 4\log 3 \approx 6.394449,$$
  $$g\!\left(\frac{\psi T}{t}\right) = g(500 e^2) = (2 + \log 500) + 4\log(3 + \log 500) \approx 8.214608 + 8.883160 = 17.097768.$$
  Therefore $f_{K, T}(t, s) = \max(17.097768, 6.394449) = 17.097768$ (driven by the clock branch).
- **(b)** The count-only bonus is $\sqrt{\frac{2}{10^6}(6.394449)} \approx 0.003576$, whereas the hybrid clock bonus is $\sqrt{\frac{2}{10^6}(17.097768)} \approx 0.005848$, nearly $6\Delta_2 = 0.006$—keeping the probability of arm $1$ dropping below arm $2$ suppressed at scale $e^{-17.1} \approx 3.7 \times 10^{-8}$ instead of $e^{-6.4} \approx 1.7 \times 10^{-3}$.

**2.** In Lemma 5.4, the clean-clock event bounds $\sigma_q - 1 = S_{B_q} + S_{M_q} + S_{G_q} \le 7 B_q^* + 7 B_q^* + 14 B_q^* = 28 B_q^*$, so $\sigma_q \le 29 B_q^*$ and the active clock exploration level is $\tilde{L}_q = g(\frac{\psi T}{29 B_q^*})$. Meanwhile the budget equation $B_q^* = A_q + C_B D_q L(B_q^*)$ uses $L(B_q^*) = g(\frac{\psi T}{2 B_q^*})$ (from Lemma 5.2's cutoff at $2 B_q^*$). Comparing the two arguments gives $\frac{\psi T / (2 B_q^*)}{\psi T / (29 B_q^*)} = \frac{29}{2} = 14.5$. At $u = e^2$:
$$g(e^2) = 2 + 4\log 3 \approx 6.394449, \qquad 2 g(e^2) \approx 12.788898,$$
$$g(14.5 e^2) = (2 + \log 14.5) + 4\log(3 + \log 14.5) \approx 4.674149 + 6.943682 = 11.617831 < 12.788898,$$
confirming $g(14.5 u) \le 2 g(u)$ with slack $> 1.17$ at the tightest point $u = e^2$.

**3.** At $a = 1$, $L = 10$, $x = 0.5$:
- $m = \lceil 10 \rceil = 10$ and $\beta = 2^{1/10} \approx 1.071773$.
- $\frac{1}{\beta} = 2^{-1/10} \approx 0.933033 \ge \max(0.5, 1 - \frac{1}{10}) = 0.90$.
- The exponent is $-\frac{1 \cdot 0.25}{4} - 0.5\sqrt{5} \approx -0.0625 - 1.118034 = -1.180534$, so
  $$e(1 + 10) e^{-10} e^{-1.180534} = 11 e^{-10.180534} \approx 4.169 \times 10^{-4}.$$

**4.** Evaluating each of the six terms in Section 4:
- Initialization: $1$.
- Small-gap threshold $2\Delta_0$: $2$.
- Underestimation of optimal arm $i^*$: $C_5 = \frac{80}{e} + 2 \approx 31.430355 < 32$, so $4 C_5 \approx 125.721421 < 128$.
- Empirical deviations (Step 4.3(a)): $16$.
- Count-bonus pulls (Step 4.3(b)): $128 e \approx 347.940074 < 348$ (Lean formalization uses the integer upper bound $349$).
- Clock-bonus last-pull integral (Step 4.3(c)): $\sum_{r=0}^\infty \frac{g(2\psi \cdot 4^r)}{2^r} \le 5(4 + 6\log 2) \approx 40.794415 < 41$, and $64 \times 41 = 2624$.
Summing gives $1 + 2 + 128 + 16 + 348 + 2624 = 3119 < 3120$ (or $3120$ with the integer bound $349$).

**5.** Fix $q \ge \max(4, r_0 + 2)$ and assume $\sigma_q \le T$ and $\omega \notin E_q^{\mathrm{base}} = E_{q, 1} \cup E_{q, 2} \cup E_{q, 3}$:
- **(a)** Since $\omega \notin E_{q, 1}$, $S_{B_q}(\sigma_q - 1) \le 7 B_q^*$. Since $\omega \notin E_{q, 3}$ and $\sigma_q \le T$, $S_{G_q}(\sigma_q - 1) \le 14 B_q^*$. If we also had $S_{M_q}(\sigma_q - 1) \le 7 B_q^*$, then by definition $\omega \in E_{q, 2} \subseteq E_q^{\mathrm{base}}$, contradiction. Hence $S_{M_q}(\sigma_q - 1) > 7 B_q^*$.
- **(b)** If $\omega \notin E_{q, 4}$, then $S_{M_q}(\sigma_{q-2} - 1) \le 7 B_q^* < S_{M_q}(\sigma_q - 1)$. Because $t \mapsto S_{M_q}(t - 1)$ is non-decreasing, this strictly forces $\sigma_{q-2} < \sigma_q \le T$.
- **(c)** Recall $G_p = \{\Delta_j \le 2^p \Delta_0\}$, $M_p = \{2^p \Delta_0 < \Delta_j \le 2^{p+2}\Delta_0\}$, and $B_p = \{\Delta_j > 2^{p+2}\Delta_0\}$. Because each middle shell $M_p$ spans a factor of $4 = 2^2$ in gap width, shifting the index by *two* levels aligns the boundaries cleanly:
  $$M_q = (2^q\Delta_0, 2^{q+2}\Delta_0] \subseteq (2^{(q-2)+2}\Delta_0, \infty) = B_{q-2},$$
  $$M_{q-2} = (2^{q-2}\Delta_0, 2^q\Delta_0] \subseteq [0, 2^q\Delta_0] = G_q.$$
  Shifting by only one level ($q - 1$) would leave $M_q \cap M_{q-1} = (2^q\Delta_0, 2^{q+1}\Delta_0]$ outside $B_{q-1}$ and $M_{q-1} \cap M_q$ outside $G_q$.

**6.** With $K = 3$, $\Delta_{\min} = 0.5$, and $\lambda = 0.1$:
- $\varepsilon = 0.05$, $\varepsilon^2/4 = 0.000625 < 10$, so $u_{\mathrm{req}} = e^{10} \approx 22{,}026.4658$.
- $T_{\mathrm{req}} = \frac{3 e^{10}}{e^2 (0.05)^2} = 1200 e^8 \approx 3.5771 \times 10^6$, and $T_{\mathrm{req}} / K = 400 e^8 \approx 1.1924 \times 10^6$.
- $s_1 = \frac{4 \cdot 10}{0.0025} = 16{,}000 \ge 1$.
- $\log_2(16{,}000) \approx 13.9658$, so $j_1 = 13 + 1 = 14$, giving $2^{j_1 - 1} = 8{,}192 \le 16{,}000 < 2^{j_1} = 16{,}384 \ll 1.1924 \times 10^6 = T_{\mathrm{req}} / K$. Every block in Ranges 1a and 1b satisfies $a = 2^j \ge 1$ with zero coverage gap.
