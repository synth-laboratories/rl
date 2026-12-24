# Worked Examples: Kaczmarz Tracking, Sign-Split Advantage Estimation, and $x \ln x$ Confidence-Width Shaving

To see every mechanism of KO-OMD (Theorem 1 and Lemmas 1–9) in concrete exact arithmetic, we trace four small self-contained calculations matching the Lean 4 formalization.

### Instance A: Three-Episode Kaczmarz Predictor Update (Lemma 3)

Consider a 2-layer tabular MDP ($H = 2$) with $\mathcal{S}_0 = \{s_0\}$, $\mathcal{S}_1 = \{s_1\}$ ($S = 2$) and $\mathcal{A} = \{a_0, a_1\}$ ($A = 2$). Index state-action pairs in the order $\bigl((s_0, a_0), (s_0, a_1), (s_1, a_0), (s_1, a_1)\bigr)$. KO-OMD initializes $m_1 = (\frac{1}{2}, \frac{1}{2}, \frac{1}{2}, \frac{1}{2})$. Suppose over episodes $t = 1, 2, 3$ the visited trajectory is always $x_t = (1, 0, 1, 0)$ (visiting $(s_0, a_0)$ then $(s_1, a_0)$, so $\|x_t\|_2^2 = 2 = H$), and the adversary chooses:
$$\ell_1 = \bigl(1, 0, \tfrac{1}{2}, 0\bigr), \qquad \ell_2 = \bigl(1, 0, \tfrac{1}{2}, 0\bigr), \qquad \ell_3 = \bigl(\tfrac{1}{2}, 0, 0, 0\bigr).$$
The learner observes only $x_t$ and the exact episode total $L_t = \langle x_t, \ell_t \rangle$, updating $m_{t+1} = \Pi_{[0,1]^4}(m_t + \frac{\Delta L_t}{H} x_t)$ where $\Delta L_t = L_t - \langle x_t, m_t \rangle$.

### Instance B: Markov Advantage Cancellation and Sign-Split Optimism (Lemma 8)

Consider a 2-layer tabular MDP ($H = 2$) with $\mathcal{S}_0 = \{s_0\}$, $\mathcal{S}_1 = \{u, v\}$, $\mathcal{A} = \{0, 1\}$, uniform policy $\pi_t(a \mid s) = \frac{1}{2}$ for all $(s, a)$, and true transition kernel
$$P(u \mid s_0, 0) = \frac{3}{4}, \quad P(v \mid s_0, 0) = \frac{1}{4}, \qquad P(u \mid s_0, 1) = \frac{1}{4}, \quad P(v \mid s_0, 1) = \frac{3}{4}.$$
Let the residual loss vector $\delta_t = \ell_t - m_t$ take values
$$\delta_t(s_0, 0) = 1, \quad \delta_t(s_0, 1) = 0, \quad \delta_t(u, 0) = 1, \quad \delta_t(u, 1) = 0, \quad \delta_t(v, 0) = 0, \quad \delta_t(v, 1) = 0.$$
Suppose the transition confidence box produces occupancy bounds $l_t(u) = \frac{2}{5}$ and $u_t(u) = \frac{3}{5}$ (note $l_t(u) \ge \frac{1}{2} u_t(u)$ and $u \notin \mathcal{B}_t$ for $S T \ge 2$), and the optimistic marginal occupancy satisfies $\widehat{r}_t(u) = \frac{1}{2}$ (so $\widehat{r}_t(u, 0) = \widehat{r}_t(u, 1) = \frac{1}{4}$).

### Instance C: KL $\ge$ Triangular Discrimination on a Stochastic Branch (Lemma 1(1) & Lemma 6(2))

At layer $k = 0$ of a 3-layer MDP, suppose $(s_0, a)$ transitions uniformly to two layer-$1$ states $v_1, v_2$ ($P(v_1 \mid s_0, a) = P(v_2 \mid s_0, a) = \frac{1}{2}$), and from layer $1$ to a target state $s \in \mathcal{S}_2$ the policy-induced reachability probabilities are $q_P(v_1 \to s) = \frac{3}{4}$ and $q_P(v_2 \to s) = \frac{1}{4}$, so $\mu_{s_0, a}(s) = \frac{1}{2}$.

### Instance D: Tight Boundary Parameters ($T = 2, S = 1, A = 1, H = 1$)

Take the minimal valid horizon $T = 2$ with $S = 1$, $A = 1$, $H = 1$ (so $T = \max\{2, S, A\}$ is tight), with $L = \ln 2$.

---

## Common Mistakes

1. **Using a single denominator ($u_t(s)$ everywhere) in the advantage estimator:** Under per-step bandit feedback, all incurred losses are nonnegative ($\ell_t \in [0, 1]$), so dividing by the upper occupancy bound $u_t(s)$ always underestimates the true loss. With Kaczmarz residuals $\delta_t = \ell_t - m_t \in [-1, 1]^{\mathcal{S} \times \mathcal{A}}$, however, $\Delta L_t = \langle x_t, \delta_t \rangle$ is *signed* and can be negative, and the baseline term $-\mathbf{1}\{s \in x_t\}\Delta L_t$ carries the opposite sign from $+\frac{\mathbf{1}\{(s,a)\in x_t\}}{\pi_t(a\mid s)}\Delta L_t$. Using $u_t(s)$ for both positive and negative parts would create *positive* estimator bias on the comparator $\pi'$. Splitting $\Delta L_t = (\Delta L_t)_+ - (\Delta L_t)_-$ and assigning opposite denominators ($u_t(s)$ vs. $l_t(s)$) guarantees pointwise optimism for every $(s, a)$ while making $-\langle \widehat{r}_t, g_t \rangle$ simplify to a positive multiple of $(u_t(s) - l_t(s))|\Delta L_t|$.
2. **Dropping the shift $\varepsilon$ in the log-barrier $\psi(r) = -\sum_{(s,a)} \ln(r(s, a) + \varepsilon)$:** In a layered tabular MDP with unknown transitions, some states may be genuinely unreachable ($r(s, a) = 0$ for every $r \in \mathcal{R}_t$), or the polytope $\mathcal{R}_t$ may have empty interior. An unshifted log-barrier $-\sum \ln r(s, a)$ diverges to $+\infty$ on every feasible point whenever an unreachable state exists. Shifting by $\varepsilon = \frac{1}{2 S A T^2}$ makes $\psi$ smooth ($C^\infty$) and strictly convex on an open neighborhood of $[0, 1]^{\mathcal{S} \times \mathcal{A}}$, giving both a finite analytic-center Bregman diameter $D_{\max} = S A \ln(1 + \varepsilon^{-1}) \le 6 S A \ln T$ and tight local norms $\widehat{r}_t(s, a) + \varepsilon \le 2\widehat{r}_t(s, a)$ on all good states $s \notin \mathcal{B}_t$.
3. **Applying Cauchy–Schwarz naively to the confidence width $u_t(s) - l_t(s)$ without the $x \ln x$ Doob-martingale bound:** A standard Cauchy–Schwarz bound on the Forward Value Difference Lemma over all $h$ layers loses an extra factor of $H$ in $\sum_{s} D_1^{\mathrm{centered}}(s)^2 / u_t(s)$, yielding $\widetilde{O}(\sqrt{H^4 S^2 A V_1})$ instead of the target $\widetilde{O}(\sqrt{H^3 S^2 A V_1})$. Applying Lemma 1(1) ($\phi(x) - \phi(y) - \phi'(y)(x - y) \ge \frac{(x-y)^2}{2(x+y)}$ for $\phi(x) = x \ln x$) telescopes the conditional-reachability Doob martingale across layers $k = 0, \dots, h - 1$ to a single entropy term $2 d^{\pi_t}(s; P)\ln(1/d^{\pi_t}(s; P))$, shaving the extra factor of $H$.

---

## Questions

1. **Tracing Kaczmarz updates and potential decrease (Instance A):** Compute $L_t$, $\Delta L_t$, $m_{t+1}$, and $\|m_{t+1} - \ell_t\|_2^2$ vs. $\|m_t - \ell_t\|_2^2 - \frac{(\Delta L_t)^2}{H}$ for $t = 1, 2, 3$. Verify that $m_2$ predicts $L_2$ with zero residual even though $m_2 \neq \ell_2$ coordinatewise, and check that $G_3 = \sum_{t=1}^3 (\Delta L_t)^2$ satisfies Lemma 3's bound $\frac{1}{4} H S A + 2 H \sum_{t=1}^2 \|\ell_{t+1} - \ell_t\|_1$.
2. **Verifying prefix-loss cancellation and pointwise optimism (Instance B):**
   - (a) Compute $d^{\pi_t}(u; P)$, $V^{\pi_t}(u; \delta_t; P)$, $A^{\pi_t}(u, 0; \delta_t; P)$, and $A^{\pi_t}(u, 1; \delta_t; P)$.
   - (b) By enumerating all $8$ trajectories $(a_0, s_1, a_1)$, verify the exact Markov advantage identity
     $$\mathbb{E}\!\left[\left(\frac{\mathbf{1}\{(u, 0) \in x_t\}}{\pi_t(0 \mid u)} - \mathbf{1}\{u \in x_t\}\right)\Delta L_t\right] = d^{\pi_t}(u; P)\, A^{\pi_t}(u, 0; \delta_t; P),$$
     noting explicitly how the nonzero layer-$0$ prefix loss $\delta_t(s_0, 0) = 1$ cancels out.
   - (c) Compute $\mathbb{E}[g_t(u, 0)]$ and $\mathbb{E}[g_t(u, 1)]$ across the $8$ trajectories and confirm Lemma 8(1): $\mathbb{E}[g_t(u, a)] \le A^{\pi_t}(u, a; \delta_t; P)$ for both $a \in \{0, 1\}$.
3. **Verifying the exact learner inner-product identity for both signs of $\Delta L_t$ (Instance B):** Evaluate $g_t(u, 0)$, $g_t(u, 1)$, and $-\sum_{a \in \{0,1\}} \widehat{r}_t(u, a) g_t(u, a)$ on a trajectory visiting $(u, 0)$ when: (a) $\Delta L_t = +2$, and (b) $\Delta L_t = -1$. Confirm both match Lemma 8(2)'s exact formula $\widehat{r}_t(u)\frac{u_t(u) - l_t(u)}{l_t(u) u_t(u)} |\Delta L_t|$.
4. **Checking KL $\ge$ triangular discrimination (Instance C):** Compute both sides of
   $$\sum_{v \in \{v_1, v_2\}} P(v \mid s_0, a)\,\frac{\bigl(q_P(v \to s) - \mu_{s_0, a}(s)\bigr)^2}{2\bigl(q_P(v \to s) + \mu_{s_0, a}(s)\bigr)} \;\le\; \sum_{v \in \{v_1, v_2\}} P(v \mid s_0, a)\,\phi\bigl(q_P(v \to s)\bigr) - \phi\bigl(\mu_{s_0, a}(s)\bigr)$$
   explicitly and verify the inequality.
5. **Checking KO-OMD parameters at the tight boundary (Instance D):** For $T = 2, S = 1, A = 1, H = 1$, compute exact expressions for $\iota$, $\varepsilon$, $D_{\max}$, and $\eta_0$, and verify all five logarithmic bounds of Lemma 1(7): $\iota \le 15 L$, $D_{\max} \le 6 S A L$, $2 + L \le 4 L$, $\max\{1, \ln(S T)\} \le 2 L$, and $2 + \log_2 T \le 5 L$.

---

## Worked answers

**1.** At each episode $t$, $H = 2$ and $x_t = (1, 0, 1, 0)$:
- **Episode $t = 1$:** $L_1 = 1 + \frac{1}{2} = \frac{3}{2}$, $\langle x_1, m_1 \rangle = \frac{1}{2} + \frac{1}{2} = 1$, so $\Delta L_1 = \frac{1}{2}$. Updating $m_2 = \Pi_{[0,1]^4}\bigl(m_1 + \frac{1}{4} x_1\bigr)$ gives
  $$m_2 = \bigl(\tfrac{3}{4}, \tfrac{1}{2}, \tfrac{3}{4}, \tfrac{1}{2}\bigr).$$
  The squared distances are $\|m_1 - \ell_1\|_2^2 = (\frac{1}{2})^2 + (\frac{1}{2})^2 + 0 + (\frac{1}{2})^2 = \frac{3}{4}$ and $\|m_2 - \ell_1\|_2^2 = (\frac{1}{4})^2 + (\frac{1}{2})^2 + (\frac{1}{4})^2 + (\frac{1}{2})^2 = \frac{5}{8}$, matching exact drop $\|m_1 - \ell_1\|_2^2 - \|m_2 - \ell_1\|_2^2 = \frac{1}{8} = \frac{(\Delta L_1)^2}{H}$.
- **Episode $t = 2$:** Notice $m_2 \neq \ell_2$ coordinatewise (since $m_2(s_0, a_0) = \frac{3}{4} \neq 1$ and $m_2(s_1, a_0) = \frac{3}{4} \neq \frac{1}{2}$), yet the episode-total prediction is $\langle x_2, m_2 \rangle = \frac{3}{4} + \frac{3}{4} = \frac{3}{2} = L_2$! Hence $\Delta L_2 = 0$, $m_3 = m_2$, and the potential drop is $0 = \frac{(\Delta L_2)^2}{H}$. (Kaczmarz only needs to match the *projected* sum along visited trajectories, never recover per-step losses individually.)
- **Episode $t = 3$:** $L_3 = \frac{1}{2} + 0 = \frac{1}{2}$, $\langle x_3, m_3 \rangle = \frac{3}{2}$, so $\Delta L_3 = -1$. Updating $m_4 = \Pi_{[0,1]^4}(m_3 - \frac{1}{2} x_3)$ gives $m_4 = (\frac{1}{4}, \frac{1}{2}, \frac{1}{4}, \frac{1}{2})$. Here $\|m_3 - \ell_3\|_2^2 = (\frac{1}{4})^2 + (\frac{1}{2})^2 + (\frac{3}{4})^2 + (\frac{1}{2})^2 = \frac{9}{8}$ and $\|m_4 - \ell_3\|_2^2 = (\frac{1}{4})^2 + (\frac{1}{2})^2 + (\frac{1}{4})^2 + (\frac{1}{2})^2 = \frac{5}{8}$, dropping by $\frac{1}{2} = \frac{(\Delta L_3)^2}{H}$.
- **Total energy vs. Lemma 3:** $G_3 = (\frac{1}{2})^2 + 0^2 + (-1)^2 = \frac{5}{4}$, while $\|\ell_2 - \ell_1\|_1 = 0$ and $\|\ell_3 - \ell_2\|_1 = \frac{1}{2} + \frac{1}{2} = 1$, giving Lemma 3's bound $\frac{1}{4}(2)(2)(2) + 2(2)(1) = 2 + 4 = 6 \ge \frac{5}{4}$.

**2.**
- **(a)** Since $\pi_t(0 \mid s_0) = \pi_t(1 \mid s_0) = \frac{1}{2}$,
  $$d^{\pi_t}(u; P) = \tfrac{1}{2}\cdot\tfrac{3}{4} + \tfrac{1}{2}\cdot\tfrac{1}{4} = \tfrac{1}{2}.$$
  At layer $1$, $Q^{\pi_t}(u, 0; \delta_t; P) = 1$, $Q^{\pi_t}(u, 1; \delta_t; P) = 0$, $V^{\pi_t}(u; \delta_t; P) = \frac{1}{2}(1 + 0) = \frac{1}{2}$, so
  $$A^{\pi_t}(u, 0; \delta_t; P) = +\tfrac{1}{2}, \qquad A^{\pi_t}(u, 1; \delta_t; P) = -\tfrac{1}{2}.$$
- **(b)** Only the 4 trajectories with $s_1 = u$ contribute to $\bigl(\frac{\mathbf{1}\{(u, 0) \in x_t\}}{1/2} - \mathbf{1}\{u \in x_t\}\bigr)\Delta L_t$:
  - $(a_0 = 0, u, a_1 = 0)$: prob $\frac{1}{2}\cdot\frac{3}{4}\cdot\frac{1}{2} = \frac{3}{16}$, $\Delta L_t = 1 + 1 = 2$, multiplier $2 - 1 = +1$, contribution $+\frac{6}{16}$;
  - $(a_0 = 0, u, a_1 = 1)$: prob $\frac{3}{16}$, $\Delta L_t = 1 + 0 = 1$, multiplier $0 - 1 = -1$, contribution $-\frac{3}{16}$;
  - $(a_0 = 1, u, a_1 = 0)$: prob $\frac{1}{2}\cdot\frac{1}{4}\cdot\frac{1}{2} = \frac{1}{16}$, $\Delta L_t = 0 + 1 = 1$, multiplier $+1$, contribution $+\frac{1}{16}$;
  - $(a_0 = 1, u, a_1 = 1)$: prob $\frac{1}{16}$, $\Delta L_t = 0 + 0 = 0$, multiplier $-1$, contribution $0$.
  Notice the prefix loss $\delta_t(s_0, 0) = 1$ appears with weight $+\frac{3}{16}$ on $a_1 = 0$ and $-\frac{3}{16}$ on $a_1 = 1$, canceling identically! Summing all contributions gives $\frac{6 - 3 + 1}{16} = \frac{4}{16} = \frac{1}{4} = \frac{1}{2} \cdot \frac{1}{2} = d^{\pi_t}(u; P)\, A^{\pi_t}(u, 0; \delta_t; P)$.
- **(c)** Since $\Delta L_t \ge 0$ on all $8$ trajectories, $g_t(u, a) = \bigl(\frac{\mathbf{1}\{(u, a)\in x_t\}}{(3/5)(1/2)} - \frac{\mathbf{1}\{u\in x_t\}}{2/5}\bigr)\Delta L_t = \bigl(\frac{10}{3}\mathbf{1}\{(u, a)\in x_t\} - \frac{5}{2}\mathbf{1}\{u\in x_t\}\bigr)\Delta L_t$. Summing over the 4 trajectories visiting $u$:
  - For $a = 0$: $\frac{3}{16}(\frac{10}{3} - \frac{5}{2})\cdot 2 + \frac{3}{16}(-\frac{5}{2})\cdot 1 + \frac{1}{16}(\frac{10}{3} - \frac{5}{2})\cdot 1 + 0 = \frac{3}{16}\cdot\frac{5}{3} - \frac{15}{32} + \frac{5}{96} = \frac{30 - 45 + 5}{96} = -\frac{10}{96} = -\frac{5}{48} \le +\frac{1}{2} = A^{\pi_t}(u, 0; \delta_t; P)$.
  - For $a = 1$: $\frac{3}{16}(-\frac{5}{2})\cdot 2 + \frac{3}{16}(\frac{10}{3} - \frac{5}{2})\cdot 1 + \frac{1}{16}(-\frac{5}{2})\cdot 1 + 0 = -\frac{15}{16} + \frac{5}{32} - \frac{5}{32} = -\frac{15}{16} \le -\frac{1}{2} = A^{\pi_t}(u, 1; \delta_t; P)$.

**3.** With $l_t(u) = \frac{2}{5}$, $u_t(u) = \frac{3}{5}$, $\pi_t(0 \mid u) = \pi_t(1 \mid u) = \frac{1}{2}$, and $\widehat{r}_t(u, 0) = \widehat{r}_t(u, 1) = \frac{1}{4}$:
- **(a) $\Delta L_t = +2$ on $(u, 0)$:** $(\Delta L_t)_+ = 2$, $(\Delta L_t)_- = 0$.
  $$g_t(u, 0) = \frac{2}{(3/5)(1/2)} - \frac{2}{2/5} = \frac{20}{3} - 5 = \frac{5}{3}, \qquad g_t(u, 1) = 0 - \frac{2}{2/5} = -5.$$
  Thus $-\sum_a \widehat{r}_t(u, a) g_t(u, a) = -\frac{1}{4}(\frac{5}{3} - 5) = -\frac{1}{4}(-\frac{10}{3}) = \frac{5}{6}$. Comparing with Lemma 8(2):
  $$\widehat{r}_t(u)\,\frac{u_t(u) - l_t(u)}{l_t(u)\, u_t(u)}\,|\Delta L_t| = \frac{1}{2}\cdot\frac{1/5}{6/25}\cdot 2 = \frac{1}{2}\cdot\frac{5}{6}\cdot 2 = \frac{5}{6}.$$
- **(b) $\Delta L_t = -1$ on $(u, 0)$:** $(\Delta L_t)_+ = 0$, $(\Delta L_t)_- = 1$.
  $$g_t(u, 0) = -\frac{1}{(2/5)(1/2)} - \left(-\frac{1}{3/5}\right) = -5 + \frac{5}{3} = -\frac{10}{3}, \qquad g_t(u, 1) = 0 - \left(-\frac{1}{3/5}\right) = +\frac{5}{3}.$$
  Thus $-\sum_a \widehat{r}_t(u, a) g_t(u, a) = -\frac{1}{4}(-\frac{10}{3} + \frac{5}{3}) = \frac{5}{12}$, again matching $\frac{1}{2}\cdot\frac{5}{6}\cdot 1 = \frac{5}{12}$ identically!

**4.** With $P(v_1 \mid s_0, a) = P(v_2 \mid s_0, a) = \frac{1}{2}$, $q_1 = \frac{3}{4}$, $q_2 = \frac{1}{4}$, and $\mu = \frac{1}{2}$:
- **Left-hand side (triangular discrimination):**
  $$\frac{1}{2}\cdot\frac{(3/4 - 1/2)^2}{2(3/4 + 1/2)} + \frac{1}{2}\cdot\frac{(1/4 - 1/2)^2}{2(1/4 + 1/2)} = \frac{1}{2}\left(\frac{1/16}{5/2} + \frac{1/16}{3/2}\right) = \frac{1}{2}\left(\frac{1}{40} + \frac{1}{24}\right) = \frac{1}{2}\cdot\frac{8}{120} = \frac{1}{30} \approx 0.033333.$$
- **Right-hand side (KL / $\phi$-Bregman divergence for $\phi(x) = x \ln x$):**
  $$\frac{1}{2}\left(\frac{3}{4}\ln\frac{3}{4} + \frac{1}{4}\ln\frac{1}{4}\right) - \frac{1}{2}\ln\frac{1}{2} = \frac{3}{8}\ln\frac{3}{2} + \frac{1}{8}\ln\frac{1}{2} = \frac{1}{8}\ln\frac{27}{16} \approx 0.065406.$$
Indeed $\frac{1}{30} \approx 0.033333 \le 0.065406 = \frac{1}{8}\ln\frac{27}{16}$.

**5.** At $T = 2, S = 1, A = 1, H = 1$, we have $L = \ln 2 \approx 0.693147 > \frac{1}{2}$:
- $\iota = \ln(2 \cdot 1^2 \cdot 1 \cdot 2^{11}) = \ln(2^{12}) = 12 \ln 2 \approx 8.317766 \le 15 \ln 2 \approx 10.397208$.
- $\varepsilon = \frac{1}{2 \cdot 1 \cdot 1 \cdot 2^2} = \frac{1}{8}$.
- $D_{\max} = 1 \cdot 1 \cdot \ln(1 + 8) = \ln 9 = 2 \ln 3 \approx 2.197225 \le 6 \ln 2 = \ln 64 \approx 4.158883$.
- $\eta_0 = \min\bigl\{\frac{1}{8}, \sqrt{\frac{\ln 9}{64}}\bigr\} = \frac{1}{8}$ (since $\ln 9 > 1 \implies \sqrt{\frac{\ln 9}{64}} > \frac{1}{8}$).
- $2 + L = 2 + \ln 2 \approx 2.693147 \le 4 \ln 2 \approx 2.772589$.
- $\max\{1, \ln(S T)\} = \max\{1, \ln 2\} = 1 \le 2 \ln 2 \approx 1.386294$.
- $2 + \log_2 T = 2 + 1 = 3 \le 5 \ln 2 \approx 3.465736$.
Every bound of Lemma 1(7) holds strictly even at the tightest legal boundary $T = 2, S = 1, A = 1$.
