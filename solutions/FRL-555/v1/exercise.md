# Worked Example: Law of Total Variance, Simplex Rounding, and Stationary Count-Splitting

Consider a stationary episodic MDP with $S = 2$ states $\mathcal{S} = \{x_1, x_2\}$, $A = 2$ actions $\mathcal{A} = \{a_0, a_1\}$, horizon $H = 4$, initial state $x_1$, and $d = 2$ reward objectives:
- **Transition kernel $P$ (shared across stages $h = 1, 2, 3$):**
  - At $x_1$, action $a_0$ stays at $x_1$ with probability $1/2$ and moves to $x_2$ with probability $1/2$: $P(x_1 \mid x_1, a_0) = P(x_2 \mid x_1, a_0) = 1/2$.
  - At $x_1$, action $a_1$ moves deterministically to $x_2$: $P(x_2 \mid x_1, a_1) = 1$.
  - State $x_2$ is absorbing under both actions: $P(x_2 \mid x_2, a_0) = P(x_2 \mid x_2, a_1) = 1$.
- **Known deterministic rewards $r_h(s, a) \in [0, 1]^2$ (identical at $h = 1, 2, 3, 4$):**
  $$r_h(x_1, a) = (1, 0), \qquad r_h(x_2, a) = (0, 1) \qquad \forall a \in \{a_0, a_1\}.$$
Thus objective 1 rewards remaining in $x_1$ and objective 2 rewards visiting $x_2$.

## Common Mistake

Why can we not obtain $\widetilde{O}\!\left(\frac{\min\{d, S\} H^2 S A}{\varepsilon^2} + \frac{H^2 S^2 A}{\varepsilon}\right)$ simply by replacing the Hoeffding bonus in `PF-UCB` with an empirical Bernstein bonus and bounding trajectory deviations by Azuma–Hoeffding?

Two separate failures occur immediately:
1. **Losing the $d$-free lower-order term (or the $\min\{d, S\}$ leading term):** In `PF-UCB-B`, we must upper-bound $\overline{V}_h^k - V_h^{\pi^k(w)}$ via the empirical transition error $(\widehat{P}^k - P) \cdot V_{h+1}^{\pi^k(w)}$. Because $\pi^k(w)$ is data-dependent, we cannot apply Bernstein's inequality directly to $V_{h+1}^{\pi^k(w)}$ without covering all possible policies (which costs an exponential factor $A^{SH}$) or covering $[0, H]^S$ (which costs $S$ instead of $\min\{d, S\}$ in the leading term!). Conversely, applying entrywise bounds with width $\iota_1 \propto d$ would inflate the lower-order $1/N^k$ term from $H^2 S^2 A / \varepsilon$ to $d H^2 S^2 A / \varepsilon$.
2. **Reintroducing $H^3$ via Azuma–Hoeffding:** The per-episode sum of stage bonuses $X_k = \sum_{h=1}^{H-1} \bar{\beta}_h^k(s_h^k, a_h^k; w^k)$ has range $[0, H^2]$. Applying Azuma–Hoeffding to $\sum_{k=1}^K (\mathbb{E}[X_k \mid \mathcal{F}_{k-1}] - X_k)$ injects an error of order $H^2 \sqrt{K \ln(1/\delta)}$—Wait: even worse, $Y_k = \sum_{h=1}^{H-1} \operatorname{Var}_P(V_{h+1}^{\pi^k})$ has range $[0, H^3/4]$, so Azuma–Hoeffding adds $H^3 \sqrt{K}$ to $\sum Y_k$ and $H^2 \sqrt{K}$ to $\sum X_k$, which divides by $K$ to give $H^2 / \sqrt{K}$ (requiring $K \gtrsim H^4 / \varepsilon^2$ episodes instead of $H^2 / \varepsilon^2$!).

`PF-UCB-B` avoids failure (1) by **$V^*$-centering** (Lemma 12) combined with a **$d$-free entrywise event $\mathcal{E}_2$** (Lemma 9), and avoids failure (2) by **forward and reverse exponential supermartingales** for bounded nonnegative sequences (Lemma 7), which replace $B \sqrt{K \ln(1/\delta)}$ by a multiplicative factor of $2$ plus a purely additive $2 B \ln(1/\delta)$!

## Questions

1. For any preference vector $w = (w_1, 1 - w_1) \in \Delta_2$, compute the exact Bellman optimal value $V_1^*(x_1; w)$ and optimal policy $\pi^*(w)$, and verify the weight-Lipschitz bound $|V_1^*(x_1; w) - V_1^*(x_1; \tilde{w})| \le H \|w - \tilde{w}\|_1$ from Lemma 1(3).
2. Fix $w = (1, 0)$ and the deterministic policy $\pi$ that always chooses $a_0$. Compute $V_h^\pi(x_1; w)$ for $h = 1, 2, 3, 4$, compute the exact expected sum of stagewise next-state variances $\mathbb{E}_{\pi, P}[\sum_{h=1}^{3} \operatorname{Var}_{P(s_h, a_h)}(V_{h+1}^\pi(\cdot; w))]$, and verify directly that it equals $\operatorname{Var}_{\pi, P}(\sum_{h=1}^4 w^\top r_h(s_h, a_h)) \le H^2 / 4 = 4$ (Lemma 2). Compare this with the naive range-squared sum $\sum_{h=1}^3 (H - h)^2$.
3. Trace the deterministic simplex rounding rule $\hat{w}(w) \in \mathcal{G}(d, M)$ of Lemma 3 for $d = 3$, grid resolution $M = 5$, and query weight $w = (0.37, 0.28, 0.35)$. Verify $\hat{w}(w) \in \mathcal{G}(3, 5)$ and check the $\ell_1$ error against the theoretical bound $d / M = 3/5$.
4. Suppose a stationary state-action pair $(s, a)$ is visited $n_k = H - 1 = 3$ times in every episode $k = 1, \dots, 6$ (the maximum possible per episode when $H = 4$). Compute the pre-episode counts $N^k(s, a)$, count the total visits occurring while $N^k(s, a) < H$, and compute the exact large-count harmonic sum $\sum_{k : N^k \ge H} n_k / N^k$. Verify both inequalities of Lemma 14.
5. Suppose we change the preference-free interaction by giving the learner **non-stationary** transitions $P_h$ (one independent kernel per stage $h = 1, \dots, H - 1$). Which exact step in the proof of Theorem 1 breaks, and why does the horizon scaling increase from $H^2$ to $H^3$?

## Worked answers
**1.** At $x_2$ (which is absorbing), the return over stages $h, \dots, 4$ is $(5 - h)(1 - w_1)$ under every policy. At $x_1$:
- Choosing $a_1$ yields immediate reward $w_1$ and deterministic transition to $x_2$, giving total return $w_1 + 3(1 - w_1) = 3 - 2 w_1$.
- Always choosing $a_0$ keeps the state at $x_1$ at stage $h$ with probability $(1/2)^{h-1}$, so the expected number of stages spent at $x_1$ is $1 + 1/2 + 1/4 + 1/8 = 15/8$ and at $x_2$ is $4 - 15/8 = 17/8$, giving return
  $$V_1^{\text{all-}a_0}(x_1; w) = \frac{15}{8} w_1 + \frac{17}{8}(1 - w_1) = \frac{17 - 2 w_1}{8}.$$
Comparing per-stage rewards $w_1$ at $x_1$ versus $1 - w_1$ at $x_2$, backward induction shows that $a_0$ is optimal at $x_1$ at every stage $h \in \{1, 2, 3\}$ when $w_1 \ge 1/2$, while $a_1$ is optimal at every stage when $w_1 < 1/2$. Therefore
$$V_1^*(x_1; w) = \max\!\left(\frac{17 - 2 w_1}{8},\; 3 - 2 w_1\right).$$
For any $w = (w_1, 1 - w_1)$ and $\tilde{w} = (\tilde{w}_1, 1 - \tilde{w}_1)$, $\|w - \tilde{w}\|_1 = 2 |w_1 - \tilde{w}_1|$. The slopes of the two linear branches with respect to $w_1$ are $-1/4$ and $-2$, so $|V_1^*(x_1; w) - V_1^*(x_1; \tilde{w})| \le 2 |w_1 - \tilde{w}_1| = 1 \cdot \|w - \tilde{w}\|_1 \le 4 \|w - \tilde{w}\|_1 = H \|w - \tilde{w}\|_1$.

**2.** For $w = (1, 0)$ and $\pi \equiv a_0$, $V_h^\pi(x_2) = 0$ for all $h$, and backward recursion $V_h^\pi(x_1) = 1 + \frac{1}{2} V_{h+1}^\pi(x_1)$ gives:
$$V_4^\pi(x_1) = 1, \qquad V_3^\pi(x_1) = \frac{3}{2}, \qquad V_2^\pi(x_1) = \frac{7}{4}, \qquad V_1^\pi(x_1) = \frac{15}{8}.$$
Since $x_2$ is absorbing with zero variance, only visits to $x_1$ contribute, with occupancy $d_h(x_1) = (1/2)^{h-1}$ and $\operatorname{Var}_{P(x_1, a_0)}(V_{h+1}^\pi) = \frac{1}{4} V_{h+1}^\pi(x_1)^2$:
- $h = 1$: $d_1(x_1) = 1$, $\operatorname{Var}_P(V_2^\pi) = \frac{1}{4}(7/4)^2 = \frac{49}{64}$, contribution $= \frac{49}{64}$.
- $h = 2$: $d_2(x_1) = \frac{1}{2}$, $\operatorname{Var}_P(V_3^\pi) = \frac{1}{4}(3/2)^2 = \frac{9}{16}$, contribution $= \frac{9}{32} = \frac{18}{64}$.
- $h = 3$: $d_3(x_1) = \frac{1}{4}$, $\operatorname{Var}_P(V_4^\pi) = \frac{1}{4}(1)^2 = \frac{1}{4}$, contribution $= \frac{1}{16} = \frac{4}{64}$.

Summing yields $\mathbb{E}[\sum_{h=1}^3 \operatorname{Var}_P(V_{h+1}^\pi)] = \frac{49 + 18 + 4}{64} = \frac{71}{64} = 1.109375$.

Directly, the cumulative return $R$ takes values $1, 2, 3, 4$ with probabilities $1/2, 1/4, 1/8, 1/8$, so $\mathbb{E}[R] = \frac{15}{8}$ and $\mathbb{E}[R^2] = \frac{1}{2}(1) + \frac{1}{4}(4) + \frac{1}{8}(9) + \frac{1}{8}(16) = \frac{37}{8} = \frac{296}{64}$, giving
$$\operatorname{Var}(R) = \frac{296}{64} - \left(\frac{15}{8}\right)^2 = \frac{296 - 225}{64} = \frac{71}{64} \le \frac{H^2}{4} = 4.$$
By contrast, the naive Hoeffding range-squared sum $\sum_{h=1}^3 (H - h)^2 = 9 + 4 + 1 = 14$ (which grows as $\Theta(H^3)$ in general) is already more than $12\times$ larger than the true variance sum $71/64$ at $H = 4$.

**3.** With $d = 3$, $M = 5$, and $w = (0.37, 0.28, 0.35)$:
- $M w = (1.85, 1.40, 1.75)$, so $z^0 = \lfloor M w \rfloor = (1, 1, 1)$ and remainders are $r = (0.85, 0.40, 0.75)$.
- The shortfall is $R = M - \sum_i z_i^0 = 5 - 3 = 2$, and $S_+ = \{i : r_i > 0\} = \{1, 2, 3\}$ satisfies $|S_+| = 3 > 2 = R$.
- Selecting the $R = 2$ smallest indices in $S_+$ gives $I = \{1, 2\}$, so $z = (2, 2, 1)$ (summing to $5$) and $\hat{w}(w) = z / 5 = (0.4, 0.4, 0.2) \in \mathcal{G}(3, 5)$.
- The $\ell_1$ error is $\|w - \hat{w}(w)\|_1 = |0.37 - 0.40| + |0.28 - 0.40| + |0.35 - 0.20| = 0.03 + 0.12 + 0.15 = 0.30 \le 0.60 = 3/5 = d/M$.

**4.** With $H = 4$, $K = 6$, and $n_k = 3$ per episode, the pre-episode counts are:
$$N^1 = 0,\quad N^2 = 3,\quad N^3 = 6,\quad N^4 = 9,\quad N^5 = 12,\quad N^6 = 15, \quad (N^7 = 18).$$
- **Small counts ($N^k < 4$):** Episodes $k = 1, 2$ satisfy $N^k < 4$, contributing $n_1 + n_2 = 3 + 3 = 6 \le 2 H - 2 < 2 H = 8$ visits (Lemma 14(1), summed over $(s, a)$ gives $\le 2 H S A$).
- **Large counts ($N^k \ge 4$):** On episodes $k = 3, 4, 5, 6$, $N^{k+1} = N^k + 3 \le 2 N^k$ holds at every step, and the exact harmonic contribution is
  $$\sum_{k=3}^6 \frac{3}{N^k} = \frac{3}{6} + \frac{3}{9} + \frac{3}{12} + \frac{3}{15} = \frac{1}{2} + \frac{1}{3} + \frac{1}{4} + \frac{1}{5} = \frac{77}{60} \approx 1.2833.$$
  Compare this against the disjoint-interval bound $2 \sum_{m=7}^{18} \frac{1}{m} \approx 2.0902$ and the closed upper bound $2(1 + \ln(KH)) = 2(1 + \ln 24) \approx 8.3561$ from Lemma 14(2). Notice that the factor of $H$ disappeared completely from $L_{\mathrm{har}} = 2 S A (1 + \ln(K H))$ because visits across all $H - 1$ stages are pooled into one stationary counter $N^k(s, a)$.

**5.** Under **non-stationary** transitions $\{P_h\}_{h=1}^{H-1}$, counts cannot be pooled across stages: each stage $h$ maintains its own counter $N_h^k(s, a)$, and the harmonic sum over $(s, a, h)$ in Lemma 14(2) sums over $H - 1$ separate stage counters, growing by a factor of $H$ from $L_{\mathrm{har}} = \widetilde{O}(S A)$ to $\widetilde{O}(H S A)$. Plugging $L_{\mathrm{har}} = \widetilde{O}(H S A)$ into Cauchy–Schwarz in Lemma 16 changes $P_{\mathrm{lead}} = O\!\left(\sqrt{\iota_1 L_{\mathrm{har}} H^2 / K}\right)$ from $\widetilde{O}\!\left(\sqrt{\min\{d, S\} H^2 S A / K}\right)$ to $\widetilde{O}\!\left(\sqrt{\min\{d, S\} H^3 S A / K}\right)$, forcing $K = \widetilde{O}\!\left(\min\{d, S\} H^3 S A / \varepsilon^2\right)$—which matches the known $\Omega(H^3 S A / \varepsilon^2)$ lower bound for non-stationary episodic MDPs even at $d = 1$.
