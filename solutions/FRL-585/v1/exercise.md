# Worked Example: Water-Filling, Cliff Drops, and Synchronized Dyadic Blocks

Take $K = 4$ arms partitioned into $M = 3$ blocks
$$\mathcal{C} = \big\{\, C_1 = \{1, 2\},\; C_2 = \{3\},\; C_3 = \{4\} \,\big\},$$
so block $C_1$ is a nonsingleton pair ($k_1 = 2$) sharing a single depletion clock, while $C_2$ and $C_3$ are independent singleton blocks ($k_2 = k_3 = 1$). Here $K_{\mathrm{ns}} = |C_1| = 2$.

## Common Mistakes

1. **Expecting rotting singletons to force $T^{2/3}$ regret under cliff drops.** Suppose arm $3$ (singleton block $C_2$) has mean $1$ on its first $m$ pulls and suddenly drops to $0$ on pull $m + 1$ (a cliff drop of size $1$, consuming $v = 1$). A sliding-window UCB with fixed window length $W$ tuned for restless rotting suffers $O(W)$ regret on the cliff, or $\tilde{O}((K v)^{1/3} T^{2/3})$ across many singletons. RAW-UCB avoids this completely: on pull $m + 2$ of arm $3$, its adaptive minimum over trailing window lengths $h \in \{1, \dots, m + 1\}$ can select $h = 1$, looking *only* at the single post-cliff pull and ignoring all $m$ stale high-reward pulls! Hence singleton blocks incur zero intra-block regret and at most $\tilde{O}(\sqrt{K T})$ excess-pull regret regardless of cliff heights.
2. **Unsynchronized drops across heterogeneous blocks in a lower bound.** If a partition has blocks of sizes $2$ and $4$ and you choose epoch lengths proportional to block size ($L_1$ and $L_2 = 2 L_1$), then their drop counts $\{L_1, 2L_1, \dots\}$ and $\{2L_1, 4L_1, \dots\}$ fail to align at odd multiples of $L_1$, wasting variation budget in $V_\nu(T) = \sum_{n=1}^{T-1} \max_i (\mu_i(n) - \mu_i(n+1))$. Dyadic bucketing avoids this waste by activating $m^*$ blocks of identical active size $k^* \ge 2$ sharing the exact same epoch length $L$ and identical drop counts $\{L, 2L, \dots, BL\}$.

## Questions

1. **Water-filling threshold and exact sample-path identity (Lemma 1).** Consider horizon $T = 6$ on $\mathcal{C} = \{\{1, 2\}, \{3\}, \{4\}\}$ with deterministic means:
   - Arm $1$: $(0.9, 0.9, 0.2, 0.2, 0.2, 0.2)$; Arm $2$: $(0.5, 0.5, 0.5, 0.5, 0.5, 0.5)$.
   - Arm $3$ (singleton): $(1.0, 1.0, 0.0, 0.0, 0.0, 0.0)$.
   - Arm $4$ (singleton): $(0.4, 0.4, 0.4, 0.4, 0.4, 0.4)$.

   Compute $V_\nu(6)$, the block envelopes $\bar{\mu}_1, \bar{\mu}_2, \bar{\mu}_3$, an optimal block allocation $(m_1^*, m_2^*, m_3^*)$, $J^\star_\nu(\mathcal{C}, 6)$, and a valid water-filling threshold $\theta^* \in [0, 1]$. Then evaluate the trajectory $(I_1, \dots, I_6) = (1, 2, 3, 4, 3, 3)$ and verify Lemma 1(3) term by term.
2. **Contiguous-suffix isolation on a stale-observation trap.** Continuing from Question 1, why do the excess pulls $E_3 = \{t \in S_{\mathrm{ex}} : I_t = 3\}$ form a contiguous suffix of arm $3$'s pull history, even if arm $3$ was interleaved arbitrarily with arms $1, 2, 4$? How does RAW-UCB use window length $h = r - 1$ on arm $3$'s $r$-th excess pull ($r \ge 2$) to eliminate the stale pulls at mean $1.0$?
3. **Why singleton blocks vanish from the nonstationary $T^{2/3}$ term.** For $\mathcal{C} = \{\{1, 2\}, \{3\}, \dots, \{K\}\}$ with $K = 100$ arms ($K_{\mathrm{ns}} = 2$), $T = 10^{12}$, and $v = 1$, compare the $(K_{\mathrm{ns}} v)^{1/3} T^{2/3}$ term in Proposition 1 against a naive $(K v)^{1/3} T^{2/3}$ bound. Why does $R_{\mathrm{intra}}(j) = 0$ on every singleton block $j \in \{2, \dots, 99\}$?
4. **Synchronized multi-block lower bound parameters (Lemma 6).** Take $K = 6$ arms partitioned into $3$ pairs $\mathcal{C} = \{\{1, 2\}, \{3, 4\}, \{5, 6\}\}$ ($m^* = 3, k^* = 2$), horizon $T = 1000$, and $v = 1$. Compute $T_{\mathrm{blk}}$, $L$, $B$, $\Delta$, $\theta_0$, the leftover tail pulls $T - m^* B L$, and verify $2 B \Delta < v$, $(B+1)\Delta < v$, and the exact Bayesian Pinsker lower bound $\frac{5}{12}\Delta m^* B L$ vs. Lemma 6's closed-form lower bound $\frac{5}{288}(m^* k^* v)^{1/3} T^{2/3}$.
5. **Variation threshold crossover.** On $\mathcal{C} = \{\{1, 2\}, \{3\}, \{4\}\}$ ($K = 4$, $K_{\mathrm{ns}} = 2$, $m^* = 1$, $k^* = 2$) at $T = 1000$, compute the transition budget $v_0 = 4\sqrt{m^* k^* / T}$. Explain why $R^\star(\mathcal{C}, T, v) = \Theta(\sqrt{K T})$ for all $v \in [0, v_0]$ and check the ratio of Proposition 1's upper bound to $\max(\text{Lemma 5}, \text{Lemma 6})$ at $v = 0$, $v = 0.1$, $v = v_0$, and $v = 1$.

## Worked answers
**1.** First compute single-step drops: at $n = 2 \to 3$, arm $1$ drops by $0.7$ and arm $3$ drops by $1.0$, while all other transitions have drop $0$. Hence
$$V_\nu(6) = \max(0.7, 0, 1.0, 0) = 1.0 \le 1.$$
The block envelopes are:
- $\bar{\mu}_1 = (0.9, 0.9, 0.5, 0.5, 0.5, 0.5)$ (achieved by arm $1$ on counts $1, 2$ and arm $2$ on counts $3, 4, 5, 6$),
- $\bar{\mu}_2 = (1.0, 1.0, 0.0, 0.0, 0.0, 0.0)$,
- $\bar{\mu}_3 = (0.4, 0.4, 0.4, 0.4, 0.4, 0.4)$.

Picking the $T = 6$ largest envelope entries gives $(m_1^*, m_2^*, m_3^*) = (4, 2, 0)$ (two pulls of $1.0$ from $C_2$, two of $0.9$ and two of $0.5$ from $C_1$, zero from $C_3$), so
$$J^\star_\nu(\mathcal{C}, 6) = (0.9 + 0.9 + 0.5 + 0.5) + (1.0 + 1.0) = 4.8.$$
The minimum taken envelope value is $\min(\bar{\mu}_1(4), \bar{\mu}_2(2)) = \min(0.5, 1.0) = 0.5$, and the maximum untaken next value is $\max(\bar{\mu}_1(5), \bar{\mu}_2(3), \bar{\mu}_3(1)) = \max(0.5, 0.0, 0.4) = 0.5$, so $\theta^* = 0.5$ is the unique water-filling threshold.

Now trace $(I_1, \dots, I_6) = (1, 2, 3, 4, 3, 3)$:
- Round $1$: arm $1$ ($C_1$, count $n_1 = 1 \le 4$), mean $0.9$, envelope $0.9$.
- Round $2$: arm $2$ ($C_1$, count $n_2 = 2 \le 4$), mean $0.5$, envelope $0.9$.
- Round $3$: arm $3$ ($C_2$, count $n_3 = 1 \le 2$), mean $1.0$, envelope $1.0$.
- Round $4$: arm $4$ ($C_3$, count $n_4 = 1 > m_3^* = 0$), **excess**, mean $0.4$.
- Round $5$: arm $3$ ($C_2$, count $n_5 = 2 \le 2$), mean $1.0$, envelope $1.0$.
- Round $6$: arm $3$ ($C_2$, count $n_6 = 3 > m_2^* = 2$), **excess**, mean $0.0$.

Total mean reward is $0.9 + 0.5 + 1.0 + 0.4 + 1.0 + 0.0 = 3.8$, so actual sample-path regret is $4.8 - 3.8 = 1.0$. Here $S_{\mathrm{ex}} = \{4, 6\}$ and $M_{\mathrm{miss}} = \{(1, 3), (1, 4)\}$ (both have size $2$). Choosing $\phi(4) = (1, 3)$ and $\phi(6) = (1, 4)$:
- Non-excess intra-block sum ($t \in \{1, 2, 3, 5\}$): $(0.9 - 0.9) + (0.9 - 0.5) + (1.0 - 1.0) + (1.0 - 1.0) = 0.4$ (note the singleton rounds $3, 5$ contribute $0$).
- Missing-optimal term ($t \in \{4, 6\}$): $(\bar{\mu}_1(3) - 0.5) + (\bar{\mu}_1(4) - 0.5) = 0 + 0 = 0$.
- Excess-pull loss ($t \in \{4, 6\}$): $(0.5 - 0.4) + (0.5 - 0.0) = 0.1 + 0.5 = 0.6$.
Sum: $0.4 + 0 + 0.6 = 1.0$, verifying Lemma 1(3) identically, with every summand in $[0, 1]$.

**2.** Because the block count $N_{C_2}(t)$ is nondecreasing in $t$, once arm $3$ is pulled at a round $t_1$ with $N_{C_2}(t_1) > m_2^*$, every later pull $t_2 > t_1$ of arm $3$ has $N_{C_2}(t_2) > N_{C_2}(t_1) > m_2^*$ and therefore also belongs to $E_3$. Interleaving pulls of other blocks does not affect arm $3$'s own chronological observation sequence $(X_{3, 1}, \dots, X_{3, n_3(t-1)})$. Consequently, on the $r$-th excess pull $t_r \in E_3$ ($r \ge 2$), the most recent $h = r - 1$ observations of arm $3$ are *exactly* the rewards from $t_1, \dots, t_{r-1}$—every single one of which has true mean $\le \theta^*$. Since $U_3(t_r)$ takes the minimum over all $h \in \{1, \dots, n_3(t_r - 1)\}$, plugging $h = r - 1$ upper-bounds $U_3(t_r)$ by $\theta^* + 2\sqrt{2 L_T / (r - 1)}$ on the good event $\mathcal{E}_{t_r}$, completely ignoring arm $3$'s earlier mean-$1.0$ pulls.

**3.** At $K = 100, K_{\mathrm{ns}} = 2$, $(K / K_{\mathrm{ns}})^{1/3} = 50^{1/3} \approx 3.684$, so Proposition 1's $(K_{\mathrm{ns}} v)^{1/3} T^{2/3}$ term is $3.684\times$ smaller than $(K v)^{1/3} T^{2/3}$ (and grows by $(K/2)^{1/3}$ as $K \to \infty$!). On every singleton block $C_j = \{i\}$, $\bar{\mu}_j(n) = \max_{a \in \{i\}} \mu_a(n) = \mu_i(n)$ for every count $n$, so every summand $\bar{\mu}_j(n_t) - \mu_{I_t}(n_t)$ in $R_{\mathrm{intra}}(j)$ is identically $0$.

**4.** With $K = 6, m^* = 3, k^* = 2, T = 1000, v = 1$:
- $T_{\mathrm{blk}} = \lfloor 1000 / 3 \rfloor = 333$.
- $x = (333\sqrt{2} / 1)^{2/3} \approx 60.5303$, so $L = \lfloor x \rfloor = 60$.
- $B = \lfloor 333 / 60 \rfloor = 5$, giving $m^* B L = 3 \cdot 5 \cdot 60 = 900$ and $T - m^* B L = 100$ leftover tail pulls (all placed at mean $\theta_0$ in active blocks, since $m^*(T - BL) = 3(1000 - 300) = 2100 \ge 100$).
- $\Delta = \frac{1}{6}\sqrt{2 / 60} \approx 0.030429$, so $2 B \Delta = 10 \Delta \approx 0.3043 < 1 = v$, $(B+1)\Delta = 6\Delta \approx 0.1826 < 1$, and $\theta_0 = 1 - 6\Delta \approx 0.8174 > 0$.
- Every active block drops only at the synchronized counts $n \in \{60, 120, 180, 240, 300\}$, so $V_{\nu_{\mathbf{a}}}(1000) \le 2 B \Delta \approx 0.3043 < 1$.
- The direct Bayesian Pinsker lower bound gives $\frac{5}{12}\Delta \cdot m^* B L \approx 11.4109$, which comfortably exceeds Lemma 6's simplified closed form $\frac{5}{288}(6 \cdot 1)^{1/3} 1000^{2/3} \approx 3.1547$.

**5.** For $K = 4, m^* = 1, k^* = 2, T = 1000$:
$$v_0 = 4\sqrt{\frac{2}{1000}} \approx 0.178885.$$
For all $v \in [0, v_0]$, $(K_{\mathrm{ns}} v)^{1/3} T^{2/3} \le 2 (\log_2 K)^{1/3} \sqrt{K T} = O(\sqrt{K T \log K})$, so the nonstationary term never exceeds the stationary minimax rate $\Omega(\sqrt{K T})$ by more than a logarithmic factor. Numerically ($\log(2KT) = \log(8000) \approx 8.9872$, stationary lower bound $\frac{5}{24}\sqrt{4000} \approx 13.1762$):
- $v = 0$: $\mathrm{UB} \approx 6{,}825.66$, $\mathrm{LB} \approx 13.18$, ratio $\approx 518.0\times$.
- $v = 0.1$: $\mathrm{UB} \approx 8{,}527.87$, $\mathrm{LB} \approx 13.18$, ratio $\approx 647.2\times$.
- $v = v_0 \approx 0.1789$: $\mathrm{UB} \approx 8{,}892.01$, $\mathrm{LB} \approx 13.18$, ratio $\approx 674.9\times$.
- $v = 1$: $\mathrm{UB} \approx 10{,}492.96$, $\mathrm{LB} \approx 13.18$, ratio $\approx 796.4\times$.

All ratios lie well below the universal bound $1350 \, [\log(8000)]^{2/3} \approx 5{,}832\times$.
