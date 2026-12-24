# Worked Example: Why Fractional Covers Fail Under Negative Inspection

Consider the **dual-$K_4$** instance $\mathcal{I} = (U, \mathcal{S})$ of Exact Cover by 3-Sets (X3C) with $q = 2$ ($U = \{1, 2, 3, 4, 5, 6\}$) and $M = 4$ triples:
$$S_1 = \{1, 2, 3\}, \qquad S_2 = \{1, 4, 5\}, \qquad S_3 = \{2, 4, 6\}, \qquad S_4 = \{3, 5, 6\}.$$
Every pair of distinct sets intersects in exactly one element (for example, $S_1 \cap S_2 = \{1\}$ and $S_3 \cap S_4 = \{6\}$), so no two sets are disjoint and $\mathcal{I}$ has **no** integer exact cover. Yet every element lies in exactly two sets, so $z = (\frac{1}{2}, \frac{1}{2}, \frac{1}{2}, \frac{1}{2})$ is a **fractional** exact cover.

Applying the reduction $\mathcal{R}$ produces a valid instance $\mathcal{J} = \mathcal{R}(\mathcal{I})$ with $L = M + 3q = 10$, $n = 2L + 3 = 23$ actions (target $i^* = 12$), $m = 2M + 2 = 10$ coarse signals, $r = 2$ refined outcomes, $\epsilon = \frac{1}{128 M} = \frac{1}{512}$, $R_{1, 1} = 3072 M = 12288$, uniform inspection costs $\gamma_k = 1$, and utility threshold
$$\tau = 384 M - \frac{37}{8} = 1536 - 4.625 = 1531.375.$$

## Common Mistake

When the transfer cap $t_{k, j} \le s_k$ is absent (the CoMI model), an LP relaxation solves the problem in polynomial time because the customer can achieve any deduction $y_k = p_k (t_{k, 1} - t_{k, 0})$ using an infinitesimal inspection probability $p_k \to 0$ and huge bonus $t_{k, 1} \sim y_k / p_k$, reducing inspection cost $\gamma_k p_k \to 0$. A natural mistake is to assume that because **weak MLRP** holds and the fractional LP system $W^0 y = \mathbf{1}$ is feasible on the dual-$K_4$ instance, a randomized negative-inspection contract with $y_{2v+1} = y_{2v+2} = \frac{1}{2}$ can also achieve utility $\tau = 1531.375$. Why does this fail? Under the negative-inspection cap $0 \le t_{k, j} \le s_k$, achieving deduction difference $|y_k|$ forces $p_k s_k \ge |y_k|$, so expected transfer plus inspection cost on signal $k$ is bounded below by the **strictly concave** penalty $\Phi(y_k) = 2\sqrt{|y_k|} - \frac{1}{2}|y_k|$ on $[-1, 1]$. Splitting weight $\frac{1}{2} + \frac{1}{2}$ between two complementary signals pays strictly more than putting $1 + 0$ on a single signal.

## Questions

1. Verify that on a single signal with uniform refined distribution $q_{i^*, 0} = q_{i^*, 1} = \frac{1}{2}$ and $\gamma = 1$, the real contract $p = s = t_1 = \frac{\sqrt{2}}{2}$, $t_0 = 0$ is feasible, induces $y = x_0 - x_1 = \frac{1}{2}$, and attains the Lemma 1 lower bound $s - \frac{1}{2}(x_0 + x_1) + p = \Phi(\frac{1}{2})$.
2. Construct the randomized contract $C_{\mathrm{frac}}$ on $\mathcal{J} = \mathcal{R}(\mathcal{I})$ implementing the fractional cover $y_1 = 0$, $y_2 = 32$, $y_{2v+1} = y_{2v+2} = \frac{1}{2}$ ($v = 1, 2, 3, 4$). Check that $i^* = 12 \in A^*(C_{\mathrm{frac}})$ and compute the exact utility shortfall $\tau - U(C_{\mathrm{frac}}; 12)$.
3. Can the customer beat $C_{\mathrm{frac}}$ on $\mathcal{J}$ by inducing a **non-target** action $i \neq 12$ (either a cheaper action $1 \le i \le 11$ or a more expensive action $13 \le i \le 23$)?
4. Can the customer beat $\tau$ on $\mathcal{J}$ by setting $y_1 > 0$ on the reward signal $k = 1$, relaxing the complement constraints to $y_{2v+1} + y_{2v+2} \ge 1 - \frac{1}{8} y_1$ and the anchor constraint to $y_2 \ge 32 - \frac{8}{3}\epsilon y_1$?
5. Compare the fractional shortfall from Question 2 with the universal promise gaps certified by Theorem 1 ($\frac{1}{24 M^2}$) and Corollary 2 ($\frac{1}{6 m^2}$). What happens if we replace $\mathcal{I}$ by the YES instance $q = 1, M = 1, S_1 = \{1, 2, 3\}$?

## Worked answers
**1.** Since $\frac{\sqrt{2}}{2} \in [0, 1]$, we have $p \in [0, 1]$, $s \ge 0$, and $0 = t_0 \le t_1 = s$, so the contract satisfies the negative-inspection transfer cap. Its deduction coordinates are
$$x_0 = p(s - t_0) = \frac{\sqrt{2}}{2}\cdot\frac{\sqrt{2}}{2} = \frac{1}{2}, \qquad x_1 = p(s - t_1) = 0, \qquad y = x_0 - x_1 = \frac{1}{2}.$$
Its total cost under action $i^*$ is
$$s - \frac{1}{2}(x_0 + x_1) + p = \frac{\sqrt{2}}{2} - \frac{1}{4} + \frac{\sqrt{2}}{2} = \sqrt{2} - \frac{1}{4} = 2\sqrt{\frac{1}{2}} - \frac{1}{2}\cdot\frac{1}{2} = \Phi\!\left(\frac{1}{2}\right) \approx 1.1642.$$
Notice that the optimal randomized contract achieving $y = \frac{1}{2}$ uses irrational inspection probability $p = \frac{\sqrt{2}}{2}$.

**2.** Set $(p_1, s_1, t_{1,0}, t_{1,1}) = (0, 0, 0, 0)$, $(p_2, s_2, t_{2,0}, t_{2,1}) = (1, 32, 0, 32)$, and $(p_k, s_k, t_{k,0}, t_{k,1}) = (\frac{\sqrt{2}}{2}, \frac{\sqrt{2}}{2}, 0, \frac{\sqrt{2}}{2})$ for all $k \in \{3, \dots, 10\}$. Then $y_1 = 0$, $y_2 = 32$, and $y_k = \frac{1}{2}$ for $k \ge 3$. For every row $\ell \in \{1, \dots, 10\}$ of $W^0$:
- Complement rows ($\ell = v \in \{1, 2, 3, 4\}$): $y_{2v+1} + y_{2v+2} = \frac{1}{2} + \frac{1}{2} = 1$.
- Element rows ($\ell = 4 + u$, $u \in \{1, \dots, 6\}$): each $u$ belongs to two sets, so $\sum_{v : u \in S_v} y_{2v+1} = \frac{1}{2} + \frac{1}{2} = 1$.

Hence $S_\ell(y) = B_\ell$ for all $\ell \in \{1, \dots, 11\}$, making all $23$ actions tie in provider payoff; in particular $12 \in A^*(C_{\mathrm{frac}})$. The customer's expected cost at $i^* = 12$ is
$$\mathrm{Cost}_{12}(C_{\mathrm{frac}}) = \frac{1}{4}\cdot 0 + \frac{1}{4}\cdot 17 + \frac{1}{16}\cdot 8\left(\sqrt{2} - \frac{1}{4}\right) = \frac{17}{4} + \frac{\sqrt{2}}{2} - \frac{1}{8} = \frac{37}{8} + \frac{\sqrt{2} - 1}{2}.$$
Therefore
$$\tau - U(C_{\mathrm{frac}}; 12) = \frac{\sqrt{2} - 1}{2} \approx 0.207107.$$
(In fact, $U(C_{\mathrm{frac}}; 12) \approx 1531.1679$ is strictly below $\tau = 1531.375$.)

**3.** No. By Lemma 6(1):
- Every lower action $i \in \{1, \dots, 11\}$ has expected reward $R(i) = 1536 - 6 = 1530$, and nonnegative transfer and inspection costs, so $U(C; i) \le 1530 = \tau - \frac{11}{8}$ (a deficit of $1.375$).
- Every upper action $i \in \{13, \dots, 23\}$ has $R(i) = 1536$, and if $i \in A^*(C)$, beating action $1$ ($c_1 = 0$, $\mathrm{Pay}_1(C) \ge 0$) forces $\mathrm{Pay}_i(C) \ge c_i \ge c_{13} = 6 + \frac{10}{256} > 6$, so $U(C; i) < 1530 = \tau - \frac{11}{8}$.

**4.** No. Any feasible contract with $12 \in A^*(C)$ must satisfy $y_1 \ge 0$, and the paired IC bounds give $\max(32 - y_2, 0) \le \frac{8}{3}\epsilon y_1 = \frac{1}{192} y_1$ and $y_{2v+1} + y_{2v+2} \ge 1 - \frac{1}{8} y_1$. Summing the three cost terms from Lemmas 1–3 yields
$$\mathrm{Cost}_{12}(C) \ge \frac{37}{8} + \left(\frac{1}{8} - \frac{3}{64} - \frac{17}{24576}\right) y_1 + \frac{1}{16}\sum_{v=1}^4 \Delta_v = \frac{37}{8} + \frac{1895}{24576} y_1 + \frac{1}{16}\sum_{v=1}^4 \Delta_v \ge \frac{37}{8} + \frac{1}{16} y_1 + \frac{1}{16}\sum_{v=1}^4 \Delta_v.$$
Paying for $y_1 > 0$ on signal $k = 1$ always costs more than it saves in IC relaxation, so $U(C; 12) \le \tau$ universally and achieving $\tau - \delta$ forces $y_1 \le 16\delta$ and $\Delta_v \le 16\delta$, which would round $y_{2v+1}$ to a valid integer exact cover once $\delta = \frac{1}{24 M^2}$.

**5.** On the dual-$K_4$ instance ($M = 4, m = 10$), the fractional shortfall $\frac{\sqrt{2}-1}{2} \approx 0.207107$ comfortably exceeds both universal lower bounds: $\frac{1}{24 M^2} = \frac{1}{384} \approx 0.002604$ (Theorem 1) and $\frac{1}{6 m^2} = \frac{1}{600} \approx 0.001667$ (Corollary 2), giving an additive inapproximability threshold of $\frac{1}{12 m^2} = \frac{1}{1200} \approx 0.000833$.

On the YES instance $q = 1, M = 1, S_1 = \{1, 2, 3\}$ ($L = 4, n = 11, m = 4, \tau = \frac{3035}{8} = 379.375$), the deterministic rational contract $C^*$ sets $(p_1, s_1, t_{1,0}, t_{1,1}) = (0, 0, 0, 0)$, $(p_2, s_2, t_{2,0}, t_{2,1}) = (1, 32, 0, 32)$, $(p_3, s_3, t_{3,0}, t_{3,1}) = (1, 1, 0, 1)$, and $(p_4, s_4, t_{4,0}, t_{4,1}) = (0, 0, 0, 0)$. This gives $y^* = (0, 32, 1, 0)$, $S_\ell(y^*) = B_\ell = 3 + \frac{5 - \ell}{64}$ for $\ell = 1, \dots, 5$, target action $i^* = 6 \in A^*(C^*)$, and $\mathrm{Cost}_6(C^*) = \frac{17}{4} + \frac{3}{8} = \frac{37}{8}$, achieving $U(C^*) = 384 - \frac{37}{8} = \tau = \max_{C \in \mathcal{C}} U(C)$.
