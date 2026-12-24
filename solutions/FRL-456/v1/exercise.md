# Worked Example: Defeating Coordinate-Revealing Probes at $k = 1$ and $k = 2$

Consider single-action finite discounted MDPs ($A = 1$) at budgets $k = 1$ ($\gamma_1 = 1/2$, $S_1 = 3 \cdot 2^1 - 2 = 4$ states $\{0, 1, 2, 3\}$) and $k = 2$ ($\gamma_2 = 2/3$, $S_2 = 3 \cdot 2^2 - 2 = 10$ states $\{0, 1, \dots, 9\}$).

## Common Mistake

In span-restricted lower bounds (Lee and Ryu, 2023, Theorem 5), the hard instance is a **deterministic directed chain** where each state transitions with probability $1$ to a single predecessor state. Starting from $v^{(0)} = 0$, iterates inside $\operatorname{span}\{T v^{(0)} - v^{(0)}, \dots\}$ can propagate information by only one hop per query.

A tempting guess is that removing the span restriction breaks the $\Omega(1/k)$ barrier completely: why not query the **coordinate-revealing probe**
$$
v^{(1)} = (1, 2, 3, 4) \in \mathbb{R}^4
$$
(or $(0, 1, \dots, S-1)$ on $S$ states)? On any deterministic chain with $0/1$-scaled rewards, every state's entry $(T v^{(1)})(s) = r(s) + \gamma v^{(1)}(\pi(s))$ uniquely exposes its successor $\pi(s)$ in a **single** query, letting the algorithm reconstruct the entire MDP and compute $V^*$ exactly!

Why does this fail against FRL-456's full MDP class? Because transition rows $P_{s,a}$ need only lie in the probability simplex $\Delta([S])$—they do not have to be deterministic point masses. Once stochastic transitions are allowed, two **disjointly supported** probability distributions can produce the exact same inner product with $v^{(1)}$, hiding whether the core states connect to the reward chain or self-absorb.

## Questions

1. **One-query game ($k = 1$, $S = 4$, $\gamma_1 = 1/2$):** Suppose an algorithm submits the coordinate-revealing probe $v^{(1)} = (1, 2, 3, 4)$. Run the dyadic resisting oracle of Section 4 step by step to compute $c_1$, the partition $B_0 \sqcup U_1$, the distributions $\mu_0$ and $\nu^*$, the oracle response $y^{(1)}$, and the two consistent MDPs $M^{(A)}$ and $M^{(B)}$.
2. **Exact minimax residual at $k = 1$:** For the pair $(M^{(A)}, M^{(B)})$ from Question 1, compute $V_{1/2}^{*,(A)}$ and $V_{1/2}^{*,(B)}$, verify $\|V_{1/2}^{*,(A)}\|_\infty = \|V_{1/2}^{*,(B)}\|_\infty = 1$, prove that no vector $u \in \mathbb{R}^4$ can achieve $\max(\|T^{(A)} u - u\|_\infty, \|T^{(B)} u - u\|_\infty) < 1/8$, and verify that $u^* = (3/4, 1/4, 3/4, 1/4)$ attains equality $1/8$ on both instances.
3. **Two-query adaptive game ($k = 2$, $S = 10$, $\gamma_2 = 2/3$):** Suppose the algorithm first probes $v^{(1)} = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9)$, observes $y^{(1)}$, and then adaptively probes
   $$
   v^{(2)} = (0, 5, 0, 10, 1, 0, 0, 10, 0, 0)
   $$
   to try to separate the remaining active groups. Run both rounds of the dyadic oracle to obtain $(B_0, \mu_0)$, $(B_1, \mu_1)$, $(U_2, \nu^*)$, and verify that $\mu_1$ and $\nu^*$ agree on **both** $v^{(1)}$ and $v^{(2)}$.
4. **Consistency and sharpness at $k = 2$:** For the $k = 2$ instances $M^{(A)}$ and $M^{(B)}$ from Question 3, compute $y^{(1)}$, $y^{(2)}$, verify $T^{(A)} v^{(\tau)} = y^{(\tau)} = T^{(B)} v^{(\tau)}$ for $\tau \in \{1, 2\}$, and compute the exact minimax residual $\frac{1 - \gamma_2}{2}\gamma_2^2$ and attaining vector $u^*$.
5. **Boundary check:** What happens if we add extra dummy states ($S = 12$ at $k = 2$, so $|W| = 2$) or multiple actions ($A = 5$)? Conversely, why does fixing $S \le 4$ for all $k \ge 1$ break the $\Omega(1/k)$ lower bound?

## Worked answers
**1.** At $k = 1$, $M_0 = 4$ and $m_1 = 2$, starting from singleton groups $G_i^{(0)} = \{i\}$ and point masses $\delta_i$ ($i \in \{0, 1, 2, 3\}$). Evaluating on $v^{(1)} = (1, 2, 3, 4)$ gives $h = (1, 2, 3, 4)$, which is already sorted, with lower median $c_1 = h_1 = 2$.
- Pair $j = 0$ merges $\{0\}$ and $\{2\}$: $B_0 = \{0, 2\}$ with weight $\lambda_0 = \frac{2 - 1}{3 - 1} = \frac{1}{2}$, giving
  $$
  \mu_0 = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_2 = \left(\frac{1}{2}, 0, \frac{1}{2}, 0\right), \qquad \langle \mu_0, v^{(1)} \rangle = \frac{1}{2}(1) + \frac{1}{2}(3) = 2.
  $$
- Pair $j = 1$ merges $\{1\}$ and $\{3\}$: $U_1 = \{1, 3\}$ with weight $\lambda_1 = \frac{2 - 2}{4 - 2} = 0$, giving
  $$
  \nu^* = \delta_1 = (0, 1, 0, 0), \qquad \langle \nu^*, v^{(1)} \rangle = 2.
  $$
- The oracle responds with $y^{(1)}(s) = (1 - \frac{1}{2}) + \frac{1}{2}(2) = \frac{3}{2}$ on $B_0 = \{0, 2\}$ and $y^{(1)}(s) = \frac{1}{2}(2) = 1$ on $U_1 = \{1, 3\}$, i.e., $y^{(1)} = (3/2, 1, 3/2, 1)$.
- Both $M^{(A)}$ and $M^{(B)}$ assign reward $1/2$ and transition $\mu_0$ on $B_0 = \{0, 2\}$, and reward $0$ on $U_1 = \{1, 3\}$. On $U_1$, $M^{(A)}$ transitions to $\mu_0$ whereas $M^{(B)}$ transitions to $\nu^*$. Because $\langle \mu_0, v^{(1)} \rangle = \langle \nu^*, v^{(1)} \rangle = 2$, both satisfy $T_{1/2}^{(A)} v^{(1)} = T_{1/2}^{(B)} v^{(1)} = (3/2, 1, 3/2, 1) = y^{(1)}$.

**2.** Direct evaluation confirms $V_{1/2}^{*,(A)} = (1, 1/2, 1, 1/2)$ and $V_{1/2}^{*,(B)} = (1, 0, 1, 0)$, both with sup-norm $1$. For any $u \in \mathbb{R}^4$, evaluating at $s_U = 1 \in U_1$ gives
$$
\frac{1}{2} = \bigl(\tfrac{1}{2} - u(1)\bigr) + u(1)
\le \|u - V_{1/2}^{*,(A)}\|_\infty + \|u - V_{1/2}^{*,(B)}\|_\infty
\le \frac{\|T^{(A)} u - u\|_\infty + \|T^{(B)} u - u\|_\infty}{1 - 1/2},
$$
so $\max(\|T^{(A)} u - u\|_\infty, \|T^{(B)} u - u\|_\infty) \ge \frac{1}{2} \cdot \frac{1}{2} \cdot \frac{1}{2} = \frac{1}{8}$.
For $u^* = (3/4, 1/4, 3/4, 1/4)$: $\langle \mu_0, u^* \rangle = 3/4$ and $\langle \nu^*, u^* \rangle = 1/4$, so
- $T^{(A)} u^* = (1/2 + 3/8,\; 3/8,\; 1/2 + 3/8,\; 3/8) = (7/8, 3/8, 7/8, 3/8)$, giving $T^{(A)} u^* - u^* = (1/8, 1/8, 1/8, 1/8)$;
- $T^{(B)} u^* = (7/8, 1/8, 7/8, 1/8)$, giving $T^{(B)} u^* - u^* = (1/8, -1/8, 1/8, -1/8)$.

Both sup-norms equal $1/8$ exactly.

**3.** At $k = 2$, $M_0 = 10$, $m_1 = 5$, $M_1 = 4$, $m_2 = 2$, $M_2 = 1$:
- **Round 1 ($v^{(1)} = (0, 1, \dots, 9)$):** Already sorted, with lower median $c_1 = 4$. Pairing $(j, j + 5)$ with $\lambda_j = \frac{4 - j}{5}$ for $j = 0, \dots, 4$ yields five distributions, each with inner product $4$ against $v^{(1)}$:
  - Peeled layer $B_0 = \{0, 5\}$ with $\mu_0 = \frac{1}{5}\delta_0 + \frac{4}{5}\delta_5$.
  - Four active groups $G_0^{(1)} = \{1, 6\}$ ($\frac{2}{5}\delta_1 + \frac{3}{5}\delta_6$), $G_1^{(1)} = \{2, 7\}$ ($\frac{3}{5}\delta_2 + \frac{2}{5}\delta_7$), $G_2^{(1)} = \{3, 8\}$ ($\frac{4}{5}\delta_3 + \frac{1}{5}\delta_8$), and $G_3^{(1)} = \{4, 9\}$ ($\delta_4$).
- **Round 2 ($v^{(2)} = (0, 5, 0, 10, 1, 0, 0, 10, 0, 0)$):** Evaluating the four active distributions on $v^{(2)}$ gives
  $$
  h^{(2)} = \left(\tfrac{2}{5}\cdot 5,\; \tfrac{2}{5}\cdot 10,\; \tfrac{4}{5}\cdot 10,\; 1\cdot 1\right) = (2, 4, 8, 1).
  $$
  Sorting yields $1 \le 2 \le 4 \le 8$ (order $3, 0, 1, 2$), with lower median $c_2 = 2$.
  - Pairing index $3$ ($h = 1$) with index $1$ ($h = 4$) uses $\lambda = \frac{2 - 1}{4 - 1} = \frac{1}{3}$, peeling off
    $$
    B_1 = \{2, 4, 7, 9\}, \qquad \mu_1 = \frac{2}{3}\delta_4 + \frac{1}{3}\left(\frac{3}{5}\delta_2 + \frac{2}{5}\delta_7\right) = \frac{1}{5}\delta_2 + \frac{2}{3}\delta_4 + \frac{2}{15}\delta_7.
    $$
  - Pairing index $0$ ($h = 2$) with index $2$ ($h = 8$) uses $\lambda = \frac{2 - 2}{8 - 2} = 0$, leaving
    $$
    U_2 = \{1, 3, 6, 8\}, \qquad \nu^* = \frac{2}{5}\delta_1 + \frac{3}{5}\delta_6.
    $$
  Direct check: $\langle \mu_1, v^{(1)} \rangle = \frac{2}{5} + \frac{8}{3} + \frac{14}{15} = 4 = \langle \nu^*, v^{(1)} \rangle$, and $\langle \mu_1, v^{(2)} \rangle = 0 + \frac{2}{3} + \frac{4}{3} = 2 = \langle \nu^*, v^{(2)} \rangle$. Both linear functionals match simultaneously!

**4.** With $\gamma_2 = 2/3$:
- On $v^{(1)}$: $y^{(1)} = \frac{1}{3} + \frac{2}{3}(4) = 3$ on $B_0$ and $\frac{2}{3}(4) = \frac{8}{3}$ on $B_1 \cup U_2$. Both $T^{(A)} v^{(1)}$ and $T^{(B)} v^{(1)}$ match because $\langle \mu_0, v^{(1)} \rangle = \langle \mu_1, v^{(1)} \rangle = \langle \nu^*, v^{(1)} \rangle = 4$.
- On $v^{(2)}$: since $\langle \mu_0, v^{(2)} \rangle = 0$, $y^{(2)} = \frac{1}{3}$ on $B_0$, $0$ on $B_1$ (transitioning to $\mu_0$), and $\frac{2}{3}(2) = \frac{4}{3}$ on $U_2$ (matching both $\mu_1$ in $M^{(A)}$ and $\nu^*$ in $M^{(B)}$).
- The exact minimax residual is $\frac{1 - 2/3}{2}(2/3)^2 = \frac{2}{27}$ (so $k \cdot \text{residual} \ge \frac{4}{27} \approx 0.1481 > \frac{1}{8}$), achieved on both $M^{(A)}$ and $M^{(B)}$ by
  $$
  u^*(s) = \begin{cases}
  1 - \frac{2}{9} = \frac{7}{9} & s \in B_0, \\
  \frac{2}{3} - \frac{2}{9} = \frac{4}{9} & s \in B_1, \\
  \frac{2}{9} & s \in U_2.
  \end{cases}
  $$

**5.**
- **Extra states ($S = 12$) and multiple actions ($A = 5$):** The extra two states form $W = \{10, 11\}$ with reward $0$ and self-loops $\delta_s$ (returning $\gamma v^{(t)}(s)$ on every query and optimal value $0$), and all $5$ actions copy the identical reward and transition row. Neither changes the consistency or the minimax residual $\frac{2}{27}$.
- **Fixed state bound $S \le 4$ for all $k$:** With $S \le 4$, the dyadic oracle runs out of groups after round $1$ ($M_1 = 1$), so it cannot construct a length-$k$ chain for $k \ge 2$. Indeed, Chen, Li, and Yannakakis (2025) show that unrestricted queries on $S \le 4$ states find residual $\varepsilon$ in $O(4 \log(1/\varepsilon))$ queries, achieving exponentially small residual $2^{-\Omega(k)} = o(1/k)$ as $k \to \infty$.
