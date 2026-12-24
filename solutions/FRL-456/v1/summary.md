# Can unrestricted Bellman queries beat the inverse-linear error rate?

**No.** Removing the linear-span restriction on iterates yields **no asymptotic order improvement** for deterministic black-box Bellman-oracle algorithms in the high-discount regime $\gamma_k = 1 - \frac{1}{k+1}$ when the state count may grow with the query budget $k$.

For every query budget $k \ge 1$, every action count $A \ge 1$, every state count $S \ge 3 \cdot 2^k - 2$, every discount $\gamma \in (0, 1)$, and **every** deterministic adaptive $k$-query algorithm—with arbitrary real query vectors, arbitrary adaptive branching, early stopping, and arbitrary unqueried outputs—there exist two valid finite discounted MDPs $M^{(A)}, M^{(B)}$ on $(S, A)$ with rewards in $[0, 1]$ and $\|V_\gamma^*\|_\infty = 1$ that return identical Bellman-oracle answers on all $k$ queries, yet force worst-case residual at least
$$
\frac{1 - \gamma}{2}\gamma^k.
$$
Evaluating at $\gamma_k = 1 - \frac{1}{k+1}$ gives, for every deterministic algorithm $\mathcal{A}$ and every $k \ge 1$,
$$
k \sup_{M:\,\|V_{\gamma_k}^*\|_\infty \le 1} \|T_{\gamma_k} u_k - u_k\|_\infty
\ge \frac{1}{2}\left(1 - \frac{1}{k + 1}\right)^{k+1}
\ge \frac{1}{8},
$$
and asymptotically
$$
\liminf_{k \to \infty} k \sup_{M:\,\|V_{\gamma_k}^*\|_\infty \le 1} \|T_{\gamma_k} u_k - u_k\|_\infty
\ge \frac{1}{2e} \approx 0.18394 > 0.
$$
Thus $\lim_{k \to \infty} k \sup_{M:\,\|V_{\gamma_k}^*\|_\infty \le 1} \|T_{\gamma_k} u_k - u_k\|_\infty = 0$ fails for every deterministic algorithm, matching the $O(1/k)$ upper bounds of Anchored Value Iteration (Lee and Ryu, 2023) and Halpern iteration (Zurek and Chen, 2025) up to a small constant factor.

## Why arbitrary queries cannot beat $\Omega(1/k)$

Classical span-restricted lower bounds (Lee and Ryu, 2023, Theorem 5) use a deterministic directed chain: an algorithm restricted to the span of prior residuals uncovers at most one layer per step. Without the span restriction, however, a single coordinate-revealing query $v^{(1)} = (1, 2, \dots, S)$ immediately identifies the entire deterministic chain because each row $e_{\pi(s)}$ outputs $\pi(s)$.

To defeat arbitrary adaptive queries while staying strictly inside the class of stochastic transition matrices (nonnegative rows summing to $1$), we construct an **online resisting oracle** driven by dyadic convex pairing of probability distributions:

1. **One-Step Halving and Matching:** Start with $M_0 = 3 \cdot 2^k - 2$ singleton groups partitioning the active states, each carrying its point-mass distribution. At round $t \in \{1, \dots, k\}$, given any query $v^{(t)} \in \mathbb{R}^S$, evaluate the current $M_{t-1} = 2 m_t$ group distributions on $v^{(t)}$, sort the resulting $2 m_t$ scalars, pick the lower median $c_t$, and form $m_t$ convex combinations pairing each lower-half group with an upper-half group. Every merged distribution simultaneously achieves inner product $c_t$ with $v^{(t)}$ while preserving all prior inner products $c_1, \dots, c_{t-1}$.
2. **Peeling one chain layer per round:** Peel off one merged group as layer $B_{t-1}$ (carrying distribution $\mu_{t-1}$) and return $\gamma c_t$ uniformly across all $M_t = m_t - 1$ remaining active groups $U_t$. Because $M_t = 3 \cdot 2^{k-t} - 2$, after $k$ queries exactly $M_k = 1$ hidden core group $U_k$ remains, carrying a distribution $\nu^*$ on $U_k$ that agrees with $\mu_{k-1}$ (supported on $B_{k-1}$) on every query $v^{(1)}, \dots, v^{(k)}$.
3. **Chain vs. absorbing completion:** After the algorithm outputs $u_k$, complete the MDP in two ways that agree identically on all $k$ queries: $M^{(A)}$ routes $U_k$ into $\mu_{k-1}$ on $B_{k-1}$ (giving $V^{*,(A)} = \gamma^k$ on $U_k$), whereas $M^{(B)}$ routes $U_k$ into $\nu^*$ on $U_k$ (giving $V^{*,(B)} = 0$ on $U_k$). Because $T_\gamma^{(A)}$ and $T_\gamma^{(B)}$ are $\gamma$-contractions whose fixed points differ by $\gamma^k$ on $U_k$, no vector $u_k \in \mathbb{R}^S$ can have residual strictly below $\frac{1 - \gamma}{2}\gamma^k$ on both instances simultaneously—and this bound is exact.

## Quantitative lower bound across query budgets

| Budget $k$ | Active states $S_k = 3 \cdot 2^k - 2$ | Discount $\gamma_k = \frac{k}{k+1}$ | Residual lower bound $\frac{1-\gamma_k}{2}\gamma_k^k$ | Scaled lower bound $k \cdot \mathrm{LB}_k = \frac{1}{2}\bigl(\frac{k}{k+1}\bigr)^{k+1}$ |
| --- | --- | --- | --- | --- |
| $1$ | $4$ | $1/2$ | $1/8 = 0.125000$ | $1/8 = 0.125000$ |
| $2$ | $10$ | $2/3$ | $2/27 \approx 0.074074$ | $4/27 \approx 0.148148$ |
| $3$ | $22$ | $3/4$ | $27/512 \approx 0.052734$ | $81/512 \approx 0.158203$ |
| $5$ | $94$ | $5/6$ | $\approx 0.033490$ | $\approx 0.167449$ |
| $10$ | $3{,}070$ | $10/11$ | $\approx 0.017525$ | $\approx 0.175247$ |
| $\to \infty$ | $3 \cdot 2^k - 2$ | $1 - \frac{1}{k+1}$ | $\sim \frac{1}{2e\,k}$ | $\nearrow \frac{1}{2e} \approx 0.183940$ |

Every boundary condition in FRL-456 aligns tightly with this theorem: fixing an upper bound $S \le S_0$ independent of $k$ allows $O(S_0 \log(1/\varepsilon))$ unrestricted queries (Chen, Li, and Yannakakis, 2025), whereas our construction uses $S_k = 3 \cdot 2^k - 2$ states; revealing transition tables eliminates the oracle problem altogether; and unlike general nonexpansive cube-map lower bounds (Diakonikolas, Guzmán, and Martínez-Rubio, 2026, Remark 2), whose contraction extension requires $1 - \gamma < \varepsilon$, our hard instances are genuine finite discounted MDPs whose residual lower bound holds directly below the contraction gap $1 - \gamma_k = \frac{1}{k+1}$.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
