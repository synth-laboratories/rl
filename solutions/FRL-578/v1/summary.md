# What is the regret exponent of policy gradient with two draws per update?

**Yes.** On every $K$-armed bandit ($K \ge 3$) with bounded reward distributions on $[-1, 1]$, strictly decreasing means $\mu_1 > \dots > \mu_K$, and finite starvation constant $\Lambda < \infty$, both two-draw leave-one-out REINFORCE ($d = 1$) and two-draw group-mean centering ($d = 1/2$) obey the exact regret power law
$$\lim_{T \to \infty} \frac{\log R_T}{\log T} = 1 - \frac{\Lambda}{K\eta} \qquad \text{for every fixed } \eta > \frac{\Lambda}{K},$$
where $\Lambda := \min_{2 \le j \le K} \sum_{i=1}^{j-1} \lambda(i, j)$ and $\lambda(i, j) \in (0, \infty]$ is the unique positive Cramér–Lundberg root of $\mathbb{E}\exp\!\big(-\frac{d\lambda}{2}(X_i - X_j)\big) = 1$ (or $+\infty$ if $X_i \ge X_j$ almost surely). This settles the second assertion of Conjecture 5 in Agrawal (2026) and is completely formalized and machine-checked in Lean 4.24.0 (`Solution.lean`).

## Why prior global supermartingales fell short

When a suboptimal arm $j \ge 2$ temporarily dominates the softmax policy, keeping it in the lead requires driving **every** better arm $i < j$ deeply negative simultaneously. Along the symmetric starvation ray of arm $j$, each pairwise comparison $\{i, j\}$ ($i < j$) contributes cost $\lambda(i, j) / \eta$ per unit drop, giving total rate $\sum_{i < j} \lambda(i, j) / \eta \ge \Lambda / \eta$ and, after accounting for the zero-sum geometry $\sum_{a=1}^K \theta_t(a) = 0$ and the $O(e^{K u})$ geometric holding time between non-diagonal draws, an expected regret scaling of $T^{1 - \Lambda / (K\eta)}$.

Agrawal's preprint already established the matching lower bound and an upper bound using $\min_{j \ge 2}\lambda(1, j)$ in place of $\Lambda$, which coincides with $\Lambda$ only when arm $2$ minimizes $\lambda(1, j)$. The obstruction to a sharp upper bound for general $K \ge 3$ is structural: a single global linear-in-$\theta$ exponential supermartingale $\exp(c \cdot \theta_t)$ must satisfy $0 \le c_b - c_a \le \lambda(a, b)/\eta$ for **all** $\binom{K}{2}$ pairs simultaneously—even pairs that are exponentially suppressed by the softmax policy near the starvation ray of arm $j$. For $K \ge 4$, spurious constraints from inactive pairs strictly cap every global linear supermartingale below $\Lambda / (K\eta)$ even along the unique minimizing starvation ray itself.

## How the proof closes the gap

The complete proof combines five ingredients, all formalized without continuous-time diffusion approximations:

1. **Regret-to-ruin reduction:** The zero-sum invariant $\sum_a \theta_t(a) = 0$ and AM–GM give $\mathbb{E}[e^{-\theta_\tau(a)}] \le 1 + C_0 T$ for every stopping time $\tau \le T$. Combined with a variational entropy inequality and the uniform positive drift of arm $1$, bounding $R_T$ reduces cleanly to bounding the infinite-horizon ruin probabilities $\mathbb{P}(\exists\, t : \max_{j \ge 2}\theta_t(j) - \theta_t(1) \ge m)$.
2. **Embedded jump chain and fast escape:** Observing the chain only on non-diagonal draws $I_t \neq J_t$ yields a Markov chain $\{\hat{\theta}_n\}$ whose mean-weighted energy $\Psi(\theta) = \sum_a \mu_a \theta(a)$ has uniformly positive drift $\ge \frac{\eta d}{2}\Delta_{\min}^2$, forcing exit from any ball $\{\|\theta\|_\infty \le M\}$ within $O(M)$ jump steps outside an exponentially tiny event.
3. **Stochastic running-record invariant:** Over $O(M)$ jump steps, pairs that are $\delta_0 M$-inactive under softmax cause total coordinate displacement at most $O(\delta_0 M)$ outside an event of probability $e^{-\Omega(\delta_0^2 M^2)}$. Consequently, every coordinate stays within $O(\delta_0 M)$ of $-R_n := -\max_{k \le n}(-\hat{\theta}_{(2)}(k))$, pinning the state at record hitting times to symmetric rays $\ell_g(K e_{J_g} - \mathbf{1})$.
4. **Filtered pair martingales and profile decomposition:** Splitting $[0, r_0]$ into $G$ record levels isolates intervals where leader $j \ge 2$ maintains its lead. On each such interval, every pair avoiding $j$ is inactive, so the *filtered* exponential martingale tracking only increments from pairs $\{i, j\}$ ($i < j$) is exact and achieves rate $\Lambda / \eta$, while upward leader switches and rebounds are penalized by a global order supermartingale and filtered worse-arm escape martingales.
5. **Cauchy–Schwarz ultrametric inequality:** For every triple $1 \le i < k < j \le K$, independence and $\mathbb{E}[e^{u X_k}]\mathbb{E}[e^{-u X_k}] \ge 1$ imply $\lambda(i, j) \ge \min(\lambda(i, k), \lambda(k, j))$, forcing $\Lambda \le (K - 1)\min_{j \ge 2}\lambda(1, j)$. This ensures that whenever arm $1$ leads up to record level $\ell_{g_*}$ and subsequently loses the lead, the optimal-arm drop supermartingale $\exp(-\frac{\lambda_{\min}}{\eta}\hat{\theta}_n(1))$ fully pays for the phase spent under leader $1$.

For the matching lower bound, a greedy warm-start reaches a distant cone around a minimizing arm $j^*$ with positive probability; an Esscher exponential tilt on the pairs $\{i, j^*\}$ ($i < j^*$) drives the chain straight down a self-balancing tube to depth $\frac{1 - 2\varepsilon}{K}\log T$; and untilting together with the exact geometric holding-time stuttering coupling freezes the chain on arm $j^*$ for $\Omega(T^{1 - 2\varepsilon})$ original-clock rounds.

## Exact exponent vs. prior upper bound on a concrete $K = 3$ instance

Take $K = 3$ and $d = 1$ (RLOO) with deterministic arm $1$ ($X_1 \equiv 0$), deterministic arm $2$ ($X_2 \equiv -1/3$), and noisy arm $3$ ($X_3 = +1$ with probability $1/7$, $X_3 = -1$ with probability $6/7$, mean $\mu_3 = -5/7$). Then $\lambda(1, 2) = +\infty$, $\lambda(1, 3) = 2\ln 6 \approx 3.5835$, and $\lambda(2, 3) = 3\ln 2 \approx 2.0794$, so $\Lambda = \lambda(1, 3) + \lambda(2, 3) = \ln 288 \approx 5.6630$, strictly larger than $\min_{j \ge 2}\lambda(1, j) = \ln 36 \approx 3.5835$:

| Step size $\eta$ (threshold $\Lambda/3 \approx 1.8877$) | Prior upper bound $1 - \frac{\min_{j \ge 2}\lambda(1,j)}{3\eta}$ | Exact regret exponent $1 - \frac{\Lambda}{3\eta}$ (proved here) | Exponent gap closed |
| --- | --- | --- | --- |
| $2.0$ | $0.4027$ | $0.0562$ | $0.3466$ |
| $3.0$ | $0.6018$ | $0.3708$ | $0.2310$ |
| $5.0$ | $0.7611$ | $0.6225$ | $0.1386$ |

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
