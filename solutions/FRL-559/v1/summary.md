# Can a bandit ration feedback slots without knowing the horizon or delays?

**No.** Without knowing the horizon $T$ or total delay $D$ in advance, no randomized algorithm respecting a hard non-preemptive tracking cap $C$ can achieve the target regret bound—or indeed **any** sublinear uniform regret rate—across valid oblivious instances.

For every arm count $K \ge 2$, every capacity $C \ge 1$, every $\varepsilon \in (0, 1)$, and every randomized learner $\mathcal{A}$ taking only $(K, C)$ as inputs, there exist arbitrarily large horizons $T \ge 3$ and valid instances satisfying $0 \le d_t \le T$ and $C \le (D + T)/\sqrt{TK}$ on which $\mathcal{A}$ suffers **linear regret**
$$R_T \ge (1 - \varepsilon)\left(1 - \frac{1}{K}\right) T,$$
arbitrarily close to blind guessing, while the target expression
$$B(T, D, K, C) = \left(\frac{T(D + T)K}{C}\right)^{1/3} + \sqrt{(D + T)\log K}$$
is polynomially smaller than $T$ (specifically $B \le O_{K,C}(T \cdot r^{-1/3})$ on geometric horizons $T_k = r^k$, and even $O_{K,C}(T^{(2+\delta)/3})$ for arbitrary $\delta > 0$). Thus $R_T / B(T, D, K, C)$ grows unboundedly as a polynomial in $T$, refuting every constant and every polylogarithmic factor in $T$ and $K$.

## Why slot rationing fails without scale information

Consider what happens if the learner runs in complete silence—receiving no feedback at any round. Because an adversary can make every delay equal to the horizon $T_M$, every slot admitted during silence remains occupied through round $T_M$. Under a hard non-preemptive cap $C$, the learner's entire **silent execution** can admit at most $C$ rounds across all time.

Now pick $M > C$ geometrically separated scales $T_1 = r,\; T_2 = r^2,\; \dots,\; T_M = r^M$. Partition $\{1, \dots, T_M\}$ into $M$ disjoint blocks $B_k = \{T_{k-1} + 1, \dots, T_k\}$. By pigeonhole, at least $M - C$ blocks receive **zero** silent admissions. For each scale $k$, construct a valid adversary on horizon $T_k$ that sets delay $T_k$ on every round before $B_k$ (clogging any slot admitted early until after the game ends) and delay $0$ on $B_k$, with one hidden zero-loss arm $j$ and loss $1$ on all other arms. On every quiet block $k$, any slot admitted before $B_k$ never finishes before $T_k$, and the learner admits nothing during $B_k$, so its execution stays locked to the silent trajectory—observing nothing and playing identically for all $K$ choices of the optimal arm $j$. Averaging over $k \in \{1, \dots, M\}$ and $j \in \{1, \dots, K\}$ forces linear normalized regret $(1 - C/M)(1 - 1/K)$ on at least one valid instance.

## Known-$(T, D)$ vs. unknown-$(T, D)$ on $K = 2, C = 1, M = 2$

On geometric horizons $T_1 = r$, $T_2 = r^2$ with $D_1 = 0$ and $D_2 = r^3$, knowing $(T, D)$ lets the scheduler of Ryabchenko, Attias, and Roy set admission probability $q(T, D) = (C^2 T K / (D + T)^2)^{1/3}$, keeping expected early admissions $q(T_2, D_2) T_1 \approx (2/r)^{1/3} \to 0$. An unknown-$(T, D)$ learner must commit its single silent slot across both scales without seeing any signal:

| Scale factor $r$ | Target ratio $B(T_2, D_2, 2, 1)/T_2$ | Known-$(T, D)$ expected early probes $q_2 T_1$ | Any unknown-$(T, D)$ learner worst $R_T / T$ | Lower bound on worst $R_T / B$ |
| --- | --- | --- | --- | --- |
| $10^3$ | $0.1524$ | $0.1259$ | $\ge 0.2500$ | $\ge 1.64\times$ |
| $10^4$ | $0.0668$ | $0.0585$ | $\ge 0.2500$ | $\ge 3.74\times$ |
| $10^6$ | $0.0134$ | $0.0126$ | $\ge 0.2500$ | $\ge 18.61\times$ |

Every boundary condition in the frozen problem is necessary for this impossibility: allowing preemption (evicting stuck slots), observing completion notices for untracked rounds (semi-clairvoyance), removing the hard cap ($C = \infty$), or supplying $(T, D)$ or $d_{\max}$ in advance each breaks the zero-feedback coupling and explains why the positive results cited in the question do not contradict this disproof. Even forbidding post-horizon arrivals ($s + d_s \le T$) leaves the linear-regret impossibility completely intact.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
