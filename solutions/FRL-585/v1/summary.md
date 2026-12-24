# Is RAW-UCB nearly minimax when related tasks share a depletion clock?

**Yes.** Even without knowing which arms share a depletion clock ($\mathcal{C}$) or how fast rewards can decay ($v$), RAW-UCB matches the graph-aware minimax optimal regret $R^\star(\mathcal{C}, T, v)$ up to a universal polylogarithmic factor across every admitted block-diagonal partition, horizon, and variation budget.

Specifically, for all integers $T \ge K \ge 3$, every partition $\mathcal{C}$ of $\{1, \dots, K\}$ with at least two nonempty blocks and at least one nonsingleton block, and every variation budget $v \in [0, 1]$,
$$\sup_{\nu : V_\nu(T) \le v} R(\pi_{\mathrm{RAW}}, \nu, \mathcal{C}, T) \le 1350 \, [\log(2 K T)]^{2/3} \, R^\star(\mathcal{C}, T, v)$$
(and hence also with integer exponent $b = 1$ and the same constant $C = 1350$).

Letting $K_{\mathrm{ns}} := \sum_{C \in \mathcal{C} : |C| \ge 2} |C|$ denote the total number of arms belonging to nonsingleton blocks, both RAW-UCB's worst-case regret and the graph-aware minimax regret satisfy the sharp graph-sensitive scaling
$$\widetilde{\Theta}\!\left(\sqrt{K T} + (K_{\mathrm{ns}} v)^{1/3} T^{2/3}\right)$$
uniformly across all $(\mathcal{C}, T, v)$. In particular, this also resolves the secondary conjecture of Genalti et al. (JMLR 2026, Section 4.2.1): the quadratic clique-size factor $\sum_{C \in \mathcal{C}} |C|^2$ in their Theorem 10 is purely an artifact of their analysis and disappears completely once the optimal block allocation is tracked through a water-filling threshold.

## Why RAW-UCB matches a graph-aware oracle

Two complementary mechanisms close the gap between the graph-blind algorithm and the graph-aware minimax benchmark:

1. **Water-filling isolation and suffix windows (Upper bound).** Because blocks are disjoint, the offline optimal policy is completely determined by optimal block pull counts $(m_1^*, \dots, m_M^*)$ summing to $T$ and a single water-filling threshold $\theta^* \in [0, 1]$ separating all optimal block-envelope rewards ($\ge \theta^*$) from all excess ones ($\le \theta^*$). For every arm $i$—including arms in singleton blocks with arbitrary single-step cliff drops—its excess pulls (beyond $m_{j(i)}^*$) form a **contiguous suffix** of arm $i$'s own pull history. Because RAW-UCB minimizes its upper confidence bound over *all* trailing window lengths $h$, it automatically isolates the post-$m_{j(i)}^*$ suffix after a single pull and pays only $O(\sqrt{K T \log(2KT)})$ total excess-pull regret across all $K$ arms. The remaining non-excess intra-block regret vanishes identically on every singleton block and is controlled on nonsingleton blocks via a greedy variation-epoch partition and Hölder's inequality with exponents $(3, 3/2)$, yielding
   $$R(\pi_{\mathrm{RAW}}, \nu, \mathcal{C}, T) \le 36 \sqrt{\log(2 K T)} \sqrt{K T} + 14 \, [\log(2 K T)]^{1/3} (K_{\mathrm{ns}} v)^{1/3} T^{2/3}.$$
2. **Dyadic bucketing with synchronized drops (Lower bound).** The stationary lower bound gives $R^\star(\mathcal{C}, T, v) \ge \frac{5}{24}\sqrt{KT}$ for all $v \in [0, 1]$. For the nonstationary term, heterogeneous nonsingleton block sizes initially appear problematic because blocks of different epoch lengths would drop at different trigger counts and add in $V_\nu(T) = \sum_{n=1}^{T-1} \max_i (\mu_i(n) - \mu_i(n+1))$. Partitioning the nonsingleton blocks into at most $\lfloor \log_2 K \rfloor$ dyadic size buckets recovers $m^*$ blocks of equal active size $k^* \ge 2$ carrying $m^* k^* > K_{\mathrm{ns}} / (2 \log_2 K)$ arms. All $m^*$ blocks share the exact same epoch drop counts $\{L, 2L, \dots, BL\}$, so their drops overlap under $\max_i$ without inflating $V_\nu(T)$, proving
   $$R^\star(\mathcal{C}, T, v) \ge \frac{5}{288} (m^* k^* v)^{1/3} T^{2/3} \ge \frac{5}{288} \frac{(K_{\mathrm{ns}} v)^{1/3} T^{2/3}}{(2 \log_2 K)^{1/3}}$$
   whenever $v \ge 4\sqrt{m^* k^* / T}$ (while the stationary bound dominates below that threshold).

## Exact rate behavior across partition geometries ($K = 64$, $T = 10^{12}$)

At $K = 64$, $T = 10^{12}$, the universal ratio cap is $1350 \, [\log(2KT)]^{2/3} \approx 13{,}744$, while RAW-UCB's certified upper bound and the graph-aware minimax lower bound track the nonsingleton mass $K_{\mathrm{ns}}$ (not $\sum_C |C|^2$ or total $K$ in the $T^{2/3}$ term):

| Partition geometry ($K = 64$, $T = 10^{12}$) | $v$ | $K_{\mathrm{ns}}$ | $\sum |C|^2$ | Dyadic $(m^*, k^*)$ | Certified lower bound on $R^\star$ | Certified RAW-UCB upper bound | Ratio $\mathrm{UB}/\mathrm{LB}$ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| One pair + $62$ singletons $\{2, 1, \dots, 1\}$ | $1$ | $2$ | $66$ | $(1, 2)$ | $2.19 \times 10^6$ | $7.27 \times 10^9$ | $3{,}323\times$ |
| $32$ disjoint pairs $\{2, \dots, 2\}$ | $1$ | $64$ | $128$ | $(32, 2)$ | $6.94 \times 10^6$ | $1.95 \times 10^{10}$ | $2{,}809\times$ |
| Heterogeneous $\{2, 3, 4, 7, 16, 32\}$ | $1$ | $64$ | $1{,}358$ | $(1, 32)$ | $5.51 \times 10^6$ | $1.95 \times 10^{10}$ | $3{,}540\times$ |
| One giant block + $1$ singleton $\{63, 1\}$ | $1$ | $63$ | $3{,}970$ | $(1, 32)$ | $5.51 \times 10^6$ | $1.94 \times 10^{10}$ | $3{,}523\times$ |
| Stationary ($v = 0$, any partition) | $0$ | $64$ | $128$ | $(32, 2)$ | $1.67 \times 10^6$ | $1.64 \times 10^9$ | $985\times$ |

Notice that $\{63, 1\}$ has a $31\times$ larger $\sum |C|^2$ than $32$ disjoint pairs, yet both have virtually identical minimax rates, while replacing $31$ pairs by $62$ singletons cuts the $T^{2/3}$ regret rate by $32^{1/3} \approx 3.17\times$ automatically—without telling RAW-UCB which arms are singletons.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
