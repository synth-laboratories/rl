# Can the log K screening factor be removed against an adaptive opponent?

**No.** Even when the practice budget $N$ is arbitrarily large and the adaptive rule is told the initial margin $\Delta$, the deterioration rate $\lambda$, and the group partition $G$ in advance, no randomized adaptive rule can simultaneously guarantee validity ($\le \varepsilon$ probability of recommending a sub-threshold strategy in every persistent environment) and success ($\ge 1 - \varepsilon$ probability of recommending a strategy meeting target $q$ in every success-class environment) once $\Delta / \lambda$ drops below $\Omega\bigl(B \ln(K / \varepsilon)\bigr)$.

Specifically, for every strategy count $K \ge 2$, practice budget $N \ge 1$, win-probability target $q \in (1/2, 1)$, error tolerance $\varepsilon \in (0, 1/16]$, initial margin $\Delta \in (0, (1 - q)/8]$, deterioration rate $\lambda > 0$, and partition $G$ of $\{1, \dots, K\}$, every adaptive rule meeting both guarantees must satisfy the unconditional lower bound
$$\frac{\Delta}{\lambda} \;\ge\; 3 B \cdot \mathrm{kl}\!\left(1 - \varepsilon \,\Big\|\, \frac{\varepsilon}{K}\right) - \frac{243}{64} \;\ge\; \frac{45}{16}\, B \ln\!\left(\frac{K}{\varepsilon}\right) - 3 B \ln 2 - 4,$$
where $B := q(1 - q) / \Delta^2$ and $\mathrm{kl}(a \,\|\, b) := a \ln(a / b) + (1 - a)\ln((1 - a)/(1 - b))$. Because the right-hand side grows as $\Omega(B \ln K)$ independently of the maximum group size $K_{\max}$ and the budget $N$, no universal constant $C \in \mathbb{R}$ and family of adaptive rules can achieve the target screening conditions
$$N \ge C B\bigl(K M + 1/\varepsilon\bigr), \qquad \frac{\Delta}{\lambda} \ge C B\bigl(K_{\max} M + 1/\varepsilon\bigr), \qquad M := \log(1/\varepsilon) + \log\log B$$
for any fixed logarithm base $b > 1$ in $M$: fixing $(q, \varepsilon, \Delta, K_{\max})$ (for instance, singleton groups $K_{\max} = 1$) and taking $K$ sufficiently large violates the deterioration lower bound while satisfying both screening conditions.

## Why the $\log K$ factor cannot be removed from $\Delta / \lambda$

The obstruction comes from the **asymmetry of Kullback–Leibler divergence** paired with a **deterioration floor**. Fix a tiny offset $\eta := \min\bigl((q - 1/2)/2,\, \Delta/8,\, \lambda/2\bigr) > 0$ and baseline win probability $p_0 := q - \eta \in (1/2, q)$, and consider $K + 1$ persistent environments:

- **Null environment $\mathcal{E}_0$:** every strategy $j \in \{1, \dots, K\}$ has constant win probability $V_n^{(0)}(j) = p_0 < q$.
- **Single-good-strategy environments $\mathcal{E}_1, \dots, \mathcal{E}_K$:** in $\mathcal{E}_i$, strategy $i$ begins at $q + \Delta$ and degrades by $\lambda$ per play of $i$ down to the floor $p_0$, i.e., $V_n^{(i)}(i) = \max\bigl(p_0,\, q + \Delta - \lambda N_n(i)\bigr)$, while every $j \ne i$ remains at $p_0$. Every $\mathcal{E}_i$ is persistent and belongs to the success class for **every** partition $G$.

Now compare the probability laws $\mathbb{P}_0$ and $\mathbb{P}_i$ induced by any valid and successful adaptive rule:

1. **Pigeonhole under $\mathcal{E}_0$:** Validity on the all-below-$q$ environment $\mathcal{E}_0$ enforces $\sum_{i=1}^K \mathbb{P}_0(\hat{J} = i) \le \varepsilon$, so some strategy $i^*$ satisfies $\mathbb{P}_0(\hat{J} = i^*) \le \varepsilon / K$.
2. **Success under $\mathcal{E}_{i^*}$:** Since every $j \ne i^*$ has win probability $p_0 < q$ under $\mathcal{E}_{i^*}$ and abstention counts as failure, success enforces $\mathbb{P}_{i^*}(\hat{J} = i^*) \ge 1 - \varepsilon$.
3. **Reverse-KL divergence amplification:** Forward divergence $\mathrm{kl}(\varepsilon / K \,\|\, 1 - \varepsilon)$ saturates at $\ln(1/\varepsilon)$ as $K \to \infty$, missing the $\ln K$ factor. By contrast, **reverse** binary KL divergence explodes logarithmically in $K$:
   $$\mathrm{kl}\!\left(\mathbb{P}_{i^*}(\hat{J} = i^*) \,\Big\|\, \mathbb{P}_0(\hat{J} = i^*)\right) \;\ge\; \mathrm{kl}\!\left(1 - \varepsilon \,\Big\|\, \frac{\varepsilon}{K}\right) \;\ge\; (1 - \varepsilon)\ln\!\left(\frac{K}{\varepsilon}\right) - \ln 2.$$
4. **Budget-independent deterioration ceiling:** Under $\mathcal{E}_{i^*}$, every play of $j \ne i^*$ has the same outcome law $\mathrm{Bern}(p_0)$ as under $\mathcal{E}_0$, contributing zero KL divergence. Moreover, after strategy $i^*$ has been played $\lceil (\Delta + \eta)/\lambda \rceil$ times, its win probability hits the floor $p_0$ and becomes indistinguishable from $\mathcal{E}_0$ forever after. By the finite KL chain rule, $\chi^2$ domination, and an exact cubic telescoping sum, every trajectory's cumulative KL divergence is bounded **deterministically** by $\frac{1}{B}\bigl(\frac{\Delta}{3\lambda} + \frac{81}{64}\bigr)$, independently of $N$, $K_{\max}$, and the rule's adaptivity or private randomness.

Combining steps 3 and 4 immediately forces $\Delta / \lambda \ge 3 B \cdot \mathrm{kl}(1 - \varepsilon \,\|\, \varepsilon / K) - 243/64 = \Omega\bigl(B \ln(K/\varepsilon)\bigr)$.

## Quantitative comparison at $q = 3/4$, $\varepsilon = 1/16$, $\Delta = 1/32$, $K_{\max} = 1$

At the concrete specialization $q = 3/4$, $\varepsilon = 1/16$, $\Delta = 1/32$, and singleton groups ($K_{\max} = 1$) with natural logarithms ($b = e$), we have $B = 192$, $M = \ln 16 + \ln\ln 192 \approx 4.4322$, and the candidate $C = 1$ screening threshold $B(K_{\max} M + 1/\varepsilon) \approx 3{,}922.99$. Already at $K = 116$, the certified lower bound exceeds $B(K_{\max} M + 1/\varepsilon)$:

| Strategies $K$ | Forward $\mathrm{kl}(\varepsilon/K \,\|\, 1-\varepsilon)$ | Reverse $\mathrm{kl}(1-\varepsilon \,\|\, \varepsilon/K)$ | Certified lower bound on $\Delta / \lambda$ | Ratio to $B(K_{\max} M + 1/\varepsilon)$ ($C = 1$) |
| --- | --- | --- | --- | --- |
| $10$ | $2.7177$ | $4.5246$ | $2{,}602.36$ | $0.66\times$ |
| $100$ | $2.7657$ | $6.6829$ | $3{,}845.55$ | $0.98\times$ |
| $1{,}000$ | $2.7718$ | $8.8415$ | $5{,}088.93$ | $1.30\times$ |
| $10^6$ | $2.7726$ | $15.3176$ | $8{,}819.11$ | $2.25\times$ |
| $10^9$ | $2.7726$ | $21.7936$ | $12{,}549.30$ | $3.20\times$ |
| $10^{12}$ | $2.7726$ | $28.2696$ | $16{,}279.49$ | $4.15\times$ |

Together with Theorem 4.2 of Lyu and Xu ($\Delta / \lambda = \Omega(B(K_{\max}\ln(1/\varepsilon) + 1/\varepsilon))$), this reveals a fundamental structural asymmetry between the two conditions of FRL-593: in the total budget $N$, the additive $\ln K$ cost of certifying the single good strategy is absorbed into $K \ln(1/\varepsilon)$ because $K \ge \ln K$, whereas in the per-group deterioration condition $\Delta / \lambda$, that $\ln K$ verification burden falls entirely on the single group containing the good strategy and cannot be absorbed into $K_{\max} M + 1/\varepsilon$ whenever $K_{\max} M + 1/\varepsilon = o(\ln K)$. All counterexample environments are realized by a concrete two-round win-loss game, and the full disproof (for every logarithm base $b > 1$ and every $K_{\max} \ge 1$) is machine-checked in Lean 4.24.0.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
