# Worked Example: Two Heterogeneous Judges Across Four Queries

Take $K = 4$ queries, $J = 2$ judges, and score range $[0, R] = [0, 10]$ (so the variance upper bound is $R^2 / 8 = 12.5$). Judge 1 is cheap and noisy with unit cost $c_1 = 1$, while Judge 2 is expensive and accurate with cost $c_2 = 4$. Suppose the known variance matrix $\sigma^2 \in (0, 12.5]^{4 \times 2}$ is:

| Query $k$ | Judge 1 ($c_1 = 1$): $\sigma_{k1}^2$ | Judge 2 ($c_2 = 4$): $\sigma_{k2}^2$ | $c_1 \sigma_{k1}^2$ | $c_2 \sigma_{k2}^2$ |
| --- | --- | --- | --- | --- |
| $1$ | $12$ | $1$ | $12$ | $4$ |
| $2$ | $12$ | $1$ | $12$ | $4$ |
| $3$ | $1$ | $0.5$ | $1$ | $2$ |
| $4$ | $1$ | $0.5$ | $1$ | $2$ |

Take confidence parameter $\delta = 0.01$ ($\ln(1/\delta) = \ln 100 \approx 4.6052$) and budget $B = 100{,}000$.

## Common Mistake

Two tempting heuristics both fail to hit the sharp minimax rate:

1. **Always using the most accurate judge (or combining both via inverse-variance weighting with equal splits):** Judge 2 has strictly smaller variance than Judge 1 on all four queries ($1 < 12$ and $0.5 < 1$). Yet on queries $3$ and $4$, four queries of Judge 1 cost the same as one query of Judge 2 and deliver variance $1/4 = 0.25$—half the variance of Judge 2 ($0.5$). Mixing Judge 2 into queries $3$ and $4$ strictly degrades variance per dollar.
2. **Using plain sample means with a coordinatewise union bound:** Even after picking the best judge per query, a plain sample mean fails catastrophically on heavily skewed $[0, 10]$-bounded laws with small $\sigma^2$ (putting rare spikes at $10$), where Bernstein's remainder demands $n_k \gtrsim (R^2/\sigma^2)\log(1/\delta)$. Meanwhile, allocating budget solely to minimize the expectation functional $\sum_k \sqrt{w_k/b_k}$ ($b_k \propto \sqrt{w_k}$ for $p = 2$) under-allocates high-$w_k$ queries for the high-probability weak-variance term, which instead requires $b_k \propto w_k$.

## Questions

1. Compute the effective cost–variance vector $w = (w_1, w_2, w_3, w_4)$, optimal judges $j^*(k)$, optimal costs $c_k^*$, and verify that the identity permutation $\pi = \mathrm{id}$ sorts $w$ in nonincreasing order.
2. Compute the expectation functional $\mathcal{E}_p(w)$, the confidence functional $\mathcal{C}_p(w)$, the explicit large-budget threshold $B_{\min}(p) := 520 \sum_{r=1}^4 c_{\pi(r)}^*(\lambda_r(p) + \ln(1/\delta))$, and the sharp minimax scale $\Psi_{p, 0.01}(10^5, w)$ for $p \in \{1, 2, \infty\}$. Verify that $B = 10^5$ lies inside the certified large-budget range $(\star)$ for all three norms.
3. For $p = 2$, construct the exact deterministic integer sample allocation $(n_1, n_2, n_3, n_4)$ and block count $M$ of Case 1 of the upper-bound proof at $B = 10^5$, $\delta = 0.01$. Verify that every query's realized budget $c_k^* n_k$ strictly exceeds $b_k^{(1)} + b_k^{(2)}$ and that total pathwise cost is at most $B$.
4. Construct the symmetric two-point distribution pair $(P^{(-1)}, P^{(+1)})$ of Lemma L1 for $(R, \sigma^2, \Delta) = (10, 1, 0.5)$ and verify its support in $[0, 10]$, exact means, exact variance $\sigma^2 = 1$, and KL/log-odds variance bounds $\mu \le \Delta^2 / (2\sigma^2)$ and $v \le \Delta^2 / \sigma^2$.
5. Why can Proposition L4 ($p > 2$) not simply reuse Lemma L1 when an adaptive learner might focus all budget on some queries and starve a single query $k^*$? Construct the fixed-base three-point law $P^{(0)}$ and Case B shifted law $P^{(1)}$ of Lemma L2 for $(R, \sigma^2, \Delta) = (10, 0.01, 2.0)$ (where $\Delta / \sigma = 20 \gg 1$), and check its support, variance, and KL bound.

## Worked answers
**1.** Taking $w_k = \min(c_1 \sigma_{k1}^2, c_2 \sigma_{k2}^2)$ row by row:
- $w_1 = \min(12, 4) = 4$, $j^*(1) = 2$, $c_1^* = 4$;
- $w_2 = \min(12, 4) = 4$, $j^*(2) = 2$, $c_2^* = 4$;
- $w_3 = \min(1, 2) = 1$, $j^*(3) = 1$, $c_3^* = 1$;
- $w_4 = \min(1, 2) = 1$, $j^*(4) = 1$, $c_4^* = 1$.

Thus $w = (4, 4, 1, 1)$ is already nonincreasing ($4 \ge 4 \ge 1 \ge 1$), so $\pi = \mathrm{id}$ is an antitone sorting permutation. Notice that Judge 2 is selected on queries $1, 2$ and Judge 1 on queries $3, 4$, even though Judge 2 has smaller variance everywhere.

**2.** Using $\ln(e \cdot r) = 1 + \ln r$ for $r = 1, 2, 3, 4$ gives $(1.0000,\; 1.6931,\; 2.0986,\; 2.3863)$ and $\ln(1/0.01) \approx 4.6052$:
- **$p = 1$:** $\lambda(1) = (1, 1, 1, 1)$.
  - $\mathcal{E}_1(w) = (4^{1/3} + 4^{1/3} + 1^{1/3} + 1^{1/3})^{3/2} = (2 \cdot 4^{1/3} + 2)^{3/2} \approx 11.7717$.
  - $\mathcal{C}_1(w) = \sum_{k=1}^4 \sqrt{w_k} = 2 + 2 + 1 + 1 = 6.0000$.
  - $B_{\min}(1) = 520 \cdot (4 + 4 + 1 + 1) \cdot (1 + \ln 100) \approx 29{,}146.9 \le 10^5$.
  - $\Psi_{1, 0.01}(10^5, w) = (11.7717 + \sqrt{4.6052} \cdot 6) / \sqrt{10^5} \approx 0.07794$.
- **$p = 2$:** $\lambda(2) = (1.0000,\; 1.6931,\; 2.0000,\; 2.0000)$.
  - $\mathcal{E}_2(w) = \sum_{r=1}^4 \sqrt{w_r \lambda_r(2)} = \sqrt{4} + \sqrt{4(1 + \ln 2)} + \sqrt{2} + \sqrt{2} \approx 7.4308$.
  - $\mathcal{C}_2(w) = (\sum_{k=1}^4 w_k)^{1/2} = \sqrt{10} \approx 3.1623$.
  - $B_{\min}(2) = 520 \sum_{r=1}^4 c_r^*(\lambda_r(2) + \ln 100) \approx 31{,}628.6 \le 10^5$.
  - $\Psi_{2, 0.01}(10^5, w) = (7.4308 + \sqrt{4.6052} \cdot \sqrt{10}) / \sqrt{10^5} \approx 0.04496$.
- **$p = \infty$:** $\lambda(\infty) = (1.0000,\; 1.6931,\; 2.0986,\; 2.3863)$.
  - $\mathcal{E}_\infty(w) = (\sum_{r=1}^4 w_r (1 + \ln r))^{1/2} \approx 3.9061$.
  - $\mathcal{C}_\infty(w) = \sqrt{10} \approx 3.1623$ (saturated at $\|\sqrt{w}\|_2$).
  - $B_{\min}(\infty) = 520 \sum_{r=1}^4 c_r^*(1 + \ln r + \ln 100) \approx 31{,}880.8 \le 10^5$.
  - $\Psi_{\infty, 0.01}(10^5, w) = (3.9061 + \sqrt{4.6052} \cdot \sqrt{10}) / \sqrt{10^5} \approx 0.03381$.

Notice how $\mathcal{C}_p(w)$ drops from $6$ at $p = 1$ to $\sqrt{10} \approx 3.1623$ at $p = 2$, and then remains fixed at $\sqrt{10}$ for all $p \in [2, \infty]$.

**3.** In Case 1 ($p = 2$, $B = 10^5$, $\delta = 0.01$):
- Odd block count $M = 2\lceil 16 \ln 100 \rceil + 1 = 2 \cdot 74 + 1 = 149$.
- Baseline cost $B^{\mathrm{base}} = M \sum_{k=1}^4 c_k^* = 149 \cdot 10 = 1490 < B / 2 = 50{,}000$.
- Split $B/2 = 50{,}000$ equally into two $25{,}000$ allocations:
  - Expectation allocation $b_k^{(1)} = 25{,}000 \cdot \frac{\sqrt{w_k}}{\sum \sqrt{w_r}} = (8333.33,\; 8333.33,\; 4166.67,\; 4166.67)$.
  - Confidence allocation $b_k^{(2)} = 25{,}000 \cdot \frac{w_k}{\sum w_r} = (10{,}000,\; 10{,}000,\; 2500,\; 2500)$.
- Combined target budgets: $b_k^{(1)} + b_k^{(2)} = (18{,}333.33,\; 18{,}333.33,\; 6666.67,\; 6666.67)$.
- Integer block sizes $m_k = 1 + \lfloor (b_k^{(1)} + b_k^{(2)}) / (M c_k^*) \rfloor$:
  - $k \in \{1, 2\}$: $M c_k^* = 596$, so $m_k = 1 + \lfloor 18{,}333.33 / 596 \rfloor = 1 + 30 = 31$, giving $n_k = 149 \cdot 31 = 4619$ draws from Judge 2 and realized cost $4 \cdot 4619 = 18{,}476 > 18{,}333.33$.
  - $k \in \{3, 4\}$: $M c_k^* = 149$, so $m_k = 1 + \lfloor 6666.67 / 149 \rfloor = 1 + 44 = 45$, giving $n_k = 149 \cdot 45 = 6705$ draws from Judge 1 and realized cost $1 \cdot 6705 = 6705 > 6666.67$.
- Total pathwise cost: $18{,}476 + 18{,}476 + 6705 + 6705 = 50{,}362 \le B^{\mathrm{base}} + B/2 = 51{,}490 \le 100{,}000$. Each query's effective variance $a_k^2 = w_k / (c_k^* n_k)$ simultaneously beats both $w_k / b_k^{(1)}$ and $w_k / b_k^{(2)}$.

**4.** At $(R, \sigma^2, \Delta) = (10, 1, 0.5)$ (with $\Delta = 0.5 \le 10/\sqrt{2} \approx 7.071$):
- $d = \sqrt{0.25 + 4} = \sqrt{4.25} \approx 2.061553$;
- $q = \frac{1}{2}(1 - 0.5 / \sqrt{4.25}) \approx 0.378732 \in (0, 1/2]$;
- $m_0 = (10 - d)/2 \approx 3.969224$, $m_1 = (10 + d)/2 \approx 6.030776$, both inside $[0, 10]$;
- Means: $\mathbb{E}[P^{(\pm 1)}] = 5 \pm 0.25$ (gap $\Delta = 0.5$);
- Exact variance: $q(1 - q)d^2 = \frac{1}{4}(1 - \frac{0.25}{4.25}) \cdot 4.25 = 1 = \sigma^2$;
- Log-odds $\ell = \ln\frac{1 - q}{q} \approx 0.494923$, giving $\mu = \mathrm{KL}(P^{(+1)} \| P^{(-1)}) = (1 - 2q)\ell \approx 0.120039 \le \frac{0.25}{2} = 0.125$ and $v = 4q(1 - q)\ell^2 \approx 0.230549 \le \frac{0.25}{1} = 0.25$.

**5.** In Proposition L4 ($p > 2$), we pick the coordinate $k^*$ receiving the smallest normalized expected budget $\bar{b}_{k^*}^{(0)} / w_{k^*}$ under the learner $\mathcal{A}$'s run on a base instance $P^{(0)}$. If $P^{(0)}$ itself depended on $k^*$ or $\Delta_{k^*}$ (as in Lemma L1), choosing $k^*$ from $\mathcal{A}$'s behavior on $P^{(0)}$ would be circular! Lemma L2 fixes $P^{(0)} = \frac{1}{4}\delta_{5 - \sqrt{2}\sigma} + \frac{1}{2}\delta_5 + \frac{1}{4}\delta_{5 + \sqrt{2}\sigma}$ **independently of $\Delta$**, and then shifts only coordinate $k^*$ to $P^{(1)}$ while keeping exact variance $\sigma^2$ even when $\Delta / \sigma \gg 1$.

At $(R, \sigma^2, \Delta) = (10, 0.01, 2.0)$ ($\Delta = 2.0 \le R/4 = 2.5$, $\sigma = 0.1$, $\Delta > \sigma/\sqrt{2}$ so Case B applies):
- Base law $P^{(0)}$ puts masses $(\frac{1}{4}, \frac{1}{2}, \frac{1}{4})$ on $(5 - 0.1\sqrt{2},\; 5,\; 5 + 0.1\sqrt{2}) \subset [0, 10]$, with mean $5$ and variance $0.01$.
- $\eta = \sigma^2 / \Delta^2 = 0.0025$; $\alpha = \frac{2\eta}{2\eta + 1 + \sqrt{4\eta + 1}} \approx 0.002488$; $1 - \alpha \approx 0.997512 > 1/2$.
- Atom location $z = 5 + \frac{2.0}{1 - \alpha} \approx 7.004988 \in [0, 10]$.
- Mixture law $P^{(1)} = \alpha P^{(0)} + (1 - \alpha)\delta_z$ has mean $5 + (1 - \alpha)(z - 5) = 7.0$, exact variance $\alpha \sigma^2 + \alpha(1 - \alpha)(z - 5)^2 = \sigma^2 = 0.01$, and $\mathrm{KL}(P^{(0)} \| P^{(1)}) \le \ln(1/\alpha) \approx 5.9964 \ll \frac{3\Delta^2}{\sigma^2} = 1200$.
