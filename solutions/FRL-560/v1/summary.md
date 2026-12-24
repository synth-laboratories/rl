# What is the sharp confidence cost of estimating scores with several noisy judges?

**Throughout an explicit large-budget regime, the sharp minimax high-probability $\ell_p$ estimation radius depends on judge prices and variances solely through the query-wise minimum cost–variance products $w_k := \min_{j \in [J]} c_j \sigma_{kj}^2$, and confidence enters additively—not multiplicatively—through the $\min(p, 2)$-norm of $\sqrt{w}$.**

Specifically, let $c_k^*$ be the lowest price among judges attaining $w_k$, sort $w$ in nonincreasing order as $w_{(1)} \ge \dots \ge w_{(K)}$ via a permutation $\pi$, and define the expectation functional $\mathcal{E}_p(w)$ and confidence functional $\mathcal{C}_p(w)$ by
$$
\mathcal{E}_p(w) :=
\begin{cases}
\displaystyle \left(\sum_{r=1}^K \big(w_{(r)} \min(p, \log(er))\big)^{\frac{p}{p+2}}\right)^{\frac{p+2}{2p}}, & 1 \le p < \infty, \\[10pt]
\displaystyle \left(\sum_{r=1}^K w_{(r)} \log(er)\right)^{1/2}, & p = \infty,
\end{cases}
\qquad
\mathcal{C}_p(w) := \|\sqrt{w}\|_{\min(p, 2)}.
$$
For every $K, J \ge 1$, $R > 0$, $\delta \in (0, 1/4]$, $p \in [1, \infty]$, $c \in (0, \infty)^J$, $\sigma^2 \in (0, R^2/8]^{K \times J}$, and every budget $B$ satisfying
$$
B \;\ge\; 520 \sum_{r=1}^K c_{\pi(r)}^* \Big(\min(p, \log(er)) + \log(1/\delta)\Big),
$$
the minimax $\ell_p$ high-probability estimation radius satisfies the uniform two-sided bound
$$
\frac{1}{1500}\,\Psi_{p, \delta}(B, w)
\;\le\;
Q_{p, \delta}(B, \sigma, c, R)
\;\le\;
5600\,\Psi_{p, \delta}(B, w),
\qquad
\Psi_{p, \delta}(B, w) := \frac{\mathcal{E}_p(w) + \sqrt{\log(1/\delta)}\,\mathcal{C}_p(w)}{\sqrt{B}}.
$$
All three constants $(520, \frac{1}{1500}, 5600)$ are pure universal numbers; $K$, $p$, and $\log(1/\delta)$ may scale arbitrarily with $B$, and **no $R/\sigma_{kj}$ factor** enters the budget threshold.

## Three geometric regimes and the additive confidence cost

The rate $\Psi_{p, \delta}(B, w)$ resolves the structural questions posed by Lee, Kim, Jedra, Proutière, and Yun (`arXiv:2605.23362v2`, §5.3 and §8):

1. **Sufficiency of the best cost–variance judge per query:** Only $w_k = \min_j c_j \sigma_{kj}^2$ matters in the large-budget regime. A non-adaptive integer schedule querying only $j^*(k)$ matches the minimax lower bound held against all adaptive randomized learners free to combine all $J$ judges.
2. **Additive confidence cost with exponent saturation at $p = 2$:** Confidence contributes $\sqrt{\log(1/\delta)/B}\,\|\sqrt{w}\|_{\min(p, 2)}$. For $1 \le p \le 2$, the expectation term scales like $\|\sqrt{w}\|_{2p/(p+2)}$ while the confidence term scales like $\|\sqrt{w}\|_p$—two genuinely different functionals. For $p = 2$ with equal weights $w_k = w$, squared error scales as $\frac{w}{B}(K^2 + K\log(1/\delta))$, recovering and generalizing the Gaussian benchmark of §5.3. For $p > 2$, $\mathcal{C}_p(w)$ saturates at $\|\sqrt{w}\|_2 = (\sum_k w_k)^{1/2}$, while $\mathcal{E}_p(w)$ smoothly interpolates between a sorted $\ell_\infty$-like head ($r \le e^p$, weighted by $\log(er)$) and a $\sqrt{p}$-amplified tail ($r > e^p$).
3. **Robust estimation removes the bounded-range $R/\sigma$ obstruction:** Plain sample means fail on heavily skewed $[0, R]$-bounded laws unless $n_k \gtrsim (R^2/\sigma^2)\log(1/\delta)$. Achieving the rate without any $R/\sigma$ budget penalty requires a finite-net Lugosi–Mendelson median-of-means estimator for $1 \le p \le 2$, non-uniform coordinatewise median-of-means for $p = \infty$ (and the head $r \le e^p$), and a two-stage pilot-clipped Lugosi–Mendelson estimator on the tail $r > e^p$ for $2 < p < \infty$.

## Additive confidence cost vs. multiplicative union bound ($p = 2$, $K = 1000$, $w_k \equiv 1$, $B = 10^8$)

Multiplying the leading expectation term by $\sqrt{\log(2K/\delta)}$ (as in standard coordinatewise union bounds) overstates the minimax error whenever $\log(1/\delta)$ grows while remaining below $K$:

| Failure probability $\delta$ | $\log(1/\delta)$ | Expectation term $\mathcal{E}_2 / \sqrt{B}$ | Additive confidence term $\sqrt{\log(1/\delta)}\,\mathcal{C}_2 / \sqrt{B}$ | Sharp scale $\Psi_{2, \delta}$ | Multiplicative benchmark $K\sqrt{\log(2K/\delta)/B}$ | Overstatement ratio |
| --- | --- | --- | --- | --- | --- | --- |
| $0.25$ | $1.39$ | $0.1414$ | $0.0037$ | $0.1451$ | $0.2998$ | $2.07\times$ |
| $10^{-4}$ | $9.21$ | $0.1414$ | $0.0096$ | $0.1510$ | $0.4100$ | $2.72\times$ |
| $10^{-10}$ | $23.03$ | $0.1414$ | $0.0152$ | $0.1565$ | $0.5534$ | $3.54\times$ |
| $10^{-20}$ | $46.05$ | $0.1414$ | $0.0215$ | $0.1628$ | $0.7325$ | $4.50\times$ |
| $10^{-50}$ | $115.13$ | $0.1414$ | $0.0339$ | $0.1753$ | $1.1078$ | $6.32\times$ |

Similarly, for $p = \infty$ on heterogeneous weights ($w_1 = 1$, $w_k = \frac{1}{K\log(eK)}$ for $k \ge 2$), the sorted functional $\mathcal{E}_\infty(w) = (\sum_r w_{(r)}\log(er))^{1/2} = \Theta(1)$ saves a $\sqrt{\log K}$ factor over the uniform-block bound $\sqrt{\log(2K/\delta)\sum_k w_k}$.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
