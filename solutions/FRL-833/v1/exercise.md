# Worked Examples: Sabotaged Shortest Path Minimax Bounds, Gadgets, and Structural Barriers

To make the mechanisms behind Theorems 1–2 and Propositions 1–4 transparent in concrete arithmetic, we trace the planted-path universal constant $C_0 > 0.0660$ and exact $K=2$ availability covariance (Theorem 1), the 1-round rank-$1$ weight-matrix cross-ratio obstruction on $G_{2,2}$ (Proposition 2), the alternating decoupled linear-regret attack (Proposition 3), the treewidth-$2$ conjunction-encoding DAG $\widetilde{G}_n$ (Theorem 2), and the Neu–Valko independent-sabotage $O(|E|)$-time factorization (Proposition 4).

*Human technical review is pending; no priority claim is made.*

### Reference Parameters

- **Part B graph $G_{K, 2(m+1)}$:** $K \ge 2$ stages, $2(m+1)$ edges per stage ($m \ge 100 K^2$), $D = (2m+2)^K$ paths, edge availability $p = 1 - 1/K$, path availability $\alpha = p^K \in [\frac{1}{4}, e^{-1})$, bias $\varepsilon = \sqrt{\frac{K\ln m}{24 \alpha^2 T}}$, and universal constant $C_0 = \frac{(1 - e^{-1})(1 - \sqrt{2(e^{0.1}-1)})}{\sqrt{24 \cdot 1.12}}$.
- **Part A simple treewidth-$2$ DAG $\widetilde{G}_n$:** $|V| = 4n+4$, $|E| = 6n+4$, $K = 2n+2$, $D = 2 \cdot 3^n$ paths, $2^{n+1}$ awake paths per input $x \in \{0, 1\}^n$.

## Common Mistakes

1. **Conflating rank-$1$ weight matrix with rank-$1$ log-weight matrix (Proposition 2):** Edge-collapsed multiplicative weights $w(i, j) = u_1(i) u_2(j)$ mean that the **weight matrix** $w$ has $\operatorname{rank}(w) = 1$, equivalently that the **log-weight matrix** $\ln w(i, j) = \ln u_1(i) + \ln u_2(j)$ is *additive* (which generally has rank $2$, not rank $1$). After even an *unsabotaged* Hedge round on $G_{2,2}$, $\operatorname{rank}(\ln w_2) = 2$ while $\operatorname{rank}(w_2) = 1$ and the cross-ratio $\ln\frac{w_2(0,0)w_2(1,1)}{w_2(0,1)w_2(1,0)}$ equals $0$. Under a single sabotaged round, the cross-ratio becomes $-\eta \ne 0$, forcing $\operatorname{rank}(w_2) = 2$ and destroying edge-factorizability.
2. **Omitting centering in the Part B planted-path bias (Theorem 1):** If Nature biased the global bit $y_t$ only when $i^* \subseteq A_t$ (using $\mathbf{1}[i^* \subseteq A_t]$ instead of the centered indicator $g_{i^*}(A_t) = \mathbf{1}[i^* \subseteq A_t] - \alpha$), then even zero-overlap pairs $d(i, i') = 0$ would have positive correlation $\alpha^2 > 0$, blowing up the likelihood-ratio second moment $\mathbb{E}_{\mathbb{P}_0}[\Delta_t^2]$ by an exponential factor. Centering via $g_i(A) = \mathbf{1}[i \subseteq A] - \alpha$ forces $c_0 = 4\varepsilon^2 \alpha^2 (p^0 - 1) = 0$, killing the entire $d(i, i') = 0$ contribution identically!
3. **Forgetting the $\sqrt{2}$ per-chain range factor in the unsabotaged benchmark on $\widetilde{G}_{K, 2(m+1)}$ (Section 2.1):** Subdividing each edge of $G_{K, 2(m+1)}$ into a $2$-edge chain doubles path length to $K_{\mathrm{simple}} = 2K$ and doubles per-chain loss range from $1$ to $2$. Running $K$ independent copies of Hedge on the $K$ stages therefore achieves $K \cdot 2\sqrt{\frac{1}{2} T \ln(2m+2)} = \sqrt{2 K T \ln D} = \sqrt{K_{\mathrm{simple}} T \ln D}$ (not $\sqrt{\frac{1}{2} K_{\mathrm{simple}} T \ln D}$).
4. **Assuming stage-wise independence without stationarity suffices in Proposition 4:** Even if $A_t = A_{t,1} \times A_{t,2}$ is a product set at every round $t$ (stage-wise independent conditioned on $t$), allowing the stage-$1$ availability probability $\rho_{t,1}$ to vary adversarially with $t$ lets the adversary simulate the deterministic alternating attack of Proposition 3, forcing $\Omega(T)$ regret on decoupled per-stage learners. Stationarity of $\rho_r$ across $t$ is genuinely needed so $\rho_{-j}$ factors outside the sum over $t$.
5. **Conflating ranking-based policy regret with specialist regret (or overlooking Kale–Lee–Pál 2016):** Kanade and Steinke (2014) proved computational hardness only for Kleinberg et al.'s (2010) stronger ranking-based policy regret. Satyen Kale, Chansoo Lee, and Dávid Pál (NIPS 2016, pp. 2181–2189; `arXiv:1509.03600`, September 2015) already proved DNF-hardness for the weaker per-action/specialist regret Eq. (1) (Part A, which therefore did not remain open for 11 years), while leaving the unconditional $\Omega(K\sqrt{T\ln D})$ statistical range-factor lower bound (Part B) open for 11 years.

## Questions

1. **Exact Part B universal constant $C_0$ and boundary parameters (Theorem 1):**
   (a) Evaluate $1 - e^{-1}$, $\sqrt{2(e^{0.1}-1)}$, $\sqrt{24 \cdot 1.12}$, $C_0$, and the odd-length constant $\frac{4}{5} C_0$. Verify $C_0 > 0.0660$ and compute the ratio between the Specialist Hedge upper constant $1/\sqrt{2}$ and $C_0$.
   (b) For $K = 2, 3, 5, 10$ with $m = 100 K^2$ and $T_{\min} = \lceil 3 K \ln m \rceil$, compute $\alpha = (1 - 1/K)^K$, $\varepsilon$, $c_K = 4\varepsilon^2\alpha(1-\alpha)$, and $\ln(2m+2)/\ln m$. Verify $\alpha \in [\frac{1}{4}, e^{-1})$, $\varepsilon < \frac{1}{2}$, $c_K \le \frac{1}{4}$, and $\ln(2m+2)/\ln m < 1.12$.
2. **Exact centered availability covariance on $G_{2, 2}$ (Eq. 7):** For $K = 2$, $p = 1/2$, $\alpha = 1/4$, compute $\mathbb{P}[i \cup i' \subseteq A] = \alpha^2 p^{-d}$ and $\mathrm{Cov}(g_i(A), g_{i'}(A)) = \alpha^2(p^{-d} - 1)$ for all three overlap values $d = d(i, i') \in \{0, 1, 2\}$. Verify exact vanishing at $d = 0$.
3. **One-round rank-$1$ weight-matrix failure on $G_{2, 2}$ (Proposition 2):** Take $\eta = 1$ with uniform $w_1 \equiv \frac{1}{4}$, $A_1 = \{(1,0)\} \cup \{(2,0), (2,1)\}$, and stage-$2$ losses $(1, 0)$. Compute the $2 \times 2$ weight matrix $w_2$, its determinant $\det(w_2) = w_2(0,0)w_2(1,1) - w_2(0,1)w_2(1,0)$, and its log cross-ratio $\ln\frac{w_2(0,0)w_2(1,1)}{w_2(0,1)w_2(1,0)}$.
4. **Alternating linear-regret attack on $G_{2, 2}$ (Proposition 3):** For horizon $T = 100$ and independent stage-$2$ Specialist Hedge with optimal learning rate $\eta = \sqrt{8\ln 2 / T}$, compute $\eta$, the even-round probability $q_{\mathrm{even}} = \frac{1}{1 + e^{-\eta}}$, and the exact closed-form regrets $\mathrm{Regret}_{100}(01)$ and $\mathrm{Regret}_{100}(10)$.
5. **Treewidth-$2$ conjunction DAG $\widetilde{G}_n$ at $n = 5$ (Theorem 2):** Compute $|V|$, $|E|$, maximum path length $K$, total paths $D$, and awake path count per input $x \in \{0, 1\}^5$ on $\widetilde{G}_5$. For a $3$-term DNF with $\varepsilon = 0.08$, what asymmetry parameter $\beta = \varepsilon/8$ is used in Eq. (12)?
6. **Sharp $\Theta(\sqrt{K})$ separation in the Neu–Valko independent-sabotage regime (Proposition 4):** Consider $G_{10, 8}$ ($K = 10$, $m = 8$) over horizon $T = 2000$. Compute $|E|$, $D$, $\ln D$, the per-stage learning rate $\eta = \sqrt{8\ln m / T}$, the decoupled $O(|E|)$-time bound $\sqrt{\frac{1}{2} K T \ln D}$, the full $O(D)$-time Specialist Hedge bound $K\sqrt{\frac{1}{2} T \ln D}$, and their exact ratio.

## Worked answers

**1.**
- **(a)** $1 - e^{-1} \approx 0.63212056$, $\sqrt{2(e^{0.1}-1)} \approx 0.45863039 < 0.4587$, and $\sqrt{24 \cdot 1.12} = \sqrt{26.88} \approx 5.18459256$. Hence
  $$C_0 = \frac{0.63212056 \times (1 - 0.45863039)}{5.18459256} \approx 0.06600535 > 0.0660, \qquad \frac{4}{5} C_0 \approx 0.05280428 > 0.0528.$$
  The ratio between Specialist Hedge's upper constant $1/\sqrt{2} \approx 0.70710678$ and $C_0$ is $\approx 10.7129$.
- **(b)** Boundary parameter table at $m = 100 K^2$, $T_{\min} = \lceil 3 K \ln m \rceil$:
  - $K = 2, m = 400, T_{\min} = 36$: $\alpha = 0.250000$, $\varepsilon \approx 0.471069 < 0.5$, $c_K \approx 0.166430 \le 0.25$, $\ln(802)/\ln(400) \approx 1.116106 < 1.12$.
  - $K = 3, m = 900, T_{\min} = 62$: $\alpha \approx 0.296296$, $\varepsilon \approx 0.395243 < 0.5$, $c_K \approx 0.130288 \le 0.25$, $\ln(1802)/\ln(900) \approx 1.102061 < 1.12$.
  - $K = 5, m = 2500, T_{\min} = 118$: $\alpha = 0.327680$, $\varepsilon \approx 0.358678 < 0.5$, $c_K \approx 0.113369 \le 0.25$, $\ln(5002)/\ln(2500) \approx 1.088643 < 1.12$.
  - $K = 10, m = 10000, T_{\min} = 277$: $\alpha \approx 0.348678$, $\varepsilon \approx 0.337573 < 0.5$, $c_K \approx 0.103518 \le 0.25$, $\ln(20002)/\ln(10000) \approx 1.075268 < 1.12$.

**2.** For $K = 2, p = 1/2, \alpha = 1/4$ ($\alpha^2 = 1/16 = 0.0625$):
- $d = 0$: $\mathbb{P}[i \cup i' \subseteq A] = \frac{1}{16} = 0.0625$, $\mathrm{Cov}(g_i, g_{i'}) = \frac{1}{16}(1 - 1) = 0$ (exact cancellation).
- $d = 1$: $\mathbb{P}[i \cup i' \subseteq A] = \frac{1}{8} = 0.125$, $\mathrm{Cov}(g_i, g_{i'}) = \frac{1}{16}(2 - 1) = \frac{1}{16} = 0.0625$.
- $d = 2$ ($i = i'$): $\mathbb{P}[i \subseteq A] = \frac{1}{4} = 0.25$, $\mathrm{Var}(g_i) = \frac{1}{16}(4 - 1) = \frac{3}{16} = 0.1875 = \alpha(1-\alpha)$.

**3.** At $\eta = 1$, $e^{-1} \approx 0.36787944$, so:
$$w_2(0, 0) = \frac{1}{2}\frac{e^{-1}}{1+e^{-1}} \approx 0.13447071, \qquad w_2(0, 1) = \frac{1}{2}\frac{1}{1+e^{-1}} \approx 0.36552929, \qquad w_2(1, 0) = w_2(1, 1) = 0.25.$$
The determinant is $\det(w_2) = (0.13447071 - 0.36552929) \times 0.25 \approx -0.05776464 \ne 0$ (so $\operatorname{rank}(w_2) = 2$), and the log cross-ratio is $\ln\frac{w_2(0,0)w_2(1,1)}{w_2(0,1)w_2(1,0)} = \ln(e^{-1}) = -1 = -\eta$.

**4.** At $T = 100$: $\eta = \sqrt{8\ln 2 / 100} \approx 0.235482$, $q_{\mathrm{even}} = \frac{1}{1 + e^{-\eta}} \approx 0.558600$, giving exact regrets
$$\mathrm{Regret}_{100}(01) = \frac{1}{2}\cdot 50 = 25.0000 = \frac{T}{4}, \qquad \mathrm{Regret}_{100}(10) = 50 \cdot \frac{1}{1 + e^{-\eta}} \approx 27.9300 > \frac{T}{4}.$$

**5.** On $\widetilde{G}_5$: $|V| = 4(5) + 4 = 24$, $|E| = 6(5) + 4 = 34$, $K = 2(5) + 2 = 12$, $D = 2 \cdot 3^5 = 486$ total paths, and $2^{5+1} = 64$ awake paths on every $x \in \{0, 1\}^5$. For $\varepsilon = 0.08$, Eq. (12) sets $\beta = \varepsilon/8 = 0.01 \in (0, 1]$.

**6.** On $G_{10, 8}$ with $T = 2000$: $|E| = 10 \cdot 8 = 80$, $D = 8^{10} = 1{,}073{,}741{,}824$, $\ln D = 10 \ln 8 \approx 20.794415$, and $\eta = \sqrt{8\ln 8 / 2000} \approx 0.091202$. Decoupled stage-wise Specialist Hedge runs in $O(80)$ per round with regret bound $\sqrt{\frac{1}{2}\cdot 10 \cdot 2000 \cdot 20.794415} \approx 456.0089$, whereas full $O(10^9)$-time Specialist Hedge has bound $10\sqrt{\frac{1}{2}\cdot 2000 \cdot 20.794415} \approx 1442.0269$ — an exact $\sqrt{K} = \sqrt{10} \approx 3.162278$ separation.
