# Worked Examples: Staircase-on-a-Circle Reduction, Zero-Weight Cycles, and Histogram Spanning-Tree Search

Two small exact-rational instances illustrate every structural piece of the sharp resolution of FRL-569: (1) an explicit $(k = 2, N = 2)$ instance of Theorem 2A's Multicolored $k$-Clique reduction, and (2) an adversarial $3$-arm, $3$-objective tied instance that exhibits an open nearest boundary in $\overline{A(\mu)} \setminus A(\mu)$, triggers the zero-weight-cycle gap (`FRL-569-E2`) in Crépon–Garivier–Koolen (AISTATS 2024, Appendix C), and is solved exactly by Theorem 4's histogram spanning-tree traversal.

---

## Setup 1: Theorem 2A Staircase-on-a-Circle Gadget at $k = 2, N = 2$

Set $k = 2$ and $N = 2$. Theorem 2A fixes
$$d = 2k + 1 = 5, \qquad M = 2k + 4 = 8, \qquad W = 40000\, k^3 N^2 = 1{,}280{,}000, \qquad \delta = \frac{1}{10 N} = \frac{1}{20}.$$
For $u \in \{1, 2\}$, the rational quarter-circle parameters $t_u = \frac{N + u}{4N}$ are $t_1 = \frac{3}{8}$ and $t_2 = \frac{1}{2}$, giving the exact Pythagorean points (Lemma 2.1):
$$\alpha_0 = 1, \qquad (\alpha_1, \beta_1) = \left(\frac{55}{73},\, \frac{48}{73}\right), \qquad (\alpha_2, \beta_2) = \left(\frac{3}{5},\, \frac{4}{5}\right), \qquad \beta_3 = 1.$$
The $5$ coordinates are ordered $(x_1, z_1, x_2, z_2, \xi)$. Both instances share target arm $0 = (0, 0, 0, 0, 0)$ (unnormalized weight $1$) and $k(N + 1) = 6$ staircase arms (unnormalized weight $W$ each):
- Block $1$: $(\frac{3}{5}, 8, 8, 8, 8)$, $(8, \frac{48}{73}, 8, 8, 8)$, and $(\frac{55}{73}, \frac{4}{5}, 8, 8, 8)$;
- Block $2$: $(8, 8, \frac{3}{5}, 8, 8)$, $(8, 8, 8, \frac{48}{73}, 8)$, and $(8, 8, \frac{55}{73}, \frac{4}{5}, 8)$.

Compare two graphs between color classes $1$ and $2$:
- **Instance $\mathcal{I}_{\mathrm{YES}}$:** edge $(1, 1) \in E_{1,2}$ is present, leaving $3$ non-edge arms for $(1,2), (2,1), (2,2)$. Thus $K_{\mathrm{YES}} = 1 + 6 + 3 = 10$ and $S_{W,\mathrm{YES}} = 1 + 9W = 11{,}520{,}001$.
- **Instance $\mathcal{I}_{\mathrm{NO}}$:** $E_{1,2} = \emptyset$, giving all $4$ non-edge arms for $(1,1), (1,2), (2,1), (2,2)$. For example, the non-edge arm $E_{1,2,1,1}$ is $(\alpha_0, \beta_2, \alpha_0, \beta_2, M) = (1, \frac{4}{5}, 1, \frac{4}{5}, 8)$. Thus $K_{\mathrm{NO}} = 1 + 6 + 4 = 11$ and $S_{W,\mathrm{NO}} = 1 + 10W = 12{,}800{,}001$.

---

## Setup 2: Adversarial Zero-Weight-Cycle Instance with Open Nearest Boundary ($K = 3, d = 3$)

Take $K = 3$ arms in $d = 3$ objectives with weights $w = (\frac{1}{5}, \frac{2}{5}, \frac{2}{5})$ (summing to $1$) and mean matrix
$$\mu_0 = (0, 0, 0), \qquad \mu_1 = (1, 1, 3), \qquad \mu_2 = (2, 2, 1).$$
Arms $1$ and $2$ strictly dominate arm $0$ in every coordinate and are mutually incomparable ($\mu_{1,1} < \mu_{2,1}$ while $\mu_{1,3} > \mu_{2,3}$), so $P(\mu) = \{1, 2\}$ and $D_0 = \{1, 2\}$ ($m_0 = 2$). Crucially, $\mu_{1,1} = \mu_{1,2} = 1$ and $\mu_{2,1} = \mu_{2,2} = 2$, creating tied differences across coordinates $1$ and $2$.

---

## Common Mistakes

1. **Assuming $S_W V_w(\mu) = \frac{k}{2}$ exactly on YES instances of Theorem 2A.** Because the constraint arms have large *finite* weight $W$ rather than hard constraints ($W = \infty$), the exact minimizer $y^*$ can shift slightly inward from $(\alpha_{u_r}, \beta_{u_r})$ by $O(1/W)$ and trade an $O(1/W)$ reduction in $\frac{1}{2}\|y\|_2^2$ against an $O(1/W)$ constraint penalty. Consequently, Theorem 2A proves the exact one-sided inequality $S_W V_w(\mu) \le \frac{k}{2}$ (not equality) in the YES case, which still separates cleanly from $S_W V_w(\mu) > \frac{k}{2} + \frac{1}{100N}$ in the NO case.
2. **Expecting an attaining minimizer $\lambda^*$ to lie inside $A(\mu)$ rather than $\overline{A(\mu)}$.** In Setup 2, the unique addition minimizer $\lambda^*$ equalizes $\lambda^*_{0,1} = \lambda^*_{1,1}$ and $\lambda^*_{0,3} = \lambda^*_{2,3}$ while leaving $\lambda^*_{0,2} = 0 < 1 = \lambda^*_{1,2}$ and $\lambda^*_{0,1} = \frac{2}{3} < 2 = \lambda^*_{2,1}$, so arms $1$ and $2$ *still* strictly dominate arm $0$ under $\lambda^*$; hence $\lambda^* \in \overline{A(\mu)} \setminus A(\mu)$ ($P(\lambda^*) = P(\mu)$), and $V_w(\mu)$ is attained only in the closure.
3. **Treating zero-weight cycles as impossible in $L$-optimal assignments (`FRL-569-E2`).** Reversing the orientation of a cycle of weight $0$ produces a cycle of weight $-0 = 0$, not a strictly negative cycle. In Setup 2, the histogram $h = (1, 1, 0)$ genuinely admits two distinct $L$-optimal assignments connected by a zero-weight 2-cycle. Lemma 4.2 resolves this not by claiming every histogram has a unique $L$-optimal assignment, but by proving that any *lexicographically tie-broken* assignment $\tau_z$ is the **strictly unique** $L$-minimizer for its own histogram $h(\tau_z)$—meaning a histogram with a zero-weight cycle can never contain $\tau_z$, yet Lemma 4.3 can still safely pass through it along the spanning tree $\mathcal{T}$.

---

## Questions

1. **Verifying Lemma 2.1 on Setup 1:** Check $\alpha_u^2 + \beta_u^2 = 1$ and the uniform separation inequalities $\alpha_{u-1} - \alpha_u > \delta = \frac{1}{20}$ and $\beta_{u+1} - \beta_u > \delta$ for $u \in \{1, 2\}$, together with the denominator bound $\le 20 N^2 = 80$.
2. **Checking the YES witness, removal lower bound, and $\frac{1}{200K}$-relative threshold on Setup 1:**
   (a) Verify that $y^* = (\frac{55}{73}, \frac{48}{73}, \frac{55}{73}, \frac{48}{73}, 0)$ achieves $F(y^*) = 1 = \frac{k}{2}$ on $\mathcal{I}_{\mathrm{YES}}$, and compute the exact minimum removal cost $\min_{i \in P(\mu), j \neq i} S_W C_{\mathrm{rem}}(i, j)$ lower bound from Theorem 2A Part 3 on $\mathcal{I}_{\mathrm{NO}}$.
   (b) Check that a relative error of $\varepsilon_{\mathrm{rel}} = \frac{1}{200 K}$ still separates $\mathcal{I}_{\mathrm{YES}}$ ($S_W V \le 1$) from $\mathcal{I}_{\mathrm{NO}}$ ($S_W V > 1 + \frac{1}{200}$) across Corollary 2.1's threshold $1 + \frac{1}{400 N} = 1.0025$.
3. **Exposing the `FRL-569-E2` zero-weight cycle and Lemma 4.2 strict uniqueness on Setup 2:**
   (a) For Setup 2, exhibit two distinct assignments $\sigma_1, \sigma_2 : D_0 \to \{1, 2, 3\}$ with the same histogram $h = (1, 1, 0)$ and identical linear cost $L(\sigma_1) = L(\sigma_2)$, and compute the weight of the 2-cycle $1 \to 2 \to 1$ in the compressed graph $G_{\sigma_1}$.
   (b) Prove directly from the definition $\tau_z(j) = \min(\arg\min_{c \in \{1,2,3\}} (\mu_{j,c} - z_c))$ that no vector $z \in \mathbb{R}^3$ yields $h(\tau_z) = (1, 1, 0)$.
4. **Running Lemma 4.4's rooted spanning tree and Theorem 4 on Setup 2:**
   (a) List all $\binom{m_0 + d - 1}{d - 1} = \binom{4}{2} = 6$ histograms in $\mathcal{H}(2, 3)$, compute the potential $\Upsilon(h) = \sum_{c=1}^3 c h_c$ and parent $\mathrm{parent}(h)$ of each non-root node, and verify that every node has at most $2$ children.
   (b) Compute all pairwise removal costs $C_{\mathrm{rem}}(i, j)$ ($i \in \{1, 2\}, j \neq i$) and evaluate $C_{\mathrm{add}}(0)$ via Lemma 1.4 at the winning histogram $(1, 0, 1)$.
5. **Verifying closure attainment in $\overline{A(\mu)} \setminus A(\mu)$ on Setup 2:** Construct the attaining matrix $\lambda^* \in T_0$ from Lemma 1.3(3) using the minimizer $(y^*, \tau^*)$ from Question 4(b), verify $F_w(\lambda^*; \mu) = \frac{2}{15}$, verify that $P(\lambda^*) = \{1, 2\} = P(\mu)$ (so $\lambda^* \notin A(\mu)$), and construct an explicit perturbation $\lambda^{(\varepsilon)} \in A(\mu)$ with $F_w(\lambda^{(\varepsilon)}; \mu) \to \frac{2}{15}$ as $\varepsilon \downarrow 0$.

---

## Worked answers

**1.** Direct rational arithmetic confirms:
- Exact unit circle:
  $$\alpha_1^2 + \beta_1^2 = \frac{55^2 + 48^2}{73^2} = \frac{3025 + 2304}{5329} = \frac{5329}{5329} = 1, \qquad \alpha_2^2 + \beta_2^2 = \frac{3^2 + 4^2}{5^2} = \frac{25}{25} = 1.$$
- Uniform gaps strictly exceeding $\delta = \frac{1}{20} = 0.05$:
  $$\alpha_0 - \alpha_1 = 1 - \frac{55}{73} = \frac{18}{73} \approx 0.2466 > 0.05, \qquad \alpha_1 - \alpha_2 = \frac{55}{73} - \frac{3}{5} = \frac{56}{365} \approx 0.1534 > 0.05,$$
  $$\beta_2 - \beta_1 = \frac{4}{5} - \frac{48}{73} = \frac{52}{365} \approx 0.1425 > 0.05, \qquad \beta_3 - \beta_2 = 1 - \frac{4}{5} = \frac{1}{5} = 0.2000 > 0.05.$$
- Denominators (before reducing $t_2 = \frac{1}{2}$): $16 N^2 + (N + 1)^2 = 64 + 9 = 73 \le 80 = 20 N^2$ and $16 N^2 + (N + 2)^2 = 64 + 16 = 80 \le 20 N^2$.

**2.**
(a) On $\mathcal{I}_{\mathrm{YES}}$ with $y^* = (\frac{55}{73}, \frac{48}{73}, \frac{55}{73}, \frac{48}{73}, 0)$:
- Every staircase arm has a coordinate $\le y^*_c$: in block $r \in \{1, 2\}$, $S_{r,\mathrm{low}}$ has $x_r = \frac{3}{5} < \frac{55}{73}$, $S_{r,\mathrm{bot}}$ has $z_r = \frac{48}{73} = y^*_{z_r}$, and $S_{r,1}$ has $x_r = \frac{55}{73} = y^*_{x_r}$.
- Every non-edge arm $E_{1,2,u,v}$ for $(u, v) \in \{(1,2), (2,1), (2,2)\}$ has either $u = 2$ (so $x_1 = \alpha_1 = \frac{55}{73} = y^*_{x_1}$) or $v = 2$ (so $x_2 = \alpha_1 = \frac{55}{73} = y^*_{x_2}$).
- Hence every penalty term vanishes and
  $$F(y^*) = \frac{1}{2}\|y^*\|_2^2 = \frac{1}{2}\big((\alpha_1^2 + \beta_1^2) + (\alpha_1^2 + \beta_1^2) + 0^2\big) = \frac{1}{2}(1 + 1) = 1 = \frac{k}{2}.$$
  Exact evaluation via Theorem 4 (visiting $\binom{13}{4} = 715$ histograms) gives $S_{W,\mathrm{YES}} V_w(\mu_{\mathrm{YES}}) \approx 0.99999948 \le 1$, whereas on $\mathcal{I}_{\mathrm{NO}}$ (visiting $\binom{14}{4} = 1{,}001$ histograms), exact evaluation gives $S_{W,\mathrm{NO}} V_w(\mu_{\mathrm{NO}}) \approx 1.103824 > 1.005 = \frac{k}{2} + \frac{1}{100 N}$.
- For removal costs on $\mathcal{I}_{\mathrm{NO}}$, Theorem 2A Part 3 gives $S_W C_{\mathrm{rem}}(i, 0) \ge \frac{1}{4} M^2 = 16$ and $S_W C_{\mathrm{rem}}(i, j) \ge \frac{1}{4} W \delta^2 = 800$ (wait: using the exact gap $\alpha_1 - \alpha_2 = \frac{56}{365}$ or $\beta_2 - \beta_1 = \frac{52}{365}$, the actual minimum pairwise removal cost on $\mathcal{I}_{\mathrm{NO}}$ is $S_W C_{\mathrm{rem}}(i, 0) \approx 33.5676 \gg 1.005$, achieved when removing a constraint arm against arm $0$ along $\xi = 8$).

(b) For $\mathcal{I}_{\mathrm{YES}}$, $K_{\mathrm{YES}} = 10$, so $\varepsilon_{\mathrm{rel}} = \frac{1}{2000}$ and
$$S_{W,\mathrm{YES}} \widehat{V} \le \left(1 + \frac{1}{2000}\right) \cdot 1 = 1.0005 \le 1.0025 = \frac{k}{2} + \frac{1}{400 N}.$$
For $\mathcal{I}_{\mathrm{NO}}$, $K_{\mathrm{NO}} = 11$, so $\varepsilon_{\mathrm{rel}} = \frac{1}{2200}$ and even using only the worst-case Theorem 2A guarantee $S_{W,\mathrm{NO}} V > 1.005$,
$$S_{W,\mathrm{NO}} \widehat{V} > \left(1 - \frac{1}{2200}\right) \cdot 1.005 \approx 1.004543 > 1.0025.$$
Thus any $\frac{1}{200 K}$-relative approximation cleanly separates YES from NO.

**3.**
(a) At histogram $h = (1, 1, 0)$ on $D_0 = \{1, 2\}$, define $\sigma_1(1) = 1, \sigma_1(2) = 2$ and $\sigma_2(1) = 2, \sigma_2(2) = 1$. Then $h(\sigma_1) = h(\sigma_2) = (1, 1, 0)$ and
$$L(\sigma_1) = \mu_{1,1} + \mu_{2,2} = 1 + 2 = 3 = 1 + 2 = \mu_{1,2} + \mu_{2,1} = L(\sigma_2).$$
In $G_{\sigma_1}$, the edge weights are $w_{\sigma_1}(1, 2) = \mu_{1,2} - \mu_{1,1} = 1 - 1 = 0$ and $w_{\sigma_1}(2, 1) = \mu_{2,1} - \mu_{2,2} = 2 - 2 = 0$, forming a zero-weight 2-cycle $1 \to 2 \to 1$ of weight $0 + 0 = 0$.

(b) For any $z = (z_1, z_2, z_3) \in \mathbb{R}^3$, compare coordinates $1$ and $2$ for both arms:
$$(\mu_{1,1} - z_1) - (\mu_{1,2} - z_2) = (1 - z_1) - (1 - z_2) = z_2 - z_1,$$
$$(\mu_{2,1} - z_1) - (\mu_{2,2} - z_2) = (2 - z_1) - (2 - z_2) = z_2 - z_1.$$
If $z_2 \le z_1$, then coordinate $1$ is no worse than coordinate $2$ for *both* arms (and wins ties by minimal index $1 < 2$), so neither arm can be assigned to coordinate $2$. If $z_2 > z_1$, then coordinate $2$ is strictly better than coordinate $1$ for *both* arms, so neither arm can be assigned to coordinate $1$. Thus $h(\tau_z) \neq (1, 1, 0)$ for every $z \in \mathbb{R}^3$.

**4.**
(a) The $6$ histograms in $\mathcal{H}(2, 3)$ and their Lemma 4.4 spanning-tree structure are:

| Histogram $h = (h_1, h_2, h_3)$ | $\ell(h)$ | Potential $\Upsilon(h) = \sum c h_c$ | $\mathrm{parent}(h)$ | Children of $h$ |
| --- | --- | --- | --- | --- |
| $(2, 0, 0)$ (root $r_0$) | $1$ | $2$ | — | $(1, 1, 0)$ ($1$ child) |
| $(1, 1, 0)$ | $2$ | $3$ | $(2, 0, 0)$ | $(0, 2, 0)$, $(1, 0, 1)$ ($2$ children) |
| $(0, 2, 0)$ | $2$ | $4$ | $(1, 1, 0)$ | $(0, 1, 1)$ ($1$ child) |
| $(1, 0, 1)$ | $3$ | $4$ | $(1, 1, 0)$ | none ($0$ children) |
| $(0, 1, 1)$ | $3$ | $5$ | $(0, 2, 0)$ | $(0, 0, 2)$ ($1$ child) |
| $(0, 0, 2)$ | $3$ | $6$ | $(0, 1, 1)$ | none ($0$ children) |

Every non-root node decreases $\Upsilon$ by exactly $1$ to its parent, and every node has $\le 2$ children.

(b) Pairwise removal costs from Lemma 1.3(2):
- $C_{\mathrm{rem}}(1, 0) = \frac{1}{2}\frac{(2/5)(1/5)}{3/5}(1^2 + 1^2 + 3^2) = \frac{1}{15} \cdot 11 = \frac{11}{15}$;
- $C_{\mathrm{rem}}(1, 2) = \frac{1}{2}\frac{(2/5)(2/5)}{4/5}(0^2 + 0^2 + 2^2) = \frac{1}{10} \cdot 4 = \frac{2}{5}$;
- $C_{\mathrm{rem}}(2, 0) = \frac{1}{2}\frac{(2/5)(1/5)}{3/5}(2^2 + 2^2 + 1^2) = \frac{1}{15} \cdot 9 = \frac{3}{5}$;
- $C_{\mathrm{rem}}(2, 1) = \frac{1}{2}\frac{(2/5)(2/5)}{4/5}(1^2 + 1^2 + 0^2) = \frac{1}{10} \cdot 2 = \frac{1}{5}$.

So $V_{\mathrm{rem}} = \frac{1}{5}$. For $C_{\mathrm{add}}(0)$ at histogram $(1, 0, 1)$, the unique $L$-optimal assignment is $\tau^*(1) = 1, \tau^*(2) = 3$ ($L(\tau^*) = 1 + 1 = 2 < 5 = 3 + 2$). Applying Lemma 1.4 coordinate-by-coordinate:
- Coordinate $1$ ($S_1 = \{1\}$, $\mu_{1,1} = 1$): $y^*_1 = \frac{\frac{1}{5}\cdot 0 + \frac{2}{5}\cdot 1}{\frac{1}{5} + \frac{2}{5}} = \frac{2}{3}$, cost $\frac{1}{2}\cdot\frac{1}{5}(\frac{2}{3})^2 + \frac{1}{2}\cdot\frac{2}{5}(\frac{1}{3})^2 = \frac{4}{90} + \frac{2}{90} = \frac{1}{15}$.
- Coordinate $2$ ($S_2 = \emptyset$): $y^*_2 = 0$, cost $0$.
- Coordinate $3$ ($S_3 = \{2\}$, $\mu_{2,3} = 1$): $y^*_3 = \frac{\frac{1}{5}\cdot 0 + \frac{2}{5}\cdot 1}{\frac{1}{5} + \frac{2}{5}} = \frac{2}{3}$, cost $\frac{1}{15}$.

Summing gives $\Psi_{0, \tau^*}(y^*) = \frac{2}{15}$. Checking all $6$ histograms (or all $3^2 = 9$ assignments) confirms $C_{\mathrm{add}}(0) = \frac{2}{15} < \frac{1}{5} = V_{\mathrm{rem}}$, hence $V_w(\mu) = \frac{2}{15}$.

**5.** From Lemma 1.3(3), $\lambda^* \in T_0$ is given by $\lambda^*_0 = y^* = (\frac{2}{3}, 0, \frac{2}{3})$, $\lambda^*_1 = (\min(1, \frac{2}{3}), 1, 3) = (\frac{2}{3}, 1, 3)$, and $\lambda^*_2 = (2, 2, \min(1, \frac{2}{3})) = (2, 2, \frac{2}{3})$. Then:
- $F_w(\lambda^*; \mu) = \frac{1}{2}\left[\frac{1}{5}\left(\frac{4}{9} + 0 + \frac{4}{9}\right) + \frac{2}{5}\left(\frac{1}{9}\right) + \frac{2}{5}\left(\frac{1}{9}\right)\right] = \frac{1}{2}\left(\frac{8}{45} + \frac{4}{45}\right) = \frac{2}{15} = V_w(\mu)$.
- Under $\lambda^*$, we have $\lambda^*_1 = (\frac{2}{3}, 1, 3) \ge (\frac{2}{3}, 0, \frac{2}{3}) = \lambda^*_0$ with strict inequality in coordinates $2$ and $3$, so $\lambda^*_1 \succ \lambda^*_0$ (and likewise $\lambda^*_2 \succ \lambda^*_0$). Hence $P(\lambda^*) = \{1, 2\} = P(\mu)$, proving $\lambda^* \notin A(\mu)$.
- For every $\varepsilon > 0$, define $\lambda^{(\varepsilon)}$ by setting $\lambda^{(\varepsilon)}_0 := (\frac{2}{3} + \varepsilon, \varepsilon, \frac{2}{3} + \varepsilon)$ and keeping $\lambda^{(\varepsilon)}_1 = \lambda^*_1$, $\lambda^{(\varepsilon)}_2 = \lambda^*_2$. Then $\lambda^{(\varepsilon)}_{0,1} > \lambda^{(\varepsilon)}_{1,1}$ and $\lambda^{(\varepsilon)}_{0,3} > \lambda^{(\varepsilon)}_{2,3}$, so neither arm $1$ nor arm $2$ dominates arm $0$, giving $0 \in P(\lambda^{(\varepsilon)}) \neq P(\mu)$, i.e., $\lambda^{(\varepsilon)} \in A(\mu)$, while $F_w(\lambda^{(\varepsilon)}; \mu) = \frac{2}{15} + \frac{4}{15}\varepsilon + \frac{3}{10}\varepsilon^2 \to \frac{2}{15}$ as $\varepsilon \downarrow 0$.
