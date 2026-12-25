# Worked Examples: Benign vs. Harmful Sample Replay in Continual Linear Regression

To make the geometry of Theorems 1–8 transparent in concrete arithmetic, we trace the three gaps of Proposition 3.6 against the exact active principal-angle spread condition $\theta_{\max} - \theta_{\min} \le \frac{\pi}{4}$ (Theorem 1), the constructive rank-1 harmful witness and variance–forgetting decomposition (Proposition 1.2 & Theorem 1), the globally optimal rank-$m$ coreset (Theorem 2), the explicit pointwise counterexample to Proposition 3.6 (Theorem 3A), the Haar-random parabola and Gaussian Claim C.3 exact constant (Theorems 4A & 4B), and the chained $T = 3, d = 4$ no-pairwise-threshold construction (Theorem 6).

*Human technical review is pending; no priority claim is made.*

### Reference Definitions

For $T = 2$, $H = P_2(V_1)$ has dimension $k = r + d_{01}$, active operator $A_0 = (P_2 P_1 P_2)|_H$ with eigenvalues $\lambda_i = \cos^2\theta_i$ ($0 < \theta_1 \le \dots \le \theta_r < \theta_{r+1} = \dots = \theta_k = \frac{\pi}{2}$), and per-mode forgetting $f(x) = x(1 - x) = \frac{1}{4}\sin^2(2\theta)$. For rank-1 replay $u \in \mathbb{S}(H)$, $\Delta\bar{F}(u) = \mathrm{Var}_u(\Lambda) - \mathbb{E}_u[f(\Lambda)]$. For $T \ge 3$, $\Delta_t\bar{F}_T(U) = \mathrm{tr}(\Pi_U C_t \Pi_U D_t) - \mathrm{tr}(\Pi_U(C_t D_t + D_t C_t))$.

## Common Mistakes

1. **Treating $\|P_2 P_1\|_{\mathrm{op}} \le \frac{\sqrt{2}}{2}$ as necessary (ignoring the 3 gaps of Proposition 3.6):** Whenever $k_1 + k_2 < d$, the shared null space $M_{11} = V_1^\perp \cap V_2^\perp \neq \{0\}$ forces $\|P_2 P_1\|_{\mathrm{op}} = 1$ even for orthogonal tasks; and even after projecting out $M_{11}$, whenever $d_{01} = \dim(V_1 \cap V_2^\perp) = 0$, both all-small-angle pairs ($\theta_k \le \frac{\pi}{4}$) and tight straddling pairs ($\theta_1 < \frac{\pi}{4} < \theta_k$ with $\theta_k - \theta_1 \le \frac{\pi}{4}$) are universally benign despite $\|(P_2 P_1)|_{V_1+V_2}\|_{\mathrm{op}} > \frac{\sqrt{2}}{2}$ (Theorem 1 & Corollary 1.3).
2. **Assuming Proposition 3.6 guarantees benign replay for a fixed target $w^\star$:** Proposition 3.6 only controls the *isotropic expectation* $w^\star \sim \mathcal{N}(0, I_d)$. Whenever $r \ge 2$ and two nontrivial principal angles differ (even with $\theta_1 = 60^\circ, \theta_2 = 70^\circ$ and $\|P_2 P_1\|_{\mathrm{op}} = 0.5 < \frac{\sqrt{2}}{2}$), a rank-1 replay vector mixing the two eigenspaces creates a strictly negative eigenvalue in $M - Q_S M Q_S$, strictly increasing $F(\tilde{w}_2; w^\star)$ for a specific $w^\star$ (Theorem 3A).
3. **Selecting raw eigenvectors without checking whether they maximize $f(\lambda_i) = \lambda_i(1-\lambda_i)$ vs. $\lambda_i$:** At $T = 2$, the globally optimal rank-$m$ coreset (Theorem 2) selects the $m$ principal angles closest to $\frac{\pi}{4}$ (largest $\sin^2(2\theta_i)$), NOT the largest eigenvalues $\lambda_i = \cos^2\theta_i$ (which correspond to small angles near $0$ that suffer almost no forgetting) and NOT the smallest eigenvalues $\lambda_i = 0$ (in $M_{01}$, which also suffer zero forgetting).
4. **Assuming pairwise near-orthogonality $\|P_s P_t\|_{\mathrm{op}} \le \varepsilon$ implies benign replay for $T \ge 3$:** At $T = 2$, $C_2 = I_H - A_0$ and $D_2 = A_0$ always commute; at $T \ge 3$ with $d \ge T + 1$, $C_T$ and $D_T$ fail to commute, allowing the anticommutator $C_T D_T + D_T C_T$ to acquire a negative eigenvalue even when every pair of tasks satisfies $\|P_s P_t\|_{\mathrm{op}} \le \varepsilon(1 + \varepsilon)$ for arbitrarily small $\varepsilon > 0$ (Theorem 6).
5. **Omitting the kernel hypothesis $\ker(\bar{M}_{<T}) \supseteq M_{\le T}$ for Algorithm A vs. Algorithm B:** Algorithm A ($C_T$-spectral coreset) guarantees pointwise benignness for every $w^\star$ whenever $P_T \bar{M}_{<T} P_T$ is block-diagonal on $H_T \oplus M_{\le T}$ (automatic for $F_{S'}$, $F_S$, and $I_d$), whereas an artificial PSD metric coupling $H_T$ and $M_{\le T}$ can break pointwise monotonicity. By contrast, causal online Algorithm B achieves $\tilde{\Sigma}_t \preceq \Sigma_t$ on all of $\mathbb{R}^d$, guaranteeing $\bar{F}_T(\tilde{w}_T^{(B)}) \le \bar{F}_T(w_T)$ for *every* PSD $\bar{M}_{<T}$ without any kernel condition (Theorem 8).

## Questions

1. **Testing the $\frac{\pi}{4}$ spread boundary vs. Proposition 3.6 (Theorem 1):** For each two-angle active spectrum below, compute $\lambda_1, \lambda_2$, $f(\lambda_1), f(\lambda_2)$, $\|(P_2 P_1)|_{V_1+V_2}\|_{\mathrm{op}} = \cos\theta_1$, the angle spread $\theta_2 - \theta_1$, and $\delta_1 = \frac{1}{4} - f(\lambda_1) - f(\lambda_2)$, and decide whether replay is universally benign:
   - (a) Tight straddling ($d_{01} = 0$): $(\theta_1, \theta_2) = (\frac{\pi}{6}, \frac{\pi}{3})$.
   - (b) All-small-angle ($d_{01} = 0$): $(\theta_1, \theta_2) = (0.1, 0.2)$ rad.
   - (c) Wide straddling ($d_{01} = 0$): $(\theta_1, \theta_2) = (\frac{\pi}{12}, \frac{5\pi}{12})$.
   - (d) Nonempty $M_{01}$ ($d_{01} = 1$): $(\theta_1, \theta_2) = (\frac{\pi}{6}, \frac{\pi}{2})$.
2. **Constructive rank-1 harmful witness & variance–forgetting tradeoff (Proposition 1.2 & Theorem 1):** For case 1(c), $(\theta_1, \theta_2) = (\frac{\pi}{12}, \frac{5\pi}{12})$, compute the optimal weight $t^\star = \frac{\lambda_1 - 1/2}{\lambda_1 - \lambda_2}$, the unit witness $u^\star = \sqrt{t^\star}\, q_1 + \sqrt{1 - t^\star}\, q_2$, and verify $\mathrm{Var}_{u^\star}(\Lambda) - \mathbb{E}_{u^\star}[f(\Lambda)] = \delta_1 = \frac{1}{8} > 0$.
3. **Globally optimal rank-$2$ coreset (Theorem 2):** Consider $k = 4$ active angles $(\frac{\pi}{12}, \frac{\pi}{6}, \frac{\pi}{3}, \frac{\pi}{2})$ with budget $m = 2$. Compute baseline forgetting $\bar{F}(P_1, P_2)$, identify the globally optimal coreset $I^\star$, and compute the resulting minimum forgetting $\bar{F}(P_1, \tilde{P}_2(R^\star))$.
4. **Pointwise counterexample to Proposition 3.6 (Theorem 3A):** Let $d = 4$, $k_1 = k_2 = 2$, $d_{01} = 0$, $\theta_1 = 60^\circ$, $\theta_2 = 70^\circ$ (so $\|P_2 P_1\|_{\mathrm{op}} = 0.5 < \frac{\sqrt{2}}{2}$). With $M = I_2 - A_0 = \mathrm{diag}(\sin^2 60^\circ, \sin^2 70^\circ)$, $u = \frac{1}{\sqrt{2}}(1, 1)^\top$, $Q_S = I_2 - u u^\top$, and $y = 0.05 u + \frac{1}{\sqrt{2}}(1, -1)^\top$, compute $F(w_2; w^\star) = y^\top M y$ and $F(\tilde{w}_2; w^\star) = y^\top Q_S M Q_S y$.
5. **Haar-random parabola and Gaussian Claim C.3 exact constant (Theorems 4A & 4B):**
   - (a) For a $k = 4$ spike spectrum $(\lambda_1, \lambda_2, \lambda_3, \lambda_4) = (\cos^2(\frac{\pi}{12}), 0, 0, 0)$, compute $\bar{F}$, $V_\lambda$, and $\mathbb{E}_{U \sim \mathrm{Haar}}[\Delta\bar{F}(U)]$ for $m = 1, 2, 3, 4$.
   - (b) For the $k = 2$ Gaussian spike with $\epsilon = \frac{1}{\sqrt{63}}$ (Mahdaviyeh et al., Claim C.3), compute the exact ratio $\frac{\mathbb{E}_{\mathrm{Gauss}, m=1}[\bar{F}(\tilde{w}_2)]}{\bar{F}(w_2)} = \frac{1}{2\epsilon}$.
6. **Chained $T = 3, d = 4$ counterexample to pairwise thresholds (Theorem 6):** Set $T = 3, d = 4, \varepsilon = 0.05$ in Theorem 6's construction. Compute $|b_1^\top b_2|$, $\alpha_3 = \varepsilon^2 (b_1^\top b_2)^2$, $\delta = \frac{\varepsilon^2}{4}$, the exact forgetting increase $\Delta_3 \bar{F}_3(u)$, and compare with the asymptotic prediction $\frac{\varepsilon^8}{16}(1 + \sqrt{2}\varepsilon)$.

## Worked answers

**1.** Evaluating $\lambda_i = \cos^2\theta_i$, $f(\lambda_i) = \lambda_i(1 - \lambda_i)$, and $\delta_1 = \frac{1}{4} - f(\lambda_1) - f(\lambda_2)$:
- **(a) $(\frac{\pi}{6}, \frac{\pi}{3})$:** $\lambda_1 = 0.75$, $\lambda_2 = 0.25$, $f(\lambda_1) = f(\lambda_2) = 0.1875$, $\cos\theta_1 = \frac{\sqrt{3}}{2} \approx 0.866025 > \frac{\sqrt{2}}{2}$, spread $= 30^\circ \le 45^\circ$, $\delta_1 = 0.25 - 0.375 = -0.125 < 0$. **Universally benign** (Gap 3 of Proposition 3.6).
- **(b) $(0.1, 0.2)$ rad:** $\lambda_1 \approx 0.990033$, $\lambda_2 \approx 0.960530$ (both $> \frac{1}{2}$, so $q = 0$), $\cos\theta_1 \approx 0.995004$, spread $= 0.1\text{ rad} \approx 5.73^\circ \le 45^\circ$. **Universally benign** (Gap 2 of Proposition 3.6; note $\delta_1$ applies only when $\lambda_k < \frac{1}{2} < \lambda_1$).
- **(c) $(\frac{\pi}{12}, \frac{5\pi}{12})$:** $\lambda_1 = \frac{2+\sqrt{3}}{4} \approx 0.933013$, $\lambda_2 = \frac{2-\sqrt{3}}{4} \approx 0.066987$, $f(\lambda_1) = f(\lambda_2) = \frac{1}{16} = 0.0625$, spread $= 60^\circ > 45^\circ$, $\delta_1 = 0.25 - 0.125 = +0.125 > 0$. **Strictly harmful** rank-1 replay exists.
- **(d) $(\frac{\pi}{6}, \frac{\pi}{2})$ ($d_{01} = 1$):** $\lambda_1 = 0.75$, $\lambda_2 = 0$, $f(\lambda_1) = 0.1875$, $f(\lambda_2) = 0$, spread $= 60^\circ > 45^\circ$, $\delta_1 = 0.25 - 0.1875 = +0.0625 > 0$. **Strictly harmful** rank-1 replay exists (illustrating Corollary 1.3: when $d_{01} \ge 1$, $\theta_1 < \frac{\pi}{4}$ always violates $\theta_{\max} - \theta_{\min} \le \frac{\pi}{4}$).

**2.** For $(\theta_1, \theta_2) = (\frac{\pi}{12}, \frac{5\pi}{12})$:
- $\lambda_1 = \frac{2+\sqrt{3}}{4} \approx 0.933013$, $\lambda_2 = \frac{2-\sqrt{3}}{4} \approx 0.066987$, so $\lambda_1 + \lambda_2 = 1$ and $t^\star = \frac{\lambda_1 - 1/2}{\lambda_1 - \lambda_2} = \frac{1}{2}$.
- Hence $u^\star = \frac{1}{\sqrt{2}}(q_1 + q_2)$ gives $\Lambda \in \{\lambda_1, \lambda_2\}$ with equal probabilities $\frac{1}{2}, \frac{1}{2}$.
- $\mathbb{E}[\Lambda] = 0.5$, $\mathrm{Var}(\Lambda) = \frac{(\lambda_1 - \lambda_2)^2}{4} = \frac{3}{16} = 0.1875$, and $\mathbb{E}[f(\Lambda)] = \frac{1}{16} = 0.0625$.
- Therefore $\Delta\bar{F}(u^\star) = \mathrm{Var}(\Lambda) - \mathbb{E}[f(\Lambda)] = 0.1875 - 0.0625 = 0.125 = \frac{1}{8} = \delta_1 > 0$.

**3.** For $(\frac{\pi}{12}, \frac{\pi}{6}, \frac{\pi}{3}, \frac{\pi}{2})$:
- $f(\lambda) = (0.0625,\; 0.1875,\; 0.1875,\; 0)$, so baseline forgetting is $\bar{F}(P_1, P_2) = 0.0625 + 0.1875 + 0.1875 + 0 = 0.4375 = \frac{7}{16}$.
- The two largest values of $f(\lambda_i)$ are indices $I^\star = \{2, 3\}$ (angles $\frac{\pi}{6}$ and $\frac{\pi}{3}$, closest to $\frac{\pi}{4}$), giving $\Delta\bar{F}(R^\star) = -(0.1875 + 0.1875) = -0.375 = -\frac{3}{8}$ and minimum forgetting $\bar{F}(P_1, \tilde{P}_2(R^\star)) = 0.4375 - 0.375 = 0.0625 = \frac{1}{16}$.

**4.** With $\theta_1 = 60^\circ, \theta_2 = 70^\circ$:
- $M = \mathrm{diag}(\sin^2 60^\circ, \sin^2 70^\circ) \approx \mathrm{diag}(0.750000,\; 0.883022)$, while $\|P_2 P_1\|_{\mathrm{op}} = \cos 60^\circ = 0.5 < \frac{\sqrt{2}}{2}$.
- For $u = \frac{1}{\sqrt{2}}(1, 1)^\top$ and $y = 0.05 u + \frac{1}{\sqrt{2}}(1, -1)^\top$, we have $Q_S y = \frac{1}{\sqrt{2}}(1, -1)^\top$.
- Direct evaluation yields $F(w_2; w^\star) = y^\top M y \approx 0.811901$, whereas $F(\tilde{w}_2; w^\star) = (Q_S y)^\top M (Q_S y) = \frac{0.750000 + 0.883022}{2} \approx 0.816511 > 0.811901$ ($\Delta F \approx +0.004610 > 0$).

**5.**
- **(a)** With $\lambda = (\frac{2+\sqrt{3}}{4}, 0, 0, 0)$ ($k = 4$): $\bar{\lambda} \approx 0.233253$, $\bar{F} = 0.062500$, and $V_\lambda = \frac{3}{16}\lambda_1^2 \approx 0.163221$. Plugging into $\mathbb{E}_{\mathrm{Haar}}[\Delta\bar{F}(U)] = m[\frac{4(4-m)}{18} V_\lambda - \frac{1}{4}\bar{F}]$ gives the concave parabola:
  - $m = 1$: $+0.093189$ (harmful),
  - $m = 2$: $+0.113835$ (peak harm),
  - $m = 3$: $+0.061939$ (still harmful one sample short of full recovery!),
  - $m = 4$: $-0.062500 = -\bar{F}$ (full recovery).
- **(b)** At $\epsilon = \frac{1}{\sqrt{63}} \approx 0.125988$, Theorem 4B(1) yields the exact ratio $\frac{1}{2\epsilon} = \frac{\sqrt{63}}{2} \approx 3.968627$ (sharpening Mahdaviyeh et al.'s Claim C.3 lower bound of $1.4$).

**6.** At $T = 3, d = 4, \varepsilon = 0.05$:
- $|b_1^\top b_2| = \varepsilon\sqrt{1 - \varepsilon^2} + \frac{\varepsilon^2}{\sqrt{2}} \approx 0.051705 \le \varepsilon(1 + \varepsilon) = 0.052500$ (all pairwise overlaps $\le 0.0525$).
- $\alpha_3 = \varepsilon^2 (b_1^\top b_2)^2 \approx 6.683576 \times 10^{-6}$, and $\delta = \frac{\varepsilon^2}{4} = 0.000625$.
- Exact forgetting increase: $\Delta_3 \bar{F}_3(u) \approx +2.618928 \times 10^{-12} > 0$.
- Comparing against the leading term $\frac{\varepsilon^8}{16} = 2.441406 \times 10^{-12}$ gives ratio $1.072713$, closely matching $1 + \sqrt{2}\varepsilon \approx 1.070711$.
