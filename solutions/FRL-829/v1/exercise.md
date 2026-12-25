# Worked Examples: Changing-Objective Semi-Gradient TD, Spectrahedral $(\Phi, D)$ Geometry, and Non-Convex $\mu$-PL

To make the sharp boundaries of Theorems 1–7 concrete in exact arithmetic, we work through the rate tightening over Asadi et al.'s Proposition 5, the step-size and 3-way Euclidean–MSPBE separation witnesses, the $d = 1$ vs. $d \ge 2$ numerical-radius separation, the Schur–Cohn non-convexity witness for $\mathcal{D}_{\mathrm{spec}}(\Phi)$, and the $K = 1$ non-convex $\mu$-PL residual blowup versus target-network stabilization.

*Human technical review is pending; no priority claim is made.*

### Reference Definitions

Recall $H(\theta, w)$ is $F_w$-strongly convex and $L$-smooth in $w$ with $F_\theta$-Lipschitz gradient in $\theta$, $\kappa = F_w / L \in (0, 1]$, $\eta = F_\theta / F_w < 1$, Proposition 5's rate $\sigma_K = \sqrt{(1 - \kappa)^K(1 - \eta^2) + \eta^2}$, and Theorem 1's sharp rate
$$\tau_K(\alpha) = \begin{cases} (1 - \alpha F_w)^K + \eta\bigl(1 - (1 - \alpha F_w)^K\bigr), & 0 < \alpha \le \frac{2}{L + F_w}, \\ (\alpha L - 1)^K + \frac{\alpha F_\theta}{2 - \alpha L}\bigl(1 - (\alpha L - 1)^K\bigr), & \frac{2}{L + F_w} < \alpha < \frac{2}{L + F_\theta}. \end{cases}$$
For linear TD, $M_w = \Phi^\top D \Phi$, $M_\theta = \gamma \Phi^\top D P \Phi$, $P_\alpha = I - \alpha M_w$, and $R_K = P_\alpha^K + M_\theta M_w^{-1}(I - P_\alpha^K)$.

## Common Mistakes

1. **Assuming the $w$-GD stability window $\alpha < 2/L$ suffices for $K = 1$ TD residual monotonicity:** Even when $\eta = F_\theta / F_w < 1$ and $F_w = L$, the target shift $M_\theta$ can oppose $M_w$ (e.g., negative eigenvalue $-F_\theta$), making $M_w - M_\theta$ have eigenvalue $L + F_\theta > L$. Consequently, $\alpha \in (\frac{2}{L + F_\theta}, \frac{2}{L})$ is strictly inside the $w$-GD stability interval yet makes $K = 1$ TD expand residuals and diverge (Theorem 2).
2. **Assuming on-policy convergence implies Euclidean residual monotonicity for $K \ge 2$ or $K = \infty$ (or confusing Euclidean vs. MSPBE norms):** When $\eta > 1$ but $\eta_{\mathrm{wh}} \le \gamma < 1$ (on-policy linear TD), $K = 1$ remains Euclidean-monotone (Theorem 3(a)) yet can *increase* the MSPBE norm $\|g\|_{M_w^{-1}}$, whereas $K = \infty$ always contracts the MSPBE norm by $\gamma$ yet can blow up the Euclidean residual $\|g\|_2$ arbitrarily (Theorem 3(b)).
3. **Treating the spectral convergence region $\mathcal{D}_{\mathrm{spec}}(\Phi) = \{d : \rho(M_w(d)^{-1}M_\theta(d)) < 1\}$ as convex:** Because $\mathcal{D}_{\mathrm{force}}(\Phi)$, $\mathcal{D}_{\mathrm{wh}}(\Phi)$, and $\mathcal{D}_{\mathrm{sym}}(\Phi)$ are convex spectrahedra / spectrahedral shadows, it is tempting to assume that mixing two convergent off-policy sampling distributions preserves TD convergence. Theorem 5(d) shows that two convergent distributions $d_1, d_2 \in \mathcal{D}_{\mathrm{spec}}(\Phi)$ can have a strictly divergent midpoint $\frac{1}{2}(d_1 + d_2) \notin \mathcal{D}_{\mathrm{spec}}(\Phi)$.
4. **Conflating the $d = 1$ and $d \ge 2$ universal ($\Phi$-agnostic) convergent distribution sets:** For $d = 1$, a distribution $d$ makes $\eta_{\mathrm{wh}}(\Phi, D) < 1$ for every nonzero 1D feature iff the *real numerical radius* $w_{\mathbb{R}}(\gamma D^{1/2} P D^{-1/2}) < 1$. For any fixed $d \ge 2$, the strictly tighter *operator norm* condition $\|\gamma P\|_D < 1$ is both necessary and sufficient (Theorem 5(c)).
5. **Assuming $K = 1$ ($\alpha = 1/L$) remains residual-monotone under non-convex $\mu$-PL:** Under $F_w$-strong convexity, Nesterov co-coercivity forces every inner GD step to contract $\|\nabla f\|_2$. Under non-convex $\mu$-PL, function value drops geometrically, but negative local curvature ($\psi'' < 0$) can amplify the gradient magnitude on a single step even at $F_\theta = 0$ (Theorem 7(c)). Restoring monotonic residual contraction requires target-network inner loops $K > K_0$ (Theorem 7(b)).

## Questions

1. **Exact tightening over Proposition 5 (Theorem 1(b)):** Take $F_w = 1$, $L = 4$ ($\kappa = 1/4$), $F_\theta = 1/2$ ($\eta = 1/2$), and $K = 2$. Compute $\tau_2(1/L)$, $\sigma_2$, the exact squared gap $\sigma_2^2 - \tau_2(1/L)^2$, and the optimal step-size rate $\tau_2(\alpha^*)$ at $\alpha^* = \frac{2}{L + F_w}$.
2. **Step-size boundary witness (Theorem 2):** For $P = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, $D = \frac{1}{2}I_2$, $\gamma = \frac{1}{2}$, and $\Phi = (1, -1)^\top$, compute $M_w$, $M_\theta$, $\frac{2}{L + F_\theta}$, and $R_1(\alpha)$ at $\alpha = 1$, $\alpha = \frac{4}{3}$, and $\alpha = \frac{3}{2}$.
3. **3-way separation witnesses (Theorem 3(b)–(c)):**
   (a) For the on-policy reversible MRP $P = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, $D = \frac{1}{2}I_2$, $\gamma = \frac{9}{10}$, $\Phi = \operatorname{diag}(1, 10)$, $\alpha = \frac{1}{50}$, verify $R_2 = \begin{pmatrix} 9801/10000 & 9/100 \\ 1791/10000 & 0 \end{pmatrix}$ and compute $\|R_2(10, 1)^\top\|_2^2 / \|(10, 1)^\top\|_2^2$ and $\|R_\infty(1, 0)^\top\|_2^2 / \|(1, 0)^\top\|_2^2$.
   (b) For the off-policy tabular MRP $P = \begin{pmatrix} 0 & 1 \\ 0 & 1 \end{pmatrix}$, $D = \operatorname{diag}(\frac{9}{10}, \frac{1}{10})$, $\gamma = \frac{4}{5}$, $\Phi = I_2$, $\alpha = \frac{10}{9}$, compute $R_1$, its eigenvalues, and $\|R_1 g_0\|_2^2 / \|g_0\|_2^2$ at $g_0 = (0, 1)^\top$ (corresponding to $\theta^0 = (40, 50)^\top$).
4. **$d = 1$ numerical radius vs. $d = 2$ operator norm and $\gamma^2$-excessive condition (Theorem 5(c)):** For $P = \begin{pmatrix} 0 & 1 \\ 0 & 1 \end{pmatrix}$, $\gamma = \frac{1}{2}$, and $d = (\frac{4}{5}, \frac{1}{5})$:
   (a) Compute $T = \gamma D^{1/2} P D^{-1/2}$, $\|T\|_2$, and $w_{\mathbb{R}}(T) = \|\frac{1}{2}(T + T^\top)\|_2$.
   (b) Check whether $d$ satisfies the $\gamma^2$-excessive condition $\gamma^2 d^\top P < d^\top$, and compute the emphatic distribution $d(\mu)$ for uniform $\mu = (\frac{1}{2}, \frac{1}{2})^\top$.
5. **Schur–Cohn non-convexity of $\mathcal{D}_{\mathrm{spec}}(\Phi)$ (Theorem 5(d)):** Given the exact invariants of $M(d) = M_w(d)^{-1}M_\theta(d)$ for the 3-state witness—$d_1$: $(\operatorname{tr}, \det) = (\frac{11}{30}, -\frac{21}{40})$; $d_2$: $(\frac{837}{730}, \frac{3969}{14600})$; $d_m = \frac{1}{2}(d_1 + d_2)$: $(\frac{333}{310}, -\frac{1701}{6200})$—verify the $2 \times 2$ Schur–Cohn stability inequalities $|\det| < 1$, $|\operatorname{tr}| < 1 + \det$ at $d_1, d_2$, and compute the unstable real eigenvalue of $M(d_m)$.
6. **Non-convex $\mu$-PL $K = 1$ failure vs. target-network threshold (Theorem 7(b)–(c)):** For $\psi(x) = \frac{1}{2}x^2 + \sin^2(x)$ ($L = 3$, certified $\mu = \frac{1}{4}$):
   (a) Starting at $x_0 = \frac{\pi}{2}$ with $F_\theta = 0$ and $\alpha = \frac{1}{3}$, compute $x_1$ and the exact ratio $|\psi'(x_1)| / |\psi'(x_0)|$.
   (b) Now couple with $\eta_{\mathrm{PL}} = \frac{3}{4}$ ($\kappa = \frac{1}{12}$). Compute $\alpha = \min(\frac{1}{L}, \frac{2(1 - \eta_{\mathrm{PL}})}{L})$, $q_\alpha$, $C(\alpha)\eta_{\mathrm{PL}}$, and the minimum integer target-network period $K_0$ guaranteed by Theorem 7(b).

## Worked answers
**1.** With $\kappa = 1/4$, $\eta = 1/2$, $K = 2$, and $s = (1 - \kappa)^2 = (3/4)^2 = 9/16$:
- $\tau_2(1/L) = \frac{9}{16} + \frac{1}{2}\bigl(1 - \frac{9}{16}\bigr) = \frac{25}{32} = 0.78125$.
- $\sigma_2 = \sqrt{\frac{9}{16}\cdot\frac{3}{4} + \frac{1}{4}} = \sqrt{\frac{43}{64}} = \frac{\sqrt{43}}{8} \approx 0.819680$.
- Exact squared gap: $\sigma_2^2 - \tau_2(1/L)^2 = \frac{43}{64} - \frac{625}{1024} = \frac{688 - 625}{1024} = \frac{63}{1024} = \frac{9}{16}\cdot\frac{7}{16}\cdot\frac{1}{4} = s(1 - s)(1 - \eta)^2 > 0$.
- At optimal $\alpha^* = \frac{2}{4 + 1} = \frac{2}{5}$, $1 - \alpha^* F_w = \frac{3}{5}$, so $s^* = \frac{9}{25}$ and $\tau_2(\alpha^*) = \frac{9}{25} + \frac{1}{2}\cdot\frac{16}{25} = \frac{17}{25} = 0.68 < 0.78125$.

**2.** Direct multiplication gives $M_w = \frac{1}{2}(1^2 + (-1)^2) = 1$ ($F_w = L = 1$) and $M_\theta = \frac{1}{2}\cdot\frac{1}{2}(1(-1) + (-1)1) = -\frac{1}{2}$ ($F_\theta = \frac{1}{2}$, $\eta = \frac{1}{2}$). Thus $M_w - M_\theta = \frac{3}{2}$, $\frac{2}{L + F_\theta} = \frac{4}{3}$, and $R_1(\alpha) = 1 - \frac{3}{2}\alpha$:
- $\alpha = 1/L = 1$: $R_1(1) = -\frac{1}{2}$ (contracts at rate $\frac{1}{2}$).
- $\alpha = \frac{4}{3}$: $R_1(\frac{4}{3}) = -1$ (non-strict monotonicity, oscillates without converging).
- $\alpha = \frac{3}{2} \in (\frac{4}{3}, 2)$: $R_1(\frac{3}{2}) = -\frac{5}{4}$, so $|g_1| = \frac{5}{4}|g_0| > |g_0|$ (monotone failure and geometric divergence).

**3.**
- **(a)** Here $M_w = \operatorname{diag}(\frac{1}{2}, 50)$, $M_\theta = \begin{pmatrix} 0 & 9/2 \\ 9/2 & 0 \end{pmatrix}$, $P_\alpha = \operatorname{diag}(\frac{99}{100}, 0)$, $P_\alpha^2 = \operatorname{diag}(\frac{9801}{10000}, 0)$, $I - P_\alpha^2 = \operatorname{diag}(\frac{199}{10000}, 1)$, and $R_\infty = M_\theta M_w^{-1} = \begin{pmatrix} 0 & 9/100 \\ 9 & 0 \end{pmatrix}$. Thus
  $$R_2 = P_\alpha^2 + R_\infty(I - P_\alpha^2) = \begin{pmatrix} 9801/10000 & 9/100 \\ 1791/10000 & 0 \end{pmatrix}.$$
  At $g_0 = (10, 1)^\top$ ($\|g_0\|_2^2 = 101$), $R_2 g_0 = (\frac{9891}{1000}, \frac{1791}{1000})^\top$, giving
  $$\frac{\|R_2 g_0\|_2^2}{\|g_0\|_2^2} = \frac{9891^2 + 1791^2}{101 \cdot 10^6} = \frac{101{,}039{,}562}{101{,}000{,}000} = \frac{50{,}519{,}781}{50{,}500{,}000} \approx 1.000392 > 1.$$
  For $K = \infty$, $R_\infty(1, 0)^\top = (0, 9)^\top$, giving Euclidean squared ratio $81$ ($9\times$ norm blowup), while $\|R_\infty g\|_{M_w^{-1}}^2 = (\frac{9}{10})^2\|g\|_{M_w^{-1}}^2$ for every $g$.
- **(b)** $M_w = \operatorname{diag}(\frac{9}{10}, \frac{1}{10})$, $M_\theta = \begin{pmatrix} 0 & 18/25 \\ 0 & 2/25 \end{pmatrix}$, $M_w - M_\theta = \begin{pmatrix} 9/10 & -18/25 \\ 0 & 1/50 \end{pmatrix}$, and $R_1 = I_2 - \frac{10}{9}(M_w - M_\theta) = \begin{pmatrix} 0 & 4/5 \\ 0 & 44/45 \end{pmatrix}$. Its eigenvalues are $\{0, \frac{44}{45}\}$ (strictly inside the unit disk, so TD converges). At $g_0 = (0, 1)^\top = (M_w - M_\theta)(40, 50)^\top$, $g_1 = R_1 g_0 = (\frac{4}{5}, \frac{44}{45})^\top$, giving
  $$\frac{\|g_1\|_2^2}{\|g_0\|_2^2} = \frac{16}{25} + \frac{1936}{2025} = \frac{1296 + 1936}{2025} = \frac{3232}{2025} \approx 1.596049 > 1.$$

**4.**
- **(a)** $D^{1/2} = \operatorname{diag}(2/\sqrt{5}, 1/\sqrt{5})$, $D^{-1/2} = \operatorname{diag}(\sqrt{5}/2, \sqrt{5})$, so $T = \frac{1}{2}D^{1/2}PD^{-1/2} = \begin{pmatrix} 0 & 1 \\ 0 & 1/2 \end{pmatrix}$. For $v = (v_0, v_1)^\top$, $\|Tv\|_2^2 = \frac{5}{4}v_1^2 \le \frac{5}{4}(v_0^2 + v_1^2)$ (attained at $v = (0, 1)^\top$), so $\|T\|_2 = \frac{\sqrt{5}}{2} \approx 1.118034 > 1$. Meanwhile $\frac{1}{2}(T + T^\top) = \begin{pmatrix} 0 & 1/2 \\ 1/2 & 1/2 \end{pmatrix}$ has eigenvalues $\frac{1 \pm \sqrt{5}}{4}$, so $w_{\mathbb{R}}(T) = \frac{1 + \sqrt{5}}{4} \approx 0.809017 < 1$ (attained at $u^\star = (1, \frac{1 + \sqrt{5}}{2})^\top$).
- **(b)** $\gamma^2 d^\top P = \frac{1}{4}(0, 1) = (0, \frac{1}{4})$, whose second entry $\frac{1}{4} > \frac{1}{5} = d_2$, so $d$ fails the $\gamma^2$-excessive condition (as it must since $\|\gamma P\|_D > 1$). With $\mu = (\frac{1}{2}, \frac{1}{2})^\top$ and $(I - \frac{1}{4}P^\top)^{-1} = \begin{pmatrix} 1 & 0 \\ 1/3 & 4/3 \end{pmatrix}$, normalizing $(I - \frac{1}{4}P^\top)^{-1}\mu = (\frac{1}{2}, \frac{5}{6})^\top$ yields the $\gamma^2$-excessive emphatic distribution $d(\mu) = (\frac{3}{8}, \frac{5}{8})^\top$, which shifts weight onto the absorbing state $s_2$ and satisfies $\gamma^2 d(\mu)^\top P = (0, \frac{1}{4}) < (\frac{3}{8}, \frac{5}{8})$.

**5.** Checking $|\det| < 1$ and $|\operatorname{tr}| < 1 + \det$:
- $d_1$: $|\det| = \frac{21}{40} < 1$, $1 + \det = \frac{19}{40} = \frac{57}{120} > \frac{44}{120} = \frac{11}{30} = |\operatorname{tr}| \implies$ convergent ($\rho \approx 0.9307 < 1$).
- $d_2$: $|\det| = \frac{3969}{14600} < 1$, $1 + \det = \frac{18569}{14600} > \frac{16740}{14600} = \frac{837}{730} = |\operatorname{tr}| \implies$ convergent ($\rho \approx 0.8116 < 1$).
- $d_m$: $1 + \det = \frac{4499}{6200} < \frac{6660}{6200} = \frac{333}{310} = \operatorname{tr}$, violating Schur–Cohn. Solving $\lambda^2 - \frac{333}{310}\lambda - \frac{1701}{6200} = 0$ gives discriminant $\Delta = (\frac{333}{310})^2 + \frac{1701}{1550} = \frac{216351}{96100}$ and unstable eigenvalue $\lambda_+ = \frac{333/310 + \sqrt{216351/96100}}{2} \approx 1.2873 > 1$.

**6.**
- **(a)** At $x_0 = \frac{\pi}{2}$, $\psi'(x_0) = \frac{\pi}{2} + \sin(\pi) = \frac{\pi}{2}$. With $\alpha = \frac{1}{3}$, $x_1 = \frac{\pi}{2} - \frac{\pi}{6} = \frac{\pi}{3}$, so $\psi'(x_1) = \frac{\pi}{3} + \sin(\frac{2\pi}{3}) = \frac{\pi}{3} + \frac{\sqrt{3}}{2}$, giving
  $$\frac{|\psi'(x_1)|}{|\psi'(x_0)|} = \frac{2}{3} + \frac{\sqrt{3}}{\pi} \approx 1.217996 > 1.$$
- **(b)** For $\eta_{\mathrm{PL}} = \frac{3}{4}$, $L = 3$, $\mu = \frac{1}{4}$ ($\kappa = \frac{1}{12}$): $\alpha = \min(\frac{1}{3}, \frac{2(1/4)}{3}) = \frac{1}{6}$, so $2 - \alpha L = \frac{3}{2}$, $q_\alpha = \sqrt{1 - \frac{1}{6}\cdot\frac{1}{4}\cdot\frac{3}{2}} = \sqrt{\frac{15}{16}} = \frac{\sqrt{15}}{4} \approx 0.968246$, $C(\alpha) = \frac{1 + q_\alpha}{3/2} \approx 1.312164$, and $C(\alpha)\eta_{\mathrm{PL}} = \frac{1 + q_\alpha}{2} \approx 0.984123 < 1$. The threshold is
  $$K_0 = \frac{\ln\bigl(\frac{1}{12}(1 - 0.984123)^2\bigr)}{\ln(15/16)} \approx \frac{\ln(2.1007 \times 10^{-5})}{-0.064539} \approx 166.9,$$
  so every target-network update period $K \ge 167$ guarantees strict monotonic residual contraction ($\rho_{\mathrm{PL}}(167, \frac{1}{6}) \approx 0.9999 < 1$) and geometric convergence to a fixed point.
