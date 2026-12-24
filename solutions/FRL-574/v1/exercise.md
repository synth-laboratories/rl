# Worked Examples: Integer-Root Pre-Scheduling, RREF Carathéodory Rounding, and Regularized Newton Bonuses

To see how every algebraic and algorithmic component of **B-LAE-GOpt** (Theorem 1) operates without irrational arithmetic, floating-point oracles, or policy-set enumeration, we trace four concrete numerical examples covering `BuildSchedule`, `FWDesign`, `CaratheodoryReduce` + uniform-slot rounding, and fixed-iteration regularized Newton `SqrtUpper`.

### Instance A: Exact Integer-Root Schedule `BuildSchedule` ($H = S = A = 2$)

Fix the minimal dimensions $H = S = A = 2$. Then:
- $D_1 = H^{5/2} S A^{1/2} = 16$, $D_2 = H^6 S^3 A^2 = 2048$, and $K^\star = (D_2 / D_1)^2 = 16384$;
- per-epoch block counts are $B_{\mathrm{A, stage}} = 2(S + 1) A = 12$, $B_{\mathrm{A}} = (H - 1) B_{\mathrm{A, stage}} = 12$, $B_{\mathrm{B}} = 2((H - 1) S A + 1) = 10$, and $B_{\mathrm{ep}} = 22$.

Comparing four horizons $K$:
1. **$K = 10^3$ (trivial regime):** $\underline{R}_0 = \mathrm{isqrt}(2^5 \cdot 2^2 \cdot 2 \cdot 10^3) + \mathrm{i4rt}(2^{20} \cdot 2^{12} \cdot 2^8 \cdot 10^3) = 505 + 5758 = 6263$. Since $H K = 2000 \le \underline{R}_0 + 2 = 6265$, `BuildSchedule` outputs $M = 1$, $K_1 = 1000$, and $U = \emptyset$ ($|U| = 0$).
2. **$K = 10^4$ (nontrivial, 2 epochs):** $\underline{R}_0 = 1600 + 10240 = 11840$, and $H K = 20000 > 11842$. Then $K_1 = \lfloor 11840 / 2 \rfloor = 5920$ (exploration epoch 1), leaving $R_{\mathrm{rem}} = 4080 \le K_{\mathrm{next}}$, so $M = 2$, epochs $(5920, 4080)$, and $|U| = (2 - 1) \cdot 22 = 22 \ll 66 \cdot 8 (1 + \ln\ln 20000) \approx 1738.64$.
3. **$K = 10^{12}$ (6 epochs):** $\underline{R}_0 = 17{,}024{,}000$; `BuildSchedule` produces $6$ epochs:
   $$(8{,}512{,}000,\;\; 3{,}104{,}255{,}329,\;\; 59{,}281{,}658{,}553,\;\; 259{,}060{,}858{,}720,\;\; 541{,}554{,}948{,}193,\;\; 136{,}989{,}767{,}205),$$
   summing exactly to $10^{12}$, with $|U| = 5 \cdot 22 = 110 \ll 2293.48$.
4. **$K = 10^{18}$ (7 epochs):** $\underline{R}_0 = 16{,}032{,}381{,}723$; `BuildSchedule` reaches $10^{18}$ episodes in just $M = 7$ epochs ($|U| = 6 \cdot 22 = 132 \ll 2503.24$)—increasing $K$ by a factor of $10^6$ adds only **one** extra epoch!

### Instance B: Exact RREF Carathéodory Compression and Uniform-Slot Rounding ($D = 2$)

Suppose `FWDesign` in dimension $D = 2$ outputs $N = 4$ policies with occupancy vectors
$$v^{(1)} = (1, 0), \qquad v^{(2)} = (0, 1), \qquad v^{(3)} = (0, 0), \qquad v^{(4)} = \bigl(\tfrac{1}{2}, \tfrac{1}{2}\bigr)$$
and uniform weights $w = (\frac{1}{4}, \frac{1}{4}, \frac{1}{4}, \frac{1}{4})$, giving convex combination $x^{\mathrm{FW}} = (\frac{3}{8}, \frac{3}{8})$. Because $N = 4 > D + 1 = 3$, `CaratheodoryReduce` forms the $3 \times 4$ matrix $M$ with columns $(v^{(r)}, 1)^\top$ and reduces the support to $m \le 3$ vertices while preserving $x^{\mathrm{FW}}$ identically, after which Lemma 3.2 rounds weights onto $M_{\mathrm{slots}} = 2(D + 1) = 6$ pre-scheduled slots.

### Instance C: Fixed-Iteration Regularized Newton `SqrtUpper` at $X = 0$

Take $X = 0$ (which occurs whenever empirical next-state variance vanishes, e.g., deterministic transitions or zero rewards) and regularization floor $\varepsilon = \frac{1}{4}$, so $\widetilde{X} = X + \varepsilon^2 = \frac{1}{16}$ and $y_0 = \max(1, \widetilde{X}) = 1$. Iterating $y_{t+1} = \frac{1}{2}(y_t + \widetilde{X} / y_t)$ produces strictly positive rational iterates converging quadratically to $\sqrt{\widetilde{X}} = \frac{1}{4}$.

### Instance D: Scale-Invariant Frank–Wolfe Step Gain ($D = 2$)

Take $D = 2$, floor $\eta = \frac{1}{8}$, current iterate $x^{(0)} = (0, 0)$, and oracle maximizer $y^{(0)} = (1, 0)$. The Frank–Wolfe score is $G_0 = \frac{1}{0 + 1/8} + 0 = 8 > 2 D = 4$, triggering the scale-invariant step size $\alpha_0 = \frac{1}{10 G_0} = \frac{1}{80}$.

## Common Mistakes

1. **Enumerating globally eliminated policies instead of maintaining rectangular action sets:** If epoch $m$ eliminates policies globally via $V^{\pi}(\widehat{M}_m) \ge \max_{\pi'} V^{\pi'}(\widehat{M}_m) - \Delta_m$, then maximizing a new linear occupancy objective $\langle g, d^\pi(\widehat{M}_{m+1}) \rangle$ over surviving policies becomes a constrained multi-model MDP problem (NP-hard in general). Maintaining rectangular sets $\mathcal{A}_m(h, s) \subseteq \mathcal{A}$ keeps $\Pi_m = \prod_{h, s} \mathcal{A}_m(h, s)$ a Cartesian product so every Frank–Wolfe oracle call is a single $O(H S^2 A)$ backward DP.
2. **Sampling mixture components independently per episode:** Even if Carathéodory reduction compresses a G-optimal mixture to $D + 1$ deterministic policies, drawing $\pi_k \sim \widetilde{w}$ independently at each episode $k$ switches policies on $\Omega(K)$ episodes, violating FRL-574's strict rule that every change of component between consecutive episodes counts as a switch. Uniform-slot rounding onto $M_{\mathrm{slots}} = 2(D + 1)$ pre-scheduled blocks deterministically caps switches at $m - 1 \le D$ while preserving at least a $\frac{1}{4}$ coverage factor.
3. **Using unregularized Newton iteration or a stopping test for $\sqrt{X}$:** Running unregularized Newton iteration on $X$ divides by zero or stalls indefinitely when $X = 0$, and takes $\Theta(\log(1 / X))$ iterations—unbounded in $(K, H, S, A, \log(1/\delta))$—when rewards are arbitrarily small (e.g., $r_h \equiv 2^{-2^K}$). Regularizing $\widetilde{X} := X + \varepsilon^2$ with $\varepsilon = H S \iota / n$ and running a fixed count $T_{\mathrm{N}} = \lceil \log_2(3 H S K \iota) \rceil + 10$ of iterations guarantees $y_t \ge \varepsilon > 0$ and deterministic $O(\log(H S K \iota))$ work on every input.
4. **Flooring irrational denominators inside `BuildSchedule`:** Computing $t_1$ via $\lfloor R_0 / \lfloor D_1 \rfloor \cdot \sqrt{K_m} \rfloor$ would *increase* the ratio and violate the strict upper bound $K_{m+1} / \sqrt{K_m} \le R_0 / D_1$ of Lemma 1.2(b). Using the exact algebraic identity $\frac{R_0}{D_1}\sqrt{K_m} = (K K_m)^{1/2} + (H^{10} S^8 A^6 K K_m^2)^{1/4}$ and taking exact integer roots $\mathrm{isqrt}(K K_m) + \mathrm{i4rt}(H^{10} S^8 A^6 K K_m^2)$ avoids irrational division completely and enforces Lemma 1.2(b) with zero rounding error.

## Questions

1. **Verifying `BuildSchedule` at $K = 10^4$, $H = S = A = 2$ (Instance A):** Using $\underline{R}_0 = 11840$ and $K_1 = 5920$, compute the exact integers $t_1 = \mathrm{isqrt}(K K_1) + \mathrm{i4rt}(H^{10} S^8 A^6 K K_1^2)$ and $t_2 = \lfloor \underline{R}_0 K_1 / D_2 \rfloor$, verify $R_{\mathrm{rem}} = 4080 \le \min(t_1, t_2)$, and check Lemma 1.2(b) ($K_2 / \sqrt{K_1} \le R_0 / D_1$ and $K_2 / K_1 \le R_0 / D_2$) and Lemma 1.2(c) ($\ell^{\mathrm{A}}_1 \ge 41$, $\ell^{\mathrm{B}}_1 \ge 42$).
2. **Executing RREF Carathéodory compression and uniform-slot rounding (Instance B):** Form the $3 \times 4$ matrix $M$, compute its RREF, find the null vector $\lambda$ with free column $c^\star = 4$, compute $\theta = \min_{r : \lambda_r > 0} (w_r / \lambda_r)$ and the compressed weights $\widetilde{w}$, confirm $\sum_j \widetilde{w}_j v^{(j)} = (\frac{3}{8}, \frac{3}{8})$, compute the rounded slot counts $k_j = \lceil 3 \widetilde{w}_j \rceil$ plus slack to sum to $M_{\mathrm{slots}} = 6$, and verify $\frac{k_j}{6} \ge \frac{1}{2}\widetilde{w}_j$ for every surviving vertex.
3. **Tracing regularized Newton `SqrtUpper` at $X = 0$ (Instance C):** Starting from $y_0 = 1$ with $\widetilde{X} = \frac{1}{16}$ ($\varepsilon = \frac{1}{4}$), compute exact rational iterates $y_1, y_2, y_3$ and errors $e_t = y_t - \frac{1}{4}$ for $t = 0, 1, 2, 3$. Verify the exact error recurrence $e_{t+1} = \frac{e_t^2}{2 y_t} \le \frac{1}{2} e_t$ and check after how many iterations $y_t \le \gamma \varepsilon = \frac{1025}{1024} \cdot \frac{1}{4}$.
4. **Checking Frank–Wolfe potential gain (Instance D):** Compute $x^{(1)} = (1 - \alpha_0) x^{(0)} + \alpha_0 y^{(0)}$ and $\Phi_\eta(x^{(1)}) - \Phi_\eta(x^{(0)})$, verifying explicitly that it exceeds Lemma 2's uniform lower bound $\frac{1}{40} = 0.025$. Also verify Step 3's backward weight pass on a $2$-step run with arbitrary step sizes $\alpha_0, \alpha_1 \in (0, 1)$.
5. **Checking why the extra $H$ in $D_2 = H^6 S^3 A^2$ costs only $O(1)$ epochs:** In Lemma 1.2(d), verify explicitly that for all $H, S, A \ge 2$ in the nontrivial regime ($K > H^{16/3} S^4 A^{8/3}$), the Phase-1 growth factor satisfies $\frac{1}{2}\rho > H^{1/3} A^{2/3}$, and check that $K_1 (H^{1/3} A^{2/3})^6 > 8 K^\star = 8 H^7 S^4 A^3$ even at the worst-case boundary $H = S = A = 2$.

## Worked answers

**1.** At $K = 10^4$, $H = S = A = 2$, $K_1 = 5920$, $D_1 = 16$, $D_2 = 2048$:
- $K K_1 = 59{,}200{,}000 \implies \mathrm{isqrt}(59{,}200{,}000) = 7694$ (since $7694^2 = 59{,}197{,}636 \le 59{,}200{,}000 < 59{,}213{,}025 = 7695^2$).
- $H^{10} S^8 A^6 K K_1^2 = 2^{24} \cdot 10^4 \cdot 5920^2 = 5{,}879{,}810{,}228{,}224{,}000{,}000 \implies \mathrm{i4rt}(\cdot) = 49{,}242$.
- Thus $t_1 = 7694 + 49242 = 56{,}936$, and $t_2 = \lfloor 11840 \cdot 5920 / 2048 \rfloor = \lfloor 70{,}092{,}800 / 2048 \rfloor = 34{,}225$, giving $K_{\mathrm{next}} = \min(t_1, t_2) = 34{,}225$.
- Since $R_{\mathrm{rem}} = 10000 - 5920 = 4080 \le 34225$, epoch $2$ is the final exploitation epoch with $K_2 = 4080$.
- Checking Lemma 1.2(b): $R_0 = 16 \cdot 100 + 1024 \cdot 10 = 11840$, so $K_2 / \sqrt{K_1} = 4080 / \sqrt{5920} \approx 53.03 \le 11840 / 16 = 740$, and $K_2 / K_1 = 4080 / 5920 \approx 0.689 \le 11840 / 2048 \approx 5.781$.
- Checking Lemma 1.2(c) for exploration epoch $1$: $L^{\mathrm{A}}_1 = \lfloor 5920 / (2 \cdot 1) \rfloor = 2960$, $L^{\mathrm{B}}_1 = 5920 - 2960 = 2960$, $\ell^{\mathrm{A}}_1 = \lfloor 2960 / 12 \rfloor = 246 \ge 41$, and $\ell^{\mathrm{B}}_1 = \lfloor 2960 / 10 \rfloor = 296 \ge 42$.

**2.** The $3 \times 4$ matrix with columns $(v^{(r)}, 1)^\top$ is
$$M = \begin{pmatrix} 1 & 0 & 0 & \tfrac{1}{2} \\ 0 & 1 & 0 & \tfrac{1}{2} \\ 1 & 1 & 1 & 1 \end{pmatrix} \xrightarrow{\text{row}_3 \leftarrow \text{row}_3 - \text{row}_1 - \text{row}_2} \begin{pmatrix} 1 & 0 & 0 & \tfrac{1}{2} \\ 0 & 1 & 0 & \tfrac{1}{2} \\ 0 & 0 & 1 & 0 \end{pmatrix} = M^{\mathrm{RREF}}.$$
Pivot columns are $c_1 = 1, c_2 = 2, c_3 = 3$, and the free column is $c^\star = 4$. Setting $\lambda_4 = 1$ and $\lambda_{c_i} = -M^{\mathrm{RREF}}_{i, 4}$ gives $\lambda = (-\frac{1}{2}, -\frac{1}{2}, 0, 1)^\top$, which indeed satisfies $M \lambda = 0$. The unique index with $\lambda_r > 0$ is $r = 4$, so $\theta = w_4 / \lambda_4 = \frac{1}{4}$. Updating $w'_r = w_r - \theta \lambda_r$ gives
$$w'_1 = \tfrac{1}{4} - \tfrac{1}{4}(-\tfrac{1}{2}) = \tfrac{3}{8}, \qquad w'_2 = \tfrac{3}{8}, \qquad w'_3 = \tfrac{1}{4}, \qquad w'_4 = 0.$$
Deleting entry $4$ leaves $m = 3 \le D + 1$ vertices with $\widetilde{w} = (\frac{3}{8}, \frac{3}{8}, \frac{1}{4})$, summing to $1$ and giving $\frac{3}{8}(1, 0) + \frac{3}{8}(0, 1) + \frac{1}{4}(0, 0) = (\frac{3}{8}, \frac{3}{8}) = x^{\mathrm{FW}}$ identically.
For uniform-slot rounding with $M_{\mathrm{slots}} = 2(D + 1) = 6$:
$$k^{\mathrm{raw}}_1 = \lceil 3 \cdot \tfrac{3}{8} \rceil = \lceil \tfrac{9}{8} \rceil = 2, \qquad k^{\mathrm{raw}}_2 = \lceil \tfrac{9}{8} \rceil = 2, \qquad k^{\mathrm{raw}}_3 = \lceil \tfrac{3}{4} \rceil = 1.$$
The sum is $5 \le 6$, so slack $6 - 5 = 1$ is added to $k_1$, yielding $(k_1, k_2, k_3) = (3, 2, 1)$. Checking $\frac{k_j}{6} \ge \frac{1}{2}\widetilde{w}_j$: $\frac{3}{6} = \frac{1}{2} \ge \frac{3}{16}$, $\frac{2}{6} = \frac{1}{3} \ge \frac{3}{16}$, and $\frac{1}{6} \ge \frac{1}{8}$.

**3.** With $\widetilde{X} = \frac{1}{16}$ ($\sqrt{\widetilde{X}} = \frac{1}{4}$) and $y_0 = 1$:
- $y_1 = \frac{1}{2}(1 + \frac{1}{16}) = \frac{17}{32} = 0.53125$, $e_1 = \frac{17}{32} - \frac{1}{4} = \frac{9}{32}$. Check: $\frac{e_0^2}{2 y_0} = \frac{(3/4)^2}{2} = \frac{9}{32} \le \frac{1}{2}\cdot\frac{3}{4} = \frac{3}{8}$.
- $y_2 = \frac{1}{2}(\frac{17}{32} + \frac{1/16}{17/32}) = \frac{1}{2}(\frac{17}{32} + \frac{2}{17}) = \frac{353}{1088} \approx 0.32445$, $e_2 = \frac{81}{1088}$. Check: $\frac{e_1^2}{2 y_1} = \frac{81/1024}{17/16} = \frac{81}{1088} \le \frac{9}{64}$.
- $y_3 = \frac{1}{2}(\frac{353}{1088} + \frac{68}{353}) = \frac{198593}{768128} \approx 0.25854$, $e_3 = \frac{6561}{768128} \approx 0.00854$. Check: $\frac{e_2^2}{2 y_2} = \frac{6561}{768128} \le \frac{81}{2176}$.
- After $4$ iterations, $y_4 = \frac{76315468673}{305089687808} \approx 0.250141 \le \frac{1025}{1024} \cdot \frac{1}{4} \approx 0.250244$! Thus $y_t \ge \frac{1}{4} > 0$ at every step and reaches the Lemma 9a tolerance in just $4$ iterations (while the conservative worst-case budget $T_{\mathrm{N}}$ guarantees convergence uniformly for all $(X, \varepsilon)$).

**4.** With $x^{(0)} = (0, 0)$, $y^{(0)} = (1, 0)$, $\eta = \frac{1}{8}$, $G_0 = 8$, and $\alpha_0 = \frac{1}{80}$:
- $x^{(1)} = (1 - \frac{1}{80})(0, 0) + \frac{1}{80}(1, 0) = (\frac{1}{80}, 0)$.
- $\Phi_\eta(x^{(1)}) - \Phi_\eta(x^{(0)}) = \bigl(\ln(\frac{1}{80} + \frac{1}{8}) + \ln(\frac{1}{8})\bigr) - 2\ln(\frac{1}{8}) = \ln\!\left(1 + \frac{1}{10}\right) = \ln(1.1) \approx 0.09531 > \frac{1}{40} = 0.025$.
For $T = 2$ steps of Step 3's backward pass: $p$ starts at $1$; at $j = 2$, $w_2 = \alpha_1$ and $p \leftarrow 1 - \alpha_1$; at $j = 1$, $w_1 = (1 - \alpha_1)\alpha_0$ and $p \leftarrow (1 - \alpha_1)(1 - \alpha_0)$; finally $w_0 = (1 - \alpha_1)(1 - \alpha_0)$. Checking the mixture identity directly:
$$w_0 x^{(0)} + w_1 y^{(0)} + w_2 y^{(1)} = (1 - \alpha_1)\bigl((1 - \alpha_0) x^{(0)} + \alpha_0 y^{(0)}\bigr) + \alpha_1 y^{(1)} = (1 - \alpha_1) x^{(1)} + \alpha_1 y^{(1)} = x^{(2)},$$
and $w_0 + w_1 + w_2 = (1 - \alpha_1)(1 - \alpha_0 + \alpha_0) + \alpha_1 = 1$, computed in $O(T)$ operations instead of $O(T^2)$.

**5.** From Lemma 1.2(a), $K^{1/4} > H^{4/3} S A^{2/3}$, so $\rho = R_0 / D_2 \ge \frac{H^5 S^3 A^2 K^{1/4}}{H^6 S^3 A^2} = \frac{K^{1/4}}{H} > H^{1/3} S A^{2/3}$. Since $S \ge 2$, $\frac{1}{2}\rho > \frac{1}{2} H^{1/3} \cdot 2 \cdot A^{2/3} = H^{1/3} A^{2/3}$. After $6$ Phase-1 epochs, using $K_1 \ge \frac{1}{2} H^{16/3} S^4 A^{8/3}$,
$$K_1 \bigl(H^{1/3} A^{2/3}\bigr)^6 \ge \frac{1}{2} H^{16/3} S^4 A^{8/3} \cdot H^2 A^4 = \frac{1}{2} H^{22/3} S^4 A^{20/3} = H^7 S^4 A^3 \cdot \left(\frac{1}{2} H^{1/3} A^{11/3}\right).$$
At the worst-case boundary $H = S = A = 2$, $\frac{1}{2} \cdot 2^{1/3} \cdot 2^{11/3} = \frac{1}{2} \cdot 2^4 = 8$, giving $K_7 > 8 K^\star$ strictly. Thus increasing $D_2$ by a factor of $H$ relative to global policy elimination adds at most $6$ constant initial epochs before entering the $\log_2\log_2 K$ regime.
