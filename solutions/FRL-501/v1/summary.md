# Can repeated task cycles achieve the optimal forgetting rate?

**No.** No universal constant $C > 0$ bounds the final forgetting of cyclic linear regression by $C\, T / m$ uniformly across all task counts $T \ge 2$, cycle counts $m \ge 1$, ambient dimensions $d \ge 1$, admissible real task matrices $X_1, \dots, X_T$ with $\|X_i\|_{\mathrm{op}} \le 1$, and unit starting parameters $w_0 \in \mathbb{R}^d$. Even in the canonical multi-cycle regime $m \ge T \ge 3$, we construct an explicit real family with $T = R^3 + 1$, $m = R^4$, and $d = 32 R^7$ whose final forgetting after $m$ cycles satisfies
$$
\frac{1}{T}\sum_{i=1}^{T}\|X_i w_{mT}\|_2^2
\;\ge\; \frac{1}{1{,}874{,}048}\,\frac{T}{m}\ln R
\;=\; \Omega\!\left(\frac{T}{m}\ln\frac{m}{T}\right)
\;=\; \Omega\!\left(\frac{T}{m}\ln T\right)
$$
for every integer $R \ge 13{,}000{,}000$. Because $\ln R$ grows without bound, the ratio of worst-case forgetting to $T/m$ diverges, refuting the [frozen conjecture in FRL-501 v1](statement.md) originally posed in Section 5 of Jeong, Kong, Needell, Swartworth, and Ward (NeurIPS 2023).

## Why cyclic projections can beat $O(T/m)$

For $T = 2$ tasks, or whenever the cycle operator $U = P_T \cdots P_1$ is symmetric, spectral theory forces every cycle's energy drop $\|U^m w_0\|_2^2 - \|U^{m+1} w_0\|_2^2$ to be $O(1/m)$ and forgetting to be $O(T/m)$. With $T \ge 3$ non-commuting tasks, however, a cycle of orthogonal projections is **non-normal**: it can transport parameter energy along a latent coordinate instead of purely damping it.

1. **Bloch-sphere holonomy creates a discrete shift.** Take $K = T - 1$ complex rank-1 projections on $\mathbb{C}^2$ tracing a latitude circle at height $p_q = q/M$ on the Bloch sphere, assembled in direct sum over $M$ Fourier modes and embedded into $\mathbb{R}^{4M}$ by splitting real and imaginary parts. One pass $P_K \cdots P_1$ picks up a geometric (Berry) phase $e^{-i 2\pi p_q}$ with only $O(p_q(1-p_q)/K)$ damping. In the dual spatial domain $\mathbb{Z}/M\mathbb{Z}$, each complete cycle acts as a **unit right shift** $S \approx S_0$ up to $O(1/K)$ perturbation, while the mean squared residual over $P_1, \dots, P_K$ equals an exact discrete **$H^{1/2}$ Sobolev seminorm**, $\frac{2K}{T}\sum_q p_q(1-p_q)|\hat{v}[q]|^2$.
2. **A single spatial cutoff creates a cliff.** Make the final task $P_T$ a sharp spatial truncation $\Pi_{[0, N)}$ keeping coordinates $0 \le x < N$. Start with a smooth compactly supported wave packet $w_0$ of width $L_0 = 152 R$ (a normalized 3-fold box convolution) placed so that $m = R K$ shifts carry its flat top right onto the cutoff $N$.
3. **The $H^{1/2}$ norm diverges logarithmically at a jump.** For cycles $k \ll m$, the packet glides smoothly inside $[0, N)$ with tiny forgetting. At cycle $k = m$, truncation slices the packet into a cliff of height $\Theta(1/\sqrt{L_0}) = \Theta(\sqrt{T/m})$ right at $N$. Because a jump discontinuity has logarithmically divergent $H^{1/2}$ energy ($\sum_{h=1}^{L_0} \frac{1}{h} \approx \ln L_0$), forgetting spikes to $\Omega\!\left(\frac{1}{L_0}\ln L_0\right) = \Omega\!\left(\frac{T}{m}\ln\frac{m}{T}\right)$. Taking $K = R^3$ and $m = R^4$ suppresses backward leakage across all $m - 1$ earlier truncations to $O(\ln R / R^2)$, strictly smaller than the $\Omega(\sqrt{\ln R / R})$ signal amplitude.

## How this fits with known forgetting bounds

| Regime / Quantity | Known rate | Compatibility with this disproof |
| --- | --- | --- |
| Time-averaged forgetting over $m$ cycles | $\le (T+1)/(2m) = O(T/m)$ | Consistent: forgetting stays $O(T/m)$ on early cycles and spikes only during the $\Theta(R)$-cycle cliff crossing. |
| Jeong et al. (2023) last-iterate forgetting | $O(T^2/m)$ | Consistent: $\frac{T}{m}\ln\frac{m}{T} \ll \frac{T^2}{m}$ in our regime $m = T^{4/3}$. |
| Jeong et al. (2023) successive cycle difference | $\|(U^m - U^{m+1})w_0\|_2^2 = O(T/m)$ | Consistent: the smooth packet shifts by $1$ inside $[0, N)$, giving difference norm squared $O(1/L_0^2) = O(T^2/m^2)$. |
| Evron et al. (2022) $T=2$ or symmetric cycles | $O(T/m)$ | Consistent: Bloch holonomy requires $K = T - 1 \ge 2$ ($T \ge 3$) and non-normal $U$. |
| Reich–Zalas (2023) fixed subspaces as $m \to \infty$ | $o(1/m)$ | Consistent: after the packet crosses $N$, truncation annihilates it; our family scales $T, m, d$ jointly. |
| **Worst-case last-iterate forgetting (this work)** | **$\Omega\!\left(\frac{T}{m}\ln\frac{m}{T}\right)$** | **Disproves any universal $C T/m$ bound.** |

## Verification and scope

[Lean](Solution.lean) formally verifies the complete disproof—including both `disproof_universal` (arbitrary positive row counts) and `disproof_square` (square real projections $X_i = I_d - P_i$)—with zero `sorry`, zero warnings, and only the standard axioms `[propext, Classical.choice, Quot.sound]`. See the [scope audit](review/scope.md) for the exact correspondence and independent replay receipt, the [literature audit](review/literature.md) for prior-work coverage through December 22, 2026, the [full proof](manuscript.md) for self-contained derivations, and the [worked exercise](exercise.md) for a small concrete calculation and scaling predictions. What remains open is the exact sharp worst-case exponent between our $\Omega\!\left(\frac{T}{m}\ln\frac{m}{T}\right)$ lower bound and Jeong et al.'s $O(T^2/m)$ upper bound.
