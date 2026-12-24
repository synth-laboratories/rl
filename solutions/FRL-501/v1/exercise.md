# Worked Exercise: Bloch Holonomy, the $H^{1/2}$ Cliff, and Cyclic Scaling

In cyclic continual linear regression, each pass visits tasks $1, \dots, T$ in fixed order by applying orthogonal projections $P_1, \dots, P_T$ onto $\ker(X_1), \dots, \ker(X_T)$. For a single complex $\mathbb{C}^2$ block at frequency $p \in [0, 1)$ and $K = T - 1 \ge 2$ steps, define unit vectors
$$
v_j(p) := \begin{pmatrix} \sqrt{1 - p} \\ \sqrt{p}\, e^{i 2\pi j / K} \end{pmatrix}, \qquad P_j(p) := v_j(p) v_j(p)^*, \qquad j = 1, \dots, K.
$$
Assemble $M$ such blocks for $p_q = q/M$ ($q = 0, \dots, M-1$) and let $P_T$ project onto vectors whose inverse DFT is supported on $\{0, \dots, N-1\}$.

---

## Questions

1. **Equator holonomy ($p = 1/2$).** Compute the exact single-step overlap $v_j(1/2)^* v_{j-1}(1/2)$ and full-cycle eigenvalue $\lambda(1/2) = \bigl(v_1(1/2)^* v_0(1/2)\bigr)^K$ for general $K \ge 2$, and evaluate $\lambda(1/2)$ explicitly for $K = 2, 3, 4$. Explain why the sign of $\lambda(1/2)$ represents a unit right shift at the Nyquist frequency $p = 1/2$, while $|\lambda(1/2)|$ measures per-cycle damping.
2. **Exact $H^{1/2}$ cliff on $\mathbb{Z}/8\mathbb{Z}$.** Set $K = 4$ ($T = 5$), $M = 8$, $N = 4$, and consider the unit-norm step profile $v = \frac{1}{2}\mathbf{1}_{[0, 4)} \in \operatorname{im}(\Pi_{[0, 4)})$. Compute the Lemma 3(2) cliff lower bound $\frac{K}{48 T}\sum_{h=1}^{4} \frac{1}{h^2}\sum_{x=4-h}^{3} |v[x]|^2$, and generalize it to a flat top of height $1/\sqrt{H}$ on $[N-H, N-1]$ to explain where the $\frac{\ln H}{H}$ blowup comes from.
3. **Smooth wave packet check ($L_0 = 4$).** Compute the 3-fold box convolution $a = b * b * b$ for $b = \mathbf{1}_{[0, 4)}$. Verify the middle-third lower bound $a[x] \ge L_0^2 / 2$ on $x \in [3, 6]$ and the norm bounds $\frac{1}{4} L_0^5 \le \|a\|_2^2 \le L_0^5$.
4. **Falsifiable scaling prediction.** Suppose an engineer runs cyclic linear regression on the Bloch-cliff family in the certified regime ($1 \ll m/T$ and $K \gg (m/T)^2$, with packet width retuned to $L_0 = 152\, m / (T - 1)$ and cutoff $N = x_c + m$):
   - *(a)* Holding a large task count $T$ fixed, what happens to the ratio $\frac{m}{T}\operatorname{Forg}(w_{mT})$ when the cycle count $m$ is doubled (while retuning $L_0$ and $N$ to keep the cliff aligned at cycle $2m$)?
   - *(b)* Holding a large cycle count $m = R^4$ fixed (with even $R \ge 26{,}000{,}000$), what happens to the certified forgetting lower bound when the task count $T = K + 1$ is doubled from $K = R^3$ to $K' = 2 R^3$ (retuning $L_0' = L_0/2$)? What if instead $m$ grows with $T$ along $m = T^{4/3}$?
5. **Common mistake.** Why does the exact telescoping bound $\frac{1}{m}\sum_{k=0}^{m-1} \operatorname{Forg}(w_{kT}) \le \frac{T+1}{2m}$ (which *is* true for every admissible instance!) fail to imply $\operatorname{Forg}(w_{mT}) \le C\, T/m$? And why does the self-adjoint estimate $\|U^m w_0\|_2^2 - \|U^{m+1} w_0\|_2^2 \le \frac{1}{em}$ break down here?

---

## Worked answers
**1.** At $p = 1/2$ (the equator of the Bloch sphere),
$$
v_j(1/2)^* v_{j-1}(1/2) = \frac{1 + e^{-i 2\pi / K}}{2} = \cos\!\left(\frac{\pi}{K}\right) e^{-i\pi / K}.
$$
Raising to the $K$-th power gives the exact cycle multiplier
$$
\lambda(1/2) = \cos^K\!\left(\frac{\pi}{K}\right) e^{-i\pi} = -\cos^K\!\left(\frac{\pi}{K}\right).
$$
- For $K = 2$: $\lambda(1/2) = -\cos^2(\pi/2) = 0$ (orthogonal equatorial steps annihilate the state).
- For $K = 3$: $\lambda(1/2) = -\cos^3(\pi/3) = -1/8$.
- For $K = 4$: $\lambda(1/2) = -\cos^4(\pi/4) = -1/4$.
- For large $K$: $\cos^K(\pi/K) = \exp\!\bigl(-\frac{\pi^2}{2K} + O(K^{-3})\bigr) \to 1$ (e.g., at $K = 100$, $\lambda(1/2) \approx -0.9518$).

Under the unitary DFT $\hat{v}[q] = \frac{1}{\sqrt{M}}\sum_x v[x] e^{-i 2\pi q x / M}$, the exact unit right shift $(S_0 v)[x] = v[(x-1)\bmod M]$ has multiplier $e^{-i 2\pi p_q}$, which equals $e^{-i\pi} = -1$ at $p = 1/2$. The minus sign is the Berry phase $-\Omega/2 = -\pi$ of the equatorial hemisphere ($\Omega = 2\pi$), so the $K$-step projection loop transports waves right by $1$ spatial index per cycle while losing only $O(1/K)$ amplitude.

**2.** For $v = \frac{1}{2}\mathbf{1}_{[0, 4)}$ on $\mathbb{Z}/8\mathbb{Z}$, every $x \in [4 - h, 3]$ has $|v[x]|^2 = 1/4$, and there are exactly $h$ such indices for each $h \in \{1, 2, 3, 4\}$. Thus
$$
\sum_{h=1}^{4} \frac{1}{h^2}\sum_{x=4-h}^{3} |v[x]|^2
= \sum_{h=1}^{4} \frac{1}{h^2}\cdot \frac{h}{4}
= \frac{1}{4}\left(1 + \frac{1}{2} + \frac{1}{3} + \frac{1}{4}\right)
= \frac{25}{48} \approx 0.52083.
$$
Multiplying by $\frac{K}{48 T} = \frac{4}{48 \cdot 5} = \frac{1}{60}$ yields the Lemma 3(2) lower bound $\frac{5}{576} \approx 0.00868$ (while the exact $H^{1/2}$ forgetting of this vector is $F(v) \approx 0.10214$).

More generally, if $|v[x]| \ge c / \sqrt{H}$ for all $x \in [N - H, N - 1]$ with $v$ zero on $[N, N + H - 1]$, then for every $h \in \{1, \dots, H\}$ there are $h$ pairs $(x, x + h)$ straddling the cliff $N$, each contributing $|v[x+h] - v[x]|^2 = |v[x]|^2 \ge c^2 / H$. Weighting by $1/h^2$ gives
$$
\sum_{h=1}^{H}\frac{1}{h^2}\cdot h\cdot \frac{c^2}{H} = \frac{c^2}{H}\sum_{h=1}^{H}\frac{1}{h} \ge \frac{c^2 \ln(H + 1)}{H}.
$$
When $H = L_0 = \Theta(m/T)$, $\frac{1}{H}$ is $\Theta(T/m)$ and the harmonic sum supplies the extra $\ln(m/T)$ factor that defeats $O(T/m)$.

**3.** For $L_0 = 4$, counting triples $(x_1, x_2, x_3) \in \{0, 1, 2, 3\}^3$ with sum $x$ gives
$$
a = (1,\; 3,\; 6,\; \mathbf{10},\; \mathbf{12},\; \mathbf{12},\; \mathbf{10},\; 6,\; 3,\; 1) \qquad (x = 0, \dots, 9).
$$
- Sum: $1 + 3 + 6 + 10 + 12 + 12 + 10 + 6 + 3 + 1 = 64 = 4^3 = L_0^3$.
- Squared $\ell^2$ norm: $2(1^2 + 3^2 + 6^2 + 10^2 + 12^2) = 2(1 + 9 + 36 + 100 + 144) = 580$, which lies strictly inside $[L_0^5 / 4, L_0^5] = [256, 1024]$.
- Middle third $x \in [L_0 - 1, 2 L_0 - 2] = [3, 6]$: entries $(10, 12, 12, 10)$ all satisfy $a[x] \ge 10 > 8 = L_0^2 / 2$, matching $a[3 + t] = \frac{4 \cdot 5}{2} + t(3 - t) = 10 + t(3 - t)$.

**4.**
- *(a) Doubling $m$ at fixed large $T$:* Under a universal $O(T/m)$ rate, doubling $m$ at fixed $T$ must cut worst-case forgetting by at least a factor of $2$ (so $\frac{m}{T}\operatorname{Forg}$ stays uniformly bounded). In our Bloch-cliff family (for $1 \ll m/T \ll T^{1/2}$, well below the saturation scale $T e^{\Theta(T)}$), doubling $m$ doubles $R = m/K$ and adds a positive constant increment $+\Theta(\ln 2)$ to $\frac{m}{T}\operatorname{Forg}$ (empirically $+0.00133$ per doubling of $R$ in `check_bloch_scaling.c` at $K = 200$). Thus worst-case forgetting decays strictly *slower* than $1/m$, scaling as $\Omega\!\left(\frac{T}{m}\ln\frac{m}{T}\right)$.
- *(b) Doubling $T$ at fixed $m$, and scaling $m = T^{4/3}$:* Holding $m = R^4$ fixed and doubling $K = R^3 \mapsto K' = 2 R^3$ halves $R' = m / K' = R / 2$ (and makes backward leakage $O(R'\ln m / K')$ strictly smaller). Retuning $L_0' = 152 R' = L_0 / 2$ doubles the peak squared amplitude $1/L_0$ while decreasing $\ln R$ by $\ln 2$, so the certified proxy bound changes by a factor of $2\bigl(1 - \frac{\ln 2}{\ln R}\bigr) \to 2$. Along the joint scaling $m = T^{4/3}$ ($T = R^3 + 1$, $m = R^4$), doubling $T$ multiplies $T/m$ by $\approx 2^{-1/3}$ while increasing the normalized ratio $\operatorname{Forg}(w_{mT}) / (T/m) = \Omega(\ln T)$ by $+\Theta(\ln 2)$, driving $\operatorname{Forg}/(T/m) \to \infty$.

**5.** **The common mistake** is treating the average of a non-monotone sequence as a bound on its final term—or assuming a non-normal product of projections $U = P_T \cdots P_1$ dissipates energy smoothly like a self-adjoint contraction.
- *Why time averaging hides the spike:* Forgetting $k \mapsto \operatorname{Forg}(w_{kT})$ is **not monotone** in $k$. In the Bloch-cliff family, forgetting is tiny ($O(T/m)$) during the first $m - \Theta(R)$ cycles while the smooth packet travels across $[0, N)$, then surges to $\Omega\!\left(\frac{T}{m}\ln\frac{m}{T}\right)$ during the short $\Theta(R)$-cycle window when the packet hits the cutoff $N$, and collapses afterward once the packet passes $N$. Because the spike lasts only a $\Theta(R/m) = \Theta(1/T)$ fraction of the $m$ cycles, its contribution to the time average $\frac{1}{m}\sum_{k=0}^{m-1} \operatorname{Forg}(w_{kT})$ is $O\!\left(\frac{1}{T}\cdot \frac{T}{m}\ln R\right) = O(\frac{\ln R}{m}) \ll \frac{T}{m}$.
- *Why the self-adjoint energy-drop bound fails:* For a self-adjoint contraction $A$ ($0 \preceq A \preceq I$), spectral calculus gives $\max_{\lambda \in [0, 1]} \lambda^{2m}(1 - \lambda^2) \le \frac{1}{em}$, forcing $\|A^m w_0\|_2^2 - \|A^{m+1} w_0\|_2^2 \le \frac{1}{em}$. By contrast, our non-normal shift-and-truncate operator $U = \Pi_{[0, N)} S$ stores almost all initial energy $\|w_0\|_2^2 = 1$ with virtually zero dissipation for $m - \Theta(R)$ cycles, and then dumps $\Theta(1/L_0) = \Theta(T/m)$ energy in a single cycle at $k = m$ when the flat top slides off the cliff $N$.
