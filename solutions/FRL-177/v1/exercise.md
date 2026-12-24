# Worked Example: Regularity Regimes, Exact Bellman Updates, and Fiber-Dropping Vector Statistics

To make the sharp boundaries between Theorems 1, 2, 3A, 3B, 4, and Section 7 concrete, we test specific return statistics $U : \mathcal{F} \to \mathbb{R}^m$ on elementary finitely supported laws and one-step undiscounted backups $\nu = \sum_{i=1}^n p_i \tau_{r_i} \nu_i$.

## Common Mistake

A frequent intuition from Rowland et al. (2019) and Garivier (2026) is that every "reasonable" continuous Bellman-closed vector statistic $U : \mathcal{F} \to \mathbb{R}^m$ must be built solely out of moments, exponential polynomials, or support endpoints $(\min\mathrm{supp}, \max\mathrm{supp})$. That intuition fails in **two opposite ways**:

1. **Too weak at $m = 1$ under standard probability topologies.** Even though the mean $\mathbb{E}_\nu[X]$ is Bellman-closed and $W_1$-continuous, it is **not** weakly continuous: a vanishing mass $1/n$ moved to $x_n = n$ converges weakly to $\delta_0$ while shifting the mean by $+1$. By Theorem 3A (Corollary 3A.1), *every* weakly continuous scalar Bellman-closed statistic is constant.
2. **Too narrow at $m \ge 2$ when boundary weights $p_i = 0$ are excluded.** Support-based statistics fail continuity at $p_i = 0$ (where a new atom disappears from the support), yet remain open-simplex continuous on $\Delta^\circ_k \times \mathbb{R}^k$. While $m = 1$ still collapses rigidly to five families (Theorem 4), already at $m = 2$ one obtains the open-simplex-continuous periodic arc-envelope $U_{T,\theta}$, and at $m = 4$ the open-simplex-continuous hybrid moment statistic $U_{\mathrm{hyb}}$ whose canonical fiber dimension genuinely drops from $2$ to $1$.

## Questions

1. **Matrix-exponential recursion (Theorem 2, Eq. (4.2)).** Consider the $d = 2$ translation-invariant subspace $W = \mathrm{span}_{\mathbb{R}}\{1, f_1(x), f_2(x)\}$ with $f_1(x) = \cos(\omega x)$ and $f_2(x) = \sin(\omega x)$ ($\omega > 0$). Compute the unique generator matrix $M \in \mathbb{R}^{3 \times 3}$ with zero first row such that $\exp(r M)(1, f_1(x), f_2(x))^\top = (1, f_1(x + r), f_2(x + r))^\top$, write out the exact one-step Bellman update for $q(\nu) = (\int \cos(\omega x)\,d\nu, \int \sin(\omega x)\,d\nu)$, and explain why $q$ is weakly continuous for $m = 2$ whereas no non-constant weakly continuous Bellman-closed statistic exists for $m = 1$.
2. **Tail-probe separation of Weak, $W_1$, and $W_2$ continuity (Theorems 3A & 3B).** Let $\eta_n := (1 - \lambda_n)\delta_0 + \lambda_n \delta_n$ for $n \ge 1$.
   - Set $\lambda_n = 1/n$ and compute $\lim_n \mathbb{E}_{\eta_n}[\phi]$ for any $\phi \in C_b(\mathbb{R})$, $W_1(\eta_n, \delta_0)$, and $\mathbb{E}_{\eta_n}[X]$.
   - Set $\lambda_n = 1/n^2$ and compute $W_1(\eta_n, \delta_0)$, $W_2(\eta_n, \delta_0)$, $\mathbb{E}_{\eta_n}[X]$, and $\mathbb{E}_{\eta_n}[X^2]$.
   - Verify how these sequences witness the sharp degree threshold $\ell \le \lfloor p \rfloor$ of Theorem 3B, and explain why $U(\nu) = \mathbb{E}_\nu[X^2]$ cannot be $W_2$-continuous and Bellman-closed at $m = 1$ even though $\lfloor 2 \rfloor = 2$.
3. **Exact Bellman backup for the periodic arc-envelope $U_{T,\theta}$ (Example 7.2, $m = 2$).** Set $T = 1$ and $\theta = 1/2$. Let $\nu_1 = \frac12\delta_{0.1} + \frac12\delta_{0.2}$ and $\nu_2 = \frac12\delta_{0.7} + \frac12\delta_{0.8}$.
   - Compute $U_{1, 1/2}(\nu_1)$ and $U_{1, 1/2}(\nu_2)$.
   - Compute $U_{1, 1/2}\bigl(\frac12 \tau_0 \nu_1 + \frac12 \tau_{0.2} \nu_2\bigr)$ directly from the mixed law **and** from $(U_{1, 1/2}(\nu_1), U_{1, 1/2}(\nu_2))$ alone via the arc-decoding update.
   - Repeat for $\frac12 \tau_0 \nu_1 + \frac12 \tau_{0.85} \nu_2$, showing collapse to $(0, 0)$.
4. **Canonical fiber-dimension drop in $U_{\mathrm{hyb}}$ (Example 7.3(2), $m = 4$).** Fix $\theta = 2$, and consider
   $$\nu_1 = \frac13 \delta_0 + \frac13 \delta_{0.5} + \frac13 \delta_1, \qquad \nu_2 = \frac12 \delta_0 + \frac12 \delta_1.$$
   - Compute $U_{\mathrm{hyb}}(\nu_1)$ and $U_{\mathrm{hyb}}(\nu_2)$, and explain why $\nu_1$ and $\nu_2$ lie in **different** strata of the canonical bundle $\mathcal{B}_{U_{\mathrm{hyb}}}$ even though both have support range $[0, 1]$ of diameter $L = 1 < 2$.
   - Compute the one-step backup $U_{\mathrm{hyb}}\bigl(\frac12 \tau_0 \nu_1 + \frac12 \tau_{1.5} \nu_2\bigr)$, and identify the canonical fiber dimensions before and after the backup.
5. **Exact Bellman update vs. discontinuity of $U_{\mathrm{bot},1}$ (Example 7.1, $m = 2$).** For $U_{\mathrm{bot},1}(\nu) = (\min\mathrm{supp}(\nu),\ \nu(\min\mathrm{supp}(\nu)))$, evaluate the one-step backup for $p = (0.3, 0.7)$, $r = (2, 3)$, $\nu_1 = 0.4\,\delta_1 + 0.6\,\delta_3$, and $\nu_2 = 0.5\,\delta_0 + 0.5\,\delta_2$. Then exhibit a sequence in $\Delta^\circ_2 \times \mathbb{R}^2$ demonstrating that $U_{\mathrm{bot},1}$ fails open-simplex continuity.

## Worked answers

**1.** Differentiating $(1, \cos(\omega(x + r)), \sin(\omega(x + r)))^\top$ with respect to $r$ at $r = 0$ gives $(0, -\omega\sin(\omega x), \omega\cos(\omega x))^\top$, so the unique generator matrix with zero first row is
$$M = \begin{pmatrix} 0 & 0 & 0 \\ 0 & 0 & -\omega \\ 0 & \omega & 0 \end{pmatrix}, \qquad \exp(rM) = \begin{pmatrix} 1 & 0 & 0 \\ 0 & \cos(\omega r) & -\sin(\omega r) \\ 0 & \sin(\omega r) & \cos(\omega r) \end{pmatrix}.$$
Thus $A(r) = R(\omega r)$ (counterclockwise rotation by $\omega r$) and $b(r) = (0, 0)^\top$, yielding the exact affine Bellman recursion
$$q\!\left(\sum_{i=1}^n p_i \tau_{r_i} \nu_i\right) = \sum_{i=1}^n p_i R(\omega r_i)\, q(\nu_i).$$
Because $\cos(\omega x), \sin(\omega x) \in C_b(\mathbb{R})$, $q : \mathcal{F} \to \overline{\mathbb{D}} \subset \mathbb{R}^2$ is weakly continuous. For $m = 1$, Theorem 3A requires $d = 2r \le m = 1$, forcing $r = 0$ and $d = 0$ (no nontrivial 1-dimensional bounded translation-invariant subspace exists without $1$, because any real eigenvalue $\alpha \ne 0$ or polynomial degree $\ge 1$ is unbounded, while any oscillatory frequency $\omega > 0$ requires the 2-dimensional sine–cosine pair). Hence every weakly continuous scalar Bellman-closed statistic is constant.

**2.** For $\eta_n = (1 - \lambda_n)\delta_0 + \lambda_n \delta_n$:
- With $\lambda_n = 1/n$: for every $\phi \in C_b(\mathbb{R})$, $|\int \phi\,d\eta_n - \phi(0)| = \frac{1}{n}|\phi(n) - \phi(0)| \le \frac{2\|\phi\|_\infty}{n} \to 0$, so $\eta_n \Rightarrow \delta_0$ weakly. However, $W_1(\eta_n, \delta_0) = \frac{1}{n} \cdot n = 1 \not\to 0$, and $\mathbb{E}_{\eta_n}[X] = 1 \ne 0 = \mathbb{E}_{\delta_0}[X]$ (confirming the mean is not weakly continuous).
- With $\lambda_n = 1/n^2$: $W_1(\eta_n, \delta_0) = \frac{1}{n^2} \cdot n = \frac{1}{n} \to 0$, whereas $W_2(\eta_n, \delta_0) = (\frac{1}{n^2} \cdot n^2)^{1/2} = 1 \not\to 0$. Here $\mathbb{E}_{\eta_n}[X] = \frac{1}{n} \to 0$ ($W_1$-continuous), while $\mathbb{E}_{\eta_n}[X^2] = \frac{1}{n^2} \cdot n^2 = 1 \ne 0 = \mathbb{E}_{\delta_0}[X^2]$ (confirming the second moment is not $W_1$-continuous).
- More generally, taking $\lambda_n = n^{-p}$ kills weak/$W_q$ distance for $q < p$ while keeping $|x|^p$ bounded away from $0$, forcing polynomial degree $\le \lfloor p \rfloor$ under $W_p$-continuity. For $m = 1$ and $p = 2$, $x^2$ satisfies the growth bound $O(1 + |x|^2)$, **but** $\mathrm{span}\{1, x^2\}$ is not translation-invariant (shifting $x \mapsto x + r$ generates $2rx$, forcing $x \in W$ and $\dim W \ge 3$, hence $d \ge 2 > m = 1$). By Corollary 3B.1, even under $W_2$-continuity, every non-constant scalar Bellman-closed map is a continuous strictly monotone transform of the mean $\mathbb{E}_\nu[X]$.

**3.** With $T = 1$, $\theta = 1/2$:
- For $\nu_1$, $\mathrm{supp}(\nu_1) = \{0.1, 0.2\}$ has minimal arc $[0.1, 0.2]$ of length $L_1 = 0.1 < 0.5$, midpoint $c_1 = 0.15$, radius $1 - L_1/\theta = 0.8$, so
  $$U_{1, 1/2}(\nu_1) = 0.8\,(\cos(0.3\pi),\ \sin(0.3\pi)) \approx (0.470228,\ 0.647214).$$
- For $\nu_2$, $\mathrm{supp}(\nu_2) = \{0.7, 0.8\}$ has minimal arc $[0.7, 0.8]$ of length $L_2 = 0.1$, midpoint $c_2 = 0.75$, radius $0.8$, so
  $$U_{1, 1/2}(\nu_2) = 0.8\,(\cos(1.5\pi),\ \sin(1.5\pi)) = (0,\ -0.8).$$
- For $\nu = \frac12\tau_0\nu_1 + \frac12\tau_{0.2}\nu_2$, the support modulo $1$ is $\{0.1, 0.2\} \cup \{0.9, 0.0\} = \{0.0, 0.1, 0.2, 0.9\}$. The circular gaps are $0.1, 0.1, 0.7, 0.1$; the largest gap is $0.7$ from $0.2$ to $0.9$, so the minimal enclosing arc is $[0.9, 1.2] \bmod 1$ of length $L = 1 - 0.7 = 0.3 < 0.5$, midpoint $c = 1.05 \equiv 0.05 \pmod 1$, radius $1 - 0.3/0.5 = 0.4$, yielding
  $$U_{1, 1/2}(\nu) = 0.4\,(\cos(0.1\pi),\ \sin(0.1\pi)) \approx (0.380423,\ 0.123607).$$
  From $(U_{1,1/2}(\nu_1), U_{1,1/2}(\nu_2))$ alone, decoding radii and angles recovers the endpoint pairs $\{0.1, 0.2\}$ and $\{0.7, 0.8\}$, shifting the second by $+0.2 \bmod 1$ gives $\{0.9, 0.0\}$, and taking the minimal enclosing arc of the union produces the identical vector $(0.380423, 0.123607)$ without knowing any interior atoms or weights.
- For $\frac12\tau_0\nu_1 + \frac12\tau_{0.85}\nu_2$, shifting $\{0.7, 0.8\}$ by $+0.85 \bmod 1$ gives $\{0.55, 0.65\}$, so the combined support modulo $1$ is $\{0.1, 0.2, 0.55, 0.65\}$ with circular gaps $0.1, 0.35, 0.1, 0.45$. The maximal gap is $0.45$, so $L = 1 - 0.45 = 0.55 \ge 0.5 = \theta$, and $U_{1, 1/2}$ collapses cleanly to $(0, 0)$.

**4.** With $\theta = 2$:
- For $\nu_1$: $a = 0$, $b = 1$, $L = 1$, $\theta - L = 1$, $m_1 = 0.5$, $m_2 = \frac{0 + 0.25 + 1}{3} = \frac{5}{12}$, so
  $$U_{\mathrm{hyb}}(\nu_1) = \bigl(0.5,\ 1,\ 0,\ \arctan(5/12)\bigr) \approx (0.5,\ 1,\ 0,\ 0.394791).$$
- For $\nu_2$: $a = 0$, $b = 1$, $L = 1$, $\theta - L = 1$, $m_1 = 0.5$, $m_2 = 0.5$, so
  $$U_{\mathrm{hyb}}(\nu_2) = \bigl(0.5,\ 1,\ 0,\ \arctan(1/2)\bigr) \approx (0.5,\ 1,\ 0,\ 0.463648).$$
  Although both have support range $[0, 1]$, every law supported on $[0, 1]$ satisfies $m_2 \le (a+b)m_1 - ab = m_1$ with equality **if and only if** $\mathrm{supp}(\nu) \subseteq \{0, 1\}$. Thus $\nu_2$ saturates the upper boundary chord $m_2 = m_1$ and cannot absorb $\nu_1$ in any nontrivial mixture ($\nu_1 \not\preceq \nu_2$): in the canonical bundle $\mathcal{B}_{U_{\mathrm{hyb}}}$, $\nu_2$ lies in the **1-dimensional** 2-point boundary stratum $\{0, 1\}$ (where $m_1$ alone determines $m_2 = m_1$), whereas $\nu_1$ lies in the **2-dimensional** open interior stratum $([0, 1], |\mathrm{supp}| \ge 3)$ (where $(m_1, m_2)$ vary freely over the open lens $m_1^2 < m_2 < m_1$).
- Under $\nu = \frac12\tau_0\nu_1 + \frac12\tau_{1.5}\nu_2$, the shifted support of $\tau_{1.5}\nu_2$ is $\{1.5, 2.5\}$, so $\nu$ has $a = 0$, $b = 2.5$, $L = 2.5 \ge 2 = \theta$, and $m_1 = \frac12(0.5) + \frac12(0.5 + 1.5) = 1.25$. Hence
  $$U_{\mathrm{hyb}}(\nu) = (1.25,\ 0,\ 0,\ 0),$$
  landing in the collapsed top stratum $\top$ whose canonical fiber dimension is **$1$** (tracking only $m_1$ via $\varphi(m_1, m_2) = m_1$). Thus mixing $\nu_1$ (canonical fiber dimension $2$) with $\tau_{1.5}\nu_2$ genuinely drops canonical fiber dimension from $2$ to $1$.

**5.** Here $U_{\mathrm{bot},1}(\nu_1) = (1, 0.4)$ and $U_{\mathrm{bot},1}(\nu_2) = (0, 0.5)$. Shifting by $r = (2, 3)$ places both shifted minima at $1 + 2 = 3$ and $0 + 3 = 3$. Therefore the backup minimum is $a = \min(3, 3) = 3$, and its exact probability sums both active branches attaining $3$:
$$w = 0.3 \cdot 0.4 + 0.7 \cdot 0.5 = 0.12 + 0.35 = 0.47, \qquad U_{\mathrm{bot},1}\bigl(0.3\,\tau_2\nu_1 + 0.7\,\tau_3\nu_2\bigr) = (3,\ 0.47).$$
To see that $U_{\mathrm{bot},1}$ fails open-simplex continuity on $\Delta^\circ_2 \times \mathbb{R}^2$, take fixed strictly positive weights $p = (\frac12, \frac12) \in \Delta^\circ_2$ and locations $x^{(n)} = (0, \frac{1}{n}) \to (0, 0)$. For every $n \ge 1$, $\pi_2(p, x^{(n)}) = \frac12\delta_0 + \frac12\delta_{1/n}$ has $U_{\mathrm{bot},1} = (0, \frac12)$, whereas at the limit $\pi_2(p, (0, 0)) = \delta_0$ the two atoms coalesce and $U_{\mathrm{bot},1}(\delta_0) = (0, 1) \ne (0, \frac12)$.
