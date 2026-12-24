# Worked Examples: Balanced Simplex Discrepancy, Global Strong Convexity, and Signed Drift Accumulation

To make every mechanism of Theorem 1 and Corollary 2 concrete in exact arithmetic, we trace two explicit instances of the balanced simplex construction (Lemma 1) and one concrete full parameter tuple for the coupled strongly convex objective (Lemmas 2–6).

### Instance A: Non-Divisible Balanced Simplex Partition ($(n, p) = (10, 8)$, $\nu = 1$)

Take $n = 10$ components and $p = 8$ coordinates (so $p \nmid n$, $q = \lfloor 10/8 \rfloor = 1$, $r = 10 \bmod 8 = 2$). Using the modulo-$p$ partition $g(i) = i \bmod 8$ for $i \in \{0, \dots, 9\}$:
- Groups $G_0 = \{0, 8\}$ and $G_1 = \{1, 9\}$ have cardinality $n_0 = n_1 = 2$, so $\pi_0 = \pi_1 = \frac{1}{5}$.
- Groups $G_2 = \{2\}, \dots, G_7 = \{7\}$ each have cardinality $n_j = 1$, so $\pi_2 = \dots = \pi_7 = \frac{1}{10}$.
- Each vector is $b_i = e_{g(i)} - \pi \in \mathbb{R}^8$, and the maximum block length allowed by Lemma 1(3) is $\lfloor p / 8 \rfloor = 1$.

### Instance B: Repeated vs. Distinct Block Sums ($(n, p) = (16, 16)$, $\nu = 1$, $m = 2$)

Take $n = p = 16$ (so $g(i) = i$, $\pi_j = \frac{1}{16}$ for all $j$, $b_i = e_i - \frac{1}{16} \mathbf{1} \in \mathbb{R}^{16}$), block length $m = \lfloor 16 / 8 \rfloor = 2$, and weights $(a_1, a_2) = (\frac{1}{2}, 1)$. Lemma 1(3) guarantees $\|a_1 b_{i_1} + a_2 b_{i_2}\|_2^2 \ge \frac{m}{8} \nu^2 = \frac{1}{4}$ for **every** pair $(i_1, i_2) \in \{0, \dots, 15\}^2$, whether $i_1 \neq i_2$ or $i_1 = i_2$.

### Instance C: Full Coupled Strongly Convex Objective ($L = 16, \mu = 1, \nu = 1, n = 16, d = 19, K = 16$)

Here $\kappa = L / \mu = 16$, $p = \min(d - 3, n) = 16$, and $d - p - 3 = 0$ (empty $\zeta$-block). The construction parameters are:
$$\alpha = \frac{L}{4} = 4, \qquad \tilde{\mu} = 2\mu = 2, \qquad \eta_{\min} = \frac{1}{4 \cdot 1 \cdot 16 \cdot 16} = \frac{1}{1024}, \qquad R_x = \frac{1 \cdot \sqrt{16}}{96 \cdot 1 \cdot 16 \cdot 16} = \frac{1}{6144},$$
$$c_0 = \frac{\sqrt{4 \cdot 2}}{8 R_x} = \frac{\sqrt{2}}{4 R_x} = 1536\sqrt{2}, \qquad R_y = \frac{4 c_0 R_x^2}{\tilde{\mu}} = \frac{R_x}{\sqrt{2}} = \frac{1}{6144\sqrt{2}}.$$
The exact identities (1) become $c_0 R_x = \frac{\sqrt{2}}{4}$, $c_0 R_y = \frac{1}{4}$, $\frac{c_0 R_x^2}{R_y} = \frac{1}{2}$, and $\frac{c_0 R_x^2}{\tilde{\mu}} = \frac{R_y}{4} = \frac{1}{24{,}576\sqrt{2}}$. The step-size interval $[\eta_{\min}, \frac{2}{L}) = [\frac{1}{1024}, \frac{1}{8})$ splits into Sub-regime (a) $[\frac{1}{1024}, \frac{1}{18}]$, Sub-regime (b) $(\frac{1}{18}, \frac{1}{9}]$, and Sub-regime (c) $(\frac{1}{9}, \frac{1}{8})$.

## Common Mistakes

1. **Attempting a quadratic counterexample with identical Hessians:** On $f_i(w) = \frac{1}{2} w^\top A w + \langle b_i, w \rangle$, the epoch error is linear in the simplex vectors $b_{\sigma(j)}$, so alternating a permutation with its reverse (FlipFlop) cancels the leading $O(\eta^2)$ drift between consecutive epochs and breaks the lower bound. The signed coupling $\chi(y)\psi(x)$ solves this because $\chi'(y)\psi(x) \ge 0$ always pushes $y_t$ strictly in the negative direction, preventing any inter-epoch cancellation.
2. **Assuming $\psi(x)$ introduces non-radial drift into the $x$-update:** A general nonlinear function $\psi(x)$ would produce a gradient $\nabla \psi(x)$ unaligned with $x$, preventing exact linear unrolling $x_{s+m} = P_{s,m} x_s - \eta \sum_\ell a_{s,\ell} b_{i_{s+\ell}}$. Because $\psi(x) = c_0 R_x^2 \frac{\|x\|_2^2}{R_x^2 + \|x\|_2^2}$ is radially symmetric, $\nabla \psi(x)$ is strictly collinear with $x$, so $\chi(y_t)\nabla \psi(x_t)$ enters the $x$-update exclusively as a bounded scalar perturbation to the contraction multiplier $r_t \in (\frac{7}{16}, 1)$.
3. **Ignoring non-divisible pairs $p \nmid n$ or repeated indices across epoch boundaries:** When $p \nmid n$, a naive uniform formula $\pi_j = 1/p$ violates $\sum_{i=1}^n b_i = 0$. Weighting by exact group proportions $\pi_j = n_j / n$ preserves $\sum b_i = 0$ and $\|b_i\|_2 \le \nu$ (via $\pi_\ell \le 2\pi_j$). Likewise, when a block $[s, s + m)$ straddles an epoch boundary, indices can repeat; Lemma 1(3) handles arbitrary repetitions cleanly because repetitions only shrink the active support size $|S| \le m$, strengthening Cauchy–Schwarz.
4. **Assuming $y_t$ stays below saturation $R_y$ throughout the trajectory:** If $u_t = -y_t$ ever exceeds $R_y$, the derivative $\chi'(u_t)$ drops below $\frac{1}{3}$ and cannot be bounded uniformly from below over the entire run. Lemma 6(3) avoids this pitfall by taking the **last** visit $t^\star$ with $u_{t^\star} > R_y$: either $nK - t^\star$ is small (so geometric decay $\rho^{nK - t^\star} R_y$ alone stays above $\frac{1}{4} R_y$) or the post-saturation tail $[t^\star + 1, nK)$ has length $\ge 2m$ and remains strictly inside $[0, R_y]$ where $\chi' \ge \frac{1}{3}$, refilling $u_{nK}$ above $\frac{c_0 R_x^2}{72 \tilde{\mu}}$.

## Questions

1. **Verifying Lemma 1 on non-divisible Instance A:** For $(n, p) = (10, 8)$ and $\nu = 1$, compute $\sum_{j=0}^7 \pi_j^2$, compute $\|b_0\|_2^2$ (a size-$2$ group) and $\|b_2\|_2^2$ (a size-$1$ group) to verify $\|b_i\|_2 \le 1$, and evaluate $\|\frac{1}{2} b_0\|_2^2$ against Lemma 1(3)'s lower bound $\frac{m}{8} \nu^2 = \frac{1}{8}$.
2. **Comparing distinct vs. repeated indices on Instance B:** For $(n, p) = (16, 16)$, $\nu = 1$, $m = 2$, and weights $(a_1, a_2) = (\frac{1}{2}, 1)$, compute exact values of $\|a_1 b_{i_1} + a_2 b_{i_2}\|_2^2$ when (a) $i_1 = 0, i_2 = 1$ (distinct) and (b) $i_1 = i_2 = 0$ (repeated). Compare both to Lemma 1(3)'s guarantee $\frac{m}{8}\nu^2 = \frac{1}{4}$ and explain why repetition increases the norm.
3. **Checking the global Hessian spectrum on Instance C:** At the point $(x, y) = (R_x e_1, R_y)$ and direction $(u, v) = (e_1, 1)$ on Instance C ($\alpha = 4, \tilde{\mu} = 2, L = 16, \mu = 1$), compute exact values of $\psi(x)$, $\langle \nabla \psi(x), u \rangle$, $\langle u, \nabla^2 \psi(x) u \rangle$, $\chi(y)$, $\chi'(y)$, $\chi''(y)$, and the resulting core Hessian quadratic form $Q_{\mathrm{core}}(u, v)$. Verify that it sits strictly inside Lemma 3's bounds $\bigl[\frac{3}{4}\alpha \|u\|_2^2 + \frac{5}{8}\tilde{\mu} v^2,\; \frac{5}{4}\alpha \|u\|_2^2 + \frac{11}{8}\tilde{\mu} v^2\bigr] \subseteq [\mu(\|u\|_2^2 + v^2),\; L(\|u\|_2^2 + v^2)]$.
4. **Tracing the block length $m$ across all three sub-regimes of Case III on Instance C:** Compute $m = \max(1, \min(\lfloor p/8 \rfloor, \lfloor \frac{4}{9\eta\alpha} \rfloor))$ and verify $(1 - \eta\tilde{\mu})^m \ge \frac{1}{2}$ at three representative step sizes: (a) $\eta = \frac{1}{1024}$ (Sub-regime a), (b) $\eta = \frac{1}{12}$ (Sub-regime b), and (c) $\eta = \frac{7}{60}$ (Sub-regime c).
5. **Verifying non-cancellation in two steps from $(x_0, y_0) = (0, 0)$:** Suppose an adversary starts at $x_0 = 0, y_0 = 0$, takes step $t = 0$ with $b_{i_0} \neq 0$, and magically cancels $x$ completely back to $x_2 = 0$ at step $t = 1$. Compute $u_1 = -y_1$ and $u_2 = -y_2$ explicitly in terms of $\eta, \tilde{\mu}, \psi(-\eta b_{i_0})$, and explain why $u_2 > 0$ survives exact $x$-cancellation.

## Worked answers

**1.** For $(n, p) = (10, 8)$, $\pi = (\frac{1}{5}, \frac{1}{5}, \frac{1}{10}, \frac{1}{10}, \frac{1}{10}, \frac{1}{10}, \frac{1}{10}, \frac{1}{10})$, so
$$\sum_{j=0}^7 \pi_j^2 = 2 \cdot \frac{1}{25} + 6 \cdot \frac{1}{100} = \frac{8 + 6}{100} = \frac{7}{50}.$$
Therefore:
- For $i = 0 \in G_0$ ($\pi_0 = \frac{1}{5}$): $\|b_0\|_2^2 = 1 - 2\bigl(\frac{1}{5}\bigr) + \frac{7}{50} = \frac{37}{50} = 0.74 \le 1$.
- For $i = 2 \in G_2$ ($\pi_2 = \frac{1}{10}$): $\|b_2\|_2^2 = 1 - 2\bigl(\frac{1}{10}\bigr) + \frac{7}{50} = \frac{47}{50} = 0.94 \le 1$.
- For $m = 1$, $a_1 = \frac{1}{2}$, $i_1 = 0$: $\|\frac{1}{2} b_0\|_2^2 = \frac{1}{4} \cdot \frac{37}{50} = \frac{37}{200} = 0.185 \ge \frac{1}{8} = 0.125$.

**2.** Here $A = a_1 + a_2 = \frac{3}{2}$, $\pi_j = \frac{1}{16}$ for all $j$, so $A \pi_j = \frac{3}{32}$ and $\sum_{j=0}^{15} (A \pi_j)^2 = 16 \cdot \frac{9}{1024} = \frac{9}{64}$, while $2 A \sum_j c_j \pi_j = \frac{2 A^2}{16} = \frac{9}{32}$.
- **(a) Distinct indices ($i_1 = 0, i_2 = 1$):** $c_0 = \frac{1}{2}, c_1 = 1$, and all other $c_j = 0$, so $\sum_j c_j^2 = \frac{1}{4} + 1 = \frac{5}{4} = \frac{80}{64}$. Thus
  $$\left\|\tfrac{1}{2} b_0 + b_1\right\|_2^2 = \frac{80}{64} - \frac{18}{64} + \frac{9}{64} = \frac{71}{64} \approx 1.1094 \ge \frac{1}{4}.$$
- **(b) Repeated index ($i_1 = i_2 = 0$):** $c_0 = \frac{3}{2}$ and all other $c_j = 0$, so $\sum_j c_j^2 = \frac{9}{4} = \frac{144}{64}$. Thus
  $$\left\|\tfrac{1}{2} b_0 + b_0\right\|_2^2 = \frac{144}{64} - \frac{18}{64} + \frac{9}{64} = \frac{135}{64} \approx 2.1094 \ge \frac{1}{4}.$$
Repetition concentrates the total weight $A = \frac{3}{2}$ onto $|S| = 1$ coordinate instead of $2$, increasing $\sum c_j^2$ from $\frac{5}{4}$ to $\frac{9}{4}$ while leaving the subtraction term $2A \sum c_j \pi_j$ unchanged.

**3.** At $x = R_x e_1$ ($\|x\|_2 = R_x$, $R_x^2 + \|x\|_2^2 = 2 R_x^2$), $y = R_y$ ($\sqrt{R_y^2 + y^2} = \sqrt{2} R_y$), $u = e_1$ ($\|u\|_2 = 1$, $\langle x, u \rangle = R_x$), and $v = 1$:
- $\psi(x) = c_0 R_x^2 \cdot \frac{1}{2} = \frac{1}{2} c_0 R_x^2$,
- $\langle \nabla \psi(x), u \rangle = \frac{2 c_0 R_x^4}{(2 R_x^2)^2} R_x = \frac{1}{2} c_0 R_x$,
- $\langle u, \nabla^2 \psi(x) u \rangle = \frac{2 c_0 R_x^4}{(2 R_x^2)^3} \bigl(2 R_x^2 - 4 R_x^2\bigr) = -\frac{1}{2} c_0$,
- $\chi(y) = \frac{R_y}{\sqrt{2}}$, $\quad \chi'(y) = \frac{1}{2\sqrt{2}}$, $\quad \chi''(y) = -\frac{3}{4\sqrt{2} R_y}$.

Substituting $c_0 R_y = \frac{1}{4}$, $c_0 R_x = \frac{\sqrt{2}}{4}$, and $\frac{c_0 R_x^2}{R_y} = \frac{1}{2}$ into $Q_{\mathrm{core}}(e_1, 1)$ gives
$$Q_{\mathrm{core}}(e_1, 1) = 4 + \frac{R_y}{\sqrt{2}}\!\left(-\frac{c_0}{2}\right) + 2(1)\!\left(\frac{1}{2\sqrt{2}}\right)\!\left(\frac{c_0 R_x}{2}\right) + \left(2 - \frac{3}{4\sqrt{2} R_y} \cdot \frac{c_0 R_x^2}{2}\right) = 4 - \frac{1}{8\sqrt{2}} + \frac{1}{8} + 2 - \frac{3}{16\sqrt{2}} = \frac{49}{8} - \frac{5}{16\sqrt{2}} \approx 5.904.$$
Lemma 3's uniform bounds give $\frac{3}{4}(4) + \frac{5}{8}(2) = \frac{17}{4} = 4.25 \le 5.904 \le \frac{31}{4} = 7.75 = \frac{5}{4}(4) + \frac{11}{8}(2)$, which lies strictly inside $[\mu(\|u\|_2^2 + v^2), L(\|u\|_2^2 + v^2)] = [2, 32]$.

**4.** On Instance C, $\lfloor p / 8 \rfloor = 2$, $\alpha = 4$, $\tilde{\mu} = 2$, and $\frac{4}{9\eta\alpha} = \frac{1}{9\eta}$:
- **(a) $\eta = \frac{1}{1024}$:** $\lfloor \frac{1024}{9} \rfloor = 113 \ge 2 \implies m = 2$, and $(1 - 2/1024)^2 = (511/512)^2 \approx 0.9961 \ge \frac{1}{2}$.
- **(b) $\eta = \frac{1}{12}$:** $\lfloor \frac{12}{9} \rfloor = 1 \in [1, 2] \implies m = 1$, and $(1 - 2/12)^1 = \frac{5}{6} \approx 0.8333 \ge \frac{1}{2}$.
- **(c) $\eta = \frac{7}{60}$:** $\lfloor \frac{60}{63} \rfloor = 0 \implies m = \max(1, 0) = 1$, and $(1 - 7/30)^1 = \frac{23}{30} \approx 0.7667 \ge \frac{1}{2}$.

**5.** At $t = 0$, $x_0 = 0$ and $u_0 = 0$, so $\psi(x_0) = 0$, giving $u_1 = (1 - \eta\tilde{\mu}) \cdot 0 + \eta \chi'(0) \cdot 0 = 0$ and $x_1 = r_0 \cdot 0 - \eta b_{i_0} = -\eta b_{i_0} \neq 0$. At $t = 1$, even if the second step drives $x_2 = 0$, the $y$-update evaluates $\psi$ at $x_1$ and $\chi'$ at $u_1 = 0$ (where $\chi'(0) = 1$):
$$u_2 = (1 - \eta\tilde{\mu}) u_1 + \eta \chi'(u_1) \psi(x_1) = \eta \psi(-\eta b_{i_0}) > 0.$$
Because every subsequent step $t \ge 2$ multiplies $u_t$ by $1 - \eta\tilde{\mu} > \frac{3}{4}$ and adds another **nonnegative** term $\eta \chi'(u_t) \psi(x_t) \ge 0$, the excursion recorded at $t = 1$ can never be cancelled by future steps—only damped geometrically at rate $\rho = 1 - \eta\tilde{\mu}$, which is continuously replenished every $2m$ steps by Lemma 5(4).
