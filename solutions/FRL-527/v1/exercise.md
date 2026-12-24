# Worked Example: Exact Period-6 Precession on the 3-Cycle and the 4-State Two-Action Embedding

To see every step of Lemmas 1–4 and Theorems 1A, 1B, and 2 in concrete exact arithmetic, we specialize to $\gamma = \frac{1}{2}$ on both counterexample MDPs.

### Setup at $\gamma = \frac{1}{2}$

At $\gamma = \frac{1}{2}$, the exact parameters of Section 4.1 are:
$$c = \frac{1}{2}, \qquad D = \frac{13}{16}, \qquad x_* = \frac{7}{13}, \qquad y_* = \frac{\sqrt{3}}{13},$$
$$\lambda_1 = 1, \qquad \lambda_2 = \frac{4}{13}, \qquad c^2 = \frac{1}{4}, \qquad \lambda_{\min} = \frac{1}{13}.$$
Observe the strict chain $1 > \frac{4}{13} > \frac{1}{4} > \frac{1}{13} > 0$, with spectral gaps $\lambda_2 - \lambda_{\min} = \frac{3}{13}$ (Theorem 1B) and $\lambda_2 - c^2 = \frac{3}{52}$ (Theorem 2).

Using the orthonormal basis $e_0 = \frac{1}{\sqrt{3}}(1, 1, 1)^\top$, $e_1 = \frac{1}{\sqrt{6}}(2, -1, -1)^\top$, $e_2 = \frac{1}{\sqrt{2}}(0, -1, 1)^\top$, the six phases $\theta_k = \frac{k\pi}{3}$ ($k = 0, 1, \dots, 5$) give remarkably simple integer-pattern vectors:

| Phase $k$ | $\theta_k$ | $\sqrt{6}\, v(\theta_k)$ | $13\sqrt{6}\, w(\theta_k)$ |
| --- | --- | --- | --- |
| $0$ | $0$ | $(2, -1, -1)^\top$ | $(14, -10, -4)^\top$ |
| $1$ | $\pi/3$ | $(1, -2, 1)^\top$ | $(4, -14, 10)^\top$ |
| $2$ | $2\pi/3$ | $(-1, -1, 2)^\top$ | $(-10, -4, 14)^\top$ |
| $3$ | $\pi$ | $(-2, 1, 1)^\top$ | $(-14, 10, 4)^\top$ |
| $4$ | $4\pi/3$ | $(-1, 2, -1)^\top$ | $(-4, 14, -10)^\top$ |
| $5$ | $5\pi/3$ | $(1, 1, -2)^\top$ | $(10, 4, -14)^\top$ |

Notice that advancing $k \mapsto k + 1$ acts on $\mathbf{1}^\perp$ as $-P^2$ (a $60^\circ$ rotation, half of the $120^\circ$ cyclic shift $P$), while advancing $k \mapsto k + 3$ negates both $v$ and $w$, leaving the outer product $w(\theta_k)v(\theta_k)^\top$—and hence $G_k$—invariant with period $3$.

At $k = 0$, the core $3 \times 3$ target matrix $K(0) = \frac{1}{2} I_3 + \frac{1}{2} P (e_0 e_0^\top + w(0) v(0)^\top)$ has exact rational entries:
$$K(0) = \frac{1}{26}\begin{pmatrix} 14 & 6 & 6 \\ 3 & 18 & 5 \\ 9 & 2 & 15 \end{pmatrix}.$$

## Common Mistakes

1. **Expecting Baird-style unbounded divergence:** Because $\|\tilde{B}_{k+1}^\top \tilde{B}_k\|_{\mathrm{op}} \le 1$ and $\|B_{k+1}(x)\|_2 \le \rho(x)^{-1/2}$, exact FB refitting obeys $\max_{x, z}\|F_{k+1}(x, z)\|_2 \le (1-\gamma)(\min_y \rho(y))^{-1/2} + \gamma \max_{x, z}\|F_k(x, z)\|_2$, so iterates are always trapped in a compact set. Trying to build a counterexample that blows up to $\infty$ cannot succeed; non-convergence must come from persistent oscillation (or an empty fixed-point set).
2. **Assuming a fixed policy makes exact FB refitting converge:** Zheng, Jayanth, and Eysenbach (2026, Proposition 3) prove non-contraction via distinct factorizations choosing different policies, which makes it tempting to assume that fixing $\pi$ guarantees convergence. Theorem 1A disproves this: even with $|\mathcal{A}| = 1$ (no policy switching at all), a non-reversible 3-cycle with $r = 2$ has **no fixed points** under exact refitting because its real spectral geometry lacks a dominant 2D real invariant subspace.
3. **Forgetting the $\rho$-scaling inside the closest-minimizer Procrustes objective:** While the least-squares loss is weighted by $d(x), q(z), \rho(y)$ (naturally using $\tilde{B} = D_\rho^{1/2} B$), the closest-minimizer rule minimizes the **unweighted** sum of squared entrywise changes $\sum_{x, z}\|F(x, z) - F_k(x, z)\|_2^2 + \sum_y \|B(y) - B_k(y)\|_2^2$. For non-uniform $\rho$, $\tilde{B}$ and $B$ carry different weights in the Procrustes cross-Gramian; choosing uniform $\rho = \frac{1}{N}$ keeps $B = \sqrt{N}\tilde{B}$ proportional so that orthogonal right-multiplications $Q \in O(r)$ remain norm-preserving in the unweighted metric.
4. **Assuming $G_k = F_k B_k^\top$ converges even if $(F_k, B_k)$ rotates:** If the factors merely rotated by $O(r)$ matrices *within* a fixed subspace (i.e., $B_{k+1} = B_k Q$, $F_{k+1} = F_k Q$), then $G_k = F_k B_k^\top$ would remain constant. Here the *2D subspace itself* rotates inside $\mathbb{R}^3$ by $60^\circ$ per step ($\operatorname{span}\{e_0, v(\theta_k)\} \ne \operatorname{span}\{e_0, v(\theta_{k+1})\}$), so $G_k$ is genuinely non-convergent (exact period $3$).

## Questions

1. **Exact verification of Theorem 1A's norm contradiction at $\gamma = \frac{1}{2}$:** Compute the explicit $3 \times 3$ matrix $M = \frac{1}{1+\gamma+\gamma^2}(I_3 + \gamma P + \gamma^2 P^2)$ at $\gamma = \frac{1}{2}$, verify $(I_3 - \frac{1}{2} P) M = \frac{1}{2} I_3$, and evaluate $\|M e_1\|_2^2$ directly for $e_1 = \frac{1}{\sqrt{6}}(2, -1, -1)^\top \in \mathbf{1}^\perp$. Compare $\|M e_1\|_2^2$ against $\|(1 - \gamma) e_0\|_2^2$.
2. **Checking the exact $k = 0 \to 1$ refit step by hand ($\gamma = \frac{1}{2}$):** Using the explicit rational matrix $K(0) = \frac{1}{26}\begin{pmatrix} 14 & 6 & 6 \\ 3 & 18 & 5 \\ 9 & 2 & 15 \end{pmatrix}$ and the table above, verify directly that:
   - (a) $K(0)\, e_0 = e_0$ and $K(0)\, v(\theta_1) = w(\theta_1)$;
   - (b) $K(0)^\top K(0)\, v(\theta_1) = \frac{4}{13} v(\theta_1)$ and $K(0)^\top K(0)\, v^\perp(\theta_1) = \frac{1}{13} v^\perp(\theta_1)$, where $v^\perp(\theta_1) = \frac{1}{\sqrt{2}}(-1, 0, 1)^\top$;
   - (c) for $M = |Z| = 1$, the Procrustes cross-Gramian is $C_0 = \operatorname{diag}(6, \frac{51}{26}) \succ 0$.
3. **Verifying strict action maximization in Theorem 2 at $\gamma = \frac{1}{2}, k = 0$:** Compute the exact action scores $F_0((s, 0), z^{(2)})^\top z^{(2)}$ for $s \in \{0, 1, 2\}$ and $z^{(2)} = (1, \frac{1}{2})^\top$, verify that every score strictly exceeds both the universal lower bound $\sqrt{\frac{8}{3}}(1 - \frac{\sqrt{2}}{2}) \approx 0.4783$ and $F_0((s, 1), z^{(2)})^\top z^{(2)} = 0$, and explain why the zero tie at $s = 3$ cannot alter $H_0$.
4. **Checking why $r = 1$ or symmetric $P$ avoids the 3-cycle obstruction:**
   - (a) On the same 3-state cyclic MDP, if we instead set $r = 1 < 3$, exhibit an explicit fixed point $(F, B) \in \mathcal{R}(F, B)$ for every $\gamma \in (0, 1)$.
   - (b) On the 3-state **lazy reversible** (symmetric) MDP with $P_{\mathrm{lazy}} = \frac{1}{2} I_3 + \frac{1}{4}(P_{\mathrm{cyc}} + P_{\mathrm{cyc}}^\top)$ and $r = 2$, find the eigenvalues of $M = (1 - \gamma)(I_3 - \gamma P_{\mathrm{lazy}})^{-1}$ and verify that $\tilde{B} = [e_0, e_1]$, $F_z = M B$ is a genuine fixed point for every $\gamma \in (0, 1)$. What happens instead if the laziness is removed ($P = \frac{1}{2}(P_{\mathrm{cyc}} + P_{\mathrm{cyc}}^\top)$)?
5. **Checking the exact step sizes and minimal periods at $\gamma = \frac{1}{2}$:** Compute the exact values of $\|B_{k+1} - B_k\|_F$, $\|F_{k+1} - F_k\|_F$, and $\|G_{k+1} - G_k\|_F$ for Theorem 1B ($M = 1$) and Theorem 2 at $\gamma = \frac{1}{2}$, and check from the phase table why $G_3 = G_0$ while $B_3 \ne B_0$.

## Worked answers

**1.** At $\gamma = \frac{1}{2}$, $1 + \gamma + \gamma^2 = \frac{7}{4}$, so
$$M = \frac{4}{7}\!\left(I_3 + \frac{1}{2} P + \frac{1}{4} P^2\right) = \frac{1}{7}\begin{pmatrix} 4 & 2 & 1 \\ 1 & 4 & 2 \\ 2 & 1 & 4 \end{pmatrix}.$$
Checking $(I_3 - \frac{1}{2} P) M$: the first row of $(I_3 - \frac{1}{2} P)$ is $(1, -\frac{1}{2}, 0)$, whose inner products with the columns of $M$ are $\frac{1}{7}(4 - \frac{1}{2}) = \frac{1}{2}$, $\frac{1}{7}(2 - 2) = 0$, and $\frac{1}{7}(1 - 1) = 0$; by cyclic symmetry, $(I_3 - \frac{1}{2} P) M = \frac{1}{2} I_3$. Applying $M$ to $e_1 = \frac{1}{\sqrt{6}}(2, -1, -1)^\top$:
$$M e_1 = \frac{1}{7\sqrt{6}}\begin{pmatrix} 8 - 2 - 1 \\ 2 - 4 - 2 \\ 4 - 1 - 4 \end{pmatrix} = \frac{1}{7\sqrt{6}}\begin{pmatrix} 5 \\ -4 \\ -1 \end{pmatrix}.$$
Hence $\|M e_1\|_2^2 = \frac{25 + 16 + 1}{49 \cdot 6} = \frac{42}{294} = \frac{1}{7}$, matching $\frac{(1 - \gamma)^2}{1 + \gamma + \gamma^2} = \frac{1/4}{7/4} = \frac{1}{7}$. By contrast, $\|(1 - \gamma) e_0\|_2^2 = (\frac{1}{2})^2 = \frac{1}{4} > \frac{1}{7}$, confirming Theorem 1A's strict contradiction $\frac{1}{4} \le \frac{1}{7}$.

**2.** Using $26 K(0) = \begin{pmatrix} 14 & 6 & 6 \\ 3 & 18 & 5 \\ 9 & 2 & 15 \end{pmatrix}$:
- **(a)** Each row sums to $14 + 6 + 6 = 3 + 18 + 5 = 9 + 2 + 15 = 26$, so $K(0) e_0 = e_0$. Next,
  $$26 K(0)\begin{pmatrix} 1 \\ -2 \\ 1 \end{pmatrix} = \begin{pmatrix} 14 - 12 + 6 \\ 3 - 36 + 5 \\ 9 - 4 + 15 \end{pmatrix} = \begin{pmatrix} 8 \\ -28 \\ 20 \end{pmatrix} = 2\begin{pmatrix} 4 \\ -14 \\ 10 \end{pmatrix}.$$
  Dividing by $26\sqrt{6}$ gives $K(0) v(\theta_1) = \frac{1}{13\sqrt{6}}(4, -14, 10)^\top = w(\theta_1)$.
- **(b)** Since $K(0) v(\theta_1) = w(\theta_1) = \frac{1}{13\sqrt{6}}(4, -14, 10)^\top$,
  $$26 K(0)^\top\begin{pmatrix} 4 \\ -14 \\ 10 \end{pmatrix} = \begin{pmatrix} 56 - 42 + 90 \\ 24 - 252 + 20 \\ 24 - 70 + 150 \end{pmatrix} = \begin{pmatrix} 104 \\ -208 \\ 104 \end{pmatrix} = 104\begin{pmatrix} 1 \\ -2 \\ 1 \end{pmatrix}.$$
  Dividing by $26 \cdot 13\sqrt{6}$ yields $K(0)^\top K(0) v(\theta_1) = \frac{4}{13} v(\theta_1)$. For $v^\perp(\theta_1) = \frac{1}{\sqrt{2}}(-1, 0, 1)^\top$:
  $$26 K(0)\begin{pmatrix} -1 \\ 0 \\ 1 \end{pmatrix} = \begin{pmatrix} -8 \\ 2 \\ 6 \end{pmatrix} = 2\begin{pmatrix} -4 \\ 1 \\ 3 \end{pmatrix}, \qquad 26 K(0)^\top\begin{pmatrix} -4 \\ 1 \\ 3 \end{pmatrix} = \begin{pmatrix} -56 + 3 + 27 \\ -24 + 18 + 6 \\ -24 + 5 + 45 \end{pmatrix} = \begin{pmatrix} -26 \\ 0 \\ 26 \end{pmatrix} = 26\begin{pmatrix} -1 \\ 0 \\ 1 \end{pmatrix},$$
  so dividing by $26 \cdot 13\sqrt{2}$ gives $K(0)^\top K(0) v^\perp(\theta_1) = \frac{1}{13} v^\perp(\theta_1)$.
- **(c)** For $M = 1$, $C_0 = 3\,\tilde{F}(\theta_1)^\top \tilde{F}(\theta_0) + 3\,\tilde{B}(\theta_1)^\top \tilde{B}(\theta_0) = \operatorname{diag}\!\big(3(1 + 1),\, 3(\frac{4}{26} + \frac{1}{2})\big) = \operatorname{diag}(6, \frac{51}{26}) \succ 0$.

**3.** At $\gamma = \frac{1}{2}, k = 0$, $w(0) = \frac{\sqrt{6}}{39}(7, -5, -2)^\top$, $\sqrt{8} e_0 = \frac{2\sqrt{6}}{3}(1, 1, 1)^\top$, and $\frac{1}{2}\sqrt{8}\, w(0) = \sqrt{2}\, w(0) = \frac{2\sqrt{3}}{39}(7, -5, -2)^\top$. Thus the action-$0$ scores for $z^{(2)} = (1, \frac{1}{2})^\top$ are:
- $s = 0$: $\frac{2\sqrt{6}}{3} + \frac{14\sqrt{3}}{39} \approx 2.2548$,
- $s = 1$: $\frac{2\sqrt{6}}{3} - \frac{10\sqrt{3}}{39} \approx 1.1889$,
- $s = 2$: $\frac{2\sqrt{6}}{3} - \frac{4\sqrt{3}}{39} \approx 1.4553$.
All three strictly exceed $\sqrt{\frac{8}{3}}(1 - \frac{\sqrt{2}}{2}) \approx 0.4783 > 0 = F_0((s, 1), z^{(2)})^\top z^{(2)}$, so $\pi_0(s, z^{(2)}) = 0$ strictly at $s \in \{0, 1, 2\}$. At sink $s = 3$, both $(3, 0)$ and $(3, 1)$ lie in $X_{\mathrm{rest}}$, where $F_0((3, a), z) = (0, 0)^\top$, so $G_0((3, \pi(3, z)), z, y) = 0$ regardless of whether $\pi(3, z) = 0$ or $1$; thus $H_0$ is invariant to any tie-breaking choice at $s = 3$.

**4.**
- **(a) Rank $r = 1$ on the 3-cycle:** Set $B = \sqrt{3}\, e_0 = (1, 1, 1)^\top$ and $F_z = (1, 1, 1)^\top$ for all $z \in Z$. Then $\frac{1}{3} B^\top B = 1$, $M e_0 = e_0$, and $A = e_0 e_0^\top + (1-\gamma)(I_3 - e_0 e_0^\top)$ has eigenvalues $1 > (1-\gamma) > 0$. By Lemma 2 ($r = 1$), the top-1 eigenspace of $A^\top A$ is uniquely $\operatorname{span}(e_0)$, and Procrustes selects $Q = +1$, so $(F, B) \in \mathcal{R}(F, B)$ is a fixed point!
- **(b) Lazy reversible vs. non-lazy symmetric 3-state MDP with $r = 2$:** Since $P_{\mathrm{cyc}} + P_{\mathrm{cyc}}^\top = \mathbf{1}\mathbf{1}^\top - I_3$ acts as $+2$ on $e_0$ and $-1$ on $\mathbf{1}^\perp$, the lazy symmetric transition matrix $P_{\mathrm{lazy}} = \frac{1}{2} I_3 + \frac{1}{4}(P_{\mathrm{cyc}} + P_{\mathrm{cyc}}^\top)$ has real positive eigenvalues $1$ (on $e_0$) and $\frac{1}{4}$ (with multiplicity $2$, on $\mathbf{1}^\perp$). Thus $M = (1-\gamma)(I_3 - \gamma P_{\mathrm{lazy}})^{-1}$ is symmetric with eigenvalues $1$ (on $e_0$) and $\frac{1-\gamma}{1 - \gamma/4} > 1 - \gamma$ (on $\mathbf{1}^\perp$). Setting $\tilde{B} = [e_0, e_1]$ and $F_z = M B$, the matrix $A = M\Pi + (1-\gamma)\Pi^\perp$ is diagonalized by $\{e_0, e_1, e_2\}$ with singular values $1 > \frac{1-\gamma}{1 - \gamma/4} > 1 - \gamma > 0$, so by Lemmas 1–3, $(F, B)$ is a strict fixed point ($\mathcal{R}(F, B) = \{(F, B)\}$) for every $\gamma \in (0, 1)$. By contrast, removing the laziness gives $P = \frac{1}{2}(P_{\mathrm{cyc}} + P_{\mathrm{cyc}}^\top)$ with negative eigenvalue $-\frac{1}{2}$ on $\mathbf{1}^\perp$: although $\operatorname{span}(e_0, e_1)$ is $P$-invariant, $M$ contracts $\mathbf{1}^\perp$ by $\frac{1-\gamma}{1 + \gamma/2} < 1 - \gamma$, so $\|A e_1\|_2 < \|A e_2\|_2$ still violates global optimality!

**5.** At $\gamma = \frac{1}{2}$, $\lambda_2 = \frac{4}{13}$:
- **Theorem 1B ($M = 1$):** $\|B_{k+1} - B_k\|_F = \sqrt{3}$, $\|F_{k+1} - F_k\|_F = \sqrt{3 \cdot \frac{4}{13}} = \frac{2\sqrt{39}}{13}$, and $\|G_{k+1} - G_k\|_F = 3\sqrt{\frac{3}{2} \cdot \frac{4}{13}} = \frac{3\sqrt{78}}{13}$.
- **Theorem 2 ($N = 8, M = 2$):** $\|B_{k+1} - B_k\|_F = 2\sqrt{2}$, $\|F_{k+1} - F_k\|_F = \frac{4}{\sqrt{13/4}} = \frac{8\sqrt{13}}{13}$, and $\|G_{k+1} - G_k\|_F = \frac{8\sqrt{3}}{\sqrt{13/4}} = \frac{16\sqrt{39}}{13}$.
From the phase table, row $k = 3$ has $v(\theta_3) = -v(\theta_0)$ and $w(\theta_3) = -w(\theta_0)$, so $B_3 \ne B_0$ (the second column flips sign), whereas $w(\theta_3) v(\theta_3)^\top = (-w(\theta_0))(-v(\theta_0))^\top = w(\theta_0) v(\theta_0)^\top$, giving $G_3 = G_0$ while $G_1 \ne G_0$ and $G_2 \ne G_0$.
