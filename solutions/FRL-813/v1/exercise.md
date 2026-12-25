# Worked Examples: Linear-Slab Continual Learning Memory and Lattice Polytopes

To make the geometric and algebraic mechanisms behind the resolution of `FRL-813` transparent in concrete arithmetic, we trace exact half-space realization at the threshold $\kappa = \frac{3}{2}$ (Lemma 1), the non-nested yet inseparable convex counterexample on $[-1, 1]^2$ (Theorem 1), the $d = 2$ Farey–Jarník vertex-cutting chain at $Q = 4$ (Theorem 2(1)), the explicit integer paraboloid with $+\frac{1}{2}$ separation margin in $d = 3$ (Theorem 4), the exact saturation exponent table $\alpha(d) = \frac{d(d-1)}{d+1}$ (Theorems 3 and 5), and equal-precision fixed-point grid alignment under dyadic $\kappa$ (Corollaries 2.2(2) and 4.1).

*Human technical review is pending; no priority claim is made.*

### Reference Parameters and Notation

Recall $N = 2^{b-1}$, $\Lambda_N^d = \{-N, \dots, N\}^d$, $\Theta_b = (R/N)\Lambda_N^d \subset [-R, R]^d$, $\mathcal{Q}_{L, \varepsilon} = \{(x, y) : \|x\|_2 \le L,\; |y| \le RL\}$, and dimensionless aspect ratio $\kappa = RL/\varepsilon$. For Lemma 1 ($\kappa \ge \frac{3}{2}$), a lattice half-space $\{z : a^\top z \le c\}$ with $|c| \le \|a\|_1 N$ is realized by $\gamma = \min\!\big(\frac{L}{\|a\|_1}, \frac{\varepsilon N}{2R(\|a\|_1 N + 1)}\big)$, $x = \gamma a$, and $y = \gamma\frac{R}{N} c - \varepsilon$. For Theorem 4, $K = \lfloor \sqrt{N/(d-1)} \rfloor$, $M_{\mathrm{par}} = \lfloor (K+1)/2 \rfloor (K+1)^{d-2}$, and $c_d = \frac{1}{3(2(d-1))^{(d-1)/2}}$.

## Common Mistakes

1. **Assuming any two non-nested feasible sets are separated (as in Boolean clauses):** In expressive Boolean classes (Knoblauch & Diethe 2026, Theorem 5.4), non-nestedness of $P_1, P_2$ immediately implies separation via $G = P_1 \triangle P_2$. For linear slabs, every $\mathrm{SAT}(G)$ is convex, so $P_1 \triangle P_2$ is unavailable. Theorem 1 proves that two intersecting compact convex sets $P_1, P_2$ are separated by a convex future task if and only if $P_1 \cup P_2$ is **not convex**; the non-nested slabs $\{\theta_1 + \theta_2 \le \frac{3}{2}\}$ and $\{\theta_1 + \theta_2 \ge -\frac{3}{2}\}$ on $[-1, 1]^2$ have convex union $[-1, 1]^2$ and cannot be separated by any slab history.
2. **Overlooking the $\kappa = RL/\varepsilon \le 1$ and homogeneous $y = 0$ triviality boundaries:** If $\kappa \le 1$ (i.e., $RL \le \varepsilon$) or if targets are restricted to $y = 0$, then $\theta \equiv 0 \in \Theta_b$ satisfies $|y - 0^\top x| = |y| \le \varepsilon$ for every admissible task. The memoryless constant algorithm $\theta_t \equiv 0$ (`I = Unit`, $0$ bits of auxiliary memory) is then literally optimal in **every** dimension $d \ge 1$ (`kappa_le_one_zero_bit_optimal`, `homogeneous_slabs_zero_bit_optimal`). Both $\kappa > 1$ and non-zero targets $y$ are mathematically necessary for memory growth.
3. **Expecting unbounded memory as $T \to \infty$ at fixed finite precision $(d, b)$:** Because $\Theta_b$ has finite cardinality $(2^b + 1)^d$, no task family over $\Theta_b$ can force state bits to diverge to $\infty$ as $T \to \infty$ with $(d, b)$ held fixed. Instead, linear slabs exhibit a **double phase transition**: linear-in-$T$ growth $\Omega_d(T b)$ for $1 \le T \le c_d 2^{\frac{d-1}{d+1} b}$, followed by saturation at the exact convex lattice-polytope ceiling $\Theta_d(2^{\frac{d(d-1)}{d+1} b})$—which is exponential in $b$ (and $d$) and strictly refutes $O(\mathrm{poly}(d, b))$ summaries. Only on unquantized continuous $\Theta = [-R, R]^d$ does finite-bit memory become impossible (already at $T = 1$, Theorem 6(1)).
4. **Omitting the $\kappa$-factor in equal-precision fixed-point alignment (Corollaries 2.2(2) and 4.1):** When $x \in \frac{L}{N}\mathbb{Z}^d$ and $y \in \frac{RL}{N}\mathbb{Z}$ share the same $b$-bit grid resolution as $\theta \in \frac{R}{N}\Lambda_N^d$, dividing $\frac{\varepsilon}{2 S_{\mathrm{pow}}}$ by the $y$-grid step $\frac{RL}{N}$ produces $\frac{N}{2\kappa S_{\mathrm{pow}}}$, **not** $\frac{N}{2 S_{\mathrm{pow}}}$. Ensuring $2\kappa S_{\mathrm{pow}} \mid N$ (for dyadic $\kappa$) forces $N_{\mathrm{eff}}$ to scale with $N/\kappa$, giving the exact $\kappa$-explicit lower bounds $\Omega((2^b/\kappa)^{1/2})$ ($d = 2$) and $\Omega_d((2^b/\kappa)^{\frac{d-1}{3}})$ ($d \ge 2$).
5. **Picking arbitrary distinct unit vectors in Theorem 6(1) without excluding antipodal pairs:** Two distinct unit vectors $u_1, u_2 \in S^{d-1}$ can be antipodal ($u_2 = -u_1$), in which case $H_1^- \cup H_2^- = [-R, R]^d$ is convex and inseparable. Restricting to the open upper semicircle $\phi_k = \frac{k\pi}{M+1} \in (0, \pi)$ guarantees $-1 < u_i^\top u_j < 1$ for all $i \neq j$ and yields an explicit non-convexity midpoint witness $\eta(u_i + u_j) \notin H_i^- \cup H_j^-$.

## Questions

1. **Exact Half-Space Realization at $\kappa = \frac{3}{2}$ (Lemma 1):** Set $d = 2$, $N = 8$ ($b = 4$), $R = 1$, $L = \frac{3}{2}$, $\varepsilon = 1$ (so $\kappa = \frac{3}{2}$). Realize the lattice half-space $a^\top z \le c$ with $a = (1, 2)$ and $c = 5$.
   (a) Compute $\|a\|_1$, $M_{\mathrm{val}} = \|a\|_1 N$, $\gamma$, $x$, and $y$.
   (b) Verify $\|x\|_2 \le L$ and $|y| \le RL$.
   (c) Evaluate $y - \theta^\top x$ at the extreme corners $z = (-8, -8)$ (where $a^\top z = -24 \le 5$) and $z = (8, 8)$ (where $a^\top z = 24 > 5$), and at the boundary point $z = (1, 2)$ ($a^\top z = 5$) and adjacent excluded point $z = (2, 2)$ ($a^\top z = 6$).
2. **Non-Nested Yet Inseparable Slabs on $[-1, 1]^2$ (Theorem 1 Counterexample):** Let $P_1 = [-1, 1]^2 \cap \{\theta_1 + \theta_2 \le \frac{3}{2}\}$ and $P_2 = [-1, 1]^2 \cap \{\theta_1 + \theta_2 \ge -\frac{3}{2}\}$. Take $p = (-0.9, -0.8) \in P_1 \setminus P_2$ and $q = (0.8, 0.9) \in P_2 \setminus P_1$. Compute the unique $\lambda \in (0, 1)$ such that $z = (1 - \lambda)p + \lambda q$ satisfies $z_1 + z_2 = 0$, verify $z \in P_1 \cap P_2$, and explain why no convex $G$ can contain $p, q$ while missing $P_1 \cap P_2$.
3. **$d = 2$ Explicit Farey–Jarník Vertex-Cutting Chain at $Q = 4$ (Theorem 2(1)):**
   (a) List the Farey sequence $\mathcal{F}_4$ of coprime pairs $(p_k, q_k)$ with $1 \le q_k \le p_k \le 4$ in increasing order of slope $q_k/p_k$, and compute the lattice vertices $w_0, \dots, w_6$ and outward normals $n_k = (q_k, -p_k)$.
   (b) For the consecutive interior pair $(w_1, w_2)$, compute $k_2 = p_1 q_3 - q_1 p_3$ and verify the mediant triple identity $n_1 + n_3 = k_2 n_2$.
   (c) Write out the vertex-cutting inequalities $F_1^-$ and $F_2^-$ and the test half-space $G_{1, 2}$, and verify that any $z \in F_1^- \cap F_2^-$ satisfies $n_2^\top z \le c_2 - \frac{1}{k_2 + 2}$, proving $F_1^- \cap F_2^- \cap G_{1, 2} = \emptyset$ over all of $\mathbb{R}^2$.
4. **Explicit Integer Paraboloid in $d = 3$ (Theorem 4, Lean 4 Certified):** Take $d = 3$, $b = 4$ ($N = 8$).
   (a) Compute $K = \lfloor \sqrt{N/(d-1)} \rfloor$, the number of disjoint pairs $M_{\mathrm{par}}$, and check that every $p_x = (x_1, x_2, x_1^2 + x_2^2)$ for $x \in \{0, 1, \dots, K\}^2$ lies in $\Lambda_8^3$.
   (b) For the adjacent pair $x = (0, 1)$ and $x' = (1, 1)$, write the explicit inequalities for $F_x$, $F_{x'}$, and $G_{x, x'}$. Verify $p_{x'} \in F_x \cap G_{x, x'}$, $p_x \in F_{x'} \cap G_{x, x'}$, and that every $(y_1, y_2, z) \in F_x \cap F_{x'} \subset \mathbb{R}^3$ satisfies $\ell_{x, x'}(y_1, y_2, z) \ge +\frac{1}{2}$.
   (c) Evaluate the Lean-certified constant $c_d = \frac{1}{3(2(d-1))^{(d-1)/2}}$ for $d = 2, 3, 4$, and check $c_3 \cdot 2^{\frac{3-1}{2} \cdot 4} \le M_{\mathrm{par}}(3, 4)$.
5. **Exact Minimax Saturation Exponent Table (Theorems 3 and 5):** Compute $\alpha(d) = \frac{d(d-1)}{d+1}$ and the explicit paraboloid exponent $\frac{d-1}{2}$ for $d = 1, 2, 3, 4, 5, 6$. At $b = 16$ ($N = 32{,}768$), compare the order of $2^{\alpha(d) b}$ against $\mathrm{poly}(d, b)$ for $d = 2, 3$.
6. **Strictly Equal-Precision Fixed-Point Grid Alignment (Corollaries 2.2(2) and 4.1):** For $d = 2$, $b = 12$ ($N = 2048$):
   (a) With $\kappa = 2$, compute $N_{\mathrm{eff}} = 2^{\lfloor \frac{3}{4}\log_2(N/\kappa) \rfloor - 3}$, $Q = \lfloor N_{\mathrm{eff}}^{1/3} \rfloor$, $Q_{\mathrm{pow}}$, $S_{\mathrm{pow}}$, and verify $2\kappa S_{\mathrm{pow}} \mid N$.
   (b) Why does fixing $N_{\mathrm{eff}} = 32$ fail for $\kappa = 16$ at $b = 12$, whereas $b = 16$ ($N = 32{,}768$) with $\kappa = 16$ yields $N_{\mathrm{eff}} = 32$, $Q = 3$, and $2\kappa S_{\mathrm{pow}} = 8192 \mid 32{,}768$?

## Worked answers

**1.** For $d = 2, N = 8, R = 1, L = \frac{3}{2}, \varepsilon = 1, a = (1, 2), c = 5$:
- **(a)** $\|a\|_1 = |1| + |2| = 3$, $M_{\mathrm{val}} = 3 \cdot 8 = 24$, so
  $$\gamma = \min\!\left(\frac{3/2}{3},\; \frac{1 \cdot 8}{2 \cdot 1 \cdot (24 + 1)}\right) = \min\!\left(\frac{1}{2},\; \frac{8}{50}\right) = \frac{4}{25}.$$
  Thus $x = \gamma a = \big(\frac{4}{25}, \frac{8}{25}\big)$ and $y = \frac{4}{25} \cdot \frac{1}{8} \cdot 5 - 1 = \frac{1}{10} - 1 = -\frac{9}{10}$.
- **(b)** $\|x\|_2 = \frac{4\sqrt{5}}{25} \approx 0.3578 \le \frac{3}{2} = L$, and $|y| = \frac{9}{10} \le \frac{3}{2} = RL$. So $(x, y) \in \mathcal{Q}_{L, \varepsilon}$.
- **(c)** Since $\theta = \frac{1}{8} z$, $\theta^\top x = \frac{1}{50} a^\top z$, so $y - \theta^\top x = -\frac{9}{10} - \frac{a^\top z}{50} = -\frac{45 + a^\top z}{50}$:
  - At $z = (-8, -8)$ ($a^\top z = -24$): $|y - \theta^\top x| = |-\frac{21}{50}| = \frac{21}{50} \le 1$ (strictly inside the lower slab boundary!).
  - At $z = (1, 2)$ ($a^\top z = 5$): $|y - \theta^\top x| = |-\frac{50}{50}| = 1 \le 1$ (exactly on the upper boundary).
  - At $z = (2, 2)$ ($a^\top z = 6$): $|y - \theta^\top x| = |-\frac{51}{50}| = \frac{51}{50} > 1$ (excluded).
  - At $z = (8, 8)$ ($a^\top z = 24$): $|y - \theta^\top x| = |-\frac{69}{50}| = \frac{69}{50} > 1$ (excluded).

**2.** Here $s_p = p_1 + p_2 = -1.7 < -1.5$ and $s_q = q_1 + q_2 = +1.7 > +1.5$. Setting $(1 - \lambda)(-1.7) + \lambda(1.7) = 0$ gives $\lambda = \frac{1.7}{3.4} = \frac{1}{2}$, and
$$z = \frac{1}{2}(-0.9, -0.8) + \frac{1}{2}(0.8, 0.9) = (-0.05, 0.05) \in [-1, 1]^2, \qquad z_1 + z_2 = 0 \in \left[-\frac{3}{2}, \frac{3}{2}\right].$$
Hence $z \in P_1 \cap P_2$. If any convex set $G$ contains both $p$ and $q$, it must contain the entire line segment $[p, q]$ and therefore $z \in P_1 \cap P_2 \cap G$, so $P_1 \cap P_2 \cap G \neq \emptyset$.

**3.** For $Q = 4$:
- **(a)** The $L = 6$ Farey pairs in $(0, 1]$ sorted by slope $q_k/p_k$ are:
  $$(p_1, q_1) = (4, 1),\; (3, 1),\; (2, 1),\; (3, 2),\; (4, 3),\; (1, 1).$$
  Cumulative vertices $w_k = w_{k-1} + (p_k, q_k)$:
  $$w_0 = (0,0),\; w_1 = (4,1),\; w_2 = (7,2),\; w_3 = (9,3),\; w_4 = (12,5),\; w_5 = (16,8),\; w_6 = (17,9),$$
  all in $[0, 17]^2 \subset [0, 64]^2 = [0, Q^3]^2$. Outward normals $n_k = (q_k, -p_k)$ and edge constants $c_k = n_k^\top w_k$:
  $$n_1 = (1, -4)\ (c_1 = 0),\quad n_2 = (1, -3)\ (c_2 = 1),\quad n_3 = (1, -2)\ (c_3 = 3),$$
  $$n_4 = (2, -3)\ (c_4 = 9),\quad n_5 = (3, -4)\ (c_5 = 16),\quad n_6 = (1, -1)\ (c_6 = 8).$$
- **(b)** For $(w_1, w_2)$: $k_2 = p_1 q_3 - q_1 p_3 = 4 \cdot 1 - 1 \cdot 2 = 2$, and indeed $n_1 + n_3 = (1, -4) + (1, -2) = (2, -6) = 2(1, -3) = k_2 n_2$.
- **(c)** $m_1 = n_1 + n_2 = (2, -7)$ with $m_1^\top w_1 = 1$, so $F_1^- = \{2z_1 - 7z_2 \le 0\}$; $m_2 = n_2 + n_3 = (2, -5)$ with $m_2^\top w_2 = 4$, so $F_2^- = \{2z_1 - 5z_2 \le 3\}$; and $G_{1,2} = \{z_1 - 3z_2 \ge 1\}$. Adding the inequalities of $F_1^-$ and $F_2^-$ gives
  $$4 z_1 - 12 z_2 \le 3 \implies n_2^\top z = z_1 - 3z_2 \le \frac{3}{4} = 1 - \frac{1}{4} = c_2 - \frac{1}{k_2 + 2} < 1,$$
  so $F_1^- \cap F_2^- \cap G_{1, 2} = \emptyset$ over all of $\mathbb{R}^2$. Meanwhile $w_2 = (7, 2) \in F_1^- \cap G_{1,2}$ ($2(7)-7(2) = 0 \le 0$, $7-6 = 1$) and $w_1 = (4, 1) \in F_2^- \cap G_{1,2}$ ($2(4)-5(1) = 3 \le 3$, $4-3 = 1$).

**4.** For $d = 3, b = 4$ ($N = 8$):
- **(a)** $K = \lfloor \sqrt{8 / 2} \rfloor = 2$. Thus $M_{\mathrm{par}} = \lfloor (2+1)/2 \rfloor \cdot (2+1)^{3-2} = 1 \cdot 3 = 3$ disjoint pairs: $\big((0, j), (1, j)\big)$ for $j \in \{0, 1, 2\}$. For every $x \in \{0, 1, 2\}^2$, $x_1^2 + x_2^2 \le 4 + 4 = 8 = N$, so $p_x \in \Lambda_8^3$.
- **(b)** For $x = (0, 1)$ ($p_x = (0, 1, 1)$) and $x' = (1, 1)$ ($p_{x'} = (1, 1, 2)$):
  - $F_x = \{z - 2 y_2 + 1 \ge 1\} = \{z - 2 y_2 \ge 0\}$. At $p_{x'}$: $2 - 2(1) = 0 \ge 0$ (in $F_x$); at $p_x$: $1 - 2(1) = -1 < 0$ (excluded).
  - $F_{x'} = \{z - 2 y_1 - 2 y_2 + 2 \ge 1\} = \{z - 2 y_1 - 2 y_2 \ge -1\}$. At $p_x$: $1 - 0 - 2 = -1 \ge -1$ (in $F_{x'}$); at $p_{x'}$: $2 - 2 - 2 = -2 < -1$ (excluded).
  - $G_{x, x'} = \{z - y_1 - 2 y_2 + 1 \le 0\}$. At $p_x$: $1 - 0 - 2 + 1 = 0 \le 0$; at $p_{x'}$: $2 - 1 - 2 + 1 = 0 \le 0$.
  - Averaging $F_x$ and $F_{x'}$ for any $(y_1, y_2, z) \in F_x \cap F_{x'}$ yields $z - y_1 - 2 y_2 \ge -\frac{1}{2}$, hence $\ell_{x, x'}(y_1, y_2, z) = z - y_1 - 2 y_2 + 1 \ge +\frac{1}{2} > 0$, proving $F_x \cap F_{x'} \cap G_{x, x'} = \emptyset$ over all of $\mathbb{R}^3$.
- **(c)** Evaluating $c_d = \frac{1}{3(2(d-1))^{(d-1)/2}}$:
  - $d = 2$: $c_2 = \frac{1}{3\sqrt{2}} \approx 0.23570$.
  - $d = 3$: $c_3 = \frac{1}{3 \cdot 4} = \frac{1}{12} \approx 0.08333$, and $c_3 \cdot 2^{1 \cdot 4} = \frac{16}{12} = \frac{4}{3} \le 3 = M_{\mathrm{par}}(3, 4)$.
  - $d = 4$: $c_4 = \frac{1}{3 \cdot 6^{3/2}} = \frac{1}{18\sqrt{6}} \approx 0.02268$.

**5.** Exact saturation exponents vs. explicit paraboloid exponents:
- $d = 1$: $\alpha(1) = 0$, $(d-1)/2 = 0$.
- $d = 2$: $\alpha(2) = \frac{2}{3} \approx 0.667$, $(d-1)/2 = \frac{1}{2} = 0.500$.
- $d = 3$: $\alpha(3) = \frac{3}{2} = 1.500$, $(d-1)/2 = 1.000$.
- $d = 4$: $\alpha(4) = \frac{12}{5} = 2.400$, $(d-1)/2 = \frac{3}{2} = 1.500$.
- $d = 5$: $\alpha(5) = \frac{10}{3} \approx 3.333$, $(d-1)/2 = 2.000$.
- $d = 6$: $\alpha(6) = \frac{30}{7} \approx 4.286$, $(d-1)/2 = \frac{5}{2} = 2.500$.
At $b = 16$: $2^{\alpha(2) \cdot 16} = 2^{32/3} \approx 1{,}625$ bits, and $2^{\alpha(3) \cdot 16} = 2^{24} = 16{,}777{,}216$ bits—growing exponentially in $b$ (and doubly-exponentially in state cardinality $|\Theta_b \times \mathcal{I}|$) even in $d = 3$ at 16-bit precision.

**6.** Equal-precision alignment in $d = 2$:
- **(a)** At $b = 12$ ($N = 2048$) and $\kappa = 2$: $N/\kappa = 1024 = 2^{10}$, so $\lfloor \frac{3}{4} \cdot 10 \rfloor - 3 = 7 - 3 = 4$, giving $N_{\mathrm{eff}} = 2^4 = 16$, $Q = \lfloor 16^{1/3} \rfloor = 2$, $Q_{\mathrm{pow}} = 2^{\lceil \log_2 4 \rceil} = 4$, and $S_{\mathrm{pow}} = 16 \cdot 4 = 64$. Then $2\kappa S_{\mathrm{pow}} = 4 \cdot 64 = 256 \mid 2048 = N$, so $\frac{N}{2\kappa S_{\mathrm{pow}}} = 8 \in \mathbb{Z}$ and both $x_k \in \frac{L}{2048}\mathbb{Z}^2$ and $y_k \in \frac{RL}{2048}\mathbb{Z}$ are exact $12$-bit fixed-point numbers.
- **(b)** At $b = 12$ ($N = 2048$) with $\kappa = 16$, fixing $N_{\mathrm{eff}} = 32$ gives $Q = 3, Q_{\mathrm{pow}} = 8, S_{\mathrm{pow}} = 256$, and $\frac{N}{2\kappa S_{\mathrm{pow}}} = \frac{2048}{32 \cdot 256} = \frac{1}{4} \notin \mathbb{Z}$, violating fixed-point alignment. Increasing precision to $b = 16$ ($N = 32{,}768$) with $\kappa = 16$ gives $N/\kappa = 2048 = 2^{11}$, $\lfloor \frac{3}{4} \cdot 11 \rfloor - 3 = 8 - 3 = 5$, $N_{\mathrm{eff}} = 32$, $Q = 3$, $Q_{\mathrm{pow}} = 8$, $S_{\mathrm{pow}} = 256$, and $2\kappa S_{\mathrm{pow}} = 32 \cdot 256 = 8192 \mid 32{,}768 = N$ ($\frac{N}{2\kappa S_{\mathrm{pow}}} = 4 \in \mathbb{Z}$), restoring exact $16$-bit alignment.
