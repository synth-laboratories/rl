# Unavoidable Dimension Penalty for Intelligent Data Ordering in Permutation-Based SGD

**No.** Even when every component function $f_i : \mathbb{R}^d \to \mathbb{R}$ is $C^\infty$, $\mu$-strongly convex, and $L$-smooth in Euclidean norm with globally bounded gradient deviation $\|\nabla f_i(w) - \nabla F(w)\|_2 \le \nu$ and initial suboptimality $F(w_0) - F^\star = \frac{\nu^2}{2L} \le \frac{\nu^2}{L}$, **every** constant-step-size permutation-selection rule—including computationally unbounded, instance-aware, history-dependent, adaptive, and randomized rules—incurs an unavoidable dimension-dependent final suboptimality
$$F(w_{nK}) - F^\star \;\ge\; c_{\mathrm{abs}} \, \frac{\min(d - 3, n) \, L \nu^2}{\mu^2 n^2 K^2}, \qquad c_{\mathrm{abs}} := \frac{1}{729 \cdot 2^{28}} = \frac{1}{195{,}689{,}447{,}424},$$
deterministically (with probability $1$). Consequently, no universal dimension-free constants $C, c > 0$ and permutation-selection rule can attain the dimension-free rate $C \, \frac{L^2 \nu^2}{\mu^3 n^2 K^2} \log^c(2 + nK\kappa)$ with probability at least $\frac{1}{2}$ for all $K \ge C \kappa \log^c(2 + nK\kappa)$. In high dimension $d \ge n + 3$, no data-ordering scheme can improve the $n$-dependence over Random Reshuffling's $\tilde{O}(1 / (n K^2))$ rate.

Every mathematical result in Sections 1–5 (the balanced simplex block-sum lower bound, smooth radial and scalar saturation calculus, global Hessian spectrum, $L$-smoothness, $\mu$-strong convexity, $\mu$-PL, bounded gradient deviation, initial gap, step-size trapping, unavoidable $x$-excursions, monotone signed $y$-drift accumulation, Theorem 1, Corollary 2, and the direct existential negation Corollary 3) is formally certified in standalone Lean 4.24.0 (`Solution.lean`, 7 certified targets, standard axioms only); see [the correspondence audit](review/scope.md).

---

## 1. Exact Problem Statement and Main Results

We follow the frozen specification of FRL-493 (Revision 1, Edition 2026.17), posed in Section 4.3 (paragraph following Equation (7), p. 9; initial March 2023 preprint, p. 12) of Jaeyoung Cha, Jaewook Lee, and Chulhee Yun, *Tighter Lower Bounds for Shuffling SGD: Random Permutations and Beyond* (ICML 2023, PMLR Vol. 202).

### 1.1. Model and Open Question

Let $F(w) = \frac{1}{n} \sum_{i=1}^n f_i(w)$ be the average of $n$ differentiable component functions $f_1, \dots, f_n : \mathbb{R}^d \to \mathbb{R}$, with $n \ge 2$. Assume:
- **Euclidean component smoothness:** Each $f_i$ has $L$-Lipschitz gradient in Euclidean norm $\|\cdot\|_2$:
  $$\|\nabla f_i(w) - \nabla f_i(w')\|_2 \le L \|w - w'\|_2 \qquad \forall w, w' \in \mathbb{R}^d.$$
  The components $f_i$ need not be convex.
- **Finite infimum and global Polyak–Łojasiewicz (PL) inequality:** $F^\star := \inf_{w \in \mathbb{R}^d} F(w)$ is finite, and for positive $\mu \le L$,
  $$\frac{1}{2} \|\nabla F(w)\|_2^2 \ge \mu \bigl(F(w) - F^\star\bigr) \qquad \forall w \in \mathbb{R}^d.$$
  Let $\kappa := L / \mu \ge 1$ denote the condition number.
- **Globally bounded gradient deviation:** For some $\nu > 0$,
  $$\|\nabla f_i(w) - \nabla F(w)\|_2 \le \nu \qquad \forall i \in \{1, \dots, n\},\; \forall w \in \mathbb{R}^d.$$
- **Bounded initial suboptimality:** The starting point $w_0 \in \mathbb{R}^d$ satisfies
  $$F(w_0) - F^\star \le \frac{\nu^2}{L}.$$
- **Epoch-wise permutation-based SGD with constant step size:** For $K$ epochs, a rule chooses a positive constant step size $\eta > 0$ across the run, and at the start of each epoch $k = 1, \dots, K$ chooses a permutation $\sigma_k \in S_n$ using the supplied functions $\{f_1, \dots, f_n\}$ and all previous iterates and gradients (with unrestricted computation cost for selecting permutations), then applies one ordinary gradient step for each component in precisely that order:
  $$w_{n(k-1) + j + 1} = w_{n(k-1) + j} - \eta \nabla f_{\sigma_k(j+1)}\bigl(w_{n(k-1) + j}\bigr), \qquad j = 0, 1, \dots, n - 1.$$
  The output is the final iterate $w_{nK}$.

**Question (FRL-493).** Do there exist universal positive constants $C, c > 0$ (independent of $d$) and a (possibly randomized) rule attaining
$$\Pr\!\left(F(w_{nK}) - F^\star \le C \, \frac{L^2 \nu^2}{\mu^3 n^2 K^2} \, \log^c(2 + n K \kappa)\right) \ge \frac{1}{2}$$
for every such objective and every integer $K \ge C \kappa \log^c(2 + n K \kappa)$?

---

### 1.2. Main Theorems

**Theorem 1 (Dimension-Dependent Lower Bound for Permutation-Based SGD).**
*Let $L, \mu, \nu > 0$ with $\kappa := L / \mu \ge 16$, let $n \ge 8$ and $d \ge 11$ be integers, let $K \ge 1$ be an integer satisfying $K \ge \kappa$, and set $p := \min(d - 3, n) \ge 8$. Then there exist $C^\infty$ component functions $f_1, \dots, f_n : \mathbb{R}^d \to \mathbb{R}$ and an initial point $w_0 \in \mathbb{R}^d$ such that:*

1. *(Component smoothness and strong convexity)* *Every $f_i$ has $L$-Lipschitz gradient in Euclidean norm $\|\cdot\|_2$:*
   $$\|\nabla f_i(w) - \nabla f_i(w')\|_2 \le L \|w - w'\|_2 \qquad \forall w, w' \in \mathbb{R}^d,$$
   *and is $\mu$-strongly convex in both first-order and midpoint forms:*
   $$f_i(w') \ge f_i(w) + \langle \nabla f_i(w), w' - w \rangle + \frac{\mu}{2} \|w' - w\|_2^2 \qquad \forall w, w' \in \mathbb{R}^d,$$
   $$f_i(a w + b w') \le a f_i(w) + b f_i(w') - \frac{\mu}{2} a b \|w - w'\|_2^2 \qquad \forall w, w' \in \mathbb{R}^d,\; \forall a, b \ge 0,\; a + b = 1.$$
2. *(Finite infimum and global $\mu$-PL inequality)* *The average $F(w) := \frac{1}{n} \sum_{i=1}^n f_i(w)$ is $\mu$-strongly convex with finite infimum $F^\star = \inf_{w \in \mathbb{R}^d} F(w) = F(0) = 0$, and satisfies the $\mu$-PL inequality everywhere:*
   $$\frac{1}{2} \|\nabla F(w)\|_2^2 \ge \mu \bigl(F(w) - F^\star\bigr) \qquad \forall w \in \mathbb{R}^d.$$
3. *(Globally bounded gradient deviation)* *For every $i \in \{1, \dots, n\}$ and every $w \in \mathbb{R}^d$,*
   $$\|\nabla f_i(w) - \nabla F(w)\|_2 \le \nu.$$
4. *(Bounded initial suboptimality)*
   $$F(w_0) - F^\star = \frac{\nu^2}{2 L} \le \frac{\nu^2}{L}.$$
5. *(Universal deterministic lower bound)* *For **every** constant step size $\eta > 0$ and **every** index sequence $(i_0, i_1, \dots, i_{nK-1}) \in \{1, \dots, n\}^{nK}$ (in particular, for every sequence of $K$ permutations $\sigma_1, \dots, \sigma_K \in S_n$ via $i_{n(k-1)+j} = \sigma_k(j+1)$), the SGD recursion*
   $$w_{t+1} = w_t - \eta \nabla f_{i_t}(w_t), \qquad t = 0, 1, \dots, nK - 1,$$
   *produces a final iterate $w_{nK}$ satisfying*
   $$F(w_{nK}) - F^\star \;\ge\; c_{\mathrm{abs}} \, \frac{p \, L \nu^2}{\mu^2 n^2 K^2}, \qquad c_{\mathrm{abs}} := \frac{1}{729 \cdot 2^{28}} = \frac{1}{195{,}689{,}447{,}424} > 5 \times 10^{-12}.$$

**Corollary 2 (Universal Pointwise Failure of Any Dimension-Free Bound).**
*For every choice of universal positive constants $C > 0$ and $c > 0$ and every logarithm base $b > 1$ (including $b = e$ and $b = 2$), there exist integers $d, n, K$ with $K \ge C \kappa \log_b^c(2 + n K \kappa)$ and an admissible objective $(f_1, \dots, f_n, w_0)$ with $C^\infty$, $\mu$-strongly convex, $L$-smooth components (specifically $L = 16$, $\mu = 1$, $\kappa = 16$, $\nu = 1$, $K = n$, $d = n + 3$, $F^\star = 0$) such that for **every** probability space $(\Omega, \mathcal{F}, \mathbb{P})$, **every** positive step-size random variable $\eta : \Omega \to (0, \infty)$, and **every** history-dependent adaptive epoch-wise permutation rule choosing $\sigma_k(\omega, \text{history}) \in S_n$ at epoch $k$, the final iterate $w_{nK}(\omega)$ strictly violates the target bound at **every** sample point $\omega \in \Omega$:*
$$F\bigl(w_{nK}(\omega)\bigr) - F^\star \;>\; C \, \frac{L^2 \nu^2}{\mu^3 n^2 K^2} \, \log_b^c(2 + n K \kappa) \qquad \forall \omega \in \Omega.$$
*In particular, the target event is literally the empty set $\emptyset \in \mathcal{F}$, which has probability $\mathbb{P}(\emptyset) = 0 < \frac{1}{2}$.*

**Corollary 3 (Negative Resolution of FRL-493).**
*For every logarithm base $b > 1$, there do **not** exist universal positive constants $C, c > 0$ such that every admissible instance satisfying $K \ge C \kappa \log_b^c(2 + n K \kappa)$ admits a (possibly randomized, instance-aware, history-dependent, computationally unbounded) constant-step-size permutation-selection rule achieving $\Pr\!\left(F(w_{nK}) - F^\star \le C \frac{L^2 \nu^2}{\mu^3 n^2 K^2} \log_b^c(2 + n K \kappa)\right) \ge \frac{1}{2}$. Thus the answer to FRL-493 is **NO**.*

**Remark 4 (Sharpness and Literature Significance).**
Theorem 1 establishes that the linear factor $\min(d, n)$ inside the squared Euclidean herding constant $H^2 = \Theta(\min(d, n))$ of GraB / Offline Herding (Lu, Guo, & De Sa, NeurIPS 2022; Cha, Lee, & Yun, ICML 2023) and the maximum effective-rank factor $r_{\mathrm{eff}} \le \min(d, n)$ of Low-Rank Thinning (Carrell, Gong, Shetty, Dwivedi, & Mackey, ICML 2025 / arXiv 2026) is **fundamentally unavoidable** under Euclidean component smoothness and globally bounded gradient deviation. In high dimension $d \ge n + 3$, Theorem 1 yields $F(w_{nK}) - F^\star = \Omega\!\left(\frac{L \nu^2}{\mu^2 n K^2}\right)$, matching the $n^{-1} K^{-2}$ scaling of Random Reshuffling and showing that intelligent data ordering offers no worst-case $n$-speedup over uniform random shuffling when $d = \Omega(n)$.

---

## 2. Proof Architecture

Why cannot a purely quadratic construction prove Theorem 1? On quadratics $f_i(w) = \frac{1}{2} w^\top A w + \langle b_i, w \rangle$ with shared Hessian $A$, the epoch drift is linear in the gradient perturbations $b_{\sigma(j)}$, allowing inter-epoch cancellation schemes such as FlipFlop or Prouhet–Tarry–Escott orderings to cancel prefix errors down to $O((\eta L n)^K)$. Our construction breaks inter-epoch cancellation while keeping every component $C^\infty$, $\mu$-strongly convex, and $L$-smooth through five interlocking mechanisms:

1. **Balanced Simplex Vectors ($x \in \mathbb{R}^p$, Lemma 1):** Partition $\{1, \dots, n\}$ as evenly as possible into $p = \min(d - 3, n)$ groups and assign each component $i$ a shifted basis vector $b_i = \nu(e_{g(i)} - \pi) \in \mathbb{R}^p$. They sum to $0$, satisfy $\|b_i\|_2 \le \nu$, and by Cauchy–Schwarz on the active support, **every** weighted sum of $m \le \lfloor p/8 \rfloor$ vectors with weights $a_\ell \ge \frac{1}{2}$ has squared Euclidean norm at least $\frac{m}{8}\nu^2$, regardless of permutation or index repetition.
2. **Smooth Signed Nonlinear Coupling ($y \in \mathbb{R}$, Lemma 2):** Couple $x \in \mathbb{R}^p$ to a scalar $y \in \mathbb{R}$ via $\chi(y)\psi(x)$, where $\psi(x) = c_0 R_x^2 \frac{\|x\|_2^2}{R_x^2 + \|x\|_2^2} \ge 0$ and $\chi(y) = \frac{R_y y}{\sqrt{R_y^2 + y^2}}$ smoothly saturate. Because $\nabla \psi(x)$ is strictly radial (collinear with $x$), the nonlinear term enters the $x$-update purely as a bounded scalar perturbation to the contraction multiplier $r_t \in (\frac{7}{16}, 1)$, preserving exact linear unrolling in $x$. Meanwhile, the $y$-gradient is $\tilde{\mu} y + \chi'(y)\psi(x)$ with $\chi'(y)\psi(x) \ge 0$ **everywhere**, driving $u_t := -y_t \ge 0$ strictly upward on every $x$-excursion with zero cancellation across steps or epochs.
3. **Global Hessian Spectrum (Lemma 3):** Choosing $\alpha = L/4$, $\tilde{\mu} = 2\mu$, $c_0 R_x = \frac{1}{8}\sqrt{\alpha\tilde{\mu}}$, and $R_y = \frac{4 c_0 R_x^2}{\tilde{\mu}}$ forces $\mu I_d \preceq \nabla^2 f_i(w) \preceq L I_d$ globally via pure sum-of-squares polynomial bounds, guaranteeing $L$-smoothness (via symmetric PSD Cauchy–Schwarz), $\mu$-strong convexity, $F^\star = F(0) = 0$, and $\mu$-PL.
4. **Step-Size Trapping ($z_1, z_2 \in \mathbb{R}$, Lemma 4):** Two decoupled noise-free scalar quadratics $\frac{\mu}{2} z_1^2 + \frac{L}{2} z_2^2$ force $\eta \in [\frac{1}{4\mu n K}, \frac{2}{L})$, else $F(w_{nK}) \ge \frac{\nu^2}{12L}$.
5. **Disjoint-Pair Excursions and Geometric Tail Accumulation (Lemmas 5–6):** For $\eta \in [\frac{1}{4\mu n K}, \frac{2}{L})$, choosing block length $m = \max(1, \min(\lfloor p/8 \rfloor, \lfloor \frac{4}{9\eta\alpha} \rfloor))$ forces $\max(\|x_s\|_2, \|x_{s+m}\|_2) \ge R_x$ on every pair $(s, s+m)$ across all three exhaustive sub-regimes of $\eta$. Tiling the rightmost $2m$-blocks of the trajectory (or of the post-saturation tail after the last visit above $R_y$) cancels $\eta$ against $\frac{1}{\eta\tilde{\mu}}$ and forces $u_{nK} \ge \frac{c_0 R_x^2}{144\tilde{\mu}} = \Omega\!\left(\frac{\sqrt{p L}\nu}{\mu^{3/2} n K}\right)$, yielding $F(w_{nK}) \ge \frac{\mu}{2} u_{nK}^2 = \Omega\!\left(\frac{p L \nu^2}{\mu^2 n^2 K^2}\right)$.

---

## 3. Complete Proof of Theorem 1

Fix $L, \mu, \nu > 0$ with $\kappa := L / \mu \ge 16$, integers $n \ge 8$, $d \ge 11$, $K \ge 1$ with $K \ge \kappa$, and $p := \min(d - 3, n)$. Note that $8 \le p \le n$ and $p + 3 \le d$.

### Lemma 1 (Balanced Simplex Vectors and Weighted Block-Sum Lower Bound)

*Let $p, n \in \mathbb{Z}$ satisfy $1 \le p \le n$ and let $\nu \ge 0$. There exist vectors $b_1, \dots, b_n \in \mathbb{R}^p$ such that:*
1. $\sum_{i=1}^n b_i = 0$.
2. $\|b_i\|_2 \le \nu$ *for every $i \in \{1, \dots, n\}$.*
3. *For every integer $m$ with $1 \le m \le \lfloor p / 8 \rfloor$ (i.e. $8m \le p$), every tuple of indices $(i_1, \dots, i_m) \in \{1, \dots, n\}^m$ (not necessarily distinct), and every tuple of real weights $a_1, \dots, a_m \ge \frac{1}{2}$,*
   $$\left\|\sum_{\ell=1}^m a_\ell b_{i_\ell}\right\|_2^2 \ge \frac{m}{8} \nu^2.$$

**Proof.**
By Euclidean division, write $n = q p + r$ with $q := \lfloor n / p \rfloor \ge 1$ and $0 \le r < p$. Partition $\{0, \dots, n - 1\}$ into $p$ disjoint groups $G_j := \{i \in \{0, \dots, n - 1\} : i \bmod p = j\}$ for $j \in \{0, \dots, p - 1\}$ (relabeling $1, \dots, n$ to $0, \dots, n - 1$), with group map $g(i) := i \bmod p$ and cardinalities
$$n_j := |G_j| = \begin{cases} q + 1 & \text{if } 0 \le j < r, \\ q & \text{if } r \le j < p. \end{cases}$$
Then $\sum_{j=0}^{p-1} n_j = qp + r = n$. Define $\pi = (\pi_0, \dots, \pi_{p-1})^\top \in \mathbb{R}^p$ by $\pi_j := n_j / n > 0$, so $\sum_{j=0}^{p-1} \pi_j = 1$. Since $q \ge 1$ and $q p \le n$, every $j, \ell \in \{0, \dots, p - 1\}$ satisfies
$$\pi_j \le \frac{q + 1}{n} \le \frac{q + 1}{q p} = \frac{1 + 1/q}{p} \le \frac{2}{p}, \qquad \pi_\ell \le \frac{q + 1}{n} \le \frac{2q}{n} \le 2 \pi_j.$$
Let $e_0, \dots, e_{p-1}$ be the standard orthonormal basis of $\mathbb{R}^p$, and define $b_i := \nu (e_{g(i)} - \pi)$.

- *(1) Zero sum:*
  $$\sum_{i=0}^{n-1} b_i = \nu \sum_{j=0}^{p-1} n_j (e_j - \pi) = \nu \left(\sum_{j=0}^{p-1} n_j e_j - n \pi\right) = \nu(n\pi - n\pi) = 0.$$
- *(2) Uniform norm bound:* For $i \in G_j$,
  $$\|b_i\|_2^2 = \nu^2 \|e_j - \pi\|_2^2 = \nu^2 \left(1 - 2 \pi_j + \sum_{\ell=0}^{p-1} \pi_\ell^2\right).$$
  Because $\pi_\ell \le 2 \pi_j$ for every $\ell$, we have $\sum_{\ell=0}^{p-1} \pi_\ell^2 \le 2 \pi_j \sum_{\ell=0}^{p-1} \pi_\ell = 2 \pi_j$, hence $\|b_i\|_2^2 \le \nu^2$ and $\|b_i\|_2 \le \nu$.
- *(3) Weighted block-sum lower bound:* Fix $1 \le m \le \lfloor p/8 \rfloor$, indices $(i_1, \dots, i_m)$, and weights $a_\ell \ge \frac{1}{2}$. For each $j \in \{0, \dots, p - 1\}$, set
  $$c_j := \sum_{\{\ell \in \{1, \dots, m\} :\, g(i_\ell) = j\}} a_\ell \ge 0, \qquad A := \sum_{\ell=1}^m a_\ell = \sum_{j=0}^{p-1} c_j \ge \frac{m}{2}.$$
  The active support $S := \{g(i_\ell) : \ell \in \{1, \dots, m\}\}$ satisfies $|S| \le m$ and $c_j = 0$ for $j \notin S$. Expanding the squared Euclidean norm yields
  $$\left\|\sum_{\ell=1}^m a_\ell b_{i_\ell}\right\|_2^2 = \nu^2 \sum_{j=0}^{p-1} (c_j - A \pi_j)^2 = \nu^2 \left(\sum_{j=0}^{p-1} c_j^2 - 2 A \sum_{j=0}^{p-1} c_j \pi_j + A^2 \sum_{j=0}^{p-1} \pi_j^2\right).$$
  By Cauchy–Schwarz on $S$,
  $$A^2 = \left(\sum_{j \in S} 1 \cdot c_j\right)^2 \le |S| \sum_{j \in S} c_j^2 \le m \sum_{j=0}^{p-1} c_j^2 \implies \sum_{j=0}^{p-1} c_j^2 \ge \frac{A^2}{m}.$$
  Since $\pi_j \le \frac{2}{p}$ and $c_j \ge 0$, we have $2 A \sum_{j=0}^{p-1} c_j \pi_j \le \frac{4 A^2}{p}$. Dropping $A^2 \sum_{j=0}^{p-1} \pi_j^2 \ge 0$ and using $8 m \le p$ (so $\frac{4}{p} \le \frac{1}{2m}$) and $A \ge \frac{m}{2}$ gives
  $$\left\|\sum_{\ell=1}^m a_\ell b_{i_\ell}\right\|_2^2 \ge \nu^2 \left(\frac{A^2}{m} - \frac{4 A^2}{p}\right) \ge \nu^2 \, \frac{A^2}{2m} \ge \nu^2 \, \frac{(m/2)^2}{2m} = \frac{m}{8} \nu^2. \qquad \square$$

---

### Lemma 2 (Smooth Saturation Functions $\psi$ and $\chi$)

*Given positive reals $c_0, R_x, R_y > 0$, define $\psi : \mathbb{R}^p \to \mathbb{R}$ and $\chi : \mathbb{R} \to \mathbb{R}$ by*
$$\psi(x) := c_0 R_x^2 \, \frac{\|x\|_2^2}{R_x^2 + \|x\|_2^2}, \qquad \chi(y) := \frac{R_y \, y}{\sqrt{R_y^2 + y^2}}.$$
*Then $\psi \in C^\infty(\mathbb{R}^p)$ and $\chi \in C^\infty(\mathbb{R})$, and for all $x, u \in \mathbb{R}^p$ and $y \in \mathbb{R}$:*
1. $0 \le \psi(x) < c_0 R_x^2$, $\psi(0) = 0$, *and whenever $\|x\|_2 \ge R_x$, $\psi(x) \ge \frac{1}{2} c_0 R_x^2$.*
2. $\nabla \psi(x) = \dfrac{2 c_0 R_x^4}{(R_x^2 + \|x\|_2^2)^2} \, x$, *with $\nabla \psi(0) = 0$ and $\|\nabla \psi(x)\|_2 \le c_0 R_x$.*
3. $\nabla^2 \psi(x) u = \dfrac{2 c_0 R_x^4}{(R_x^2 + \|x\|_2^2)^2} u - \dfrac{8 c_0 R_x^4}{(R_x^2 + \|x\|_2^2)^3} \langle x, u \rangle x$, *which is symmetric and satisfies $\bigl|\langle u, \nabla^2 \psi(x) u \rangle\bigr| \le 2 c_0 \|u\|_2^2$.*
4. $|\chi(y)| < R_y$ *and $\chi(0) = 0$.*
5. $\chi'(y) = \dfrac{R_y^3}{(R_y^2 + y^2)^{3/2}} \in (0, 1]$ *is even, and whenever $|y| \le R_y$, $\chi'(y) \ge \frac{1}{3}$.*
6. $\chi''(y) = \dfrac{-3 R_y^3 y}{(R_y^2 + y^2)^{5/2}}$, *and $|\chi''(y)| \le \dfrac{1}{R_y}$.*

**Proof.**
Since $R_x^2 + \|x\|_2^2 \ge R_x^2 > 0$ and $R_y^2 + y^2 \ge R_y^2 > 0$, both $\psi$ and $\chi$ are $C^\infty$.
1. Immediate from $0 \le \frac{\|x\|_2^2}{R_x^2 + \|x\|_2^2} < 1$, and $\|x\|_2 \ge R_x \implies R_x^2 + \|x\|_2^2 \le 2 \|x\|_2^2 \implies \psi(x) \ge \frac{1}{2} c_0 R_x^2$.
2. Differentiating $r \mapsto c_0 R_x^2 \frac{r}{R_x^2 + r}$ at $r = \|x\|_2^2$ via the chain rule yields $\nabla \psi(x) = \frac{2 c_0 R_x^4}{(R_x^2 + \|x\|_2^2)^2} x$. The algebraic sum-of-squares identity
   $$(R_x^2 + \|x\|_2^2)^2 - 2 R_x^3 \|x\|_2 = R_x^2 (R_x - \|x\|_2)^2 + R_x^2 \|x\|_2^2 + \|x\|_2^4 \ge 0$$
   immediately gives $\|\nabla \psi(x)\|_2 = \frac{2 c_0 R_x^4 \|x\|_2}{(R_x^2 + \|x\|_2^2)^2} \le c_0 R_x$.
3. Differentiating $\nabla \psi(x)$ in direction $u$ gives the stated symmetric operator $\nabla^2 \psi(x)$, with quadratic form
   $$\langle u, \nabla^2 \psi(x) u \rangle = \frac{2 c_0 R_x^4}{(R_x^2 + \|x\|_2^2)^3} \Bigl((R_x^2 + \|x\|_2^2) \|u\|_2^2 - 4 \langle x, u \rangle^2\Bigr).$$
   By Cauchy–Schwarz, $0 \le \langle x, u \rangle^2 \le \|x\|_2^2 \|u\|_2^2$, whence
   $$(R_x^2 - 3 \|x\|_2^2) \|u\|_2^2 \le (R_x^2 + \|x\|_2^2) \|u\|_2^2 - 4 \langle x, u \rangle^2 \le (R_x^2 + \|x\|_2^2) \|u\|_2^2.$$
   Using $R_x^4 (R_x^2 + \|x\|_2^2) \le (R_x^2 + \|x\|_2^2)^3$ and the explicit sum-of-squares identity
   $$(R_x^2 + \|x\|_2^2)^3 + R_x^4 (R_x^2 - 3 \|x\|_2^2) = 2 R_x^6 + 3 R_x^2 \|x\|_2^4 + \|x\|_2^6 \ge 0,$$
   we obtain $R_x^4 \bigl|(R_x^2 + \|x\|_2^2)\|u\|_2^2 - 4 \langle x, u \rangle^2\bigr| \le (R_x^2 + \|x\|_2^2)^3 \|u\|_2^2$, so $|\langle u, \nabla^2 \psi(x) u \rangle| \le 2 c_0 \|u\|_2^2$.
4. Immediate from $|y| < \sqrt{R_y^2 + y^2}$ and $\chi(0) = 0$.
5. Direct differentiation gives $\chi'(y) = R_y^3 (R_y^2 + y^2)^{-3/2} \in (0, 1]$, which is even in $y$. If $|y| \le R_y$, then $(R_y^2 + y^2)^3 \le (2 R_y^2)^3 = 8 R_y^6 < 9 R_y^6$, so taking square roots yields $\chi'(y) > \frac{1}{3}$.
6. Differentiating $\chi'(y)$ yields $\chi''(y) = -3 R_y^3 y (R_y^2 + y^2)^{-5/2}$. The explicit sum-of-squares identity
   $$(R_y^2 + y^2)^5 - 9 R_y^8 y^2 = R_y^6 (R_y^2 - 3 y^2)^2 + 2 R_y^8 y^2 + R_y^6 y^4 + 10 R_y^4 y^6 + 5 R_y^2 y^8 + y^{10} \ge 0$$
   implies $(3 R_y^4 |y|)^2 = 9 R_y^8 y^2 \le (R_y^2 + y^2)^5$, so $3 R_y^4 |y| \le (R_y^2 + y^2)^{5/2}$, i.e., $|\chi''(y)| \le \frac{1}{R_y}$. $\square$

---

### Construction of the Objective and Verification of Hypotheses

Set the construction parameters
$$\alpha := \frac{L}{4}, \qquad \tilde{\mu} := 2 \mu, \qquad \eta_{\min} := \frac{1}{4 \mu n K}, \qquad R_x := \frac{\nu \sqrt{p}}{96 \mu n K},$$
$$c_0 := \frac{\sqrt{\alpha \tilde{\mu}}}{8 R_x}, \qquad R_y := \frac{4 c_0 R_x^2}{\tilde{\mu}}.$$
These satisfy the exact algebraic identities
$$c_0 R_x = \frac{\sqrt{\alpha \tilde{\mu}}}{8}, \qquad c_0 R_y = \frac{4 (c_0 R_x)^2}{\tilde{\mu}} = \frac{\alpha}{16}, \qquad \frac{c_0 R_x^2}{R_y} = \frac{\tilde{\mu}}{4}, \qquad \frac{c_0 R_x^2}{\tilde{\mu}} = \frac{R_y}{4} = \frac{\sqrt{\kappa}}{16 \sqrt{2}} R_x. \tag{1}$$

Decompose $w \in \mathbb{R}^d$ orthogonally as $w = (x, y, z_1, z_2, \zeta) \in \mathbb{R}^p \times \mathbb{R} \times \mathbb{R} \times \mathbb{R} \times \mathbb{R}^{d - p - 3}$ (with the $\zeta$-block empty when $d = p + 3$). Let $b_1, \dots, b_n \in \mathbb{R}^p$ be the vectors from Lemma 1, and let $\psi, \chi$ be as in Lemma 2 with $(c_0, R_x, R_y)$. Define $f_1, \dots, f_n : \mathbb{R}^d \to \mathbb{R}$ by
$$f_i(x, y, z_1, z_2, \zeta) := \frac{\alpha}{2} \|x\|_2^2 + \langle b_i, x \rangle + \frac{\tilde{\mu}}{2} y^2 + \chi(y) \psi(x) + \frac{\mu}{2} z_1^2 + \frac{L}{2} z_2^2 + \frac{\mu}{2} \|\zeta\|_2^2,$$
and define the starting point $w_0 = (x_0, y_0, z_{1,0}, z_{2,0}, \zeta_0) \in \mathbb{R}^d$ by
$$x_0 := 0, \qquad y_0 := 0, \qquad z_{1,0} := \sqrt{\frac{\nu^2}{2 \mu L}}, \qquad z_{2,0} := \sqrt{\frac{\nu^2}{2 L^2}}, \qquad \zeta_0 := 0.$$

### Lemma 3 (Verification of All Hypotheses of FRL-493)

*The functions $f_1, \dots, f_n$, their average $F = \frac{1}{n} \sum_{i=1}^n f_i$, and $w_0$ satisfy Claims 1–4 of Theorem 1.*

**Proof.**
By Lemma 1(1), $\sum_{i=1}^n b_i = 0$, so
$$F(x, y, z_1, z_2, \zeta) = \frac{\alpha}{2} \|x\|_2^2 + \frac{\tilde{\mu}}{2} y^2 + \chi(y) \psi(x) + \frac{\mu}{2} z_1^2 + \frac{L}{2} z_2^2 + \frac{\mu}{2} \|\zeta\|_2^2.$$
Since each block term is $C^\infty$ by Lemma 2, every $f_i \in C^\infty(\mathbb{R}^d)$.

- *Gradient deviation (Claim 3):* For every $i \in \{1, \dots, n\}$ and $w \in \mathbb{R}^d$,
  $$\nabla f_i(w) = \Bigl(\alpha x + \chi(y) \nabla \psi(x) + b_i,\; \tilde{\mu} y + \chi'(y) \psi(x),\; \mu z_1,\; L z_2,\; \mu \zeta\Bigr),$$
  so $\nabla f_i(w) - \nabla F(w) = (b_i, 0, 0, 0, 0)$. By Lemma 1(2), $\|\nabla f_i(w) - \nabla F(w)\|_2 = \|b_i\|_2 \le \nu$.

- *Global Hessian spectrum, $L$-smoothness, and $\mu$-strong convexity (Claim 1):* Every $f_i$ and $F$ share the same symmetric Hessian $H(w) := \nabla^2 f_i(w) = \nabla^2 F(w)$ everywhere. For any direction $h = (u, v, h_1, h_2, h_\zeta)$,
  $$\langle h, H(w) h \rangle = Q_{\mathrm{core}}(u, v) + \mu h_1^2 + L h_2^2 + \mu \|h_\zeta\|_2^2,$$
  where
  $$Q_{\mathrm{core}}(u, v) := \alpha \|u\|_2^2 + \chi(y) \langle u, \nabla^2 \psi(x) u \rangle + 2 v \chi'(y) \langle \nabla \psi(x), u \rangle + \bigl(\tilde{\mu} + \chi''(y) \psi(x)\bigr) v^2.$$
  By Lemma 2 and (1):
  - $\bigl|\chi(y) \langle u, \nabla^2 \psi(x) u \rangle\bigr| \le R_y \cdot 2 c_0 \|u\|_2^2 = \frac{1}{8} \alpha \|u\|_2^2$,
  - $\bigl|\chi''(y) \psi(x)\bigr| v^2 \le \frac{c_0 R_x^2}{R_y} v^2 = \frac{1}{4} \tilde{\mu} v^2$,
  - $\bigl|2 v \chi'(y) \langle \nabla \psi(x), u \rangle\bigr| \le 2 |v| (c_0 R_x) \|u\|_2 = \frac{1}{4} \sqrt{\alpha \tilde{\mu}} \|u\|_2 |v| \le \frac{1}{8} \alpha \|u\|_2^2 + \frac{1}{8} \tilde{\mu} v^2$, since $\bigl(\sqrt{\alpha/8} \|u\|_2 - \sqrt{\tilde{\mu}/8} |v|\bigr)^2 \ge 0$.

  Combining these three bounds yields
  $$\frac{3}{4} \alpha \|u\|_2^2 + \frac{5}{8} \tilde{\mu} v^2 \le Q_{\mathrm{core}}(u, v) \le \frac{5}{4} \alpha \|u\|_2^2 + \frac{11}{8} \tilde{\mu} v^2.$$
  Since $\alpha = \frac{L}{4}$, $\tilde{\mu} = 2\mu$, and $\kappa = L / \mu \ge 16$, we have $\frac{3}{4}\alpha = \frac{3}{16} L \ge 3\mu \ge \mu$, $\frac{5}{8}\tilde{\mu} = \frac{5}{4}\mu \ge \mu$, $\frac{5}{4}\alpha = \frac{5}{16} L \le L$, and $\frac{11}{8}\tilde{\mu} = \frac{11}{4}\mu \le \frac{11}{64} L \le L$. Together with $\mu \le L$ on $(h_1, h_2, h_\zeta)$,
  $$\mu \|h\|_2^2 \le \langle h, H(w) h \rangle \le L \|h\|_2^2 \qquad \forall w, h \in \mathbb{R}^d. \tag{2}$$
  To deduce $\|H(w)\|_{\mathrm{op}} \le L$ without spectral diagonalization, observe that because $H(w)$ is symmetric and positive definite, the quadratic form $t \mapsto \langle a + t b, H(w)(a + t b) \rangle \ge 0$ yields the PSD Cauchy–Schwarz inequality $\langle a, H(w) b \rangle^2 \le \langle a, H(w) a \rangle \langle b, H(w) b \rangle$. Setting $a = h$ and $b = g := H(w) h$ gives
  $$\|g\|_2^4 = \langle h, H(w) g \rangle^2 \le \langle h, H(w) h \rangle \langle g, H(w) g \rangle \le (L \|h\|_2^2)(L \|g\|_2^2) = L^2 \|h\|_2^2 \|g\|_2^2,$$
  whence $\|H(w) h\|_2 \le L \|h\|_2$ for all $h$, so $\|H(w)\|_{\mathrm{op}} \le L$. By the Mean Value Theorem on $\nabla f_i$, $\|\nabla f_i(w) - \nabla f_i(w')\|_2 \le L \|w - w'\|_2$ for all $w, w' \in \mathbb{R}^d$.

  For $\mu$-strong convexity, set $d_0 := w' - w$ and $\varphi(t) := f_i(w + t d_0) - f_i(w) - t \langle \nabla f_i(w), d_0 \rangle - \frac{\mu}{2} t^2 \|d_0\|_2^2$. Then $\varphi(0) = 0$, $\varphi'(0) = 0$, and $\varphi''(t) = \langle d_0, H(w + t d_0) d_0 \rangle - \mu \|d_0\|_2^2 \ge 0$ by (2), so $\varphi'$ is monotone increasing ($\varphi'(t) \ge 0$ on $[0, \infty)$) and hence $\varphi(1) \ge \varphi(0) = 0$, proving the first-order $\mu$-strong convexity inequality for every $f_i$ and identically for $F$:
  $$F(w') \ge F(w) + \langle \nabla F(w), w' - w \rangle + \frac{\mu}{2} \|w' - w\|_2^2 \qquad \forall w, w' \in \mathbb{R}^d. \tag{3}$$
  Applying the first-order inequality for $f_i$ at $w_t := a w + b w'$ ($a, b \ge 0$, $a + b = 1$) toward $w$ and $w'$ and forming the $a, b$-weighted combination cancels the linear gradient term and yields the midpoint strong-convexity inequality immediately.

- *Finite infimum, blockwise bounds, and $\mu$-PL (Claim 2):* By Lemma 2, $\psi(0) = 0$, $\nabla \psi(0) = 0$, and $\chi(0) = 0$, so $F(0) = 0$ and $\nabla F(0) = 0$. Setting $w = 0$ in (3) yields $F(w') \ge \frac{\mu}{2} \|w'\|_2^2 \ge 0 = F(0)$, proving $F^\star = \inf_{w \in \mathbb{R}^d} F(w) = 0$ (finite and attained at $0$). Evaluating $F(x, y, 0, 0, 0) \ge \frac{\mu}{2}(\|x\|_2^2 + y^2)$ shows that the $(x, y)$ core is itself bounded below by $\frac{\mu}{2}(\|x\|_2^2 + y^2) \ge 0$, so every additive block of $F$ is nonnegative:
  $$F(w) \ge \max\!\left(\frac{\mu}{2} y^2,\; \frac{\mu}{2} z_1^2,\; \frac{L}{2} z_2^2\right) \qquad \forall w = (x, y, z_1, z_2, \zeta) \in \mathbb{R}^d. \tag{4}$$
  Setting $w' = 0$ in (3) for arbitrary $w \in \mathbb{R}^d$ and completing the square gives
  $$0 = F^\star \ge F(w) + \langle \nabla F(w), -w \rangle + \frac{\mu}{2} \|-w\|_2^2 = F(w) + \frac{\mu}{2} \left\|-w + \frac{1}{\mu} \nabla F(w)\right\|_2^2 - \frac{1}{2\mu} \|\nabla F(w)\|_2^2 \ge F(w) - \frac{1}{2\mu} \|\nabla F(w)\|_2^2,$$
  so $\frac{1}{2} \|\nabla F(w)\|_2^2 \ge \mu (F(w) - F^\star)$ everywhere.

- *Initial suboptimality (Claim 4):* Since $x_0 = 0$, $y_0 = 0$, $\zeta_0 = 0$, and $\chi(0)\psi(0) = 0$,
  $$F(w_0) - F^\star = \frac{\mu}{2} z_{1,0}^2 + \frac{L}{2} z_{2,0}^2 = \frac{\mu}{2} \cdot \frac{\nu^2}{2 \mu L} + \frac{L}{2} \cdot \frac{\nu^2}{2 L^2} = \frac{\nu^2}{2 L} \le \frac{\nu^2}{L}. \qquad \square$$

---

### Analysis of the SGD Trajectory

Fix an arbitrary constant step size $\eta > 0$ and an arbitrary index sequence $(i_t)_{t \ge 0}$ in $\{1, \dots, n\}$. Write $w_t = (x_t, y_t, z_{1,t}, z_{2,t}, \zeta_t)$. Because $\nabla \psi(x)$ is radial, the SGD recursion $w_{t+1} = w_t - \eta \nabla f_{i_t}(w_t)$ decouples cleanly into
$$x_{t+1} = r_t x_t - \eta b_{i_t}, \qquad r_t := 1 - \eta \left(\alpha + \frac{2 c_0 R_x^4 \chi(y_t)}{(R_x^2 + \|x_t\|_2^2)^2}\right), \tag{5}$$
$$y_{t+1} = (1 - \eta \tilde{\mu}) y_t - \eta \chi'(y_t) \psi(x_t), \tag{6}$$
$$z_{1, t+1} = (1 - \eta \mu) z_{1, t}, \qquad z_{2, t+1} = (1 - \eta L) z_{2, t}, \qquad \zeta_{t+1} = (1 - \eta \mu) \zeta_t = 0. \tag{7}$$

### Lemma 4 (Step-Size Trapping: Cases I and II)

1. *(Case I: $\eta \ge \frac{2}{L}$)* $F(w_{nK}) - F^\star \ge \dfrac{\nu^2}{4 L}$.
2. *(Case II: $0 < \eta < \eta_{\min} = \frac{1}{4 \mu n K}$)* $F(w_{nK}) - F^\star \ge \dfrac{\nu^2}{12 L}$.

**Proof.**
1. If $\eta \ge \frac{2}{L}$, then $|1 - \eta L| = \eta L - 1 \ge 1$, so by (7) and (4),
   $$F(w_{nK}) - F^\star \ge \frac{L}{2} z_{2, nK}^2 = \frac{L}{2} (1 - \eta L)^{2 n K} z_{2,0}^2 \ge \frac{L}{2} z_{2,0}^2 = \frac{\nu^2}{4 L}.$$
2. If $0 < \eta < \frac{1}{4 \mu n K}$, then $u := \eta \mu$ satisfies $0 < u < \frac{1}{4 n K} \le \frac{1}{2}$ (as $n \ge 8, K \ge 1$). For every $u \in [0, \frac{1}{2}]$, $(1 - u)(1 + 2u) = 1 + u - 2u^2 = 1 + u(1 - 2u) \ge 1$ and $1 + 2u \le e^{2u}$ imply $1 - u \ge e^{-2u}$. Moreover, $(5/6)^6 = \frac{15625}{46656} > \frac{1}{3}$ and $5/6 \le e^{-1/6}$ imply $e^{-1} \ge (5/6)^6 > \frac{1}{3}$. Hence by (7) and (4),
   $$z_{1, nK}^2 = (1 - \eta \mu)^{2 n K} z_{1,0}^2 \ge e^{-4 \eta \mu n K} z_{1,0}^2 \ge e^{-1} z_{1,0}^2 > \frac{1}{3} z_{1,0}^2,$$
   so $F(w_{nK}) - F^\star \ge \frac{\mu}{2} z_{1, nK}^2 \ge \frac{\mu}{6} z_{1,0}^2 = \frac{\nu^2}{12 L}$. $\square$

---

### Lemma 5 (Contraction Bounds and Unavoidable $x$-Excursions in Case III)

*Assume $\eta_{\min} \le \eta < \frac{2}{L}$, and define the positive integer block length*
$$m := \max\!\left(1,\; \min\!\left(\left\lfloor \frac{p}{8} \right\rfloor,\; \left\lfloor \frac{4}{9 \eta \alpha} \right\rfloor\right)\right).$$
*Then:*
1. $1 \le m \le \lfloor p / 8 \rfloor$ *(so $8 m \le p$).*
2. *For every $t \ge 0$, $r_t \in \bigl[1 - \frac{9}{8} \eta \alpha,\; 1 - \frac{7}{8} \eta \alpha\bigr] \subset \bigl(\frac{7}{16}, 1\bigr)$.*
3. $\rho := 1 - \eta \tilde{\mu} \in \bigl(\frac{3}{4}, 1\bigr)$ *and $\rho^m \ge \frac{1}{2}$.*
4. *For every integer $s \ge 0$,*
   $$\max\!\left(\|x_s\|_2,\; \|x_{s+m}\|_2\right) \ge R_x, \qquad \text{and hence} \qquad \max\!\left(\psi(x_s),\; \psi(x_{s+m})\right) \ge \frac{1}{2} c_0 R_x^2.$$

**Proof.**
1. Immediate since $p \ge 8$ implies $\lfloor p / 8 \rfloor \ge 1$.
2. By Lemma 2(4) and (1), $|\chi(y_t)| < R_y$ and $2 c_0 R_y = \frac{\alpha}{8}$. Because $0 < \frac{R_x^4}{(R_x^2 + \|x_t\|_2^2)^2} \le 1$, (5) gives $1 - \frac{9}{8}\eta\alpha \le r_t \le 1 - \frac{7}{8}\eta\alpha$. Since $\alpha = \frac{L}{4}$ and $0 < \eta < \frac{2}{L}$, we have $0 < \frac{9}{8}\eta\alpha < \frac{9}{16}$, whence $r_t \in (\frac{7}{16}, 1)$.
3. Since $\tilde{\mu} = 2\mu$, $16\mu \le L$, and $0 < \eta < \frac{2}{L}$, we have $0 < \eta \tilde{\mu} < \frac{4\mu}{L} \le \frac{1}{4}$, so $\rho \in (\frac{3}{4}, 1)$.
   - If $m = 1$, then $\rho^m = \rho > \frac{3}{4} > \frac{1}{2}$.
   - If $m \ge 2$, then $m \le \lfloor \frac{4}{9\eta\alpha} \rfloor \le \frac{4}{9\eta\alpha} = \frac{16}{9\eta L}$, so $m \eta \tilde{\mu} \le \frac{32\mu}{9L} \le \frac{2}{9}$. By Bernoulli's inequality ($(1 - u)^m \ge 1 - m u$ for $u \le 1$), $\rho^m \ge 1 - m \eta \tilde{\mu} \ge \frac{7}{9} > \frac{1}{2}$.
4. Unrolling the scalar-weighted recursion (5) from $s$ to $s + m$ yields
   $$x_{s+m} = P_{s,m} x_s - \eta \sum_{\ell=0}^{m-1} a_{s,\ell} b_{i_{s+\ell}}, \qquad P_{s,m} := \prod_{j=s}^{s+m-1} r_j, \qquad a_{s,\ell} := \prod_{j=s+\ell+1}^{s+m-1} r_j,$$
   with empty products equal to $1$. By Part (2), $P_{s,m} \in (0, 1)$. Moreover, $a_{s,\ell} \ge \frac{1}{2}$ for all $\ell \in \{0, \dots, m - 1\}$:
   - if $m = 1$, then $\ell = 0$ and $a_{s,0} = 1 \ge \frac{1}{2}$;
   - if $m \ge 2$, then $m \le \frac{4}{9\eta\alpha}$ gives $\frac{9}{8}\eta\alpha m \le \frac{1}{2}$, so by Part (2) and Bernoulli's inequality,
     $$a_{s,\ell} \ge \left(1 - \frac{9}{8} \eta \alpha\right)^{m - 1 - \ell} \ge 1 - (m - 1 - \ell) \cdot \frac{9}{8}\eta\alpha \ge 1 - \frac{9}{8}\eta\alpha m \ge \frac{1}{2}.$$
   Applying Lemma 1(3) (which requires only $1 \le m \le \lfloor p/8 \rfloor$ and $a_{s,\ell} \ge \frac{1}{2}$) gives $\left\|\sum_{\ell=0}^{m-1} a_{s,\ell} b_{i_{s+\ell}}\right\|_2 \ge \frac{\sqrt{m}}{2\sqrt{2}} \nu$. By the triangle inequality and $P_{s,m} \in (0, 1)$,
   $$2 \max\!\left(\|x_s\|_2, \|x_{s+m}\|_2\right) \ge \|x_{s+m}\|_2 + \|x_s\|_2 \ge \|x_{s+m}\|_2 + P_{s,m} \|x_s\|_2 \ge \|P_{s,m} x_s - x_{s+m}\|_2 \ge \frac{\eta \nu \sqrt{m}}{2\sqrt{2}},$$
   and hence
   $$\max\!\left(\|x_s\|_2, \|x_{s+m}\|_2\right) \ge \frac{1}{4\sqrt{2}} \, \eta \nu \sqrt{m}. \tag{8}$$
   We verify $\frac{1}{4\sqrt{2}} \eta \nu \sqrt{m} \ge R_x$ across all three exhaustive sub-regimes of $\eta \ge \eta_{\min}$:
   - *Sub-regime (a):* $\eta \le \frac{4}{9 \alpha \lfloor p/8 \rfloor}$. Then $\lfloor \frac{4}{9\eta\alpha} \rfloor \ge \lfloor p/8 \rfloor \ge 1$, so $m = \lfloor p/8 \rfloor$. Because $p \ge 8$, writing $p = 8k + r'$ with $k \ge 1$ and $0 \le r' \le 7$ gives $p \le 15 k = 15 m$, i.e., $m \ge p / 15$. Together with $\eta \ge \eta_{\min} = \frac{1}{4\mu n K}$ and $16^2 \cdot 30 = 7680 < 9216 = 96^2$,
     $$\left(\frac{1}{4\sqrt{2}} \eta \nu \sqrt{m}\right)^2 = \frac{\eta^2 \nu^2 m}{32} \ge \frac{\nu^2 p}{16 \cdot 15 \cdot 32 (\mu n K)^2} = \frac{\nu^2 p}{7680 (\mu n K)^2} > \frac{\nu^2 p}{9216 (\mu n K)^2} = R_x^2.$$
   - *Sub-regime (b):* $\frac{4}{9 \alpha \lfloor p/8 \rfloor} < \eta \le \frac{4}{9 \alpha}$. Then $1 \le \lfloor \frac{4}{9\eta\alpha} \rfloor \le \lfloor p/8 \rfloor$, so $m = \lfloor \frac{4}{9\eta\alpha} \rfloor$. Since $\lfloor u \rfloor > \frac{u}{2}$ for all $u \ge 1$, $m > \frac{2}{9\eta\alpha} = \frac{8}{9\eta L}$. Also $\eta > \frac{4}{9(L/4)(p/8)} = \frac{128}{9 L p}$. Using $p \le n$, $L \le \mu K$ (so $L p \le \mu n K$), and $32 / 81 > 1 / 4$,
     $$\frac{\eta^2 \nu^2 m}{32} > \frac{\eta \nu^2}{36 L} > \frac{32 \nu^2}{81 L^2 p} > \frac{\nu^2}{4 L^2 p} = \frac{2304 (\mu n K)^2}{(L p)^2} R_x^2 \ge 2304 R_x^2 > R_x^2.$$
   - *Sub-regime (c):* $\eta > \frac{4}{9\alpha} = \frac{16}{9L}$. Here $m \ge 1$, and using $8 / 81 > 1 / 16$, $p \ge 1$, and $L p \le \mu n K$,
     $$\frac{\eta^2 \nu^2 m}{32} \ge \frac{(16 / (9L))^2 \nu^2}{32} = \frac{8 \nu^2}{81 L^2} > \frac{\nu^2}{16 L^2} \ge \frac{\nu^2}{16 L^2 p} = \frac{576 (\mu n K)^2}{(L p)^2} R_x^2 \ge 576 R_x^2 > R_x^2.$$

   In every sub-regime, $\frac{1}{4\sqrt{2}} \eta \nu \sqrt{m} \ge R_x$, so (8) yields $\max(\|x_s\|_2, \|x_{s+m}\|_2) \ge R_x$. Lemma 2(1) immediately implies $\max(\psi(x_s), \psi(x_{s+m})) \ge \frac{1}{2} c_0 R_x^2$. $\square$

---

### Lemma 6 (Monotone Signed Drift and Tail Accumulation of $y$ in Case III)

*Assume $\eta_{\min} \le \eta < \frac{2}{L}$, and set $u_t := -y_t$ for $t \ge 0$ and $\rho := 1 - \eta \tilde{\mu}$. Then:*
1. $u_t \ge 0$ *for every $t \ge 0$.*
2. *For every pair of integers $t_0, N$ with $L_{\mathrm{tail}} := N - t_0 \ge 2m$,*
   $$\frac{\eta}{3} \sum_{t = t_0}^{N - 1} \rho^{N - 1 - t} \psi(x_t) \ge \frac{c_0 R_x^2}{48 \tilde{\mu}} \bigl(1 - \rho^{L_{\mathrm{tail}}}\bigr).$$
3. $u_{nK} \ge \dfrac{c_0 R_x^2}{144 \tilde{\mu}}$.

**Proof.**
By (6) and evenness of $\chi'$ (Lemma 2(5)), $u_0 = 0$ and
$$u_{t+1} = \rho u_t + \eta \chi'(u_t) \psi(x_t) \qquad (t \ge 0). \tag{9}$$

- *(1) Nonnegativity:* By Lemma 5(3), $\rho > \frac{3}{4} > 0$, and by Lemma 2(1,5), $\chi'(u_t) > 0$ and $\psi(x_t) \ge 0$. Induction from $u_0 = 0$ gives $u_t \ge 0$ for all $t \ge 0$.

- *(2) Geometric tail tiling:* Set $W_t := \rho^{N - 1 - t} > 0$ for $t \in \{t_0, \dots, N - 1\}$; since $\rho \in (0, 1)$, $W_t$ is increasing in $t$. Let $q' := \lfloor L_{\mathrm{tail}} / (2m) \rfloor \ge 1$ and $B := 2 m q'$. Then $2m \le B \le L_{\mathrm{tail}}$ and $0 \le L_{\mathrm{tail}} - B < 2m \le B$. Notice that $N - B \in \{t_0, \dots, N - 1\}$ always holds (even when $L_{\mathrm{tail}} = B$, where the left sum is empty). Comparing both halves against the pivot weight $W_{N - B}$ yields
  $$\sum_{t = t_0}^{N - B - 1} W_t \le (L_{\mathrm{tail}} - B) W_{N - B} \le B \, W_{N - B} \le \sum_{t = N - B}^{N - 1} W_t,$$
  which implies
  $$\sum_{t = N - B}^{N - 1} W_t \ge \frac{1}{2} \sum_{t = t_0}^{N - 1} W_t = \frac{1 - \rho^{L_{\mathrm{tail}}}}{2(1 - \rho)} = \frac{1 - \rho^{L_{\mathrm{tail}}}}{2 \eta \tilde{\mu}}. \tag{10}$$
  Partition $\{N - B, \dots, N - 1\}$ into $q'$ contiguous blocks $\{a, \dots, a + 2m - 1\}$ of length $2m$, and partition each block into $m$ disjoint pairs $(t_1, t_2) = (a + j, a + m + j)$ for $j \in \{0, \dots, m - 1\}$. On every pair, $W_{t_1} = \rho^m W_{t_2} \le W_{t_2}$, and by Lemma 5(3), $\rho^m \ge \frac{1}{2}$, hence
  $$W_{t_1} \ge \frac{1}{2} W_{t_2} \implies \min(W_{t_1}, W_{t_2}) = W_{t_1} \ge \frac{1}{4}(W_{t_1} + W_{t_2}).$$
  Combining this with Lemma 5(4) ($\max(\psi(x_{t_1}), \psi(x_{t_2})) \ge \frac{1}{2} c_0 R_x^2$) and $\psi \ge 0$ gives
  $$W_{t_1} \psi(x_{t_1}) + W_{t_2} \psi(x_{t_2}) \ge \frac{1}{4}(W_{t_1} + W_{t_2}) \cdot \frac{1}{2} c_0 R_x^2 = \frac{1}{8} c_0 R_x^2 (W_{t_1} + W_{t_2}).$$
  Summing over all $m q'$ disjoint pairs, dropping nonnegative terms $t < N - B$, and applying (10) cancels $\eta$ identically:
  $$\frac{\eta}{3} \sum_{t = t_0}^{N - 1} W_t \psi(x_t) \ge \frac{\eta}{3} \sum_{t = N - B}^{N - 1} W_t \psi(x_t) \ge \frac{\eta}{24} c_0 R_x^2 \sum_{t = N - B}^{N - 1} W_t \ge \frac{c_0 R_x^2}{48 \tilde{\mu}} \bigl(1 - \rho^{L_{\mathrm{tail}}}\bigr).$$

- *(3) Post-saturation dichotomy:* Set $N := nK$. By Part (1) ($u_t \ge 0$) and Lemma 2(5), whenever $t_0 \in \{0, \dots, N\}$ satisfies $u_t \le R_y$ for all $t \in \{t_0, \dots, N - 1\}$, we have $\chi'(u_t) \ge \frac{1}{3}$ on every such step, so induction on (9) yields
  $$u_N \ge \rho^{N - t_0} u_{t_0} + \frac{\eta}{3} \sum_{t = t_0}^{N - 1} \rho^{N - 1 - t} \psi(x_t), \tag{11}$$
  where the sum is $0$ when $t_0 = N$. Recall from (1) that $R_y = \frac{4 c_0 R_x^2}{\tilde{\mu}}$.
  - *Subcase A:* $u_t \le R_y$ for all $t \in \{0, \dots, N\}$. Taking $t_0 = 0$ in (11) and noting $N = nK \ge n \ge p \ge 8m \ge 2m$ (Lemma 5(1)), Part (2) yields $u_N \ge \frac{c_0 R_x^2}{48 \tilde{\mu}}(1 - \rho^N)$. Using $1 - \eta \tilde{\mu} \le e^{-\eta \tilde{\mu}}$, $\tilde{\mu} = 2\mu$, $\eta \ge \frac{1}{4 \mu N}$, and $e^{1/2} \ge (5/4)^2 = \frac{25}{16} > \frac{3}{2}$ (so $e^{-1/2} < \frac{2}{3}$):
    $$\rho^N \le e^{-\eta \tilde{\mu} N} = e^{-2 \eta \mu N} \le e^{-1/2} < \frac{2}{3} \implies 1 - \rho^N > \frac{1}{3},$$
    giving $u_N \ge \frac{c_0 R_x^2}{144 \tilde{\mu}}$.
  - *Subcase B:* There exists $t \in \{0, \dots, N\}$ with $u_t > R_y$. Let $t^\star \in \{0, \dots, N\}$ be the largest such index.
    - If $t^\star = N$, then $u_N > R_y = \frac{4 c_0 R_x^2}{\tilde{\mu}} > \frac{c_0 R_x^2}{144 \tilde{\mu}}$.
    - If $t^\star < N$, put $t_0 := t^\star + 1 \le N$. By (9), $u_{t_0} \ge \rho u_{t^\star} > \rho R_y$. By maximality of $t^\star$, $u_t \le R_y$ for all $t \in \{t_0, \dots, N - 1\}$, so (11) gives
      $$u_N \ge \rho^{N - t^\star} R_y + \frac{\eta}{3} \sum_{t = t_0}^{N - 1} \rho^{N - 1 - t} \psi(x_t).$$
      - If $\rho^{N - t^\star} \ge \frac{1}{4}$, the first term alone gives $u_N \ge \frac{1}{4} R_y = \frac{c_0 R_x^2}{\tilde{\mu}} > \frac{c_0 R_x^2}{144 \tilde{\mu}}$.
      - If $\rho^{N - t^\star} < \frac{1}{4}$, then since $\rho^{2m} = (\rho^m)^2 \ge \frac{1}{4}$ by Lemma 5(3) and $\rho \in (0, 1)$, we must have $N - t^\star \ge 2m + 1$, so $L_{\mathrm{tail}} := N - t_0 = N - t^\star - 1 \ge 2m$. Furthermore, since $\rho > \frac{3}{4}$,
        $$\rho^{L_{\mathrm{tail}}} = \frac{\rho^{N - t^\star}}{\rho} < \frac{1/4}{3/4} = \frac{1}{3} \implies 1 - \rho^{L_{\mathrm{tail}}} > \frac{2}{3}.$$
        Applying Part (2) to the second term yields $u_N \ge \frac{c_0 R_x^2}{48 \tilde{\mu}} \cdot \frac{2}{3} = \frac{c_0 R_x^2}{72 \tilde{\mu}} > \frac{c_0 R_x^2}{144 \tilde{\mu}}$. $\square$

---

### Completion of the Proof of Theorem 1

Claims 1–4 were established in Lemma 3. For Claim 5, we combine the three exhaustive step-size cases:

- *Case III ($\eta_{\min} \le \eta < \frac{2}{L}$):* By Lemma 6(3), (1), and the definition of $R_x$,
  $$u_{nK} \ge \frac{c_0 R_x^2}{144 \tilde{\mu}} = \frac{\sqrt{\kappa}}{144 \cdot 16 \sqrt{2}} R_x = \frac{\sqrt{\kappa}}{2304 \sqrt{2}} \cdot \frac{\nu \sqrt{p}}{96 \mu n K} = \frac{\sqrt{p L} \, \nu}{221{,}184 \sqrt{2} \, \mu^{3/2} n K}.$$
  Since $221{,}184 = 27 \cdot 2^{13}$, we have $4 \cdot 221{,}184^2 = 729 \cdot 2^{28} = 195{,}689{,}447{,}424$. By (4),
  $$F(w_{nK}) - F^\star \ge \frac{\mu}{2} u_{nK}^2 \ge \frac{1}{4 \cdot 221{,}184^2} \, \frac{p \, L \nu^2}{\mu^2 n^2 K^2} = c_{\mathrm{abs}} \, \frac{p \, L \nu^2}{\mu^2 n^2 K^2}.$$

- *Cases I and II ($\eta \ge \frac{2}{L}$ or $0 < \eta < \eta_{\min}$):* By Lemma 4, $F(w_{nK}) - F^\star \ge \frac{\nu^2}{12 L}$. Using $p \le n$, $L \le \mu K$, and $n \ge 8$,
  $$\frac{p \, L \nu^2}{\mu^2 n^2 K^2} = \frac{p}{n} \cdot \frac{L^2}{\mu^2 K^2} \cdot \frac{1}{n} \cdot \frac{\nu^2}{L} \le \frac{\nu^2}{8 L},$$
  hence $c_{\mathrm{abs}} \, \frac{p \, L \nu^2}{\mu^2 n^2 K^2} \le \frac{c_{\mathrm{abs}}}{8} \frac{\nu^2}{L} < \frac{\nu^2}{12 L} \le F(w_{nK}) - F^\star$.

Thus Claim 5 holds for every $\eta > 0$ and every index sequence $(i_t)_{t \ge 0}$. $\square$

---

## 4. Adaptive Permutation Rules and Proofs of Corollaries 2 and 3

### 4.1. Reduction of Adaptive Epoch-Wise Rules to Schedule-Wise SGD

Consider any probability space $(\Omega, \mathcal{F}, \mathbb{P})$, any positive step-size random variable $\eta : \Omega \to (0, \infty)$, and any adaptive epoch-wise permutation-selection rule that, on sample path $\omega \in \Omega$, chooses at the start of epoch $k \in \{0, \dots, K - 1\}$ a permutation $\pi_k \in S_n$ as an arbitrary function of $\omega$, the supplied objective $(f_1, \dots, f_n, w_0)$, the epoch index $k$, and the entire iterate history $(w_0, \dots, w_{nk})$ (and hence all past gradients and arbitrary computationally unbounded side calculations), then executes the $n$ steps $w_{nk + j + 1} = w_{nk + j} - \eta(\omega) \nabla f_{\pi_k(j+1)}(w_{nk + j})$ for $j = 0, \dots, n - 1$.

Fix $\omega \in \Omega$. By induction on $K$, the realized trajectory $(w_0, \dots, w_{nK})$ coincides identically with the fixed-schedule SGD recursion $w_{t+1} = w_t - \eta(\omega) \nabla f_{i_t}(w_t)$ for the realized index sequence $i_{nk + j} := \pi_k(j + 1) \in \{1, \dots, n\}$. Consequently, Theorem 1(5) applies deterministically at every sample point $\omega \in \Omega$.

### 4.2. Proof of Corollary 2

Fix universal constants $C > 0$, $c > 0$, and logarithm base $b > 1$. Set
$$C_b := C \cdot (\ln b)^{-c} > 0, \qquad M := \frac{48 (4c)^c C_b}{c_{\mathrm{abs}}} > 0, \qquad n := \max\!\bigl(17,\; \lfloor M^2 \rfloor + 1\bigr).$$
Then $n \ge 17 > 16 \ge 8$ and $\sqrt{n} > M$. Set $L := 16$, $\mu := 1$ (so $\kappa = 16$), $\nu := 1$, $K := n$, and $d := n + 3$. Then $d \ge 20 \ge 11$, $K = n > 16 = \kappa$, and $p = \min(d - 3, n) = n$.

Set $X := 2 + n K \kappa = 2 + 16 n^2 > 1$. For any $x > 1$ and $c > 0$, applying $e^u > u$ to $u := \frac{\ln x}{4c} > 0$ gives $x^{1/(4c)} > \frac{\ln x}{4c}$, i.e., $\ln x < 4 c \, x^{1/(4c)}$, and raising to the $c$-th power yields
$$(\ln x)^c < (4c)^c x^{1/4}.$$
Since $n \ge 16$, we have $X = 2 + 16 n^2 \le 81 n^2 = (3\sqrt{n})^4$, so $X^{1/4} \le 3\sqrt{n}$. Using $C \log_b^c(X) = C_b (\ln X)^c$ and $M < \sqrt{n}$,
$$16 C \log_b^c(X) = 16 C_b (\ln X)^c < 48 (4c)^c C_b \sqrt{n} = c_{\mathrm{abs}} M \sqrt{n} < c_{\mathrm{abs}} \, n. \tag{12}$$
Because $0 < c_{\mathrm{abs}} < 1$, (12) verifies the epoch threshold of FRL-493:
$$C \kappa \log_b^c(2 + n K \kappa) = 16 C \log_b^c(X) < c_{\mathrm{abs}} \, n < n = K.$$

Let $(f_1, \dots, f_n, w_0)$ be the $C^\infty$, $\mu$-strongly convex, $L$-smooth admissible objective on $\mathbb{R}^d$ constructed by Theorem 1 for $(16, 1, 1, n, n + 3, n)$ with $F^\star = 0$. For **every** probability space $(\Omega, \mathcal{F}, \mathbb{P})$, positive step-size rule $\eta(\omega) > 0$, and adaptive epoch-wise permutation rule, applying Section 4.1, Theorem 1(5), and (12) at every $\omega \in \Omega$ yields
$$F\bigl(w_{nK}(\omega)\bigr) - F^\star \ge c_{\mathrm{abs}} \, \frac{n \cdot 16 \cdot 1^2}{1^2 \cdot n^2 \cdot n^2} = \frac{16 (c_{\mathrm{abs}} n)}{n^4} > \frac{16 \bigl(16 C \log_b^c(X)\bigr)}{n^4} = C \, \frac{L^2 \nu^2}{\mu^3 n^2 K^2} \, \log_b^c(2 + n K \kappa).$$
Hence the target event
$$E := \left\{\omega \in \Omega : F\bigl(w_{nK}(\omega)\bigr) - F^\star \le C \, \frac{L^2 \nu^2}{\mu^3 n^2 K^2} \, \log_b^c(2 + n K \kappa)\right\}$$
is literally the empty set $E = \emptyset \in \mathcal{F}$, which satisfies $\mathbb{P}(E) = \mathbb{P}(\emptyset) = 0 < \frac{1}{2}$ without any additional measurability assumptions. $\square$

### 4.3. Proof of Corollary 3

Suppose for contradiction that for some logarithm base $b > 1$ there exist $C > 0$ and $c > 0$ such that every admissible instance meeting $K \ge C \kappa \log_b^c(2 + n K \kappa)$ admits a probability space $(\Omega, \mathcal{F}, \mathbb{P})$, positive step-size rule $\eta(\omega) > 0$, and adaptive epoch-wise permutation rule achieving $\mathbb{P}(E) \ge \frac{1}{2}$. Instantiating the admissible counterexample produced by Corollary 2 for $(C, c, b)$ forces both $\mathbb{P}(E) \ge \frac{1}{2}$ and $\mathbb{P}(E) < \frac{1}{2}$, a contradiction. $\square$
