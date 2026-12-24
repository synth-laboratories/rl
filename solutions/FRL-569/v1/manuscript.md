# Sharp Complexity-Theoretic Resolution of Finding the Nearest Change to a Pareto Set

**Sharp Complexity-Theoretic Resolution (`PARTIAL`: Conditional Negative Answer + Unconditional BSS Complexity Barrier + Tie-Proof Exact Algorithm).** Given $K \ge 2$ arms with mean vectors $\mu_1, \dots, \mu_K \in \mathbb{R}^d$ ($d \ge 1$) and positive weights $w_1, \dots, w_K > 0$ summing to $1$, let $P(x)$ denote the Pareto set of $x \in \mathbb{R}^{K \times d}$ (with equal maximal rows all retaining their indices) and let $A(\mu) := \{\lambda \in \mathbb{R}^{K \times d} : P(\lambda) \neq P(\mu)\}$. Consider the exact inner minimization problem
$$V_w(\mu) = \inf_{\lambda \in A(\mu)} \frac{1}{2} \sum_{i=1}^K w_i \|\mu_i - \lambda_i\|_2^2$$
together with returning an attaining matrix $\lambda^* \in \overline{A(\mu)}$, posed as an open computational-complexity question in Section 5 (p. 9, printed p. 3591) of Élise Crépon, Aurélien Garivier, and Wouter M. Koolen, *Sequential learning of the Pareto front for multi-objective bandits* (AISTATS 2024, PMLR 238, `arXiv:2501.17513`).

We establish a sharp two-sided resolution consisting of four completely self-contained, unconditional theorems:
1. **Theorem 1 (Exact Closure & Variational Decomposition):** Exact topological characterization of $\overline{A(\mu)}$, attainment of $V_w(\mu)$ in $\overline{A(\mu)}$ under arbitrary coordinate and row ties, closed-form pairwise removal costs, exact assignment-minimization reformulation of single-arm additions, and an exact closed-form rational 1D piecewise-quadratic solver.
2. **Theorem 2 (Conditional Negative Resolution — Theorems 2A–2B & Corollaries 2.1–2.2):** Exact rational geometric reductions from both **Multicolored $k$-Clique** and **3-SAT** (without the Sparsification Lemma) proving that any uniform algorithm solving the problem (or even approximating $V_w(\mu)$ within relative error $\frac{1}{200 K}$) in $f(d) K^c$ real arithmetic operations and comparisons places $k$-Clique in $\mathrm{FPT}_{\mathbb{R}}$ and solves $n$-variable 3-SAT in $2^{o(n)}$ real arithmetic operations and comparisons (refuting $\mathrm{ETH}_{\mathbb{R}}$). In bit-bounded exact arithmetic (Turing machine / word-RAM), the problem is $\mathrm{W[1]}$-hard parameterized by $d$, $\mathrm{NP}$-hard when $d$ is unbounded, and admits no $f(d) K^{\varepsilon(d) d}$ algorithm with $\varepsilon(d) \to 0$ (even for non-computable $f$) unless $\mathrm{ETH}$ fails.
3. **Theorem 3 (Unconditional Complexity-Theoretic Barrier):** Exact search for $(V_w(\mu), \lambda^* \in \overline{A(\mu)})$ reduces in $O(K^3 d^2)$ rational-constant Blum–Shub–Smale (BSS) operations to at most $K^2 d$ queries to a single language $L_{\mathrm{pref}} \in \mathrm{D}\Sigma_2^{\mathbb{R}, 0}$. Hence any unconditional negative resolution implies $\mathrm{P}_{\mathbb{R}}^0 \neq \mathrm{DNP}_{\mathbb{R}}^0$ (in particular $\mathrm{P}_{\mathbb{R}}^0 \neq \mathrm{NP}_{\mathbb{R}}^0$) for rational-constant machines, and—if arbitrary real machine constants are permitted—also implies $\mathrm{P}_{\mathbb{R}} \neq \mathrm{DNP}_{\mathbb{R}}$ (in particular $\mathrm{P}_{\mathbb{R}} \neq \mathrm{NP}_{\mathbb{R}}$).
4. **Theorem 4 (Tie-Proof Exact Algorithm & Tightness of $K^{\Theta(d)}$):** Resolving the zero-weight-cycle tie gap (`FRL-569-E2`) in Appendix C of Crépon–Garivier–Koolen (AISTATS 2024), we construct an exact, tie-proof, polynomial-bit-length algorithm valid for all real inputs and all $d \ge 1$ running in
   $$O\!\left(K^2 d + \sum_{i \notin P(\mu)} \binom{m_i + d - 1}{d - 1}(m_i d + d^3)\right) = O_d(K^{d+1})$$
   real arithmetic operations and comparisons ($m_i = |D_i| \le K - 1$, simplifying to $O(K^2)$ at $d = 1$), proving that the optimal exponent of $K$ is $\Theta(d)$ under $\mathrm{ETH}$ / $\mathrm{ETH}_{\mathbb{R}}$.

Every lemma, theorem, and corollary in Sections 1–4 is formally machine-checked in standalone Lean 4.24.0 (`Solution.lean`, 7 certified targets, standard axioms only); see [the correspondence audit](review/scope.md).

---

## 1. Exact Closure and Variational Characterization (Theorem 1)

Throughout, let $[n] := \{1, \dots, n\}$, let $K \ge 2$ and $d \ge 1$ be integers, let $\mu \in \mathbb{R}^{K \times d}$ have rows $\mu_1, \dots, \mu_K \in \mathbb{R}^d$, and let $w = (w_1, \dots, w_K) \in \mathbb{R}_{>0}^K$ satisfy $\sum_{i=1}^K w_i = 1$. Write $(t)_+ := \max(t, 0)$ for $t \in \mathbb{R}$.

For vectors $u, v \in \mathbb{R}^d$, write:
- $u \ge v$ if and only if $u_c \ge v_c$ for all $c \in [d]$;
- $u > v$ if and only if $u_c > v_c$ for all $c \in [d]$;
- $u \succ v$ if and only if $u \ge v$ and there exists $c \in [d]$ with $u_c > v_c$ (equivalently, $u \ge v$ and $u \neq v$).

For any $x \in \mathbb{R}^{K \times d}$, the Pareto set is
$$P(x) := \{i \in [K] : \forall j \in [K] \setminus \{i\},\, \neg(x_j \succ x_i)\}.$$
Because $\neg(x_i \succ x_i)$ holds identically, quantifying over $j \neq i$ and over $j \in [K]$ coincide; moreover, whenever $x_i = x_j$, we have $i \in P(x) \iff j \in P(x)$, so equal maximal rows all retain their indices. Define the weighted squared Euclidean objective
$$F_w(\lambda; \mu) := \frac{1}{2} \sum_{k=1}^K w_k \|\mu_k - \lambda_k\|_2^2,$$
the alternative set $A(\mu) := \{\lambda \in \mathbb{R}^{K \times d} : P(\lambda) \neq P(\mu)\}$ equipped with the Euclidean (product) topology on $\mathbb{R}^{K \times d}$, and
$$V_w(\mu) := \inf_{\lambda \in A(\mu)} F_w(\lambda; \mu).$$
Let $\mathrm{FRL569}$ denote the exact problem of computing $V_w(\mu)$ and returning a matrix $\lambda^* \in \overline{A(\mu)}$ satisfying $F_w(\lambda^*; \mu) = V_w(\mu)$.

### Lemma 1.1 (Nonemptiness of $P(x)$ and $A(\mu)$)
For every $x \in \mathbb{R}^{K \times d}$ with $K \ge 2$ and $d \ge 1$, both $P(x)$ and $A(x)$ are nonempty.

*Proof.* Let $i^* \in \arg\max_{i \in [K]} \sum_{c=1}^d x_{i,c}$. If $x_j \succ x_{i^*}$ for some $j \in [K]$, then $\sum_{c=1}^d x_{j,c} > \sum_{c=1}^d x_{i^*,c}$, contradicting the choice of $i^*$. Hence $i^* \in P(x)$, so $P(x) \neq \emptyset$. Since $K \ge 2$, choose any $j^* \in [K] \setminus \{i^*\}$, and define $\lambda \in \mathbb{R}^{K \times d}$ by $\lambda_k := x_k$ for $k \neq j^*$, $\lambda_{j^*,1} := x_{i^*,1} + 1$, and $\lambda_{j^*,c} := x_{i^*,c}$ for $c \in \{2, \dots, d\}$. Then $\lambda_{j^*} \succ \lambda_{i^*}$, so $i^* \notin P(\lambda)$, whereas $i^* \in P(x)$; thus $P(\lambda) \neq P(x)$ and $\lambda \in A(x)$. $\square$

### Lemma 1.2 (Exact Characterization of $\overline{A(\mu)}$)
For every $\mu \in \mathbb{R}^{K \times d}$ with $K \ge 2$ and $d \ge 1$,
$$\overline{A(\mu)} = \left(\bigcup_{i \in P(\mu)} \bigcup_{j \in [K]\setminus\{i\}} Q_{i,j}\right) \cup \left(\bigcup_{i \in [K]\setminus P(\mu)} T_i\right),$$
where
$$Q_{i,j} := \{\lambda \in \mathbb{R}^{K \times d} : \lambda_j \ge \lambda_i\}, \qquad T_i := \{\lambda \in \mathbb{R}^{K \times d} : \forall j \in [K]\setminus\{i\},\; \exists c \in [d],\; \lambda_{i,c} \ge \lambda_{j,c}\}.$$

*Proof.* By definition, $P(\lambda) \neq P(\mu)$ holds if and only if either some $i \in P(\mu)$ leaves $P(\lambda)$ or some $i \notin P(\mu)$ enters $P(\lambda)$:
$$A(\mu) = \left(\bigcup_{i \in P(\mu)} \bigcup_{j \neq i} R_{i,j}\right) \cup \left(\bigcup_{i \notin P(\mu)} S_i\right),$$
where $R_{i,j} := \{\lambda : \lambda_j \succ \lambda_i\}$ and $S_i := \{\lambda : \forall j \neq i,\, \neg(\lambda_j \succ \lambda_i)\}$. Since the closure of a finite union equals the union of the closures, it suffices to prove $\overline{R_{i,j}} = Q_{i,j}$ (for $j \neq i$) and $\overline{S_i} = T_i$.

1. **Proof that $\overline{R_{i,j}} = Q_{i,j}$:** Every $\lambda \in R_{i,j}$ satisfies $\lambda_j \ge \lambda_i$, and $Q_{i,j} = \bigcap_{c=1}^d \{\lambda : \lambda_{j,c} - \lambda_{i,c} \ge 0\}$ is closed, so $\overline{R_{i,j}} \subseteq Q_{i,j}$. Conversely, given $\lambda \in Q_{i,j}$ and any $\varepsilon > 0$, define $\lambda^{(\varepsilon)}$ identical to $\lambda$ except $\lambda^{(\varepsilon)}_{j,1} := \lambda_{j,1} + \varepsilon$ (using $d \ge 1$ and $j \neq i$). Then $\lambda^{(\varepsilon)}_j \ge \lambda_j \ge \lambda_i = \lambda^{(\varepsilon)}_i$ and $\lambda^{(\varepsilon)}_{j,1} > \lambda^{(\varepsilon)}_{i,1}$, so $\lambda^{(\varepsilon)} \in R_{i,j}$ and $\|\lambda^{(\varepsilon)} - \lambda\|_F = \varepsilon \to 0$. Thus $Q_{i,j} \subseteq \overline{R_{i,j}}$.

2. **Proof that $\overline{S_i} = T_i$:** Suppose $\lambda \in S_i$ and $j \neq i$. Since $\neg(\lambda_j \succ \lambda_i)$, either there exists $c \in [d]$ with $\lambda_{j,c} < \lambda_{i,c}$, or $\lambda_{j,c} \le \lambda_{i,c}$ for all $c \in [d]$. Since $d \ge 1$, in either case there exists $c \in [d]$ with $\lambda_{i,c} \ge \lambda_{j,c}$. Hence $S_i \subseteq T_i$. Because $T_i = \bigcap_{j \neq i} \bigcup_{c=1}^d \{\lambda : \lambda_{i,c} - \lambda_{j,c} \ge 0\}$ is a finite intersection of finite unions of closed halfspaces, $T_i$ is closed, so $\overline{S_i} \subseteq T_i$. Conversely, given $\lambda \in T_i$ and any $\varepsilon > 0$, define $\lambda^{(\varepsilon)}$ identical to $\lambda$ except $\lambda^{(\varepsilon)}_{i,c} := \lambda_{i,c} + \varepsilon$ for all $c \in [d]$. For every $j \neq i$, choose $c_j \in [d]$ with $\lambda_{i,c_j} \ge \lambda_{j,c_j}$; then $\lambda^{(\varepsilon)}_{i,c_j} = \lambda_{i,c_j} + \varepsilon > \lambda_{j,c_j} = \lambda^{(\varepsilon)}_{j,c_j}$, so $\neg(\lambda^{(\varepsilon)}_j \succ \lambda^{(\varepsilon)}_i)$. Thus $\lambda^{(\varepsilon)} \in S_i$ and $\|\lambda^{(\varepsilon)} - \lambda\|_F = \varepsilon \sqrt{d} \to 0$, showing $T_i \subseteq \overline{S_i}$. $\square$

### Lemma 1.3 (Attainment and Exact Branch Formulas)
1. $V_w(\mu) = \min_{\lambda \in \overline{A(\mu)}} F_w(\lambda; \mu)$, and the minimum is attained by some $\lambda^* \in \overline{A(\mu)}$.
2. For each $i \in P(\mu)$ and $j \neq i$,
   $$C_{\mathrm{rem}}(i, j) := \min_{\lambda \in Q_{i,j}} F_w(\lambda; \mu) = \frac{1}{2} \frac{w_i w_j}{w_i + w_j} \sum_{c=1}^d (\mu_{i,c} - \mu_{j,c})_+^2,$$
   attained uniquely by $\lambda_k = \mu_k$ for $k \notin \{i, j\}$ and, for each $c \in [d]$,
   $$(\lambda_{i,c}, \lambda_{j,c}) = \begin{cases} (\mu_{i,c}, \mu_{j,c}) & \text{if } \mu_{j,c} \ge \mu_{i,c}, \\ \left(\dfrac{w_i \mu_{i,c} + w_j \mu_{j,c}}{w_i + w_j},\, \dfrac{w_i \mu_{i,c} + w_j \mu_{j,c}}{w_i + w_j}\right) & \text{if } \mu_{j,c} < \mu_{i,c}. \end{cases}$$
3. For each $i \notin P(\mu)$, letting $D_i := \{j \in [K]\setminus\{i\} : \mu_j > \mu_i\}$,
   $$C_{\mathrm{add}}(i) := \min_{\lambda \in T_i} F_w(\lambda; \mu) = \min_{y \in \mathbb{R}^d} \Phi_i(y) = \min_{\tau \in [d]^{D_i}} \min_{y \in \mathbb{R}^d} \Psi_{i,\tau}(y),$$
   where
   $$\Phi_i(y) := \frac{1}{2} w_i \|y - \mu_i\|_2^2 + \frac{1}{2} \sum_{j \in D_i} w_j \min_{c \in [d]} (\mu_{j,c} - y_c)_+^2,$$
   $$\Psi_{i,\tau}(y) := \frac{1}{2} w_i \|y - \mu_i\|_2^2 + \frac{1}{2} \sum_{j \in D_i} w_j (\mu_{j,\tau(j)} - y_{\tau(j)})_+^2.$$
   Moreover, if $(y^*, \tau^*)$ achieves this minimum with $y^* \ge \mu_i$ (which always holds for the minimizer of $\Psi_{i,\tau^*}$), then the matrix $\lambda^{(i)}$ defined by $\lambda^{(i)}_i := y^*$, $\lambda^{(i)}_j := \mu_j$ for $j \notin D_i \cup \{i\}$, and for $j \in D_i$,
   $$\lambda^{(i)}_{j,c} := \begin{cases} \min(\mu_{j,c}, y^*_c) & \text{if } c = \tau^*(j), \\ \mu_{j,c} & \text{if } c \neq \tau^*(j), \end{cases}$$
   satisfies $\lambda^{(i)} \in T_i \subseteq \overline{A(\mu)}$ and $F_w(\lambda^{(i)}; \mu) = C_{\mathrm{add}}(i)$.

*Proof.*
1. Continuity of $F_w(\cdot; \mu)$ implies $\inf_{\lambda \in A(\mu)} F_w(\lambda; \mu) = \inf_{\lambda \in \overline{A(\mu)}} F_w(\lambda; \mu)$. Pick any $\lambda^{(0)} \in \overline{A(\mu)}$ (nonempty by Lemma 1.1), and let $R := \sqrt{2 F_w(\lambda^{(0)}; \mu) / \min_k w_k}$. Since $w_k > 0$ for all $k$, any $\lambda$ with $\|\lambda - \mu\|_F > R$ has $F_w(\lambda; \mu) > F_w(\lambda^{(0)}; \mu)$. Thus minimizing over $\overline{A(\mu)}$ reduces to minimizing the continuous function $F_w(\cdot; \mu)$ over the nonempty compact set $\overline{A(\mu)} \cap \{\lambda : \|\lambda - \mu\|_F \le R\}$, which is attained.

2. On $Q_{i,j} = \{\lambda : \lambda_j \ge \lambda_i\}$, rows $k \notin \{i, j\}$ are unconstrained and uniquely minimize their terms at $\lambda_k = \mu_k$. Coordinates $c \in [d]$ decouple. For fixed $c$, minimizing $\frac{1}{2} w_i (a - \mu_{i,c})^2 + \frac{1}{2} w_j (b - \mu_{j,c})^2$ subject to $b \ge a$ is strictly convex: if $\mu_{j,c} \ge \mu_{i,c}$, the unconstrained minimizer $(\mu_{i,c}, \mu_{j,c})$ is feasible with cost $0$; if $\mu_{j,c} < \mu_{i,c}$, writing $t^* := \frac{w_i \mu_{i,c} + w_j \mu_{j,c}}{w_i + w_j}$, the algebraic identity
   $$w_i (\mu_{i,c} - a)^2 + w_j (\mu_{j,c} - b)^2 = \frac{w_i w_j}{w_i + w_j}(\mu_{i,c} - \mu_{j,c})^2 + w_i(a - t^*)^2 + w_j(b - t^*)^2 + 2\frac{w_i w_j(\mu_{i,c} - \mu_{j,c})}{w_i + w_j}(b - a)$$
   (whose final term is nonnegative for $b \ge a$ when $\mu_{i,c} > \mu_{j,c}$) immediately establishes both the exact minimum value $\frac{1}{2}\frac{w_i w_j}{w_i + w_j}(\mu_{i,c} - \mu_{j,c})^2$ and strict uniqueness at $a = b = t^*$.

3. Fix $i \notin P(\mu)$. For any $\lambda \in T_i$, set $y := \lambda_i$. Given $y$, the constraints on rows $j \neq i$ decouple: row $j$ must satisfy $\lambda_{j,c} \le y_c$ for at least one $c \in [d]$. For fixed $c \in [d]$, minimizing $\frac{1}{2} w_j \|\lambda_j - \mu_j\|_2^2$ subject to $\lambda_{j,c} \le y_c$ sets $\lambda_{j,c'} = \mu_{j,c'}$ for $c' \neq c$ and $\lambda_{j,c} = \min(\mu_{j,c}, y_c)$, yielding cost $\frac{1}{2} w_j (\mu_{j,c} - y_c)_+^2$. Minimizing over $c \in [d]$ gives
   $$\min_{\lambda \in T_i} F_w(\lambda; \mu) = \min_{y \in \mathbb{R}^d} \widetilde{\Phi}_i(y), \qquad \widetilde{\Phi}_i(y) := \frac{1}{2} w_i \|y - \mu_i\|_2^2 + \frac{1}{2} \sum_{j \neq i} w_j \min_{c \in [d]} (\mu_{j,c} - y_c)_+^2.$$
   For any $y \in \mathbb{R}^d$, define $\tilde{y}_c := \max(y_c, \mu_{i,c})$. Then $|\tilde{y}_c - \mu_{i,c}| \le |y_c - \mu_{i,c}|$ and $(\mu_{j,c} - \tilde{y}_c)_+ \le (\mu_{j,c} - y_c)_+$ for all $j, c$, so $\widetilde{\Phi}_i(\tilde{y}) \le \widetilde{\Phi}_i(y)$ and $\Phi_i(\tilde{y}) \le \Phi_i(y)$. Whenever $y \ge \mu_i$, every $j \in ([K]\setminus\{i\}) \setminus D_i$ has some $c_j \in [d]$ with $\mu_{j, c_j} \le \mu_{i, c_j} \le y_{c_j}$, so $(\mu_{j, c_j} - y_{c_j})_+ = 0$; hence $\widetilde{\Phi}_i(y) = \Phi_i(y)$ for all $y \ge \mu_i$. Since $\Phi_i(y) \le \widetilde{\Phi}_i(y)$ everywhere,
   $$\min_{y \in \mathbb{R}^d} \widetilde{\Phi}_i(y) = \min_{y \ge \mu_i} \widetilde{\Phi}_i(y) = \min_{y \ge \mu_i} \Phi_i(y) = \min_{y \in \mathbb{R}^d} \Phi_i(y).$$
   Because $w_i > 0$, $\Phi_i$ is continuous and coercive ($\Phi_i(y) \ge \frac{1}{2} w_i \|y - \mu_i\|_2^2 \to \infty$ as $\|y\|_2 \to \infty$), so $\Phi_i$ attains its minimum on $\mathbb{R}^d$. For every $\tau \in [d]^{D_i}$ and $y \in \mathbb{R}^d$, $\Phi_i(y) \le \Psi_{i,\tau}(y)$, so $\min_y \Phi_i(y) \le \min_\tau \min_y \Psi_{i,\tau}(y)$. Conversely, at a minimizer $y^*$ of $\Phi_i$, choosing $\tau^*(j) \in \arg\min_{c \in [d]} (\mu_{j,c} - y^*_c)_+^2$ gives $\Psi_{i,\tau^*}(y^*) = \Phi_i(y^*)$, proving equality. Finally, at the minimizer $y^*$ of $\Psi_{i,\tau^*}$ we have $y^* \ge \mu_i$ (as clamping to $\max(y^*_c, \mu_{i,c})$ strictly lowers $\Psi_{i,\tau^*}$ whenever $y^*_c < \mu_{i,c}$); then $\lambda^{(i)}_{j, \tau^*(j)} = \min(\mu_{j,\tau^*(j)}, y^*_{\tau^*(j)}) \le y^*_{\tau^*(j)} = \lambda^{(i)}_{i, \tau^*(j)}$ for $j \in D_i$, while for $j \notin D_i \cup \{i\}$ some $c_j$ satisfies $\lambda^{(i)}_{j, c_j} = \mu_{j, c_j} \le \mu_{i, c_j} \le y^*_{c_j} = \lambda^{(i)}_{i, c_j}$. Thus $\lambda^{(i)} \in T_i$ and $F_w(\lambda^{(i)}; \mu) = \Psi_{i,\tau^*}(y^*) = C_{\mathrm{add}}(i)$. $\square$

### Lemma 1.4 (Exact 1D Piecewise-Quadratic Solver)
Fix $i \notin P(\mu)$ and $\tau \in [d]^{D_i}$. Then $\Psi_{i,\tau}(y) = \sum_{c=1}^d \psi_c(y_c)$, where with $S_c := \{j \in D_i : \tau(j) = c\}$,
$$\psi_c(t) := \frac{1}{2} w_i (t - \mu_{i,c})^2 + \frac{1}{2} \sum_{j \in S_c} w_j (\mu_{j,c} - t)_+^2.$$
For each $c \in [d]$, $\psi_c$ is $C^1$ and strictly convex with a unique minimizer $y^*_c \ge \mu_{i,c}$. Ordering $S_c = \{j_1, \dots, j_s\}$ so that $\mu_{j_1, c} \ge \dots \ge \mu_{j_s, c}$ and setting prefix sums $W_r := \sum_{\ell=1}^r w_{j_\ell}$ and $U_r := \sum_{\ell=1}^r w_{j_\ell} \mu_{j_\ell, c}$ ($W_0 = U_0 = 0$):
- If $s = 0$, then $y^*_c = \mu_{i,c}$ and $\psi_c(y^*_c) = 0$.
- If $s \ge 1$, then $\psi_c'(\mu_{j_1, c}) = w_i (\mu_{j_1, c} - \mu_{i,c}) > 0$; letting $r^* \in \{1, \dots, s\}$ be the largest index such that
  $$\psi_c'(\mu_{j_r, c}) = (w_i + W_{r-1}) \mu_{j_r, c} - (w_i \mu_{i,c} + U_{r-1}) > 0,$$
  the unique minimizer is the exact rational expression
  $$y^*_c = \frac{w_i \mu_{i,c} + U_{r^*}}{w_i + W_{r^*}} \in (\mu_{i,c}, \mu_{j_1, c}).$$
Computing $y^*(i,\tau)$ and $\Psi_{i,\tau}(y^*(i,\tau))$ takes $O(|D_i| \log(|D_i|+1) + d)$ real arithmetic operations and comparisons, or $O(|D_i| + d)$ once $S_c$ is given in sorted order for each $c$.

*Proof.* Since $w_i > 0$, for every $y, t \in \mathbb{R}$ we have the elementary convexity bound $(a - t)_+^2 - (a - y)_+^2 \ge -2(a - y)_+(t - y)$, which sums to
$$\psi_c(t) - \psi_c(y) \ge \psi_c'(y)(t - y) + \frac{1}{2} w_i (t - y)^2, \qquad \psi_c'(t) := w_i (t - \mu_{i,c}) - \sum_{j \in S_c} w_j (\mu_{j,c} - t)_+.$$
Thus any root of $\psi_c'(y) = 0$ is the strictly unique global minimizer of $\psi_c$. If $s = 0$, $\psi_c'(\mu_{i,c}) = 0$. If $s \ge 1$, every $j \in S_c \subseteq D_i$ satisfies $\mu_{j,c} > \mu_{i,c}$, so $\psi_c'(\mu_{i,c}) < 0 < w_i(\mu_{j_1, c} - \mu_{i,c}) = \psi_c'(\mu_{j_1, c})$. At $t = \mu_{j_r, c}$, every $\ell < r$ satisfies $\mu_{j_\ell, c} \ge \mu_{j_r, c}$ (hence $(\mu_{j_\ell, c} - \mu_{j_r, c})_+ = \mu_{j_\ell, c} - \mu_{j_r, c}$, even under ties), while every $\ell \ge r$ satisfies $(\mu_{j_\ell, c} - \mu_{j_r, c})_+ = 0$; therefore $\psi_c'(\mu_{j_r, c}) = (w_i + W_{r-1})\mu_{j_r, c} - (w_i \mu_{i,c} + U_{r-1})$. By strict monotonicity of $\psi_c'$, the largest active index $r^*$ satisfies $\psi_c'(\mu_{j_{r^*}, c}) > 0$ and (if $r^* < s$) $\psi_c'(\mu_{j_{r^*+1}, c}) \le 0$. Consequently $y^*_c = \frac{w_i \mu_{i,c} + U_{r^*}}{w_i + W_{r^*}}$ lies in $[\mu_{j_{r^*+1}, c}, \mu_{j_{r^*}, c})$ (with $\mu_{j_{s+1}, c} := \mu_{i,c}$ when $r^* = s$), on which the active terms are precisely $\{1, \dots, r^*\}$ and $\psi_c'(y^*_c) = 0$. $\square$

### Theorem 1 (Exact Closure and Variational Decomposition)
For every $K \ge 2$, $d \ge 1$, $\mu \in \mathbb{R}^{K \times d}$, and $w \in \mathbb{R}_{>0}^K$ with $\sum_{i=1}^K w_i = 1$, $V_w(\mu)$ is attained in $\overline{A(\mu)}$ and satisfies
$$V_w(\mu) = \min\!\left(\min_{i \in P(\mu),\, j \neq i} C_{\mathrm{rem}}(i, j),\; \min_{i \notin P(\mu)} C_{\mathrm{add}}(i)\right),$$
where $C_{\mathrm{rem}}(i, j)$ and $C_{\mathrm{add}}(i) = \min_{\tau \in [d]^{D_i}} \min_{y \in \mathbb{R}^d} \Psi_{i,\tau}(y)$ are given by Lemmas 1.3–1.4.

*Proof.* Immediate from Lemmas 1.1–1.4. $\square$

---

## 2. Parameterized $\mathrm{W[1]}$-Hardness, $K^{\Omega(d)}$ Lower Bounds, and Conditional Disproof (Theorem 2)

We prove two exact rational reductions using a unified geometric **staircase-on-a-circle** construction.

### Lemma 2.1 (Rational Quarter-Circle Grid with Uniform Separation)
Let $N \ge 2$ be an integer. For each $u \in [N]$, define
$$t_u := \frac{N + u}{4 N} \in \left(\frac{1}{4}, \frac{1}{2}\right], \qquad \alpha_u := \frac{1 - t_u^2}{1 + t_u^2} = \frac{16 N^2 - (N+u)^2}{16 N^2 + (N+u)^2}, \qquad \beta_u := \frac{2 t_u}{1 + t_u^2} = \frac{8 N (N+u)}{16 N^2 + (N+u)^2},$$
with sentinels $\alpha_0 := 1$, $\beta_{N+1} := 1$, and $\delta := \frac{1}{10 N}$. Then:
1. **Exact unit circle:** $\alpha_u^2 + \beta_u^2 = 1$ for every $u \in [N]$.
2. **Range bounds:** For every $u \in [N]$,
   $$\frac{3}{5} = \alpha_N \le \alpha_u < \alpha_0 = 1, \qquad \frac{2}{5} < \frac{8}{17} < \beta_1 \le \beta_u \le \frac{4}{5} < \beta_{N+1} = 1.$$
3. **Uniform gap:** For every $u \in [N]$, $\alpha_{u-1} - \alpha_u > \delta$ and $\beta_{u+1} - \beta_u > \delta$.
4. **Bit-length:** Every $\alpha_u$ ($0 \le u \le N$) and $\beta_u$ ($1 \le u \le N+1$) is a positive rational number with numerator and denominator bounded by $20 N^2$.

*Proof.*
1. $\alpha_u^2 + \beta_u^2 = \frac{(1 - t_u^2)^2 + 4 t_u^2}{(1 + t_u^2)^2} = \frac{(1 + t_u^2)^2}{(1 + t_u^2)^2} = 1$.
2. Because $\frac{1}{4} < t_1 < \dots < t_N = \frac{1}{2}$ and $t \mapsto \frac{1-t^2}{1+t^2}$ is strictly decreasing while $t \mapsto \frac{2t}{1+t^2}$ is strictly increasing on $[0, 1]$, evaluating at $t = \frac{1}{4}$ and $t = \frac{1}{2}$ gives $\frac{3}{5} = \alpha_N \le \alpha_u < \frac{15}{17} < 1$ and $\frac{8}{17} < \beta_1 \le \beta_u \le \frac{4}{5} < 1$.
3. For $u = 1$: $\alpha_0 - \alpha_1 = \frac{2 t_1^2}{1 + t_1^2} > \frac{2(1/16)}{5/4} = \frac{1}{10} > \frac{1}{10 N} = \delta$ (as $N \ge 2$). For $2 \le u \le N$: $t_u - t_{u-1} = \frac{1}{4N}$, $t_u + t_{u-1} > \frac{1}{2}$, and $(1+t_{u-1}^2)(1+t_u^2) \le \frac{25}{16}$, so
   $$\alpha_{u-1} - \alpha_u = \frac{2(t_u - t_{u-1})(t_u + t_{u-1})}{(1+t_{u-1}^2)(1+t_u^2)} > \frac{2 \cdot \frac{1}{4N} \cdot \frac{1}{2}}{25/16} = \frac{4}{25 N} > \delta.$$
   For $u = N$: $\beta_{N+1} - \beta_N = 1 - \frac{4}{5} = \frac{1}{5} > \delta$. For $1 \le u \le N-1$: $1 - t_u t_{u+1} \ge \frac{3}{4}$, so
   $$\beta_{u+1} - \beta_u = \frac{2(t_{u+1} - t_u)(1 - t_u t_{u+1})}{(1+t_u^2)(1+t_{u+1}^2)} \ge \frac{2 \cdot \frac{1}{4N} \cdot \frac{3}{4}}{25/16} = \frac{6}{25 N} > \delta.$$
4. Immediate from $16 N^2 + (N+u)^2 \le 16 N^2 + 4 N^2 = 20 N^2$. $\square$

### Lemma 2.2 (Staircase Equivalence)
With $\alpha_1 > \dots > \alpha_N$ and $\beta_1 < \dots < \beta_N$ as in Lemma 2.1, a point $(\tilde{x}, \tilde{z}) \in \mathbb{R}^2$ satisfies the $N + 1$ inequalities
$$\tilde{x} \ge \alpha_N, \qquad \tilde{z} \ge \beta_1, \qquad \forall u \in [N-1]:\; (\tilde{x} \ge \alpha_u \;\lor\; \tilde{z} \ge \beta_{u+1})$$
if and only if there exists $u^* \in [N]$ such that $\tilde{x} \ge \alpha_{u^*}$ and $\tilde{z} \ge \beta_{u^*}$.

*Proof.* ($\Rightarrow$) Since $\tilde{x} \ge \alpha_N$, the set $\{u \in [N] : \tilde{x} \ge \alpha_u\}$ is nonempty; let $u^*$ be its minimum element. If $u^* = 1$, then $\tilde{x} \ge \alpha_1$ and $\tilde{z} \ge \beta_1$. If $u^* \ge 2$, then $\tilde{x} < \alpha_{u^*-1}$ by minimality, so the $(u^* - 1)$-th disjunction forces $\tilde{z} \ge \beta_{u^*}$.
($\Leftarrow$) If $\tilde{x} \ge \alpha_{u^*}$ and $\tilde{z} \ge \beta_{u^*}$, then $\tilde{x} \ge \alpha_{u^*} \ge \alpha_N$, $\tilde{z} \ge \beta_{u^*} \ge \beta_1$, and for each $u \in [N-1]$: if $u \ge u^*$ then $\tilde{x} \ge \alpha_{u^*} \ge \alpha_u$, while if $u < u^*$ then $u + 1 \le u^*$ so $\tilde{z} \ge \beta_{u^*} \ge \beta_{u+1}$. $\square$

### Theorem 2A (Exact Reduction from Multicolored $k$-Clique to $\mathrm{FRL569}$)
Let $\mathcal{I} = (k, N, \{E_{r,s}\}_{1 \le r < s \le k})$ be an instance of **Multicolored $k$-Clique**, where $k \ge 2$, $N \ge 2$, and $E_{r,s} \subseteq [N] \times [N]$ is the edge set between color classes $r$ and $s$ (write $\overline{E}_{r,s} := ([N] \times [N]) \setminus E_{r,s}$). Define
$$d := 2k + 1, \qquad M := 2k + 4, \qquad W := 40000\, k^3 N^2, \qquad \delta := \frac{1}{10 N}.$$
Label the $2k + 1$ coordinates as $(x_1, z_1, \dots, x_k, z_k, \xi)$. Construct $\mu \in \mathbb{Q}^{K \times d}$ consisting of:
- **Target arm $0$:** $\mu_0 := (0, \dots, 0) \in \mathbb{Q}^d$ with unnormalized weight $\tilde{w}_0 := 1$.
- **Staircase arms** (for each $r \in [k]$, each with unnormalized weight $W$):
  - $S_{r,\mathrm{low}}$: $x_r = \alpha_N$, all other coordinates $= M$;
  - $S_{r,\mathrm{bot}}$: $z_r = \beta_1$, all other coordinates $= M$;
  - $S_{r,u}$ ($u \in [N-1]$): $x_r = \alpha_u$, $z_r = \beta_{u+1}$, all other coordinates $= M$.
- **Non-edge arms** (for each $1 \le r < s \le k$ and each $(u, v) \in \overline{E}_{r,s}$, each with unnormalized weight $W$):
  - $E_{r,s,u,v}$: $x_r = \alpha_{u-1}$, $z_r = \beta_{u+1}$, $x_s = \alpha_{v-1}$, $z_s = \beta_{v+1}$, all other coordinates $= M$.

Let $K := 1 + k(N+1) + \sum_{1 \le r < s \le k} |\overline{E}_{r,s}| \le 1 + k(N+1) + \binom{k}{2} N^2 \le k^2 N^2$, let $S_W := 1 + (K-1)W \le 40000 k^5 N^4$, and set normalized weights $w_j := \tilde{w}_j / S_W > 0$ ($\sum_j w_j = 1$). Then:
1. **Construction cost & bit-length:** $(\mu, w)$ is built in $O(k^3 N^2)$ rational operations, with every entry a rational of numerator and denominator bounded by $O(k^5 N^4)$ (bit-length $O(\log(k N))$).
2. **Exact Pareto set:** $P(\mu) = \{1, 2, \dots, K - 1\}$ and $D_0 = \{1, 2, \dots, K - 1\}$.
3. **Removal lower bound:** For every $i \in P(\mu)$ and $j \neq i$, $S_W C_{\mathrm{rem}}(i, j) > k > \frac{k}{2} + \frac{1}{100 N}$.
4. **Exact YES/NO gap:**
   - If $\mathcal{I}$ has a multicolored $k$-clique, then $S_W V_w(\mu) \le \frac{k}{2}$.
   - If $\mathcal{I}$ has no multicolored $k$-clique, then $S_W V_w(\mu) > \frac{k}{2} + \frac{1}{10}\delta = \frac{k}{2} + \frac{1}{100 N}$.

*Proof.*
**Part 1 (Size and construction).** Since $k, N \ge 2$, $1 + k(N+1) \le 2 k N \le \frac{1}{2} k^2 N^2$ and $\binom{k}{2} N^2 < \frac{1}{2} k^2 N^2$, so $K \le k^2 N^2$ and $S_W \le 40000 k^5 N^4$. Writing $K$ rows of length $2k + 1$ takes $O(k^3 N^2)$ operations, and Lemma 2.1(4) bounds all entry denominators by $\max(20 N^2, S_W) = O(k^5 N^4)$.

**Part 2 (Exact Pareto set $P(\mu) = \{1, \dots, K-1\}$).** Every entry of every constraint arm $j \ge 1$ is at least $\min(\alpha_N, \beta_1) > \frac{8}{17} > 0 = \mu_{0,c}$, so every arm $j \ge 1$ strictly dominates arm $0$; hence $0 \notin P(\mu)$ and $D_0 = \{1, \dots, K-1\}$. We verify that no distinct constraint arms $a, b \ge 1$ satisfy $a \ge b$:
- *Two distinct staircase arms $a, b$:* If they belong to different blocks $r \neq r'$, $a$ has an entry $\le 1 < M$ in block $r$ where $b$ has $M$. In the same block $r$, the $(x_r, z_r)$ pairs $(\alpha_N, M), (\alpha_{N-1}, \beta_N), \dots, (\alpha_1, \beta_2), (M, \beta_1)$ are strictly increasing in $x_r$ and strictly decreasing in $z_r$, hence pairwise incomparable.
- *Non-edge arm $a = E_{r,s,u,v}$ vs. staircase arm $b$ (block $q$):* At least one of $r, s$ differs from $q$, giving $a \le 1 < M = b$ on that block.
- *Staircase arm $a$ (block $q$) vs. non-edge arm $b = E_{r,s,u,v}$:* If $q \notin \{r, s\}$, $a$ has an entry $\le 1 < M = b$ in block $q$. If $q = r$ (analogously $q = s$), where $b$ has $(x_r, z_r) = (\alpha_{u-1}, \beta_{u+1})$: $S_{r,\mathrm{low}}$ has $\alpha_N < \alpha_{u-1}$; $S_{r,\mathrm{bot}}$ has $\beta_1 < \beta_{u+1}$; and $S_{r,u'}$ ($u' \in [N-1]$) would require both $\alpha_{u'} \ge \alpha_{u-1}$ ($u' \le u - 1$) and $\beta_{u'+1} \ge \beta_{u+1}$ ($u' \ge u$), impossible.
- *Two distinct non-edge arms $a = E_{r,s,u,v}$ and $b = E_{r',s',u',v'}$:* If $\{r, s\} \neq \{r', s'\}$, pick $q \in \{r, s\} \setminus \{r', s'\}$; then $a \le 1 < M = b$ in block $q$. If $\{r, s\} = \{r', s'\}$, then $(u, v) \neq (u', v')$; on a differing coordinate (say $u \neq u'$), $u < u' \implies a_{z_r} = \beta_{u+1} < \beta_{u'+1} = b_{z_r}$ while $u > u' \implies a_{x_r} = \alpha_{u-1} < \alpha_{u'-1} = b_{x_r}$.

Thus $P(\mu) = \{1, \dots, K-1\}$, and every distinct pair $i, j \in \{1, \dots, K-1\}$ has some $c \in [2k]$ with $\mu_{i,c} > \mu_{j,c}$.

**Part 3 (Lower bound on all removal costs).** For any $i \in P(\mu) = \{1, \dots, K-1\}$ and $j \neq i$:
- If $j = 0$: on coordinate $\xi$, $\mu_{i,\xi} = M = 2k + 4$ and $\mu_{0,\xi} = 0$, so by Lemma 1.3(2),
  $$S_W C_{\mathrm{rem}}(i, 0) \ge \frac{1}{2}\frac{W}{W + 1} M^2 \ge \frac{1}{4}(2k + 4)^2 = (k + 2)^2 > k > \frac{k}{2} + \frac{1}{10}\delta.$$
- If $j \ge 1$: pick $c \in [2k]$ with $\mu_{i,c} > \mu_{j,c}$. All entries of constraint arms in column $x_r$ lie in $\{\alpha_0, \dots, \alpha_N, M\}$ and in column $z_r$ lie in $\{\beta_1, \dots, \beta_{N+1}, M\}$; by Lemma 2.1(3) (and $M - 1 > \delta$), any two distinct entries differ by at least $\delta$. Thus
  $$S_W C_{\mathrm{rem}}(i, j) \ge \frac{1}{2}\frac{W^2}{2W}\delta^2 = \frac{1}{4} W \delta^2 = 100 k^3 > k > \frac{k}{2} + \frac{1}{10}\delta.$$

**Part 4 (Exact YES/NO separation for $S_W C_{\mathrm{add}}(0)$).** By Lemma 1.3(3), $S_W C_{\mathrm{add}}(0) = \min_{y \in \mathbb{R}^d} F(y)$ where
$$F(y) := \frac{1}{2}\|y\|_2^2 + \frac{1}{2} W \sum_{j=1}^{K-1} \min_{c \in [d]} (\mu_{j,c} - y_c)_+^2.$$

*YES case:* Let $(u_1, \dots, u_k) \in [N]^k$ be a multicolored $k$-clique and set $y^*_{x_r} := \alpha_{u_r}$, $y^*_{z_r} := \beta_{u_r}$ ($r \in [k]$), $y^*_\xi := 0$. By Lemma 2.2, every staircase arm has $\min_c (\mu_{j,c} - y^*_c)_+ = 0$. For every non-edge arm $E_{r,s,u,v}$ ($(u, v) \in \overline{E}_{r,s}$), we have $(u_r, u_s) \neq (u, v)$, so at least one of $u_r \le u - 1$ ($\implies y^*_{x_r} \ge \alpha_{u-1}$), $u_r \ge u + 1$ ($\implies y^*_{z_r} \ge \beta_{u+1}$), $u_s \le v - 1$ ($\implies y^*_{x_s} \ge \alpha_{v-1}$), or $u_s \ge v + 1$ ($\implies y^*_{z_s} \ge \beta_{v+1}$) holds; thus every penalty term vanishes. By Lemma 2.1(1), $\|y^*\|_2^2 = \sum_{r=1}^k (\alpha_{u_r}^2 + \beta_{u_r}^2) = k$, giving $S_W V_w(\mu) \le S_W C_{\mathrm{add}}(0) \le F(y^*) = \frac{k}{2}$.

*NO case:* Suppose $\mathcal{I}$ has no multicolored $k$-clique. By Part 3 and $P(\mu)^c = \{0\}$, it suffices to show $F(y) > \frac{k}{2} + \frac{1}{10}\delta$ for every $y \in \mathbb{R}^d$. Assume for contradiction that $F(y) \le \frac{k}{2} + \frac{1}{10}\delta$. Clamping $y_c \leftarrow \max(y_c, 0)$ cannot increase $F(y)$, so we may assume $y \ge 0$. Since $k \ge 2$ and $\delta \le \frac{1}{20}$, we have $F(y) < k$.
1. *Excluding $M$-coordinates:* $\frac{1}{2}\|y\|_2^2 \le F(y) < k$ implies $0 \le y_c < \sqrt{2k} < 2k$, so $M - y_c > 4 > 1$ wherever $\mu_{j,c} = M$, whereas every constraint arm has a coordinate $c'$ with $\mu_{j,c'} \le 1$ (giving $(\mu_{j,c'} - y_{c'})_+ \le 1 < 4$). Hence $\min_c (\mu_{j,c} - y_c)_+^2$ is never achieved at an $M$-coordinate.
2. *Uniform slack bound:* For every $j \ge 1$, $\frac{1}{2} W \min_c (\mu_{j,c} - y_c)_+^2 \le F(y) < k$ gives $\min_c (\mu_{j,c} - y_c)_+ < \eta := \sqrt{2k / W} = \frac{1}{100\sqrt{2}\,k N} < \frac{\delta}{14 k}$. Since $k \ge 2$, $\eta < \frac{\delta}{28}$ and $\delta - \eta > \frac{3}{4}\delta$.
3. *Rounding to grid vertices:* For each $r \in [k]$, applying Steps 1–2 to block $r$'s staircase arms shows that $(\tilde{x}_r, \tilde{z}_r) := (y_{x_r} + \eta, y_{z_r} + \eta)$ satisfies Lemma 2.2's hypotheses; hence there exists $u_r \in [N]$ with $y_{x_r} \ge \alpha_{u_r} - \eta > 0$ and $y_{z_r} \ge \beta_{u_r} - \eta > 0$.
4. *Forced non-edge norm boost:* Since $(u_1, \dots, u_k)$ is not a clique, there exist $1 \le r < s \le k$ with $(u_r, u_s) \in \overline{E}_{r,s}$. Applying Steps 1–2 to arm $E_{r,s,u_r,u_s}$ forces one of $y_{x_r} > \alpha_{u_r - 1} - \eta$, $y_{z_r} > \beta_{u_r + 1} - \eta$, $y_{x_s} > \alpha_{u_s - 1} - \eta$, or $y_{z_s} > \beta_{u_s + 1} - \eta$. Let $q \in \{r, s\}$ be the boosted block. By Lemma 2.1(3), either $y_{x_q} > \alpha_{u_q} + \delta - \eta$ or $y_{z_q} > \beta_{u_q} + \delta - \eta$. Using $\alpha_{u_q}^2 + \beta_{u_q}^2 = 1$, $\alpha_{u_q} \ge \frac{3}{5}$, $\beta_{u_q} > \frac{2}{5}$, $\alpha_{u_q}, \beta_{u_q} \le 1$, and $\delta - \eta > \frac{3}{4}\delta$:
   - if $y_{x_q} > \alpha_{u_q} + \delta - \eta$, then $y_{x_q}^2 + y_{z_q}^2 \ge 1 + 2\alpha_{u_q}(\delta - \eta) - 2\beta_{u_q}\eta \ge 1 + \frac{9}{10}\delta - 2\eta$;
   - if $y_{z_q} > \beta_{u_q} + \delta - \eta$, then $y_{x_q}^2 + y_{z_q}^2 \ge 1 + 2\beta_{u_q}(\delta - \eta) - 2\alpha_{u_q}\eta > 1 + \frac{3}{5}\delta - 2\eta$.
   For every other block $p \in [k] \setminus \{q\}$, $y_{x_p}^2 + y_{z_p}^2 \ge (\alpha_{u_p} - \eta)^2 + (\beta_{u_p} - \eta)^2 \ge 1 - 4\eta$. Summing over $k$ blocks and using $2k\eta < \frac{1}{7}\delta < \frac{1}{5}\delta$ yields
   $$F(y) \ge \frac{1}{2}\|y\|_2^2 > \frac{1}{2}\!\left(k + \frac{3}{5}\delta - (4k - 2)\eta\right) > \frac{k}{2} + \frac{3}{10}\delta - 2k\eta > \frac{k}{2} + \frac{1}{10}\delta,$$
   contradicting $F(y) \le \frac{k}{2} + \frac{1}{10}\delta$. $\square$

### Theorem 2B (Direct 3-SAT Reduction Without the Sparsification Lemma)
Let $\phi$ be any 3-CNF formula on $n \ge 1$ variables with $m$ clauses (each with at most $3$ literals), and let $k \ge 3$ be an integer. Set $b := \lceil n/k \rceil \ge 1$, $N := 2^b \ge 2$, $d := 2k + 1$, $M := 2k + 4$, $W := 40000\, k^3 N^2$, and $\delta := \frac{1}{10N}$. Partition $\{1, \dots, n\}$ into $k$ disjoint blocks $B_1, \dots, B_k$ of size $\le b$, identify each $u \in [N]$ with a truth assignment $\sigma_{r,u}: B_r \to \{0, 1\}$, and assign each clause $C$ to a canonical $3$-element subset $T(C) = \{r_C, s_C, t_C\} \subseteq [k]$ containing all blocks touched by $C$. For each $1 \le r < s < t \le k$, let $U_{r,s,t} \subseteq [N]^3$ be the triples $(u, v, w)$ falsifying at least one clause $C$ with $T(C) = \{r, s, t\}$.

Construct $(\mu, w) \in \mathbb{Q}^{K \times d} \times \mathbb{Q}_{>0}^K$ exactly as in Theorem 2A, replacing the 2-ary non-edge arms with **3-ary forbidden-triple arms**: for each $1 \le r < s < t \le k$ and $(u, v, w) \in U_{r,s,t}$, include arm $F_{r,s,t,u,v,w}$ (unnormalized weight $W$) having
$$(x_r, z_r, x_s, z_s, x_t, z_t) = (\alpha_{u-1}, \beta_{u+1}, \alpha_{v-1}, \beta_{v+1}, \alpha_{w-1}, \beta_{w+1})$$
and all other coordinates equal to $M$. Then $K \le 1 + k(N+1) + \binom{k}{3} N^3 \le k^3 N^3$, the construction uses $O((m + k^4) N^3)$ rational arithmetic operations, $P(\mu) = \{1, \dots, K-1\}$, every removal satisfies $S_W C_{\mathrm{rem}}(i, j) > \frac{k}{2} + \frac{1}{100N}$, and with $S_W := 1 + (K-1)W$:
- If $\phi$ is satisfiable, then $S_W V_w(\mu) \le \frac{k}{2}$.
- If $\phi$ is unsatisfiable, then $S_W V_w(\mu) > \frac{k}{2} + \frac{1}{100N}$.

*Proof.* Identical to Theorem 2A with arity $3$ replacing arity $2$:
1. *Pareto optimality:* Every 3-ary arm has $\le 1 < M$ in 3 blocks while each staircase arm has $\le 1$ in 1 block, so no 3-ary arm dominates a staircase arm; comparing a staircase arm to a 3-ary arm on its active block (or a non-shared block) and comparing two distinct 3-ary arms on a non-shared block or differing index block shows all constraint arms are pairwise incomparable.
2. *Construction cost:* Precomputing the $N \times b$ binary table by recursive doubling takes $O(b N) \le O(N^3)$ arithmetic operations; bucketing clauses into canonical triples $T(C)$ takes $O(m + k^3)$ operations; evaluating all triples $(u, v, w) \in [N]^3$ against each clause's bucket takes $O((m + k^3) N^3)$ operations; writing $K \le k^3 N^3$ rows of dimension $2k + 1$ takes $O(k^4 N^3)$ operations, totaling $O((m + k^4) N^3)$.
3. *Removal bounds & YES/NO gap:* Removal bounds are identical. A satisfying assignment avoids every $U_{r,s,t}$ and yields $F(y^*) = \frac{k}{2}$. Conversely, if $\phi$ is unsatisfiable, the rounded tuple $(u_1, \dots, u_k)$ falsifies some clause $C$, placing $(u_r, u_s, u_t) \in U_{r,s,t}$ for $\{r, s, t\} = T(C)$; arm $F_{r,s,t,u_r,u_s,u_t}$ boosts at least one block $q \in \{r, s, t\}$ by $\delta - \eta$, yielding the identical contradiction $F(y) > \frac{k}{2} + \frac{1}{10}\delta$. $\square$

### Corollary 2.1 (Real-RAM / BSS Model Conditional Disproof)
Suppose a single uniform real-RAM algorithm $\mathcal{A}$ computes $V_w(\mu)$ (even within relative error $\frac{1}{200 K}$) in at most $f(d) K^c$ real arithmetic operations and comparisons, where $f : \mathbb{Z}_{\ge 1} \to \mathbb{R}_{>0}$ is finite and computable and $c \ge 0$ is a universal constant. Then:
1. **($k$-Clique $\in \mathrm{FPT}_{\mathbb{R}}$):** Multicolored $k$-Clique (and $k$-Clique on $N$-vertex graphs) is decidable in $O(k^3 N^2 + f(2k+1) k^{2c} N^{2c}) = g(k) N^{O(1)}$ real arithmetic operations and comparisons.
2. **(Refutation of $\mathrm{ETH}_{\mathbb{R}}$):** 3-SAT on $n$ variables ($m \le 8 n^3$ distinct clauses) is decidable in $2^{o(n)}$ real arithmetic operations and comparisons. The same $2^{o(n)}$ refutation of $\mathrm{ETH}_{\mathbb{R}}$ holds for any $f(d) K^{\varepsilon(d) d}$ algorithm with computable $f$ and any $\varepsilon(d) \to 0$.

*Proof.* In both Theorems 2A and 2B, $K \ge 1 + k(N+1) > k N$, so $\varepsilon_{\mathrm{rel}} := \frac{1}{200 K} < \frac{1}{200 k N}$. Any estimate $\widehat{V}$ satisfying $(1 - \varepsilon_{\mathrm{rel}}) V_w(\mu) \le \widehat{V} \le (1 + \varepsilon_{\mathrm{rel}}) V_w(\mu)$ gives $S_W \widehat{V} \le (1 + \frac{1}{200 k N})\frac{k}{2} = \frac{k}{2} + \frac{1}{400 N}$ on YES instances and
$$S_W \widehat{V} > \left(1 - \frac{1}{200 k N}\right)\left(\frac{k}{2} + \frac{1}{100 N}\right) = \frac{k}{2} + \frac{3}{400 N} - \frac{1}{20000 k N^2} > \frac{k}{2} + \frac{1}{400 N}$$
on NO instances ($k, N \ge 2$). Part 1 follows immediately from Theorem 2A ($K \le k^2 N^2$).

For Part 2 (in the general $f(d) K^{\varepsilon(d) d}$ form, covering $f(d) K^c$ by setting $\varepsilon(d) := c / d \to 0$), let a total Turing machine $M_f$ compute an integer bound $\mathrm{out}(d) \ge f(d)$ in $\mathrm{steps}(d)$ steps. Define $k(n)$ as the largest integer $k \in \{3, \dots, \max(3, \lfloor \sqrt{n} \rfloor)\}$ such that $\max(\mathrm{steps}(2j+1), \mathrm{out}(2j+1)) \le 2^{\lfloor \sqrt{n} \rfloor}$ for every $j \in \{3, \dots, k\}$ (or $k(n) := 3$ if none exists). Then $k(n) \to \infty$ as $n \to \infty$ while $k(n) \le \sqrt{n}$ ($n \ge 9$), computing $k(n)$ takes at most $k(n) \cdot 2^{\lfloor \sqrt{n} \rfloor} = 2^{o(n)}$ steps, running Theorem 2B with $k = k(n)$ constructs $(\mu, w)$ with $d = 2k(n)+1$ and $K \le k(n)^3 \cdot 2^{3\lceil n/k(n)\rceil}$ in $O((8 n^3 + k(n)^4) \cdot 2^{3\lceil n/k(n)\rceil}) = 2^{o(n)}$ operations, and for all sufficiently large $n$ we have $f(2k(n)+1) \le 2^{\lfloor \sqrt{n} \rfloor}$, so running $\mathcal{A}$ takes
$$f(2k(n)+1) \cdot K^{\varepsilon(2k(n)+1)(2k(n)+1)} \le 2^{\sqrt{n} + O(\varepsilon(2k(n)+1) \cdot n)} = 2^{o(n)}$$
real arithmetic operations and comparisons. $\square$

### Corollary 2.2 (Turing-Machine / Word-RAM / Bit-Bounded Exact Arithmetic Consequences)
For exact algorithms on a Turing machine, word-RAM, or bit-bounded real-RAM:
1. $\mathrm{FRL569}$ is **$\mathrm{W[1]}$-hard** parameterized by $d$: no $f(d) K^c$-time algorithm exists unless $\mathrm{FPT} = \mathrm{W[1]}$.
2. $\mathrm{FRL569}$ is **$\mathrm{NP}$-hard** when $d$ is part of the input: no $\mathrm{poly}(K, d)$-time algorithm exists unless $\mathrm{P} = \mathrm{NP}$.
3. Under $\mathrm{ETH}$ ($\exists s_3 > 0$ such that $n$-variable 3-SAT $\notin \mathrm{DTIME}(2^{s_3 n})$), $\mathrm{FRL569}$ admits **no $f(d) K^{\varepsilon(d) d}$-time algorithm** for any function $f : \mathbb{Z}_{\ge 1} \to \mathbb{R}_{>0}$ (even non-computable) and any $\varepsilon(d) \to 0$—even to approximate $V_w(\mu)$ within relative error $\frac{1}{200 K}$.

*Proof.* Entry bit-lengths in Theorems 2A–2B are $O(\log(k N))$, so both reductions run in polynomial time in their output size on a Turing machine; Parts 1–2 follow from $\mathrm{W[1]}$-hardness and $\mathrm{NP}$-hardness of Multicolored $k$-Clique. For Part 3, pick a fixed integer $k_0 \ge 3$ with $\frac{3}{k_0} < \frac{s_3}{2}$ and $7\varepsilon(2k_0 + 1) < \frac{s_3}{2}$. Running Theorem 2B with constant $k = k_0$ takes $\mathrm{poly}(n) \cdot 2^{3n/k_0} = o(2^{s_3 n})$ time and produces $d = 2k_0 + 1$, $K \le k_0^3 2^{3\lceil n/k_0\rceil}$, and entry bit-length $O(n)$. Since $\frac{3(2k_0 + 1)}{k_0} = 6 + \frac{3}{k_0} \le 7$, running the supposed algorithm takes $O(f(2k_0 + 1)\,\mathrm{poly}(n)\, 2^{7\varepsilon(2k_0+1) n}) = o(2^{s_3 n})$ time, contradicting $\mathrm{ETH}$. $\square$

---

## 3. Unconditional Complexity-Theoretic Barrier (Theorem 3)

We now prove that an *unconditional* negative resolution of the literal real-RAM question in FRL-569 cannot be achieved without separating foundational complexity classes over the reals.

### BSS Complexity Definitions
A **rational-constant BSS machine** (uniform real RAM with rational constants performing $+, -, \times, /$ and $<, =, >$ at unit cost) acts on flat real tuples $x \in \mathbb{R}^\infty := \bigsqcup_{n \ge 1} \mathbb{R}^n$ of length $|x| = n$. Let $\mathrm{P}_{\mathbb{R}}^0$ denote languages $L \subseteq \mathbb{R}^\infty$ decidable in $\mathrm{poly}(|x|)$ rational-constant BSS operations, and define digital nondeterminism and its second hierarchy level via flat-tuple concatenation $(|x|, x, u)$ and $(|x|, x, u, v)$:
- $L \in \mathrm{DNP}_{\mathbb{R}}^0$ iff there exist a nondecreasing polynomial $p : \mathbb{Z}_{\ge 1} \to \mathbb{Z}_{\ge 1}$ and $V \in \mathrm{P}_{\mathbb{R}}^0$ such that $x \in L \iff \exists u \in \{0, 1\}^{p(|x|)},\, (|x|, x, u) \in V$.
- $L \in \mathrm{D}\Sigma_2^{\mathbb{R}, 0}$ iff there exist nondecreasing polynomials $p, q : \mathbb{Z}_{\ge 1} \to \mathbb{Z}_{\ge 1}$ and $V \in \mathrm{P}_{\mathbb{R}}^0$ such that $x \in L \iff \exists u \in \{0, 1\}^{p(|x|)}\, \forall v \in \{0, 1\}^{q(|x|)},\, (|x|, x, u, v) \in V$.

The analogous real-constant classes $\mathrm{P}_{\mathbb{R}}, \mathrm{DNP}_{\mathbb{R}}, \mathrm{D}\Sigma_2^{\mathbb{R}}$ permit arbitrary real machine constants. Because checking $u_r \in \{0, 1\}$ is simply $u_r(u_r - 1) = 0$, we have $\mathrm{DNP}_{\mathbb{R}}^0 \subseteq \mathrm{NP}_{\mathbb{R}}^0$ and $\mathrm{DNP}_{\mathbb{R}} \subseteq \mathrm{NP}_{\mathbb{R}}$; hence $\mathrm{P}_{\mathbb{R}}^0 = \mathrm{NP}_{\mathbb{R}}^0 \implies \mathrm{P}_{\mathbb{R}}^0 = \mathrm{DNP}_{\mathbb{R}}^0$ and $\mathrm{P}_{\mathbb{R}} = \mathrm{NP}_{\mathbb{R}} \implies \mathrm{P}_{\mathbb{R}} = \mathrm{DNP}_{\mathbb{R}}$.

### Lemma 3.1 (Collapse of the Digital Second Level)
If $\mathrm{P}_{\mathbb{R}}^0 = \mathrm{DNP}_{\mathbb{R}}^0$, then $\mathrm{D}\Sigma_2^{\mathbb{R}, 0} = \mathrm{P}_{\mathbb{R}}^0$. Similarly, if $\mathrm{P}_{\mathbb{R}} = \mathrm{DNP}_{\mathbb{R}}$, then $\mathrm{D}\Sigma_2^{\mathbb{R}} = \mathrm{P}_{\mathbb{R}}$.

*Proof.* Let $L \in \mathrm{D}\Sigma_2^{\mathbb{R}, 0}$ via $V \in \mathrm{P}_{\mathbb{R}}^0$ and nondecreasing polynomials $p, q$. Define $L' \subseteq \mathbb{R}^\infty$ as the set of valid encodings $z = (n, x, u)$ ($n \in [|z|]$, $|z| = 1 + n + p(n)$, $x \in \mathbb{R}^n$, $u \in \{0, 1\}^{p(n)}$) such that $\exists v \in \{0, 1\}^{q(|z|)}$ with $(n, x, u, v_{1..q(n)}) \notin V$. Since $|z| \ge n$ and $q$ is nondecreasing, $q(|z|) \ge q(n)$ and ignoring the trailing $q(|z|) - q(n)$ padding bits preserves the quantifier identically. Syntax validation and complementation stay in $\mathrm{P}_{\mathbb{R}}^0$, so $L' \in \mathrm{DNP}_{\mathbb{R}}^0 = \mathrm{P}_{\mathbb{R}}^0$, hence $\overline{L'} \in \mathrm{P}_{\mathbb{R}}^0$, and $x \in L \iff \exists u \in \{0, 1\}^{p(n)}\, ((n, x, u) \in \overline{L'})$ places $L \in \mathrm{DNP}_{\mathbb{R}}^0 = \mathrm{P}_{\mathbb{R}}^0$. The identical proof applies to $(\mathrm{P}_{\mathbb{R}}, \mathrm{DNP}_{\mathbb{R}}, \mathrm{D}\Sigma_2^{\mathbb{R}})$. $\square$

### Theorem 3 (Exact Polynomial-Time Real-RAM Reduction of $\mathrm{FRL569}$ to $\mathrm{D}\Sigma_2^{\mathbb{R}, 0}$)
There exists a single uniform rational-constant BSS oracle algorithm computing exact $(V_w(\mu), \lambda^* \in \overline{A(\mu)})$ in $O(K^3 d^2)$ arithmetic operations and comparisons (including writing every query explicitly to the oracle tape) plus at most $K^2 d$ queries to a single decision problem $L_{\mathrm{pref}} \in \mathrm{D}\Sigma_2^{\mathbb{R}, 0}$. Consequently:
1. If $\mathrm{P}_{\mathbb{R}}^0 = \mathrm{DNP}_{\mathbb{R}}^0$ (in particular, if $\mathrm{P}_{\mathbb{R}}^0 = \mathrm{NP}_{\mathbb{R}}^0$), then a single uniform rational-constant BSS algorithm solves $\mathrm{FRL569}$ exactly in $\mathrm{poly}(K, d)$ real arithmetic operations and comparisons (hence $f(d) K^c$ with $f(d) = d^{O(1)}$).
2. If $\mathrm{P}_{\mathbb{R}} = \mathrm{DNP}_{\mathbb{R}}$ (in particular, if $\mathrm{P}_{\mathbb{R}} = \mathrm{NP}_{\mathbb{R}}$), then a single uniform real-constant BSS algorithm solves $\mathrm{FRL569}$ exactly in $\mathrm{poly}(K, d)$ real arithmetic operations and comparisons.

*Proof.* For any $d \ge 1$, set $\ell := \max(1, \lceil \log_2 d \rceil)$. Then $1 \le \ell \le d$ and $d \le 2^\ell \le 2d$ (at $d = 1$, $\ell = 1$ gives $2^\ell = 2 = 2d$; for $d \ge 2$, $\ell < \log_2 d + 1$ gives $d \le 2^\ell < 2d$). Define $\mathrm{dec}_d : \{0, 1\}^\ell \to [d]$ by reading a bit-string as $r \in \{0, \dots, 2^\ell - 1\}$ and outputting $r + 1$ if $r < d$ and $r - d + 1$ otherwise (valid since $d \le r \le 2d - 1 \implies 1 \le r - d + 1 \le d$). Then $\mathrm{dec}_d$ is surjective onto $[d]$, and extends componentwise to $\{0, 1\}^{s\ell} \to [d]^s$.

For $i \notin P(\mu)$ with $D_i = \{j_1, \dots, j_{m_i}\}$ ($m_i \ge 1$) and $\tau \in [d]^{m_i}$, write $\Psi_i^*(\tau) := \min_{y \in \mathbb{R}^d} \Psi_{i,\tau}(y)$, computable in $O(K \log K + K d)$ rational-constant BSS operations via Lemma 1.4. Encode a prefix query as the flat vector $x = (K, d, i, t, \mu, w, \tau_1, \dots, \tau_{t-1}, c)$ of length $|x| = 4 + K d + K + t$. For every valid query ($K \ge 2, d \ge 1, i \notin P(\mu), 1 \le t \le m_i \le K - 1$),
$$(m_i - t + 1)\ell \le m_i d \le (K - 1) d < 4 + K d + K + t = |x|.$$
Using fixed linear witness polynomials $p(|x|) = q(|x|) = |x|$, define $L_{\mathrm{pref}} \subseteq \mathbb{R}^\infty$ as the set of syntactically valid queries $x$ satisfying
$$\exists u \in \{0, 1\}^{|x|}\; \forall v \in \{0, 1\}^{|x|}:\quad \Psi_i^*\!\big(\tau_1, \dots, \tau_{t-1}, c, \mathrm{dec}_d(u_{\mathrm{pref}})\big) \le \Psi_i^*\!\big(\tau_1, \dots, \tau_{t-1}, \mathrm{dec}_d(v_{\mathrm{pref}})\big),$$
where $u_{\mathrm{pref}}$ has length $(m_i - t)\ell$ and $v_{\mathrm{pref}}$ has length $(m_i - t + 1)\ell$ (trailing padding bits do not affect the quantifier, including at $t = m_i$). The verifier $V_{\mathrm{pref}}$ validates syntax and integer ranges in $\mathrm{poly}(|x|)$ rational-constant BSS operations and evaluates both sides via Lemma 1.4, so $L_{\mathrm{pref}} \in \mathrm{D}\Sigma_2^{\mathbb{R}, 0}$.

The oracle algorithm computes $P(\mu)$ and $V_{\mathrm{rem}} = \min_{i \in P(\mu), j \neq i} C_{\mathrm{rem}}(i, j)$ in $O(K^2 d)$ operations. For each $i \notin P(\mu)$, it computes $D_i$; if $D_i = \emptyset$, $\mu \in T_i$ achieves $V_w(\mu) = 0$; otherwise ($m_i \ge 1$) it constructs $\tau^* = (\tau^*_1, \dots, \tau^*_{m_i})$ sequentially for $t = 1, \dots, m_i$ by querying $L_{\mathrm{pref}}$ for $c = 1, \dots, d$ and setting $\tau^*_t$ to the smallest $c$ returning YES. By induction on $t$ and surjectivity of $\mathrm{dec}_d$, $(\tau^*_1, \dots, \tau^*_t)$ always extends to a global minimizer of $\Psi_i^*$, so $\Psi_i^*(\tau^*) = C_{\mathrm{add}}(i)$. Picking the smallest value across $V_{\mathrm{rem}}$ and $\{C_{\mathrm{add}}(i) : i \notin P(\mu)\}$ and materializing the single winning matrix $\lambda^* \in \overline{A(\mu)}$ via Lemma 1.3(2) or 1.3(3) returns exact $(V_w(\mu), \lambda^*)$.

The total query count is $\sum_{i \notin P(\mu)} m_i d \le K^2 d$, each query has length $|x| \le 7 K d$, and writing queries takes $O(K^3 d^2)$ operations. Applying Lemma 3.1 under $\mathrm{P}_{\mathbb{R}}^0 = \mathrm{DNP}_{\mathbb{R}}^0$ (or $\mathrm{P}_{\mathbb{R}} = \mathrm{DNP}_{\mathbb{R}}$, using $L_{\mathrm{pref}} \in \mathrm{D}\Sigma_2^{\mathbb{R}, 0} \subseteq \mathrm{D}\Sigma_2^{\mathbb{R}}$) substitutes a $\mathrm{poly}(|x|)$-time decider for $L_{\mathrm{pref}}$ and yields total complexity $\mathrm{poly}(K, d)$. $\square$

---

## 4. Tie-Proof Exact Algorithm Fixing `FRL-569-E2` and Tightness of $K^{\Theta(d)}$ (Theorem 4)

Appendix C of Crépon–Garivier–Koolen (AISTATS 2024, pp. 14–15) counts feasible assignments by reversing the sign of a cycle weight; as flagged in `FRL-569-E2`, reversing a *zero-weight* cycle created by coordinate ties does not yield a strictly negative cycle. We resolve this tie gap unconditionally and match Theorem 2's $K^{\Omega(d)}$ exponent up to a constant factor.

Fix $i \notin P(\mu)$ with $m := |D_i| \ge 1$. For any $z \in \mathbb{R}^d$, define the **lexicographically tie-broken assignment** $\tau_z : D_i \to [d]$ by
$$\tau_z(j) := \min\!\left(\arg\min_{c \in [d]} (\mu_{j,c} - z_c)\right) \qquad (j \in D_i).$$
For any assignment $\tau : D_i \to [d]$, define its **histogram** $h(\tau) \in \mathcal{H}(m, d) := \{h \in \mathbb{Z}_{\ge 0}^d : \sum_{c=1}^d h_c = m\}$ by $h_c(\tau) := |\tau^{-1}(c)|$, and its **linear cost** by $L(\tau) := \sum_{j \in D_i} \mu_{j, \tau(j)}$. Note $|\mathcal{H}(m, d)| = \binom{m + d - 1}{d - 1}$.

### Lemma 4.1 (Sufficiency of Tie-Broken Assignments)
For every $y \in \mathbb{R}^d$, $\Psi_{i, \tau_y}(y) = \Phi_i(y)$. Hence $C_{\mathrm{add}}(i) = \min_{y \in \mathbb{R}^d} \Psi_{i, \tau_y}(y)$.

*Proof.* For each $j \in D_i$ and $c^* := \tau_y(j)$, we have $\mu_{j, c^*} - y_{c^*} \le \mu_{j, c} - y_c$ for all $c \in [d]$. Since $t \mapsto (t_+)^2$ is nondecreasing, $(\mu_{j, c^*} - y_{c^*})_+^2 = \min_{c \in [d]} (\mu_{j, c} - y_c)_+^2$. Summing over $j \in D_i$ yields $\Psi_{i, \tau_y}(y) = \Phi_i(y)$. $\square$

### Lemma 4.2 (Strict Uniqueness of Tie-Broken Assignments at Fixed Histogram — Arbitrary Ties Allowed)
For every $z \in \mathbb{R}^d$ and every assignment $\sigma : D_i \to [d]$ with $h(\sigma) = h(\tau_z)$ and $\sigma \neq \tau_z$,
$$L(\tau_z) < L(\sigma).$$
In particular, $\tau_z$ is the **strictly unique** minimizer of $L(\cdot)$ over all assignments with histogram $h(\tau_z)$, and at most $\binom{m + d - 1}{d - 1}$ distinct assignments have the form $\tau_z$, even under arbitrary coordinate ties.

*Proof.* Write $\tau := \tau_z$. For every $j \in D_i$, optimality of $\tau(j)$ gives $\mu_{j, \tau(j)} - z_{\tau(j)} \le \mu_{j, \sigma(j)} - z_{\sigma(j)}$, with **strict** inequality whenever $\sigma(j) < \tau(j)$ (since $\tau(j)$ is the *minimum* minimizing index). Because $h(\sigma) = h(\tau)$,
$$\sum_{j \in D_i} (\sigma(j) - \tau(j)) = \sum_{c=1}^d c\big(h_c(\sigma) - h_c(\tau)\big) = 0.$$
Since $\sigma \neq \tau$, not all terms $\sigma(j) - \tau(j)$ vanish, so at least one $j^* \in D_i$ satisfies $\sigma(j^*) < \tau(j^*)$, giving a strict inequality for $j^*$. Summing over all $j \in D_i$ yields $\sum_{j \in D_i} (\mu_{j, \tau(j)} - z_{\tau(j)}) < \sum_{j \in D_i} (\mu_{j, \sigma(j)} - z_{\sigma(j)})$. Because $\sum_{j \in D_i} z_{\tau(j)} = \sum_{c=1}^d h_c(\tau) z_c = \sum_{c=1}^d h_c(\sigma) z_c = \sum_{j \in D_i} z_{\sigma(j)}$, the $z$-terms cancel identically, giving $L(\tau) < L(\sigma)$. $\square$

### Lemma 4.3 (Single-Unit Histogram Update via Compressed $d$-Vertex Shortest Paths)
Let $\tau : D_i \to [d]$ minimize $L(\cdot)$ among all assignments with histogram $h \in \mathcal{H}(m, d)$, and let $a, b \in [d]$ be distinct with $h_a \ge 1$. Define the weighted directed graph $G_\tau$ on $[d]$ with directed edge $c \to c'$ whenever $c \neq c'$ and $h_c \ge 1$, weight $w_\tau(c, c') := \min_{j \in \tau^{-1}(c)} (\mu_{j, c'} - \mu_{j, c})$, and an attaining arm $j_\tau(c, c') \in \tau^{-1}(c)$. Then:
1. $G_\tau$ has no negative-weight directed cycle, and every $c \in [d]$ is reachable from $a$ in at most $1$ edge.
2. Let $\pi(c) := \mathrm{dist}_{G_\tau}(a, c) \in \mathbb{R}$, and let $P = (a = c_0 \to c_1 \to \dots \to c_r = b)$ ($1 \le r \le d - 1$) be a minimum-hop shortest path from $a$ to $b$. Then $c_0, \dots, c_r$ are pairwise distinct, so the arms $j_\ell := j_\tau(c_\ell, c_{\ell+1})$ ($0 \le \ell < r$) are pairwise distinct.
3. Defining $\tau'(j_\ell) := c_{\ell+1}$ ($0 \le \ell < r$) and $\tau'(j) := \tau(j)$ elsewhere yields histogram $h' = h - e_a + e_b$ and minimizes $L(\cdot)$ among all assignments with histogram $h'$.
4. Computing $\tau'$ from $\tau$ takes $O(m d + d^3)$ real arithmetic operations and comparisons.

*Proof.*
1. Any simple directed cycle $u_0 \to u_1 \to \dots \to u_q = u_0$ of strictly negative weight uses pairwise disjoint fibers $\tau^{-1}(u_\ell)$, hence pairwise distinct arms $j_\tau(u_\ell, u_{\ell+1})$; shifting them cyclically preserves $h$ and strictly decreases $L(\tau)$, contradicting optimality of $\tau$. Since $h_a \ge 1$, $a$ has an edge to every $c \neq a$.
2. Absence of negative cycles guarantees $\pi(c) \in \mathbb{R}$ is attained by a walk of $\le d - 1$ edges. If a minimum-hop shortest path repeated a vertex, deleting the closed subwalk (weight $\ge 0$) would strictly decrease hops without increasing weight, a contradiction.
3. For every $j \in D_i$ (letting $c = \tau(j)$) and $c' \in [d]$, $\pi(c') \le \pi(c) + w_\tau(c, c') \le \pi(c) + \mu_{j, c'} - \mu_{j, c}$ (trivially for $c' = c$), i.e., $\mu_{j, c} - \pi(c) \le \mu_{j, c'} - \pi(c')$. Along $P$, $\pi(c_{\ell+1}) = \pi(c_\ell) + \mu_{j_\ell, c_{\ell+1}} - \mu_{j_\ell, c_\ell}$, so $\mu_{j_\ell, \tau'(j_\ell)} - \pi(\tau'(j_\ell)) = \mu_{j_\ell, \tau(j_\ell)} - \pi(\tau(j_\ell))$. Thus $\mu_{j, \tau'(j)} - \pi(\tau'(j)) \le \mu_{j, c'} - \pi(c')$ holds for *every* $j \in D_i$ and $c' \in [d]$. Summing at $c' = \sigma(j)$ for any $\sigma$ with $h(\sigma) = h'$ cancels the $\pi$-terms and gives $L(\tau') \le L(\sigma)$.
4. Building $w_\tau, j_\tau$ takes $O(m d)$ operations. Define $\mathrm{DP}[s][c]$ ($0 \le s \le d - 1, c \in [d]$) as the minimum weight of a walk of *at most* $s$ edges from $a$ to $c$: $\mathrm{DP}[0][a] := 0$, $\mathrm{DP}[0][c] := +\infty$ ($c \neq a$), and
   $$\mathrm{DP}[s][c'] := \min\!\left(\mathrm{DP}[s-1][c'],\; \min_{c \neq c',\, h_c \ge 1} \big(\mathrm{DP}[s-1][c] + w_\tau(c, c')\big)\right) \qquad (1 \le s \le d - 1).$$
   Computing all $d - 1$ layers takes $O(d^3)$ operations and achieves $\mathrm{DP}[d-1][c] = \pi(c)$. Choosing the smallest $r \in \{1, \dots, d - 1\}$ with $\mathrm{DP}[r][b] = \mathrm{DP}[d-1][b]$ and backtracking to layer $0$ takes $O(d)$ operations, never takes a self-stay, and visits pairwise distinct vertices. $\square$

### Lemma 4.4 (Rooted Spanning Tree on $\mathcal{H}(m, d)$)
For $m \ge 1, d \ge 1$, set $r_0 := (m, 0, \dots, 0) \in \mathcal{H}(m, d)$. For every $h \in \mathcal{H}(m, d) \setminus \{r_0\}$, let $\ell(h) := \max\{c \in [d] : h_c > 0\} \ge 2$ and $\mathrm{parent}(h) := h - e_{\ell(h)} + e_{\ell(h)-1} \in \mathcal{H}(m, d)$. Then $\mathrm{parent}$ defines a rooted spanning tree $\mathcal{T}$ on $\mathcal{H}(m, d)$ rooted at $r_0$ in which every node $h$ has at most $2$ children, namely $h - e_a + e_{a+1}$ for $a \in \{\ell(h) - 1, \ell(h)\} \cap [d - 1]$ with $h_a > 0$ ($\ell(r_0) := 1$).

*Proof.* The potential $\Upsilon(h) := \sum_{c=1}^d c h_c \in \{m, \dots, d m\}$ satisfies $\Upsilon(\mathrm{parent}(h)) = \Upsilon(h) - 1$ and attains its unique minimum $m$ at $r_0$. A step $h' = h - e_a + e_{a+1}$ ($a \in [d-1], h_a > 0$) has $\mathrm{parent}(h') = h$ iff $\ell(h') = a + 1$, iff $a + 1 \ge \ell(h)$; since $h_a > 0 \implies a \le \ell(h)$, this holds iff $a \in \{\ell(h) - 1, \ell(h)\} \cap [d - 1]$. $\square$

### Theorem 4 (Tie-Proof Exact Algorithm for $\mathrm{FRL569}$)
There exists a single uniform exact algorithm (using only $+, -, \times, /$, order comparisons, and polynomial bit-length) computing $V_w(\mu)$ and returning an attaining matrix $\lambda^* \in \overline{A(\mu)}$ for all $K \ge 2$, $d \ge 1$, $\mu \in \mathbb{R}^{K \times d}$, and $w \in \mathbb{R}_{>0}^K$ ($\sum_i w_i = 1$) including arbitrary ties, in at most
$$O\!\left(K^2 d + \sum_{i \notin P(\mu)} \binom{m_i + d - 1}{d - 1}(m_i d + d^3)\right) = O\!\left(K^2 d + K \binom{K + d - 2}{d - 1}(K d + d^3)\right) = O_d(K^{d+1})$$
real arithmetic operations and comparisons ($m_i := |D_i| \le K - 1$), valid for all $d \ge 1$ (including $O(K^2)$ at $d = 1$).

*Proof.*
1. Compute $P(\mu)$ and the best removal cost $V_{\mathrm{rem}}$ with its attaining pair $(i_{\mathrm{rem}}, j_{\mathrm{rem}})$ in $O(K^2 d)$ operations (Lemma 1.3(2)).
2. **Hoisted global coordinate pre-sorting:** Once per coordinate $c \in [d]$, sort all $K$ arms $[K]$ in descending order of $\mu_{j,c}$ in $O(K d \log K) \subseteq O(K^2 d)$ total comparisons.
3. For each $i \notin P(\mu)$, compute $D_i$ and filter the $d$ globally sorted lists to $D_i$ in $O(K d)$ operations ($O(K^2 d)$ total across all $i$). If $m_i = 0$, return $V_w(\mu) = 0$ and $\lambda^* = \mu \in T_i$. Otherwise ($m_i \ge 1$):
   - Initialize at $r_0 = (m_i, 0, \dots, 0)$ with the unique assignment $\tau \equiv 1$ (trivially $L$-optimal).
   - Traverse $\mathcal{T}$ (Lemma 4.4) by depth-first search. Each of the $\binom{m_i + d - 1}{d - 1} - 1$ tree edges is traversed once forward and once backward via Lemma 4.3 ($O(m_i d + d^3)$ operations per crossing).
   - At each visited histogram $h$ with current $L$-optimal assignment $\tau_h$, compute $\Psi_i^*(\tau_h)$ and $y^*(i, \tau_h)$ in $O(m_i d)$ operations by scanning the $d$ filtered sorted lists and applying Lemma 1.4. Whenever a strictly better cost is found, store only the compact witness $(i, \tau_h, y^*(i, \tau_h))$ of size $O(m_i + d) \le O(m_i d)$.
4. Compare $V_{\mathrm{rem}}$ against the best recorded addition cost and materialize the single winning output matrix $\lambda^* \in \overline{A(\mu)}$ once at the end in $O(K d)$ operations (Lemma 1.3(2) or 1.3(3)).
5. **Exactness under arbitrary ties:** Every visited $\tau_h$ satisfies $\Psi_i^*(\tau_h) \ge C_{\mathrm{add}}(i)$. Conversely, let $y^\circ$ minimize $\Phi_i$, let $\tau^\circ := \tau_{y^\circ}$, and let $h^\circ := h(\tau^\circ) \in \mathcal{H}(m_i, d)$. By Lemma 4.3 (inductively along the DFS), when the DFS visits $h^\circ$, its maintained assignment $\tau_{h^\circ}$ minimizes $L(\cdot)$ over all assignments with histogram $h^\circ$. By Lemma 4.2, $\tau^\circ$ is the **strictly unique** $L$-minimizer for $h^\circ$; therefore $\tau_{h^\circ} = \tau^\circ$ identically, and Lemma 4.1 gives
   $$\Psi_i^*(\tau_{h^\circ}) \le \Psi_{i, \tau^\circ}(y^\circ) = \Phi_i(y^\circ) = C_{\mathrm{add}}(i).$$
6. **Polynomial bit-length & operation count:** Every path weight in Lemma 4.3 is a sum of $\le d - 1$ coordinate differences, and every $y^*_c$ in Lemma 1.4 is a single ratio of weighted sums of input entries. Explicitly summing the bounds yields the claimed $O_d(K^{d+1})$ complexity for every $d \ge 1$ (since $\binom{K + d - 2}{d - 1} \le (2d)^{d-1} K^{d-1}$ and $K^2 d \le d K^{d+1}$). $\square$

---

## 5. Summary of the Exact Remaining Gap

Together, Theorems 1–4 settle the computational complexity of FRL-569 up to standard conjectures in parameterized and real algebraic complexity:
- Under $\mathrm{ETH}_{\mathbb{R}}$ (or $k$-Clique $\notin \mathrm{FPT}_{\mathbb{R}}$) in the exact real-RAM model—and under $\mathrm{FPT} \neq \mathrm{W[1]}$ or $\mathrm{ETH}$ in bit-bounded exact arithmetic—the answer to FRL-569 is **no**, and Theorem 4 proves that the optimal degree of $K$ is $\Theta(d)$.
- Conversely, proving an *unconditional* negative resolution of the literal statement in FRL-569 requires separating $\mathrm{P}_{\mathbb{R}}^0$ from $\mathrm{DNP}_{\mathbb{R}}^0$ (hence $\mathrm{P}_{\mathbb{R}}^0 \neq \mathrm{NP}_{\mathbb{R}}^0$) for rational-constant BSS machines, and also separating $\mathrm{P}_{\mathbb{R}}$ from $\mathrm{DNP}_{\mathbb{R}}$ (hence $\mathrm{P}_{\mathbb{R}} \neq \mathrm{NP}_{\mathbb{R}}$) if arbitrary real machine constants are allowed (Theorem 3).
