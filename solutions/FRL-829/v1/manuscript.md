# Monotonic Residual Descent, Multi-Dimensional $(\Phi, D)$ Geometry, and Non-Convex PL Stabilization for Changing-Objective Semi-Gradient TD

*Resolution of Open Questions I, II, and IV of FrontierRL open question `FRL-829` (Asadi, Sabach, Liu, Gottesman, & Fakoor, NeurIPS 2023, Section 8, p. 10). Open Question III (stochastic and Markovian $K$-step minibatches) remains open and outside scope. Human technical review is pending; no priority claim is made.*

---

## Abstract

We resolve Open Questions I, II, and IV posed by Asadi, Sabach, Liu, Gottesman, and Fakoor (*TD Convergence: An Optimization Perspective*, NeurIPS 2023, `arXiv:2306.17750v2`, Section 8, p. 10) for deterministic changing-objective semi-gradient temporal-difference (TD) learning.

1. **Open Question I (Unconditionally Affirmative & Tightening of Proposition 5):** Under Assumptions I–II with force ratio $\eta = F_\theta / F_w < 1$, exact updates ($K = \infty$) monotonically contract the Euclidean gradient residual $\|\nabla_w H(\theta^t, \theta^t)\|_2$ at exact rate $\eta < 1$ without requiring $L$-smoothness. Under Assumption III ($L$-smoothness in $w$), $K$-step gradient updates contract both $\|\nabla_w H(\theta^t, \theta^t)\|_2$ and parameter distance $\|\theta^t - \theta^\star\|_2$ for every $K \ge 1$ and every step size $\alpha \in (0, \frac{2}{L + F_\theta})$ at the sharp attainable rate $\tau_K(\alpha) < 1$. At $\alpha = 1/L$, $\tau_K(1/L)$ strictly tightens Asadi et al.'s Proposition 5 rate $\sigma_K$ by the exact squared gap $\sigma_K^2 - \tau_K(1/L)^2 = (1 - \kappa)^K(1 - (1 - \kappa)^K)(1 - \eta)^2 > 0$. In linear TD, the non-normal similarity $(A - B)M_K(A - B)^{-1}$ cancels algebraically to $P_\alpha^K + B A^{-1}(I - P_\alpha^K)$. We also establish the exact step-size boundary $\alpha < \frac{2}{L + F_\theta} < \frac{2}{L}$ and a 3-way Euclidean–MSPBE separation once $\eta \ge 1$.
2. **Open Question II (Complete Multi-Dimensional $(\Phi, D)$ Characterization):** For linear TD, the infimum of $\eta(\Phi T, D)$ over invertible basis changes $T \in \mathrm{GL}(d)$ equals the basis-invariant whitened ratio $\eta_{\mathrm{wh}}(\Phi, D) = \|M_w^{-1/2}M_\theta M_w^{-1/2}\|_2 = \|\Pi_D(\gamma P)\Pi_D\|_D$, attained in particular by $D$-orthonormal bases. In the simplex $\Delta_+(\mathcal{S})$, the force, whitened, and symmetric-Lyapunov regions $\mathcal{D}_{\mathrm{force}}(\Phi) \subseteq \mathcal{D}_{\mathrm{wh}}(\Phi) \subseteq \mathcal{D}_{\mathrm{sym}}(\Phi) \cap \mathcal{D}_{\mathrm{spec}}(\Phi)$ (strict inclusions) are exact convex spectrahedra / spectrahedral shadows solvable by polynomial-time SDP, whereas $\mathcal{D}_{\mathrm{spec}}(\Phi)$ is non-convex (exact 3-state rational Schur–Cohn witness). Universal ($\Phi$-agnostic) distributions split sharply between $d = 1$ (real numerical-radius spectrahedron) and every fixed $d \in \{2, \dots, n\}$ (operator-norm spectrahedron $\{d : \|\gamma P\|_D < 1\}$), both containing the explicit open polytope of $\gamma^2$-excessive emphatic measures $d(\mu) \propto (I - \gamma^2 P^\top)^{-1}\mu$. For fixed $(P, \gamma, D)$, Bellman-contractive subspaces exist up to exact dimension $n_+(P, \gamma, D) = \#\{\sigma_i(\gamma D^{1/2}PD^{-1/2}) < 1\}$, while distribution-agnostic contraction in $d \ge 2$ enforces row-wise collinearity $\bar\phi_+(s) = c_s\phi(s)$ with $\gamma|c_s| < 1$ (and unwhitened $\eta(\Phi, D) < 1\ \forall D \succ 0$ is impossible unless $M_\theta \equiv 0$).
3. **Open Question IV (Non-Convex $\mu$-PL Stabilization & $K = 1$ Contrast):** Replacing $F_w$-strong convexity with the non-convex $\mu$-Polyak–Łojasiewicz (PL) condition ($\eta_{\mathrm{PL}} = F_\theta/\mu < 1$) preserves monotonic Euclidean residual contraction at rate $\eta_{\mathrm{PL}}$ for exact nearest-minimizer or gradient-flow updates ($K = \infty$), and yields geometric residual and iterate convergence for finite-$K$ target-network TD once $K > K_0$ via a discrete Kurdyka–Łojasiewicz path-length bound. In sharp contrast to strong convexity, $K = 1$ ($\alpha = 1/L$) fails residual monotonicity under $\mu$-PL across all $\eta_{\mathrm{PL}} \in [0, 1)$ (even at $F_\theta = 0$).

The complete Hilbert-space resolution of Open Question I (Descent Lemma, Baillon–Haddad, Nesterov co-coercivity, Lemma 1, Theorems 1(a)–(c), Proposition 1, and all rational boundary witnesses of Theorems 2, 3(b), and 3(c)) together with the general $n$-state $\gamma^2$-excessive polytope contraction, the $d = 1$ vs. $d \ge 2$ numerical-radius separation witness, and the 3-state Schur–Cohn non-convexity of $\mathcal{D}_{\mathrm{spec}}(\Phi)$ (Theorems 5(c)–(d)) are machine-checked in standalone Lean 4.24.0 + Mathlib (`Solution.lean`, 16 declarations, standard axioms only).

---

## 1. Preliminaries, Exact Notation, and Two Source Clarifications

We match the formulation of Asadi et al. (`arXiv:2306.17750v2`, Sections 2–6), denoting the number of states by $n := |\mathcal{S}|$ and the parameter dimension by $d$ (Section 6 of the source paper reuses $n$ for parameter dimension).

### 1.1 General Iterative Value-Function Optimization
Let $E$ be a real Hilbert space (in particular $E = \mathbb{R}^d$ with the Euclidean inner product and norm $\|\cdot\|_2$), and let $H : E \times E \to \mathbb{R}$ be Fréchet differentiable in its second argument $w$, with partial gradient $\nabla_w H(\theta, w) \in E$.

- **Assumption I ($F_\theta$-Lipschitz target force):** There exists $F_\theta \ge 0$ such that
  $$\|\nabla_w H(\theta_1, w) - \nabla_w H(\theta_2, w)\|_2 \;\le\; F_\theta \|\theta_1 - \theta_2\|_2 \qquad \forall\,\theta_1, \theta_2, w \in E.$$
- **Assumption II ($F_w$-strongly convex optimization force):** There exists $F_w > 0$ such that for every fixed $\theta \in E$,
  $$H(\theta, w_1) + \bigl\langle \nabla_w H(\theta, w_1),\, w_2 - w_1 \bigr\rangle + \frac{F_w}{2}\|w_2 - w_1\|_2^2 \;\le\; H(\theta, w_2) \qquad \forall\,w_1, w_2 \in E,$$
  which implies $\langle \nabla_w H(\theta, w_1) - \nabla_w H(\theta, w_2),\, w_1 - w_2 \rangle \ge F_w \|w_1 - w_2\|_2^2$.
- **Assumption III ($L$-smoothness in $w$, used only for Algorithm 2):** There exists $L \ge F_w$ such that for every fixed $\theta \in E$,
  $$\|\nabla_w H(\theta, w_1) - \nabla_w H(\theta, w_2)\|_2 \;\le\; L \|w_1 - w_2\|_2 \qquad \forall\,w_1, w_2 \in E.$$

Define the inverse condition number $\kappa := F_w / L \in (0, 1]$ and the force ratio $\eta := F_\theta / F_w \ge 0$. A **TD fixed point** $\theta^\star \in E$ satisfies $\nabla_w H(\theta^\star, \theta^\star) = 0$. The two algorithms of Asadi et al. (Section 3, p. 4) are:
- **Algorithm 1 (Exact Updates / FVI, $K = \infty$):** $\theta^{t+1} := \arg\min_{w \in E} H(\theta^t, w)$, characterized by $\nabla_w H(\theta^t, \theta^{t+1}) = 0$.
- **Algorithm 2 ($K$-Step Gradient Updates, $K \in \mathbb{N}_{\ge 1}$, step size $\alpha > 0$):** Set $w^{t,0} := \theta^t$, iterate $w^{t,k+1} := w^{t,k} - \alpha \nabla_w H(\theta^t, w^{t,k})$ for $k = 0, \dots, K-1$, and set $\theta^{t+1} := w^{t,K}$.

We denote the **TD gradient residual** at iterate $\theta^t$ by $g_t := \nabla_w H(\theta^t, \theta^t)$.

### 1.2 Linear TD with Quadratic Loss and Two Clarifications on the Source Text
For a finite discounted MRP $\langle \mathcal{S}, R, P, \gamma \rangle$ with $\gamma \in (0, 1)$, full-column-rank feature matrix $\Phi \in \mathbb{R}^{n \times d}$ (whose $s$-th row is $\phi(s)^\top \in \mathbb{R}^{1 \times d}$), and positive state-sampling distribution $d \in \Delta_+(\mathcal{S}) := \{d \in \mathbb{R}_{>0}^n : \sum_s d(s) = 1\}$ with $D := \operatorname{diag}(d)$, Eqs. (6)–(7) of Asadi et al. define
$$H(\theta, w) = \frac{1}{2}\|R + \gamma P \Phi \theta - \Phi w\|_D^2, \qquad \nabla_w H(\theta, w) = M_w w - M_\theta \theta - \Phi^\top D R,$$
where $M_w := \Phi^\top D \Phi \succ 0$ and $M_\theta := \gamma \Phi^\top D P \Phi \in \mathbb{R}^{d \times d}$.

Two precision notes regarding the source paper:
1. **Exact $F_\theta$ for non-symmetric $M_\theta$:** Page 7 of Asadi et al. informally writes "$F_\theta = \lambda_{\max}(M_\theta)$". Since $M_\theta = \gamma \Phi^\top D P \Phi$ is generally non-symmetric whenever $DP$ is non-symmetric, the exact optimal Euclidean Lipschitz constant of $\theta \mapsto \nabla_w H(\theta, w)$ is the operator norm $F_\theta = \|M_\theta\|_2 = \sigma_{\max}(M_\theta) = \sqrt{\lambda_{\max}(M_\theta^\top M_\theta)}$ (which equals $\lambda_{\max}(M_\theta)$ when $M_\theta \succeq 0$ is symmetric). Throughout, we use the exact constants $F_w = \lambda_{\min}(M_w)$, $L = \lambda_{\max}(M_w)$, and $F_\theta = \|M_\theta\|_2$.
2. **Reversed inequality sign in Open Question II:** Page 10 of the source paper writes "$\phi(s) \le \gamma \phi(s')$ whenever $P(s' \mid s) > 0$". As Section 4 (p. 5) establishes, convergence in the 1D positive-feature example requires the reverse inequality $\gamma \phi(s') < \phi(s)$ (more generally $\gamma |(P\phi)(s)| < |\phi(s)|$), since $\phi(s_1) = 1 < 2\gamma = \gamma\phi(s_2)$ is what induces divergence for $\gamma > 1/2$.

---

## 2. Complete Resolution of Open Question I: Monotonic Euclidean Residual Descent

Open Question I (Asadi et al., Section 8, p. 10) asks whether under $\eta = F_\theta / F_w < 1$, the TD residual norm decreases monotonically at every step:
$$\|\nabla_w H(\theta^{t+1}, \theta^{t+1})\|_2 \;\le\; \|\nabla_w H(\theta^t, \theta^t)\|_2 \qquad \forall\, t \in \mathbb{N}.$$

### 2.1 Fundamental Co-Coercivity Lemma for Inner Gradient Steps

**Lemma 1 (Exact Gradient-Norm Contraction of Strongly Convex Smooth GD; `H20_09.lemma1_grad_contraction`).** *Let $f : E \to \mathbb{R}$ be Fréchet differentiable with gradient $g = \nabla f$, $F_w$-strongly convex, and $L$-smooth ($0 < F_w \le L$). For any $x \in E$ and any $\alpha > 0$, set $y := x - \alpha \nabla f(x)$. Then*
$$\|\nabla f(y)\|_2 \;\le\; \rho(\alpha)\,\|\nabla f(x)\|_2, \qquad \rho(\alpha) := \max\bigl(|1 - \alpha F_w|,\; |1 - \alpha L|\bigr).$$
*In particular, $\rho(\alpha) = 1 - \alpha F_w < 1$ for $\alpha \in \bigl(0, \frac{2}{L + F_w}\bigr]$, and $\rho(\alpha) = \alpha L - 1 < 1$ for $\alpha \in \bigl(\frac{2}{L + F_w}, \frac{2}{L}\bigr)$.*

*Proof.* By the Descent Lemma (`H20_09.descent_lemma`), $f(y) \le f(x) + \langle g(x), y - x\rangle + \frac{L}{2}\|y - x\|_2^2$ for all $x, y \in E$. Define $\varphi(z) := f(z) - \frac{F_w}{2}\|z\|_2^2$ with gradient $g_\varphi(z) := g(z) - F_w z$. Since $f$ is $F_w$-strongly convex and $L$-smooth, $\varphi$ is convex and obeys the $(L - F_w)$-quadratic upper bound. If $L = F_w$, then $f(z) - f(x) - \langle g(x), z - x\rangle - \frac{F_w}{2}\|z - x\|_2^2 \equiv 0$, so taking the directional derivative gives $g(y) - g(x) = F_w(y - x)$ and $g(x - \alpha g(x)) = (1 - \alpha F_w)g(x)$, yielding equality. If $L > F_w$, applying the Baillon–Haddad theorem (`H20_09.baillon_haddad`) to $\varphi$ yields
$$\langle g_\varphi(x) - g_\varphi(y),\, x - y \rangle \;\ge\; \frac{1}{L - F_w}\|g_\varphi(x) - g_\varphi(y)\|_2^2.$$
Substituting $g_\varphi(z) = g(z) - F_w z$, multiplying by $(L - F_w) > 0$, and collecting terms gives Nesterov's co-coercivity inequality (`H20_09.nesterov_cocoercivity`):
$$(L + F_w)\langle g(x) - g(y),\, x - y \rangle \;\ge\; \|g(x) - g(y)\|_2^2 + F_w L \|x - y\|_2^2.$$
Now let $g_0 := g(x)$, $g_1 := g(y)$, and substitute $x - y = \alpha g_0$:
$$\alpha(L + F_w)\bigl(\|g_0\|_2^2 - \langle g_1, g_0 \rangle\bigr) \;\ge\; \|g_0\|_2^2 - 2\langle g_1, g_0 \rangle + \|g_1\|_2^2 + \alpha^2 F_w L \|g_0\|_2^2.$$
Rearranging isolates $\|g_1\|_2^2$:
$$\|g_1\|_2^2 - 2\left(1 - \frac{\alpha(L + F_w)}{2}\right)\langle g_1, g_0 \rangle + (1 - \alpha F_w)(1 - \alpha L)\|g_0\|_2^2 \;\le\; 0.$$
Completing the square via $\bigl(1 - \frac{\alpha(L + F_w)}{2}\bigr)^2 - (1 - \alpha F_w)(1 - \alpha L) = \frac{\alpha^2(L - F_w)^2}{4}$ gives
$$\left\|g_1 - \left(1 - \frac{\alpha(L + F_w)}{2}\right)g_0\right\|_2 \;\le\; \frac{\alpha(L - F_w)}{2}\|g_0\|_2.$$
By the triangle inequality and $|u| + v = \max(|u + v|, |u - v|)$ for $v \ge 0$,
$$\|g_1\|_2 \;\le\; \left(\left|1 - \frac{\alpha(L + F_w)}{2}\right| + \frac{\alpha(L - F_w)}{2}\right)\|g_0\|_2 \;=\; \max\bigl(|1 - \alpha F_w|,\; |1 - \alpha L|\bigr)\|g_0\|_2. \quad \square$$

### 2.2 Main Positive Theorem: Free Monotonic Residual Descent and Tightened Proposition 5

**Theorem 1 (Unconditional Affirmative Resolution of Open Question I & Tightening of Proposition 5; `H20_09.theorem1a_alg1_residual_descent`, `theorem1b_alg2_residual_descent`, `theorem1b_strict_tightening_prop5`, `theorem1c_param_contraction`).** *Suppose $H : E \times E \to \mathbb{R}$ satisfies Assumptions I and II with $\eta := F_\theta / F_w < 1$.*

*(a) **Algorithm 1 (Exact Updates / FVI, $K = \infty$):** Without requiring Assumption III ($L$-smoothness), any exact update $\nabla_w H(\theta^t, \theta^{t+1}) = 0$ satisfies monotonic Euclidean residual contraction at every step (strictly whenever $\nabla_w H(\theta^t, \theta^t) \neq 0$):*
$$\|\nabla_w H(\theta^{t+1}, \theta^{t+1})\|_2 \;\le\; \eta\,\|\nabla_w H(\theta^t, \theta^t)\|_2 \;\le\; \|\nabla_w H(\theta^t, \theta^t)\|_2.$$

*(b) **Algorithm 2 ($K$-Step Gradient TD, arbitrary $K \ge 1$):** Assume additionally Assumption III ($L$-smoothness in $w$). Then for every $K \ge 1$ and every step size $\alpha \in \bigl(0, \frac{2}{L + F_\theta}\bigr)$, the TD residual norm contracts monotonically at every iteration $t \in \mathbb{N}$ (strictly whenever $\nabla_w H(\theta^t, \theta^t) \neq 0$):*
$$\|\nabla_w H(\theta^{t+1}, \theta^{t+1})\|_2 \;\le\; \tau_K(\alpha)\,\|\nabla_w H(\theta^t, \theta^t)\|_2 \;\le\; \|\nabla_w H(\theta^t, \theta^t)\|_2,$$
*where*
$$\tau_K(\alpha) \;:=\; \begin{cases}
(1 - \alpha F_w)^K + \eta\bigl(1 - (1 - \alpha F_w)^K\bigr), & \text{if } 0 < \alpha \le \dfrac{2}{L + F_w}, \\[10pt]
(\alpha L - 1)^K + \dfrac{\alpha F_\theta}{2 - \alpha L}\bigl(1 - (\alpha L - 1)^K\bigr), & \text{if } \dfrac{2}{L + F_w} < \alpha < \dfrac{2}{L + F_\theta}.
\end{cases}$$
*In particular, at Asadi et al.'s step size $\alpha = 1/L$ (since $1/L \le \frac{2}{L + F_w}$),*
$$\tau_K(1/L) \;=\; (1 - \kappa)^K + \eta\bigl(1 - (1 - \kappa)^K\bigr) \;<\; \sigma_K \;=\; \sqrt{(1 - \kappa)^K(1 - \eta^2) + \eta^2} \;<\; 1,$$
*with exact squared gap $\sigma_K^2 - \tau_K(1/L)^2 = (1 - \kappa)^K\bigl(1 - (1 - \kappa)^K\bigr)(1 - \eta)^2 > 0$ whenever $K \ge 1$, $0 < F_w < L$, and $0 \le F_\theta < F_w$. At the optimal GD step size $\alpha^* = \frac{2}{L + F_w}$, the inner factor sharpens further from $1 - \kappa$ to $\frac{1 - \kappa}{1 + \kappa}$.*

*(c) **Sharpened Parameter Contraction (Tightening of Proposition 5):** Under Assumptions I–III with $\eta < 1$, for every TD fixed point $\theta^\star$ ($\nabla_w H(\theta^\star, \theta^\star) = 0$), every $K \ge 1$, and every $\alpha \in \bigl(0, \frac{2}{L + F_\theta}\bigr)$,*
$$\|\theta^{t+1} - \theta^\star\|_2 \;\le\; \tau_K(\alpha)\,\|\theta^t - \theta^\star\|_2,$$
*strictly improving Asadi et al.'s Proposition 5 rate $\sigma_K$ for all finite $K \ge 1$, $\kappa \in (0, 1)$, and $\eta \in [0, 1)$.*

*(d) **Exact Sharpness (Attainment in Linear TD):** For every $0 < F_w \le L$, $0 \le F_\theta < F_w$, $K \ge 1$, and $\alpha \in \bigl(0, \frac{2}{L + F_w}\bigr]$, the rate $\tau_K(\alpha)$ is attained with equality in a valid 2-state linear MRP with an absorbing zero-value terminal state.*

*Proof.*
**(a)** From $\nabla_w H(\theta^t, \theta^{t+1}) = 0$ and Assumption I at fixed $w = \theta^{t+1}$,
$$\|\nabla_w H(\theta^{t+1}, \theta^{t+1})\|_2 \;=\; \|\nabla_w H(\theta^{t+1}, \theta^{t+1}) - \nabla_w H(\theta^t, \theta^{t+1})\|_2 \;\le\; F_\theta \|\theta^{t+1} - \theta^t\|_2.$$
By Assumption II at $(\theta^{t+1}, \theta^t)$ and Cauchy–Schwarz,
$$F_w \|\theta^{t+1} - \theta^t\|_2^2 \;\le\; \bigl\langle -\nabla_w H(\theta^t, \theta^t),\, \theta^{t+1} - \theta^t \bigr\rangle \;\le\; \|\nabla_w H(\theta^t, \theta^t)\|_2 \|\theta^{t+1} - \theta^t\|_2,$$
so $\|\theta^{t+1} - \theta^t\|_2 \le F_w^{-1}\|\nabla_w H(\theta^t, \theta^t)\|_2$. Combining the two bounds gives $\|g_{t+1}\|_2 \le (F_\theta / F_w)\|g_t\|_2 = \eta\|g_t\|_2$.

**(b)** Fix $t$ and let $f_t(w) := H(\theta^t, w)$, which is $F_w$-strongly convex and $L$-smooth. Decompose
$$g_{t+1} \;=\; \nabla_w H(\theta^t, \theta^{t+1}) + \bigl(\nabla_w H(\theta^{t+1}, \theta^{t+1}) - \nabla_w H(\theta^t, \theta^{t+1})\bigr).$$
For $\rho := \rho(\alpha) = \max(|1 - \alpha F_w|, |1 - \alpha L|) \in [0, 1)$, iterating Lemma 1 along $w^{t,0} = \theta^t \to \cdots \to w^{t,K} = \theta^{t+1}$ gives $\|\nabla f_t(w^{t,k})\|_2 \le \rho^k \|g_t\|_2$ for $0 \le k \le K$. Hence $\|\nabla_w H(\theta^t, \theta^{t+1})\|_2 \le \rho^K\|g_t\|_2$, while Assumption I and the triangle inequality over the $K$ inner steps give
$$\|\nabla_w H(\theta^{t+1}, \theta^{t+1}) - \nabla_w H(\theta^t, \theta^{t+1})\|_2 \;\le\; F_\theta \sum_{k=0}^{K-1} \alpha \|\nabla f_t(w^{t,k})\|_2 \;\le\; \alpha F_\theta \left(\sum_{k=0}^{K-1} \rho^k\right)\|g_t\|_2 \;=\; \frac{\alpha F_\theta}{1 - \rho}(1 - \rho^K)\|g_t\|_2.$$
Summing the two bounds yields $\|g_{t+1}\|_2 \le \bigl(\rho^K + \frac{\alpha F_\theta}{1 - \rho}(1 - \rho^K)\bigr)\|g_t\|_2 = \tau_K(\alpha)\|g_t\|_2$:
- For $0 < \alpha \le \frac{2}{L + F_w}$, $\rho = 1 - \alpha F_w$, $1 - \rho = \alpha F_w$, and $\frac{\alpha F_\theta}{1 - \rho} = \eta < 1$, so $\tau_K(\alpha) < 1$.
- For $\frac{2}{L + F_w} < \alpha < \frac{2}{L + F_\theta}$, $\rho = \alpha L - 1$, $1 - \rho = 2 - \alpha L > 0$, and $\frac{\alpha F_\theta}{2 - \alpha L} < 1 \iff \alpha < \frac{2}{L + F_\theta}$, so $\tau_K(\alpha) < 1$.

Setting $s := (1 - \kappa)^K \in (0, 1)$ gives $\sigma_K^2 - \tau_K(1/L)^2 = \bigl(s(1 - \eta^2) + \eta^2\bigr) - \bigl(s + \eta(1 - s)\bigr)^2 = s(1 - s)(1 - \eta)^2 > 0$.

**(c)** Define $T_{\theta^\star}(w) := w - \alpha \nabla_w H(\theta^\star, w)$. Applying Nesterov co-coercivity to $w \mapsto H(\theta^\star, w)$ (`iterate_contraction_of_cocoercive`) gives $\|T_{\theta^\star}(w) - T_{\theta^\star}(\theta^\star)\|_2 \le \rho(\alpha)\|w - \theta^\star\|_2$. Splitting each inner step as
$$w^{t,k+1} - \theta^\star \;=\; \bigl(T_{\theta^\star}(w^{t,k}) - T_{\theta^\star}(\theta^\star)\bigr) - \alpha\bigl(\nabla_w H(\theta^t, w^{t,k}) - \nabla_w H(\theta^\star, w^{t,k})\bigr)$$
and applying Assumption I gives $\|w^{t,k+1} - \theta^\star\|_2 \le \rho(\alpha)\|w^{t,k} - \theta^\star\|_2 + \alpha F_\theta \|\theta^t - \theta^\star\|_2$. Unrolling from $k = 0$ to $K$ yields $\|\theta^{t+1} - \theta^\star\|_2 \le \tau_K(\alpha)\|\theta^t - \theta^\star\|_2$.

**(d)** Take two non-terminal states $\{s_1, s_2\}$ plus an absorbing zero-value terminal state $s_0$, with $P(s_0 \mid s_1) = 1$, $R = 0$, $D = \frac{1}{2}I_2$, and $\Phi = \operatorname{diag}(\sqrt{2L}, \sqrt{2F_w})$. If $F_\theta > 0$, set $P(s_2 \mid s_2) = 1$ and $\gamma = \eta = F_\theta / F_w \in (0, 1)$; if $F_\theta = 0$, set $P(s_0 \mid s_2) = 1$ with any $\gamma \in (0, 1)$. Then $M_w = \operatorname{diag}(L, F_w)$ and $M_\theta = \operatorname{diag}(0, F_\theta)$, and along $e_2 = (0, 1)^\top$ the residual satisfies $g_{t+1} = \tau_K(\alpha) g_t$ with equality. $\square$

### 2.3 Structural Mechanism in Linear TD: Non-Normal Similarity Cancellation

In linear TD ($A = M_w \succ 0$, $B = M_\theta$, $P_\alpha = I - \alpha A$), parameter error evolves as $e_{t+1} = M_K e_t$ with $M_K := P_\alpha^K + (I - P_\alpha^K)A^{-1}B$, while $g_t = (A - B)e_t$ evolves as $g_{t+1} = R_K g_t$ with $R_K := (A - B)M_K(A - B)^{-1}$. Even when $A$ and $B$ do not commute, the non-normal similarity cancels identically:

**Proposition 1 (Exact Linear-TD Residual Evolution Operator; `H20_09.prop1_similarity_cancellation`).** *For any invertible matrices $A$ and $A - B$ in $\mathbb{R}^{n \times n}$, any $\alpha \in \mathbb{R}$, and $P_\alpha := I - \alpha A$,*
$$R_\infty := (A - B) A^{-1} B (A - B)^{-1} \;=\; B A^{-1}, \qquad R_K := (A - B) M_K (A - B)^{-1} \;=\; P_\alpha^K + B A^{-1}(I - P_\alpha^K) \quad (\forall\, K \in \mathbb{N}).$$

*Proof.* Since $(A - B)A^{-1}B = (I - BA^{-1})B = B(I - A^{-1}B) = BA^{-1}(A - B)$, right-multiplying by $(A - B)^{-1}$ gives $R_\infty = BA^{-1}$. Writing $M_K = A^{-1}B + P_\alpha^K A^{-1}(A - B)$ and using $P_\alpha^K A = A P_\alpha^K$ (hence $P_\alpha^K A^{-1} = A^{-1} P_\alpha^K$) yields
$$R_K \;=\; (A - B)A^{-1}B(A - B)^{-1} + (A - B)P_\alpha^K A^{-1} \;=\; BA^{-1} + P_\alpha^K - BA^{-1}P_\alpha^K \;=\; P_\alpha^K + BA^{-1}(I - P_\alpha^K). \quad \square$$

### 2.4 Exact Boundaries: Step-Size Sharpness and the 3-Way Separation When $\eta \ge 1$

**Theorem 2 (Sharpness of $\alpha < \frac{2}{L + F_\theta} < \frac{2}{L}$; witness `H20_09.theorem2_stepsize_blowup_witness`).** *For $K = 1$, $\alpha < \frac{2}{L + F_\theta}$ is necessary and sufficient for strict monotonic Euclidean residual contraction (and convergence), while $\alpha \le \frac{2}{L + F_\theta}$ is necessary and sufficient for non-strict monotonicity $\|g_{t+1}\|_2 \le \|g_t\|_2$, across valid finite linear MRPs with $0 < F_\theta < F_w \le L$. For every $\alpha \in (\frac{2}{L + F_\theta}, \frac{2}{L})$, standard TD violates residual monotonicity and diverges.*

*Exact Rational Witness & General Construction.* For $(F_w, L, F_\theta) = (1, 1, \frac{1}{2})$, take the 2-state on-policy MRP $P = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, $D = \frac{1}{2}I_2$, $R = 0$, $\gamma = \frac{1}{2}$, and $\Phi = \begin{pmatrix} 1 \\ -1 \end{pmatrix}$. Then $M_w = 1$, $M_\theta = -\frac{1}{2}$, and $\frac{2}{L + F_\theta} = \frac{4}{3} < 2 = \frac{2}{L}$. At $\alpha = \frac{4}{3}$, $R_1 = -1$ gives non-strict monotonicity without convergence; at $\alpha = \frac{3}{2} \in (\frac{4}{3}, 2)$, $R_1 = -\frac{5}{4}$, so $|g_1| = \frac{5}{4}|g_0| > |g_0|$ and TD diverges geometrically. For arbitrary $0 < F_\theta < F_w \le L$, taking 3 non-terminal states $\{s_1, s_2, s_3\}$ (plus absorbing $s_0$) with $P(s_2 \mid s_1) = P(s_1 \mid s_2) = P(s_0 \mid s_3) = 1$, $D = \frac{1}{3}I_3$, $\gamma = F_\theta/L \in (0, 1)$, and $\Phi = \begin{pmatrix} \sqrt{3L/2} & 0 \\ -\sqrt{3L/2} & 0 \\ 0 & \sqrt{3F_w} \end{pmatrix}$ yields $M_w = \operatorname{diag}(L, F_w)$, $M_\theta = \operatorname{diag}(-F_\theta, 0)$, and $R_1 e_1 = (1 - \alpha(L + F_\theta))e_1$, which expands for every $\alpha > \frac{2}{L + F_\theta}$. $\square$

**Theorem 3 (Exact 3-Way Separation in Convergent Linear TD When $\eta > 1$; witnesses `H20_09.theorem3b_onpolicy_k2_kinf_mspbe_witness`, `theorem3c_offpolicy_tabular_witness`).** *Consider linear TD with $A = M_w \succ 0$, $B = M_\theta$, $F_w = \lambda_{\min}(A)$, $L = \lambda_{\max}(A)$, and $\eta = \|B\|_2/F_w$.*

*(a) **On-Policy / Whitened-Contractive $K = 1$ Remains Euclidean-Monotone Even When $\eta \gg 1$:** Whenever $\beta := \|A^{-1/2} B A^{-1/2}\|_2 < 1$ (in particular, for every on-policy MRP $D = D_\pi$ with $\beta \le \gamma < 1$), $K = 1$ TD with any $\alpha \in (0, \frac{2}{L(1 + \beta)})$ satisfies*
$$\|R_1\|_2 \;\le\; \sqrt{1 - \alpha F_w\,c(\alpha, \beta)} \;<\; 1, \qquad c(\alpha, \beta) := \begin{cases} (1 - \beta)\bigl(2 - \alpha L(1 - \beta)\bigr), & 0 < \alpha \le 1/L, \\ (1 + \beta)\bigl(2 - \alpha L(1 + \beta)\bigr), & 1/L \le \alpha < \frac{2}{L(1 + \beta)}. \end{cases}$$
*At $\alpha = 1/L$, $\|R_1\|_2 \le \sqrt{1 - \kappa(1 - \beta^2)} < 1$.*

*(b) **On-Policy $K \ge 2$ and $K = \infty$ Fail Euclidean Monotonicity, Revealing Euclidean–MSPBE Norm Duality:** When $\eta > 1$, even in an irreducible reversible on-policy MRP ($D = D_\pi$, $M_\theta = M_\theta^\top$), Euclidean residual monotonicity fails for $K = 2$ and $K = \infty$ at $\alpha = 1/L$. Moreover, comparing $\|g\|_2$ against the GTD2/TDC MSPBE norm $\|g\|_{M_w^{-1}} = \|\Pi_D(T\Phi\theta - \Phi\theta)\|_D$:*
- *For $K = \infty$ (FVI), $\|g_{t+1}\|_{M_w^{-1}} \le \gamma \|g_t\|_{M_w^{-1}}$ always holds on-policy, whereas $\|g_{t+1}\|_2 / \|g_t\|_2$ can be arbitrarily large.*
- *For $K = 1$ ($\alpha = 1/L$), $\|g_{t+1}\|_2 < \|g_t\|_2$ always holds on-policy (by (a)), whereas $\|g_{t+1}\|_{M_w^{-1}} > \|g_t\|_{M_w^{-1}}$ can occur.*

*(c) **Convergent Off-Policy Tabular TD Fails Euclidean Monotonicity Even at $K = 1$, $\alpha = 1/L$:** There exist 2-state tabular MRPs where both FVI ($\rho(M_w^{-1}M_\theta) < 1$) and $K = 1$ TD ($\rho(R_1) < 1$) converge globally, yet $\|R_1\|_2 > 1$ strictly.*

*Proof.*
**(a)** Let $u := A^{1/2}v$ and $C := A^{-1/2}BA^{-1/2}$ ($\|C\|_2 \le \beta$). Since $v^\top(A - B)v = \langle u, (I - C)u\rangle$ and $\|(A - B)v\|_2^2 \le L\|(I - C)u\|_2^2$,
$$\|R_1 v\|_2^2 \;\le\; \|v\|_2^2 - \alpha\Bigl(2\langle u, (I - C)u\rangle - \alpha L\|(I - C)u\|_2^2\Bigr).$$
For $\|u\|_2 = 1$, $t := \|Cu\|_2 \in [0, \beta]$, and $\langle u, Cu\rangle = t\cos\theta$, we have $2\langle u, u - Cu\rangle - \alpha L\|u - Cu\|_2^2 = (2 - \alpha L) + 2(\alpha L - 1)t\cos\theta - \alpha L t^2$. Minimizing over $\cos\theta \in [-1, 1]$ and then $t \in [0, \beta]$ yields $c(\alpha, \beta) > 0$ in both regimes ($\cos\theta = 1$ when $\alpha L \le 1$; $\cos\theta = -1$ when $1 < \alpha L < \frac{2}{1 + \beta}$). Using $\|u\|_2^2 = v^\top A v \ge F_w\|v\|_2^2$ gives $\|R_1 v\|_2^2 \le (1 - \alpha F_w c(\alpha, \beta))\|v\|_2^2$.

**(b) Exact Rational Witnesses (Lean-checked).**
- *2-state reversible on-policy MRP:* $P = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, $D = \frac{1}{2}I_2$, $R = 0$, $\gamma = \frac{9}{10}$, $\Phi = \operatorname{diag}(1, 10)$. Here $M_w = \operatorname{diag}(\frac{1}{2}, 50)$, $M_\theta = \begin{pmatrix} 0 & 9/2 \\ 9/2 & 0 \end{pmatrix}$, $\alpha = \frac{1}{50}$, $\eta = 9 > 1$, $\eta_{\mathrm{wh}} = \frac{9}{10} < 1$. Then $R_2 = \begin{pmatrix} 9801/10000 & 9/100 \\ 1791/10000 & 0 \end{pmatrix}$ gives $\|R_2 (10, 1)^\top\|_2^2 / \|(10, 1)^\top\|_2^2 = \frac{50{,}519{,}781}{50{,}500{,}000} > 1$; and $R_\infty = \begin{pmatrix} 0 & 9/100 \\ 9 & 0 \end{pmatrix}$ gives $\|R_\infty (1, 0)^\top\|_2^2 / \|(1, 0)^\top\|_2^2 = 81$ ($9\times$ Euclidean blowup), while $\|R_\infty g\|_{M_w^{-1}}^2 = (\frac{9}{10})^2\|g\|_{M_w^{-1}}^2$ for every $g \in \mathbb{R}^2$.
- *3-state cyclic on-policy MRP ($K = 1$ MSPBE failure):* $P = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ 1 & 0 & 0 \end{pmatrix}$, $D = \frac{1}{3}I_3$, $R = 0$, $\gamma = \frac{9}{10}$, $\Phi = \begin{pmatrix} 1 & 5 \\ -1 & 5 \\ 0 & -10 \end{pmatrix}$. Here $M_w = \operatorname{diag}(\frac{2}{3}, 50)$, $\alpha = \frac{1}{50}$, $M_\theta = \begin{pmatrix} -3/10 & 9/2 \\ -9/2 & -45/2 \end{pmatrix}$, $\|R_1\|_2 < 1$ by (a), yet at $g_0 = (1, 1)^\top$, $\|R_1 g_0\|_{M_w^{-1}}^2 / \|g_0\|_{M_w^{-1}}^2 = \frac{161{,}749}{142{,}500} > 1$.

**(c) Exact Rational Off-Policy Tabular Witness (Lean-checked).** Take $P = \begin{pmatrix} 0 & 1 \\ 0 & 1 \end{pmatrix}$, $R = 0$, $\gamma = \frac{4}{5}$, $\Phi = I_2$, $D = \operatorname{diag}(\frac{9}{10}, \frac{1}{10})$, and $\alpha = \frac{10}{9} = 1/L$. Then $M_w = \operatorname{diag}(\frac{9}{10}, \frac{1}{10})$, $M_\theta = \begin{pmatrix} 0 & 18/25 \\ 0 & 2/25 \end{pmatrix}$, $M_w^{-1}M_\theta = \begin{pmatrix} 0 & 4/5 \\ 0 & 4/5 \end{pmatrix}$ ($\rho = \frac{4}{5} < 1$), and $R_1 = \begin{pmatrix} 0 & 4/5 \\ 0 & 44/45 \end{pmatrix}$ ($\rho = \frac{44}{45} < 1$). Yet at $\theta^0 = (40, 50)^\top$, $g_0 = (0, 1)^\top$ and $g_1 = (\frac{4}{5}, \frac{44}{45})^\top$, giving $\|g_1\|_2^2 / \|g_0\|_2^2 = \frac{3232}{2025} > 1$. $\square$

---

## 3. Complete Resolution of Open Question II: Multi-Dimensional $(\Phi, D)$ Characterizations

Open Question II (Asadi et al., Section 8, p. 10) asks for both directions in multi-dimensional linear TD: (II-B) given $(P, \gamma, \Phi)$, characterize convergent off-policy sampling distributions $d \in \Delta_+(\mathcal{S})$ and give a systematic method to identify them; (II-A) given $(P, \gamma, D)$, characterize multi-dimensional representations $\Phi \in \mathbb{R}^{n \times d}$ yielding convergent updates, and determine how the 1D row-wise rule generalizes to $d \ge 2$.

### 3.1 Whitening Optimality and Subspace Invariance

**Theorem 4 (Optimal Feature Reparameterization & Whitening Equivalence).** *For any full-column-rank $\Phi \in \mathbb{R}^{n \times d}$ and any $D \succ 0$, define the whitened force ratio*
$$\eta_{\mathrm{wh}}(\Phi, D) \;:=\; \|M_w^{-1/2} M_\theta M_w^{-1/2}\|_2 \;=\; \|\Pi_D(\gamma P)\Pi_D\|_D.$$
*Then:*
1. *$\eta_{\mathrm{wh}}(\Phi, D)$ is invariant under every invertible basis change $\Phi \mapsto \Phi T$ ($T \in \mathrm{GL}(d)$).*
2. *The exact infimum of Asadi et al.'s force ratio over all bases of $\operatorname{col}(\Phi)$ is*
   $$\inf_{T \in \mathrm{GL}(d)} \eta(\Phi T, D) \;=\; \eta_{\mathrm{wh}}(\Phi, D),$$
   *attained in particular by every $D$-orthonormal (or uniformly scaled $D$-orthogonal) basis $\tilde\Phi = \sqrt{c}\,\Phi M_w^{-1/2} Q$ ($c > 0$, $Q \in O(d)$), for which $\tilde\Phi^\top D \tilde\Phi = c I_d$, $\kappa = 1$, and $\eta(\tilde\Phi, D) = \eta_{\mathrm{wh}}(\Phi, D)$. (Non-uniformly-scaled bases can also attain the infimum, e.g., when $M_\theta$ acts solely on the minimum-eigenvalue subspace of $M_w$ or when $M_\theta = 0$.)*
3. *With Gram condition number $\kappa_G(\Phi, D) := \lambda_{\max}(M_w)/\lambda_{\min}(M_w) = \kappa^{-1}$,*
   $$\eta_{\mathrm{wh}}(\Phi, D) \;\le\; \eta(\Phi, D) \;\le\; \kappa_G(\Phi, D)\,\eta_{\mathrm{wh}}(\Phi, D),$$
   *and both bounds are tight. Thus $\operatorname{col}(\Phi)$ admits a basis with $\eta < 1$ if and only if $\eta_{\mathrm{wh}}(\Phi, D) < 1$.*

*Proof.* For $T \in \mathrm{GL}(d)$, set $M_w^T := T^\top M_w T$, $M_\theta^T := T^\top M_\theta T$, and $S := (M_w^T)^{1/2} T^{-1} M_w^{-1/2}$. Then $S^\top S = I_d$, so $S \in O(d)$ and $(M_w^T)^{-1/2} M_\theta^T (M_w^T)^{-1/2} = S(M_w^{-1/2}M_\theta M_w^{-1/2})S^\top$, proving (1). Moreover, $\eta_{\mathrm{wh}}(\Phi, D) \le \|(M_w^T)^{-1/2}\|_2^2 \|M_\theta^T\|_2 = \eta(\Phi T, D)$ with equality whenever $M_w^T = c I_d$, proving (2). For (3), $\|M_\theta\|_2 = \|M_w^{1/2}(M_w^{-1/2}M_\theta M_w^{-1/2})M_w^{1/2}\|_2 \le \lambda_{\max}(M_w)\eta_{\mathrm{wh}}(\Phi, D)$, and dividing by $\lambda_{\min}(M_w)$ gives the upper bound. For $v = \Phi x$ with $\|v\|_D = \|M_w^{1/2}x\|_2 = 1$, $\|\Pi_D(\gamma P)v\|_D = \|(M_w^{-1/2}M_\theta M_w^{-1/2})(M_w^{1/2}x)\|_2$, establishing $\eta_{\mathrm{wh}}(\Phi, D) = \|\Pi_D(\gamma P)\Pi_D\|_D$. $\square$

### 3.2 Half II-B: Spectrahedral Convexity, Non-Convex $\mathcal{D}_{\mathrm{spec}}(\Phi)$, and Universal Emphatic Distributions

Fix $(P, \gamma)$ and full-column-rank $\Phi \in \mathbb{R}^{n \times d}$. Both $M_w(d) = \sum_s d(s)\phi(s)\phi(s)^\top$ and $M_\theta(d) = \gamma\sum_s d(s)\phi(s)\bar\phi_+(s)^\top$ (where $\bar\phi_+(s) := (P\Phi)_s^\top$) are linear in $d \in \Delta_+(\mathcal{S})$. Define:
$$\begin{aligned}
\mathcal{D}_{\mathrm{force}}(\Phi) &:= \{d \in \Delta_+(\mathcal{S}) : \eta(\Phi, \operatorname{diag}(d)) < 1\}, \\
\mathcal{D}_{\mathrm{wh}}(\Phi) &:= \{d \in \Delta_+(\mathcal{S}) : \eta_{\mathrm{wh}}(\Phi, \operatorname{diag}(d)) < 1\}, \\
\mathcal{D}_{\mathrm{sym}}(\Phi) &:= \bigl\{d \in \Delta_+(\mathcal{S}) : M_w(d) - \tfrac{1}{2}\bigl(M_\theta(d) + M_\theta(d)^\top\bigr) \succ 0\bigr\}, \\
\mathcal{D}_{\mathrm{spec}}(\Phi) &:= \{d \in \Delta_+(\mathcal{S}) : \rho(M_w(d)^{-1} M_\theta(d)) < 1\}.
\end{aligned}$$

**Theorem 5 (Exact Geometry & Systematic SDP Identification of Convergent Off-Policy Distributions; `H20_09.theorem5c_numerical_radius_vs_opnorm_witness`, `theorem5c_excessive_polytope`, `theorem5d_dspec_nonconvex_witness`).**

*(a) **Strict Hierarchy:** $\mathcal{D}_{\mathrm{force}}(\Phi) \subseteq \mathcal{D}_{\mathrm{wh}}(\Phi) \subseteq \mathcal{D}_{\mathrm{sym}}(\Phi) \cap \mathcal{D}_{\mathrm{spec}}(\Phi)$, and every inclusion can be strict.*

*(b) **Convexity & Polynomial-Time SDP Characterization:** The first three regions are convex and admit explicit Linear Matrix Inequality (LMI) representations in $d$:*
1. *$\mathcal{D}_{\mathrm{force}}(\Phi)$ is a convex spectrahedral shadow: $d \in \mathcal{D}_{\mathrm{force}}(\Phi)$ iff there exists $t > 0$ such that $M_w(d) - t I_d \succ 0$ and $\begin{pmatrix} t I_d & M_\theta(d) \\ M_\theta(d)^\top & t I_d \end{pmatrix} \succ 0$.*
2. *$\mathcal{D}_{\mathrm{wh}}(\Phi)$ is an exact convex spectrahedron:* $d \in \mathcal{D}_{\mathrm{wh}}(\Phi) \iff \begin{pmatrix} M_w(d) & M_\theta(d)^\top \\ M_\theta(d) & M_w(d) \end{pmatrix} \succ 0$.
3. *$\mathcal{D}_{\mathrm{sym}}(\Phi)$ is an exact convex spectrahedron:* $M_w(d) - \frac{1}{2}(M_\theta(d) + M_\theta(d)^\top) \succ 0$.

*(c) **Universal ($\Phi$-Agnostic) Convergent Distributions ($d = 1$ vs. $d \ge 2$ Split) & $\gamma^2$-Excessive Emphatic Polytope:***
1. *For every fixed $d \in \{2, \dots, n\}$ (and across all $1 \le d \le n$),*
   $$\bigcap_{\Phi \in \mathbb{R}^{n \times d},\,\operatorname{rank}(\Phi) = d} \mathcal{D}_{\mathrm{wh}}(\Phi) \;=\; \bigl\{d \in \Delta_+(\mathcal{S}) : \|\gamma P\|_D < 1\bigr\} \;=\; \left\{d \in \Delta_+(\mathcal{S}) : \begin{pmatrix} D & \gamma P^\top D \\ \gamma D P & D \end{pmatrix} \succ 0\right\}.$$
2. *For $d = 1$, the universal set is strictly larger in general and equals the real numerical-radius spectrahedron*
   $$\bigcap_{\Phi \in \mathbb{R}^{n \times 1} \setminus \{0\}} \mathcal{D}_{\mathrm{wh}}(\Phi) \;=\; \bigl\{d \in \Delta_+(\mathcal{S}) : w_{\mathbb{R}}(\gamma D^{1/2} P D^{-1/2}) < 1\bigr\} \;=\; \left\{d \in \Delta_+(\mathcal{S}) : D \pm \tfrac{\gamma}{2}(D P + P^\top D) \succ 0\right\},$$
   *where $w_{\mathbb{R}}(T) := \max_{\|u\|_2=1,\, u \in \mathbb{R}^n} |u^\top T u| = \|\frac{1}{2}(T + T^\top)\|_2 \le \|T\|_2$.*
3. *The operator-norm spectrahedron $\{d \in \Delta_+(\mathcal{S}) : \|\gamma P\|_D < 1\}$ contains the explicit open polytope of $\gamma^2$-excessive (emphatic occupancy) measures*
   $$\mathcal{D}_{\mathrm{univ}}(P, \gamma) \;:=\; \bigl\{d \in \Delta_+(\mathcal{S}) : d^\top (\gamma^2 P) < d^\top\bigr\} \;=\; \left\{\frac{(I - \gamma^2 P^\top)^{-1}\mu}{\mathbf{1}^\top (I - \gamma^2 P^\top)^{-1}\mu} \;:\; \mu \in \Delta_+(\mathcal{S})\right\}.$$

*(d) **Non-Convexity of $\mathcal{D}_{\mathrm{spec}}(\Phi)$:** In sharp contrast to (b), $\mathcal{D}_{\mathrm{spec}}(\Phi)$ is non-convex in general.*

*Proof.*
**(a)** The inclusions follow from Theorem 4(3) and $\rho(M_w^{-1}M_\theta) = \rho(C) \le \|C\|_2$ together with $x^\top M_\theta x = y^\top C y < \|y\|_2^2 = x^\top M_w x$ ($C = M_w^{-1/2}M_\theta M_w^{-1/2}$, $y = M_w^{1/2}x$). Strictness of $\mathcal{D}_{\mathrm{force}} \subsetneq \mathcal{D}_{\mathrm{wh}}$ follows from Witness 3(b) ($\eta_{\mathrm{wh}} = \frac{9}{10} < 1$, $\eta = 9$); strictness of $\mathcal{D}_{\mathrm{wh}} \subsetneq \mathcal{D}_{\mathrm{sym}} \cap \mathcal{D}_{\mathrm{spec}}$ is witnessed by $P = \begin{pmatrix} 0 & 1 \\ 0 & 1 \end{pmatrix}$, $\Phi = I_2$, $\gamma = \frac{1}{2}$, $d = (\frac{4}{5}, \frac{1}{5})$ ($\det(M_w - \frac{1}{2}(M_\theta + M_\theta^\top)) = \frac{1}{25} > 0$, $\rho = \frac{1}{2} < 1$, yet $\eta_{\mathrm{wh}}^2 = \frac{5}{4} > 1$).

**(b)** Immediate by Schur complement on $t^2 I_d - M_\theta M_\theta^\top \succ 0$ and $M_w - M_\theta M_w^{-1} M_\theta^\top \succ 0$; affinity of the LMIs in $(d, t)$ or $d$ yields convexity.

**(c)** Set $T := \gamma D^{1/2} P D^{-1/2}$, so $\|T\|_2 = \|\gamma P\|_D$.
1. For fixed $d \in \{2, \dots, n\}$, $\|T\|_2 < 1 \implies \eta_{\mathrm{wh}}(\Phi, D) = \|\Pi_D(\gamma P)\Pi_D\|_D \le \|T\|_2 < 1$. Conversely, let $(u_1, v_1)$ be a top unit singular vector pair of $T$ ($T v_1 = \sigma_1 u_1$, $\sigma_1 = \|T\|_2$). Since $\dim(\operatorname{span}\{u_1, v_1\}) \le 2 \le d \le n$, choose any $d$-dimensional subspace $\mathcal{U} \supseteq \operatorname{span}\{u_1, v_1\}$ with orthonormal basis $U \in \mathbb{R}^{n \times d}$ and set $\Phi := D^{-1/2}U$. Then $\eta_{\mathrm{wh}}(\Phi, D) = \|U^\top T U\|_2 \ge \|P_{\mathcal{U}} T v_1\|_2 = \sigma_1 = \|\gamma P\|_D$.
2. For $d = 1$, writing $u := D^{1/2}\Phi / \|D^{1/2}\Phi\|_2$ gives $\sup_{\Phi \neq 0}\eta_{\mathrm{wh}}(\Phi, D) = \max_{\|u\|_2=1}|u^\top T u| = w_{\mathbb{R}}(T)$, which is $< 1$ iff $-I_n \prec \frac{1}{2}(T + T^\top) \prec I_n$, equivalently $D \pm \frac{\gamma}{2}(DP + P^\top D) \succ 0$. Strict separation from $d \ge 2$ is Lean-checked for $P = \begin{pmatrix} 0 & 1 \\ 0 & 1 \end{pmatrix}$, $\gamma = \frac{1}{2}$, $d = (\frac{4}{5}, \frac{1}{5})$: $T = \begin{pmatrix} 0 & 1 \\ 0 & 1/2 \end{pmatrix}$ has $\|\gamma P\|_D = \frac{\sqrt{5}}{2} > 1$ while $w_{\mathbb{R}}(T) = \frac{1 + \sqrt{5}}{4} < 1$.
3. By Cauchy–Schwarz / Jensen's inequality (Lean-checked in `H20_09.theorem5c_excessive_polytope`), for every nonzero $v \in \mathbb{R}^n$,
   $$\|\gamma P v\|_D^2 \;=\; \gamma^2 \sum_s d(s)\Bigl(\sum_{s'} P(s' \mid s) v(s')\Bigr)^2 \;\le\; \sum_{s'} \Bigl(\gamma^2 \sum_s d(s) P(s' \mid s)\Bigr) v(s')^2 \;<\; \sum_{s'} d(s') v(s')^2 \;=\; \|v\|_D^2.$$
   Since $\rho(\gamma^2 P) \le \gamma^2 < 1$, $(I - \gamma^2 P^\top)^{-1} = \sum_{k=0}^\infty \gamma^{2k}(P^\top)^k$ is entrywise nonnegative with positive diagonal, so $\mu \mapsto \frac{(I - \gamma^2 P^\top)^{-1}\mu}{\mathbf{1}^\top(I - \gamma^2 P^\top)^{-1}\mu}$ is a bijection from $\Delta_+(\mathcal{S})$ onto $\mathcal{D}_{\mathrm{univ}}(P, \gamma)$.

**(d) Exact Rational Non-Convexity Witness (Lean-checked).** Take $P = \begin{pmatrix} 0 & 1/2 & 1/2 \\ 0 & 0 & 1 \\ 1 & 0 & 0 \end{pmatrix}$, $\gamma = \frac{9}{10}$, $\Phi = \begin{pmatrix} -2 & 1 \\ 2 & -2 \\ 1 & -2 \end{pmatrix}$, $d_1 = (\frac{4}{5}, \frac{1}{10}, \frac{1}{10})$, $d_2 = (\frac{1}{10}, \frac{4}{5}, \frac{1}{10})$, and $d_m = \frac{1}{2}(d_1 + d_2) = (\frac{9}{20}, \frac{9}{20}, \frac{1}{10})$. For $M(d) := M_w(d)^{-1}M_\theta(d)$, the $2 \times 2$ Schur–Cohn criterion ($|\det M| < 1$ and $|\operatorname{tr} M| < 1 + \det M \implies$ all complex eigenvalues have modulus $< 1$, proved in `schur_cohn_2x2_roots_lt_one`) certifies:
- $d_1$: $\operatorname{tr} = \frac{11}{30}$, $\det = -\frac{21}{40}$ ($|\det| < 1$, $|\operatorname{tr}| < \frac{19}{40} = 1 + \det$, convergent, $\rho \approx 0.9307 < 1$);
- $d_2$: $\operatorname{tr} = \frac{837}{730}$, $\det = \frac{3969}{14600}$ ($|\det| < 1$, $|\operatorname{tr}| < \frac{18569}{14600} = 1 + \det$, convergent, $\rho \approx 0.8116 < 1$);
- $d_m$: $\operatorname{tr} = \frac{333}{310}$, $\det = -\frac{1701}{6200}$ ($M(d_m)$ has exact real eigenvalue $\lambda = \frac{333/310 + \sqrt{216351/96100}}{2} \approx 1.2873 > 1$, divergent). $\square$

### 3.3 Half II-A: Multi-Dimensional Representations $\Phi$ and Exact $d \ge 2$ Rigidity

**Theorem 6 (Spectral Subspace Construction & Distribution-Agnostic Rigidity in $d \ge 2$).**

*(a) **Fixed $(P, \gamma, D)$ — Exact Subspace Dimension & SVD Construction:** Let $G(P, \gamma, D) := D - \gamma^2 P^\top D P$, and let $n_+(P, \gamma, D)$ be its number of strictly positive eigenvalues (equivalently $\#\{\sigma_i(\gamma D^{1/2} P D^{-1/2}) < 1\}$).*
1. *A $d$-dimensional subspace $\mathcal{V} \subseteq \mathbb{R}^n$ satisfies $\|\gamma P v\|_D < \|v\|_D$ for all $v \in \mathcal{V} \setminus \{0\}$ iff $\Phi^\top G(P, \gamma, D)\Phi \succ 0$ for any basis $\Phi$ of $\mathcal{V}$; such a subspace exists iff $d \le n_+(P, \gamma, D)$.*
2. *Let $\gamma D^{1/2} P D^{-1/2} = U\Sigma V^\top$ be an SVD and let $V_+ \in \mathbb{R}^{n \times n_+}$ collect the right singular vectors with $\sigma_i < 1$. For any $d \le n_+(P, \gamma, D)$ and any $C \in \mathbb{R}^{n_+ \times d}$ with $C^\top C = I_d$, $\Phi := D^{-1/2} V_+ C$ is $D$-orthonormal ($M_w = I_d$) and achieves $\eta(\Phi, D) = \eta_{\mathrm{wh}}(\Phi, D) \le \max_{\sigma_i < 1}\sigma_i < 1$, even when $\|\gamma P\|_D \gg 1$ globally.*

*(b) **Distribution-Agnostic Multi-Dimensional Representations ($d \ge 2$ Rigidity):** Let $\Phi \in \mathbb{R}^{n \times d}$ have full column rank, $\bar\phi_+(s) := (P\Phi)_s^\top \in \mathbb{R}^d$, and $\mathcal{S}_+ := \{s \in \mathcal{S} : \phi(s) \neq 0\}$.*
1. *$\sup_{D \succ 0}\eta_{\mathrm{wh}}(\Phi, D) < 1$ holds iff for every $s \in \mathcal{S}_+$, $\bar\phi_+(s) = c_s\phi(s)$ with $\gamma|c_s| < 1$ (equivalently $P\Phi = \operatorname{diag}(c)\Phi$ with $\gamma\|c\|_\infty < 1$ when all rows $\phi(s) \neq 0$). Pointwise $\eta_{\mathrm{wh}}(\Phi, D) < 1\ \forall D \succ 0$ likewise requires collinearity $\bar\phi_+(s) = c_s\phi(s)$ with $\gamma|c_s| \le 1$ on $\mathcal{S}_+$.*
2. *Pointwise Hurwitz–Lyapunov stability $M_w(D) - \frac{1}{2}(M_\theta(D) + M_\theta(D)^\top) \succ 0$ holds for every $D \succ 0$ iff $\bar\phi_+(s) = c_s\phi(s)$ with $\gamma c_s \le 1$ on $\mathcal{S}_+$ and $\{\phi(s) : s \in \mathcal{S}_+,\ \gamma c_s < 1\}$ spans $\mathbb{R}^d$; uniform $M_w$-relative stability ($\exists\delta > 0$, $M_w - \frac{1}{2}(M_\theta + M_\theta^\top) \succeq \delta M_w\ \forall D \succ 0$) holds iff $\bar\phi_+(s) = c_s\phi(s)$ with $\gamma c_s < 1$ on $\mathcal{S}_+$.*
3. *(Impossibility of unwhitened distribution-agnostic force dominance in $d \ge 2$) For $d \ge 2$, $\eta(\Phi, D) < 1$ holds for every $D \succ 0$ iff $\phi(s) = 0$ or $\bar\phi_+(s) = 0$ for every $s \in \mathcal{S}$ (i.e., $M_\theta(D) \equiv 0$ identically).*

*Proof.*
**(a)** $\|v\|_D^2 - \|\gamma P v\|_D^2 = x^\top \Phi^\top G(P, \gamma, D)\Phi x$, and $D^{-1/2}G(P, \gamma, D)D^{-1/2} = I_n - T^\top T$ ($T = \gamma D^{1/2}PD^{-1/2}$). By Sylvester's law of inertia and Courant–Fischer, the maximum positive-definite subspace dimension is $n_+(P, \gamma, D) = \#\{\sigma_i(T) < 1\}$. For $\Phi = D^{-1/2}V_+ C$, $M_w = I_d$ and $\|\Pi_D(\gamma P)\Phi x\|_D \le \|T(V_+ C x)\|_2 \le (\max_{\sigma_i < 1}\sigma_i)\|x\|_2$.

**(b)** Sufficiency in (1) and (2) is immediate since $M_\theta(d) = \sum_{s \in \mathcal{S}_+} d(s)(\gamma c_s)\phi(s)\phi(s)^\top$ is symmetric. For necessity, if $\bar\phi_+(s_0) \notin \operatorname{span}\{\phi(s_0)\}$ at some $s_0 \in \mathcal{S}_+$, set $a := \phi(s_0)$, $b := \gamma\bar\phi_+(s_0)$, pick $u$ with $a^\top u = 0$ and $b^\top u > 0$, and concentrate $d_\varepsilon$ with mass $1 - \varepsilon$ on $s_0$ and $\frac{\varepsilon}{n-1}$ elsewhere. Then $u^\top M_w(d_\varepsilon) u = \Theta(\varepsilon)$, so the Rayleigh quotient with $(a, u)$ gives $\eta_{\mathrm{wh}}(\Phi, D_\varepsilon) = \Theta(\varepsilon^{-1/2}) \to +\infty$, violating (1). For (2), $z := t a + u$ gives $z^\top(M_w(d_\varepsilon) - \frac{1}{2}(M_\theta(d_\varepsilon) + M_\theta(d_\varepsilon)^\top))z = (1 - \varepsilon)\|a\|_2^2[t^2(\|a\|_2^2 - a^\top b) - t(b^\top u)] + O(\varepsilon)$, strictly negative for small $t, \varepsilon > 0$. Once collinearity holds, concentrating $d_\varepsilon$ on $s_0$ yields the scalar bounds on $\gamma c_{s_0}$ and spanning condition. For (3), if $d \ge 2$ and $\phi(s_0) \neq 0$, $\bar\phi_+(s_0) \neq 0$, then $\|M_\theta(d_\varepsilon)\|_2 \to \gamma\|\phi(s_0)\|_2\|\bar\phi_+(s_0)\|_2 > 0$ while $\operatorname{rank}(\phi(s_0)\phi(s_0)^\top) = 1 < d$ forces $\lambda_{\min}(M_w(d_\varepsilon)) = O(\varepsilon)$, so $\eta(\Phi, D_\varepsilon) = \Theta(\varepsilon^{-1}) \to +\infty$. $\square$

---

## 4. Complete Resolution of Open Question IV: Relaxing Strong Convexity to Non-Convex $\mu$-PL

Open Question IV asks whether $F_w$-strong convexity can be replaced by a non-convex condition such as the Polyak–Łojasiewicz (PL) inequality (which holds for overparameterized neural TD objectives $H(\theta, w) = \frac{1}{2}\|v(w) - T v(\theta)\|_D^2$ wherever $\sigma_{\min}(J_v(w)^\top D^{1/2}) \ge \sqrt{\mu} > 0$):

- **Assumption II-PL ($\mu$-PL optimization force):** There exists $\mu > 0$ such that for every fixed $\theta \in \mathbb{R}^d$, $H^*(\theta) := \inf_{w \in \mathbb{R}^d} H(\theta, w) > -\infty$ is attained on a nonempty (possibly non-singleton) set $\mathcal{W}^*(\theta) := \arg\min_w H(\theta, w)$, and
  $$\frac{1}{2}\|\nabla_w H(\theta, w)\|_2^2 \;\ge\; \mu\bigl(H(\theta, w) - H^*(\theta)\bigr) \qquad \forall\,w \in \mathbb{R}^d.$$

Set $\eta_{\mathrm{PL}} := F_\theta / \mu$ and (under Assumption III) $\kappa := \mu / L \in (0, 1]$.

**Theorem 7 (Non-Convex $\mu$-PL Convergence, Target-Network Stabilization, & $K = 1$ Contrast).** *Suppose $H : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$ satisfies Assumptions I ($F_\theta$-Lipschitz in $\theta$) and II-PL ($\mu$-PL in $w$) with $\eta_{\mathrm{PL}} := F_\theta / \mu < 1$.*

*(a) **Exact Nearest-Minimizer or Gradient-Flow Updates ($K = \infty$):** If $\theta^{t+1}$ is chosen either as a nearest minimizer $\theta^{t+1} \in \operatorname{Proj}_{\mathcal{W}^*(\theta^t)}(\theta^t)$ (assuming $w \mapsto H(\theta^t, w)$ is $C^1$ with locally Lipschitz gradient) or as the limit $\theta^{t+1} = \lim_{s \to \infty} w^t(s)$ of continuous gradient flow $\dot w^t(s) = -\nabla_w H(\theta^t, w^t(s))$ from $w^t(0) = \theta^t$, then for every $t \in \mathbb{N}$,*
$$\|\nabla_w H(\theta^{t+1}, \theta^{t+1})\|_2 \;\le\; \eta_{\mathrm{PL}}\,\|\nabla_w H(\theta^t, \theta^t)\|_2, \qquad \|\theta^{t+1} - \theta^t\|_2 \;\le\; \frac{1}{\mu}\|\nabla_w H(\theta^t, \theta^t)\|_2,$$
*and $\{\theta^t\}$ converges geometrically at rate $\eta_{\mathrm{PL}}$ to a TD fixed point $\theta^\star$ with $\nabla_w H(\theta^\star, \theta^\star) = 0$.*

*(b) **Target-Network Stabilization for Finite-$K$ Algorithm 2 (Under Assumption III, $L$-Smoothness):** Choose any step size $\alpha \in \bigl(0, \min\bigl(\frac{1}{L},\, \frac{2(1 - \eta_{\mathrm{PL}})}{L}\bigr)\bigr]$ and define*
$$q_\alpha \;:=\; \sqrt{1 - \alpha\mu(2 - \alpha L)} \;\in\; [0, 1), \qquad C(\alpha) \;:=\; \frac{1 + q_\alpha}{2 - \alpha L}.$$
*Then $C(\alpha)\eta_{\mathrm{PL}} < 1$ strictly, and for every target-network update period $K \ge 1$ satisfying $K \ge 1$ if $q_\alpha = 0$ (i.e., $\kappa = 1, \alpha = 1/L$) or $K > \frac{\ln(\kappa(1 - C(\alpha)\eta_{\mathrm{PL}})^2)}{\ln(q_\alpha^2)}$ if $q_\alpha \in (0, 1)$, Algorithm 2 achieves strict monotonic Euclidean residual contraction (whenever $\nabla_w H(\theta^t, \theta^t) \neq 0$) and geometric convergence to a TD fixed point $\theta^\star$:*
$$\|\nabla_w H(\theta^{t+1}, \theta^{t+1})\|_2 \;\le\; \rho_{\mathrm{PL}}(K, \alpha)\,\|\nabla_w H(\theta^t, \theta^t)\|_2, \qquad \rho_{\mathrm{PL}}(K, \alpha) \;:=\; \frac{q_\alpha^K}{\sqrt{\kappa}} + C(\alpha)\,\eta_{\mathrm{PL}} \;<\; 1,$$
*with $\|\theta^t - \theta^\star\|_2 \le \frac{C(\alpha)\|g_0\|_2}{\mu(1 - \rho_{\mathrm{PL}}(K, \alpha))}\,\rho_{\mathrm{PL}}(K, \alpha)^t$.*

*(c) **Sharp Contrast at $K = 1$:** Unlike strong convexity (Theorem 1), under $\mu$-PL and $L$-smoothness, Algorithm 2 with $K = 1$ and $\alpha = 1/L$ fails monotonic Euclidean residual descent across all $\eta_{\mathrm{PL}} \in [0, 1)$ (even at $F_\theta = 0$).*

*Proof.*
**(a)** Fix $t$ and let $f(w) := H(\theta^t, w)$, $f^* := H^*(\theta^t)$, and $\Delta(s) := \sqrt{f(w(s)) - f^*}$ along $\dot w(s) = -\nabla f(w(s))$, $w(0) = \theta^t$. Wherever $f(w(s)) > f^*$, $\frac{d}{ds}\Delta(s) = -\frac{\|\nabla f(w(s))\|_2^2}{2\Delta(s)} \le -\sqrt{\frac{\mu}{2}}\|\dot w(s)\|_2$. Integrating over $s \in [0, \infty)$ gives finite arc length and convergence to $w(\infty) \in \mathcal{W}^*(\theta^t)$ with
$$\operatorname{dist}(\theta^t, \mathcal{W}^*(\theta^t)) \;\le\; \|w(\infty) - \theta^t\|_2 \;\le\; \sqrt{\frac{2}{\mu}}\Delta(0) \;\le\; \frac{1}{\mu}\|g_t\|_2.$$
Hence both $\theta^{t+1} = w(\infty)$ and $\theta^{t+1} \in \operatorname{Proj}_{\mathcal{W}^*(\theta^t)}(\theta^t)$ satisfy $\nabla_w H(\theta^t, \theta^{t+1}) = 0$ and $\|\theta^{t+1} - \theta^t\|_2 \le \frac{1}{\mu}\|g_t\|_2$. Assumption I then yields $\|g_{t+1}\|_2 \le F_\theta\|\theta^{t+1} - \theta^t\|_2 \le \eta_{\mathrm{PL}}\|g_t\|_2$, so $\{\theta^t\}$ is Cauchy and converges geometrically to a fixed point $\theta^\star$.

**(b)** Fix $t$, let $w_k := w^{t,k}$, and $\Delta_k := \sqrt{f(w_k) - f^*}$. By the $L$-smoothness Descent Lemma and $\mu$-PL,
$$f(w_k) - f(w_{k+1}) \;\ge\; \alpha\Bigl(1 - \frac{\alpha L}{2}\Bigr)\|\nabla f(w_k)\|_2^2 \;=\; \frac{2 - \alpha L}{2}\|w_{k+1} - w_k\|_2\|\nabla f(w_k)\|_2,$$
so $\Delta_{k+1} \le q_\alpha \Delta_k$ and $\Delta_K \le q_\alpha^K \Delta_0$. Smoothness ($\|\nabla f(w_K)\|_2 \le \sqrt{2L}\Delta_K$) and $\mu$-PL ($\Delta_0 \le \frac{1}{\sqrt{2\mu}}\|g_t\|_2$) give $\|\nabla_w H(\theta^t, \theta^{t+1})\|_2 \le \frac{q_\alpha^K}{\sqrt{\kappa}}\|g_t\|_2$. For the discrete KL path length, whenever $\Delta_k > 0$,
$$\frac{2 - \alpha L}{2}\|w_{k+1} - w_k\|_2\sqrt{2\mu}\,\Delta_k \;\le\; \Delta_k^2 - \Delta_{k+1}^2 \;\le\; (1 + q_\alpha)\Delta_k(\Delta_k - \Delta_{k+1}),$$
so $\|w_{k+1} - w_k\|_2 \le \frac{2(1 + q_\alpha)}{(2 - \alpha L)\sqrt{2\mu}}(\Delta_k - \Delta_{k+1})$. Telescoping over $k = 0, \dots, K - 1$ gives $\|\theta^{t+1} - \theta^t\|_2 \le \frac{C(\alpha)}{\mu}\|g_t\|_2$. For $\alpha \le \min(\frac{1}{L}, \frac{2(1 - \eta_{\mathrm{PL}})}{L})$, $2 - \alpha L \ge \max(1, 2\eta_{\mathrm{PL}})$, so $C(\alpha)\eta_{\mathrm{PL}} < 1$ strictly (for $\eta_{\mathrm{PL}} < \frac{1}{2}$, $(1 + q_\alpha)\eta_{\mathrm{PL}} < 1$; for $\eta_{\mathrm{PL}} \ge \frac{1}{2}$, $\frac{1 + q_\alpha}{2} < 1$). Combining the two bounds via Assumption I yields $\|g_{t+1}\|_2 \le \rho_{\mathrm{PL}}(K, \alpha)\|g_t\|_2$ with $\rho_{\mathrm{PL}}(K, \alpha) < 1$ for $K > K_0$, and summability of $\|\theta^{t+1} - \theta^t\|_2$ yields geometric convergence to a fixed point $\theta^\star$.

**(c) Exact 1D Non-Convex $\mu$-PL Witness Across All $\eta_{\mathrm{PL}} \in [0, 1)$.** Define $\psi(x) := \frac{1}{2}x^2 + \sin^2(x)$, so $\psi'(x) = x + \sin(2x)$ and $\psi''(x) = 1 + 2\cos(2x)$. Then $\psi$ is non-convex ($\psi''(\frac{\pi}{2}) = -1 < 0$), $L$-smooth with $L = 3$, and globally $\mu$-PL with optimal constant $\mu := \inf_{x \neq 0} \frac{(x + \sin 2x)^2}{x^2 + 2\sin^2 x} \in (0.029, \frac{1}{3})$ (analytically: $\ge \frac{1}{3}$ on $(0, \frac{\pi}{2}]$, $\ge \frac{4}{11}$ on $|x| \ge 3$ via $11(x - 1)^2 - 4(x^2 + 2) = (x - 3)(7x - 1) \ge 0$, $\ge \frac{(\pi/2 - 1)^2}{11} > 0.029$ on $[\frac{\pi}{2}, 3]$, and $\le \frac{(3\pi/4 - 1)^2}{(3\pi/4)^2 + 1} < \frac{1}{3}$ at $x = \frac{3\pi}{4}$; numerically $\mu \approx 0.252579 > \frac{1}{4}$). For any $\eta_{\mathrm{PL}} \in [0, 1)$, set $c := \eta_{\mathrm{PL}}\mu/L \in [0, \frac{1}{9})$ and $H(\theta, w) := \psi(w - c\theta)$, which is $\mu$-PL and $L$-smooth in $w$ with $F_\theta = cL = \eta_{\mathrm{PL}}\mu < \mu$. Starting at $\theta^0 = \frac{\pi}{2(1 - c)}$ ($z_0 = \frac{\pi}{2}$, $g_0 = \frac{\pi}{2}$), one step at $K = 1, \alpha = \frac{1}{3}$ gives $z_1 = \frac{\pi}{3} + \frac{c\pi}{6} \in [\frac{\pi}{3}, \frac{3\pi}{8}]$. Because $\psi'' \le 0$ on $[\frac{\pi}{3}, \frac{\pi}{2}]$, $\psi'$ is non-increasing on $[\frac{\pi}{3}, \frac{3\pi}{8}]$, yielding
$$\frac{|g_1|}{|g_0|} \;=\; \frac{\psi'(z_1)}{\pi/2} \;\ge\; \frac{\psi'(3\pi/8)}{\pi/2} \;=\; \frac{3}{4} + \frac{\sqrt{2}}{\pi} \;\approx\; 1.200158 \;>\; 1 \qquad (\text{and } \tfrac{2}{3} + \tfrac{\sqrt{3}}{\pi} \approx 1.217996 \text{ at } \eta_{\mathrm{PL}} = 0). \quad \square$$

---

## 5. Formal Verification Scope

The standalone Lean 4.24.0 + Mathlib file `lean/Solution.lean` certifies 16 declarations in namespace `H20_09` with `--trust=0 -DwarningAsError=true` and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`):
- First-principles real-Hilbert-space foundations: `descent_lemma`, `baillon_haddad`, `nesterov_cocoercivity`, `lemma1_grad_contraction_of_cocoercive`, and `lemma1_grad_contraction`.
- Complete resolution of Open Question I: `theorem1a_alg1_residual_descent`, `theorem1b_alg2_residual_descent`, `theorem1b_strict_tightening_prop5`, `theorem1c_param_contraction`, and `prop1_similarity_cancellation`.
- Exact rational boundary and Open Question II theorems/witnesses: `theorem2_stepsize_blowup_witness`, `theorem3b_onpolicy_k2_kinf_mspbe_witness`, `theorem3c_offpolicy_tabular_witness`, `theorem5c_numerical_radius_vs_opnorm_witness`, `theorem5c_excessive_polytope`, and `theorem5d_dspec_nonconvex_witness`.

The remaining Open Question II results (Theorems 4, 5(a)–(b), converse of 5(c)(1–2), and Theorem 6) and the non-convex $\mu$-PL Open Question IV results (Theorem 7) are proved analytically above. Open Question III (stochastic and Markovian $K$-step minibatches) is outside the scope of this submission. See [review/scope.md](review/scope.md) for the complete clause-by-clause audit against `FRL-829/v1/question.json`.
