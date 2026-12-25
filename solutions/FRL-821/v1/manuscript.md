# Sharp Equivalence of Strong Gradient-Mapping Domination and Proximal-PL, and Quantitative Finite-Horizon Policy Gradient Dominance

*Resolution of FrontierRL open question `FRL-821`. Human technical review is pending; no priority claim is made.*

---

## Abstract

We resolve both parts of FrontierRL open question `FRL-821`, uniting Lin Xiao's conjecture in composite non-convex optimization (*JMLR* 2022, `arXiv:2201.07443v2`, Section 6 and Appendix A.2) with Jalaj Bhandari and Daniel Russo's open problem on quantitative finite-horizon policy gradient dominance (*Operations Research* 2024, `arXiv:1906.01786v3`, Section 5.4, Theorem 3).

In **Part I**, for every $L$-smooth non-convex function $f$ on $\mathrm{dom}\,\Psi$ and every proper, closed, convex function $\Psi$ on any real inner product space $E$ (with zero compactness, attainment, or constraint-qualification assumptions), we prove that the proximal Polyak–Łojasiewicz condition ($\mathrm{PPL}$), Xiao's strong gradient-mapping domination ($\mathrm{SGMD}$), and the global Kurdyka–Łojasiewicz condition with exponent $1/2$ ($\mathrm{KL}_{1/2}$) are globally equivalent. At $\beta = L$, $\mathrm{PPL}(L, \mu_{\mathrm{PL}})$ implies $\mathrm{SGMD}(L, \mu_{\mathrm{PL}}/4)$ (with $F(x^+) \equiv F^\star$ when $\mu_{\mathrm{PL}} = L$) and $\mathrm{SGMD}(L, \mu_{\mathrm{GM}})$ implies $\mathrm{PPL}(L, \frac{L\mu_{\mathrm{GM}}}{L + 3\mu_{\mathrm{GM}}})$ (with $L/3$ when $\mu_{\mathrm{GM}} = \infty$). Both constants are exact and unimprovable, attained identically by explicit one-dimensional $C^{1,1}$ composite witnesses across all parameter regimes. We further establish step-size invariance across all $\beta > 0$, strictly improve the direct single-step $\mathrm{KL}_{1/2} \implies \mathrm{PPL}(L)$ constant via $\beta^\star = L\sqrt{1 + \tilde{\mu}/L}$, derive sharper unconstrained ($\Psi \equiv 0$) bounds, and establish an exact trichotomy across all KL exponents $\theta \in (0, 1]$ showing that $\theta = 1/2$ is the unique globally equivalent exponent while Xiao's weak gradient-mapping domination ($\theta = 1$) fails global equivalence on $F(x) = \frac{L}{2}x^2$ yet holds on every bounded-gap sublevel set. Every theorem, witness, and counterexample in Part I is machine-checked in standalone Lean 4.24.0 + Mathlib (`Solution.lean`, 14 certified targets).

In **Part II**, we resolve quantitative finite-horizon gradient dominance for non-stationary product policy classes $\Pi_\Theta = \Pi_{\Theta_1} \times \cdots \times \Pi_{\Theta_H}$ for all $\gamma \in (0, 1]$ (including undiscounted $\gamma = 1$). For policy-complete (closed) classes, we prove exact global $(C^\star c_{\max}, C^\star \mu_{\min})$-gradient dominance free of the $(1-\gamma)^{-1}$ singularity. For non-closed classes containing $\pi^\star$ with regularity imposed only on $J^\star$ (the exact setting of Bhandari–Russo Theorem 3), we introduce a verifiable Kernel-Gradient Sensitivity (KGS) condition $\Lambda_h$, prove global degree-1 $(C_{\mathrm{FH}}, 0)$-gradient dominance with $C_{\mathrm{FH}} = \max_j c_j \prod_{k=1}^{j-1}(1 + \gamma c_k R_k \Lambda_k)$, global bounded-gap degree-2 dominance, and a horizon-free local degree-2 PL theorem with amplification factor $< e$ inside an explicit sublevel basin, and verify all hypotheses on tabular direct, softmax, and smooth finite-horizon inventory control (Bhandari–Russo Example 8). Finally, we construct explicit finite-horizon MDPs proving matching $\Omega((1-\alpha)^{-(H-1)})$ (without stage-exploratory $\rho$) and $\Omega((\gamma\Lambda)^{H-1})$ (without closure, even under full-support stage-exploratory $\rho$) lower bounds.

---

# Part I: Affirmative Resolution of Lin Xiao's Conjecture

*All results in Part I (Lemmas 1.1–1.4, Theorems 1.1–1.3, Tightness Witnesses 1 & 2, and Quadratic Counterexamples) are machine-checked in Lean 4.24.0 (`lean/Solution.lean`).*

## 1.0 Exact Problem Setup and Definitions

Following Xiao (`arXiv:2201.07443v2`, Section 3.1, Eqs. (27)–(31), and Appendix A.2, Definition 16 and Eqs. (75)–(77)), consider the composite optimization problem on a real inner product space $E$ (in particular $\mathbb{R}^n$) equipped with inner product $\langle \cdot, \cdot \rangle$ and norm $\|\cdot\|_2$:
$$\min_{x \in E} \; F(x) := f(x) + \Psi(x), \tag{27}$$
under the standing hypotheses:
- **(H1)** $\Psi : E \to \mathbb{R} \cup \{+\infty\}$ is proper and convex with nonempty convex effective domain $\mathrm{dom}\,\Psi := \{x \in E : \Psi(x) < \infty\}$, and for every $\beta > 0$ and $x \in \mathrm{dom}\,\Psi$ the quadratic proximal model $q_{\beta, x}$ admits a minimizer in $\mathrm{dom}\,\Psi$ (guaranteed automatically for any proper, closed, convex $\Psi$ in a real Hilbert space, in particular $\mathbb{R}^n$).
- **(H2)** $f$ is Fréchet differentiable on $\mathrm{dom}\,\Psi$ and $L$-smooth on $\mathrm{dom}\,\Psi$ for a constant $L > 0$:
  $$\|\nabla f(x) - \nabla f(y)\|_2 \le L\|x - y\|_2, \qquad \forall x, y \in \mathrm{dom}\,\Psi. \tag{28}$$
- **(H3)** $F$ is bounded below on $\mathrm{dom}\,\Psi$, with $F^\star := \inf_{x \in \mathrm{dom}\,\Psi} F(x) > -\infty$. *(Attainment of $F^\star$ is not required for any theorem in Part I; if a minimizer exists, $F^\star = \min_x F(x)$.)*

For any parameter $\beta > 0$ (with $\beta = L$ being Xiao's canonical choice) and any $x \in \mathrm{dom}\,\Psi$, define the quadratic proximal model
$$q_{\beta, x}(y) := \langle \nabla f(x), y - x\rangle + \frac{\beta}{2}\|y - x\|_2^2 + \Psi(y) - \Psi(x), \qquad y \in \mathrm{dom}\,\Psi.$$
By $\beta$-strong convexity of $y \mapsto q_{\beta, x}(y)$ (verified directly via the parallelogram identity), the minimizer $T_\beta(x) \in \mathrm{dom}\,\Psi$ is unique:
$$T_\beta(x) := \arg\min_{y \in \mathrm{dom}\,\Psi} q_{\beta, x}(y). \tag{30}$$
We abbreviate $x^+ := T_L(x)$ when $\beta = L$. The **gradient mapping** and **Proximal-PL quantity** (denoted $\mathcal{D}_L(x)$ in Karimi–Nutini–Schmidt 2016 and $P_L(x)$ in Xiao Eq. (77)) at step-size parameter $\beta > 0$ are
$$G_\beta(x) := \beta\bigl(x - T_\beta(x)\bigr), \tag{31}$$
$$P_\beta(x) := -2\beta \min_{y \in \mathrm{dom}\,\Psi} q_{\beta, x}(y) = -2\beta\, q_{\beta, x}\bigl(T_\beta(x)\bigr) \ge 0. \tag{77'}$$
*(Note on notation in Xiao p. 32: In the unnumbered interlacing display immediately below Eq. (77) on p. 32 of `2201.07443v2`, the first term is printed as $\frac{1}{2}\|P_L(x)\|_2^2$; since $P_L(x)$ is already a nonnegative scalar with units of squared gradient norm as defined in Eq. (77), this is a typographical slip for $\frac{1}{2}P_L(x)$. The interlacing chain is $\frac{1}{2}P_L(x) \ge \frac{1}{2}\|G_L(x)\|_2^2$ and $F(x) - F^\star \ge F(x^+) - F^\star$.)*

We study the three global dominance conditions on $\mathrm{dom}\,\Psi$ (Xiao Eqs. (75)–(77)):
- **Strong Gradient-Mapping Domination $\mathrm{SGMD}(\beta, \mu_{\mathrm{GM}})$** (Def. 16 / Eq. (75) at $\beta = L$):
  $$\frac{1}{2}\|G_\beta(x)\|_2^2 \ge \mu_{\mathrm{GM}}\bigl(F(T_\beta(x)) - F^\star\bigr), \qquad \forall x \in \mathrm{dom}\,\Psi. \tag{SGMD}$$
- **Proximal Polyak–Łojasiewicz $\mathrm{PPL}(\beta, \mu_{\mathrm{PL}})$** (Eq. (77) at $\beta = L$):
  $$\frac{1}{2}P_\beta(x) \ge \mu_{\mathrm{PL}}\bigl(F(x) - F^\star\bigr), \qquad \forall x \in \mathrm{dom}\,\Psi. \tag{PPL}$$
- **Global Kurdyka–Łojasiewicz with exponent $1/2$, $\mathrm{KL}_{1/2}(\tilde{\mu})$** (Eq. (76)):
  $$\inf_{s \in \partial F(x)} \frac{1}{2}\|s\|_2^2 \ge \tilde{\mu}\bigl(F(x) - F^\star\bigr), \qquad \forall x \in \mathrm{dom}\,\Psi, \tag{KL-1/2}$$
  where $\partial F(x) := \nabla f(x) + \partial \Psi(x)$ with $\partial\Psi(x) := \{g \in E : \Psi(y) \ge \Psi(x) + \langle g, y - x\rangle\;\forall y \in \mathrm{dom}\,\Psi\}$ the convex subdifferential of $\Psi$ (and $\inf\emptyset := +\infty$). Under (H1)–(H2) on $\mathbb{R}^n$ with closed $\Psi$, since $\nabla f$ is continuous along sequences in $\mathrm{dom}\,\Psi$, $\nabla f(x) + \partial \Psi(x)$ coincides with the Fréchet and limiting (Mordukhovich) subdifferentials of $F$ at every $x \in \mathrm{dom}\,\Psi$ (and also with the Clarke subdifferential whenever $f$ is $C^1$ on an open neighborhood of $\mathrm{dom}\,\Psi$).

---

## 1.1 Elementary Variational Lemmas (Self-Contained, Zero Qualification Assumptions)

Every proof in Part I rests on the following four completely elementary lemmas.

**Lemma 1.1 (Proximal Subgradient Inequality — Direct Proof without Sum Rule).**
*For every $\beta > 0$ and $x \in \mathrm{dom}\,\Psi$, let $x_\beta := T_\beta(x) \in \mathrm{dom}\,\Psi$. Then $g_\beta := G_\beta(x) - \nabla f(x) \in \partial \Psi(x_\beta)$, i.e.,*
$$\Psi(y) - \Psi(x_\beta) \ge \langle G_\beta(x) - \nabla f(x),\, y - x_\beta\rangle, \qquad \forall y \in \mathrm{dom}\,\Psi. \tag{1.1}$$
*Consequently, the vector*
$$v_\beta := \nabla f(x_\beta) - \nabla f(x) + G_\beta(x)$$
*satisfies $v_\beta \in \partial F(x_\beta)$ and*
$$\|v_\beta\|_2 \le \left(1 + \frac{L}{\beta}\right)\|G_\beta(x)\|_2. \tag{1.2}$$

*Proof.* Let $y \in \mathrm{dom}\,\Psi$. For $t \in (0, 1]$, set $y_t := (1 - t)x_\beta + t y = x_\beta + t(y - x_\beta) \in \mathrm{dom}\,\Psi$. By optimality of $x_\beta$ for $q_{\beta, x}$ and convexity of $\Psi$,
$$\begin{aligned}
0 &\le q_{\beta, x}(y_t) - q_{\beta, x}(x_\beta) \\
&= t\langle \nabla f(x), y - x_\beta\rangle + \frac{\beta}{2}\bigl(\|x_\beta - x + t(y - x_\beta)\|_2^2 - \|x_\beta - x\|_2^2\bigr) + \Psi(y_t) - \Psi(x_\beta) \\
&\le t\langle \nabla f(x) + \beta(x_\beta - x),\, y - x_\beta\rangle + \frac{\beta t^2}{2}\|y - x_\beta\|_2^2 + t\bigl(\Psi(y) - \Psi(x_\beta)\bigr).
\end{aligned}$$
Dividing by $t > 0$ and letting $t \downarrow 0$ yields $\Psi(y) - \Psi(x_\beta) \ge -\langle \nabla f(x) + \beta(x_\beta - x), y - x_\beta\rangle = \langle G_\beta(x) - \nabla f(x), y - x_\beta\rangle$, proving (1.1). Thus $v_\beta = \nabla f(x_\beta) + g_\beta \in \nabla f(x_\beta) + \partial\Psi(x_\beta) = \partial F(x_\beta)$. Since $x, x_\beta \in \mathrm{dom}\,\Psi$, $L$-smoothness (28) and $x - x_\beta = \frac{1}{\beta}G_\beta(x)$ give
$$\|v_\beta\|_2 \le \|\nabla f(x_\beta) - \nabla f(x)\|_2 + \|G_\beta(x)\|_2 \le L\|x_\beta - x\|_2 + \|G_\beta(x)\|_2 = \left(1 + \frac{L}{\beta}\right)\|G_\beta(x)\|_2. \qquad \square$$

**Lemma 1.2 (Interlacing Bounds: $P_\beta(x)$ vs $\|G_\beta(x)\|_2^2$ and $\partial F(x)$).**
*For every $\beta > 0$ and $x \in \mathrm{dom}\,\Psi$:*
$$\|G_\beta(x)\|_2^2 \le P_\beta(x) \le \inf_{s \in \partial F(x)} \|s\|_2^2. \tag{1.3}$$
*Moreover, at $x_\beta = T_\beta(x)$:*
$$P_\beta(x_\beta) \le \|v_\beta\|_2^2 \le \left(1 + \frac{L}{\beta}\right)^2 \|G_\beta(x)\|_2^2. \tag{1.4}$$

*Proof.*
1. *Left inequality of (1.3):* Applying (1.1) with $y = x$ gives $\Psi(x) - \Psi(x_\beta) \ge \langle G_\beta(x) - \nabla f(x), x - x_\beta\rangle = \frac{1}{\beta}\|G_\beta(x)\|_2^2 - \langle \nabla f(x), x - x_\beta\rangle$. Substituting into $\frac{1}{2\beta}P_\beta(x) = -q_{\beta, x}(x_\beta) = \langle \nabla f(x), x - x_\beta\rangle - \frac{\beta}{2}\|x - x_\beta\|_2^2 + \Psi(x) - \Psi(x_\beta)$ yields
   $$\frac{1}{2\beta}P_\beta(x) \ge \frac{1}{\beta}\|G_\beta(x)\|_2^2 - \frac{1}{2\beta}\|G_\beta(x)\|_2^2 = \frac{1}{2\beta}\|G_\beta(x)\|_2^2 \implies P_\beta(x) \ge \|G_\beta(x)\|_2^2.$$
2. *Right inequality of (1.3):* If $\partial F(x) = \emptyset$, the right-hand side is $+\infty$ and the inequality is trivial. Otherwise, let $s = \nabla f(x) + g \in \partial F(x)$ with $g \in \partial\Psi(x)$. For every $y \in \mathrm{dom}\,\Psi$, convexity of $\Psi$ gives $\Psi(y) - \Psi(x) \ge \langle g, y - x\rangle$, hence
   $$q_{\beta, x}(y) = \langle \nabla f(x), y - x\rangle + \frac{\beta}{2}\|y - x\|_2^2 + \Psi(y) - \Psi(x) \ge \langle s, y - x\rangle + \frac{\beta}{2}\|y - x\|_2^2 = \frac{1}{2\beta}\|s + \beta(y - x)\|_2^2 - \frac{1}{2\beta}\|s\|_2^2 \ge -\frac{1}{2\beta}\|s\|_2^2.$$
   Evaluating at $y = x_\beta$ and multiplying by $-2\beta$ gives $P_\beta(x) \le \|s\|_2^2$. Taking the infimum over $s \in \partial F(x)$ proves the right inequality of (1.3).
3. *Inequality (1.4):* Apply the right inequality of (1.3) at $x_\beta \in \mathrm{dom}\,\Psi$ with the subgradient $v_\beta \in \partial F(x_\beta)$ from Lemma 1.1, and combine with (1.2). $\square$

**Lemma 1.3 (Two-Sided Smoothness Bounds on $F(x) - F(x_\beta)$).**
*For every $\beta > 0$ and $x \in \mathrm{dom}\,\Psi$, with $x_\beta := T_\beta(x)$:*
$$\frac{1}{2\beta}P_\beta(x) + \frac{\beta - L}{2\beta^2}\|G_\beta(x)\|_2^2 \;\le\; F(x) - F(x_\beta) \;\le\; \frac{1}{2\beta}P_\beta(x) + \frac{\beta + L}{2\beta^2}\|G_\beta(x)\|_2^2. \tag{1.5}$$
*In particular, at $\beta = L$:*
$$\frac{1}{2L}P_L(x) \;\le\; F(x) - F(x^+) \;\le\; \frac{1}{2L}P_L(x) + \frac{1}{L}\|G_L(x)\|_2^2 \;\le\; \frac{3}{2L}P_L(x). \tag{1.6}$$

*Proof.* Because $\mathrm{dom}\,\Psi$ is convex and $x, x_\beta \in \mathrm{dom}\,\Psi$, the segment $\gamma(t) := x + t(x_\beta - x)$ ($t \in [0, 1]$) lies in $\mathrm{dom}\,\Psi$. Setting $h(t) := f(\gamma(t)) - f(x) - t\langle \nabla f(x), x_\beta - x\rangle$ and $B(t) := \frac{L}{2}t^2\|x_\beta - x\|_2^2$, we have $h(0) = B(0) = 0$ and $|h'(t)| = |\langle \nabla f(\gamma(t)) - \nabla f(x), x_\beta - x\rangle| \le L t \|x_\beta - x\|_2^2 = B'(t)$ on $[0, 1)$. Mean-value comparison on $[0, 1]$ yields
$$\bigl|f(x_\beta) - f(x) - \langle \nabla f(x), x_\beta - x\rangle\bigr| \le \frac{L}{2}\|x_\beta - x\|_2^2.$$
Adding $\Psi(x_\beta) - \Psi(x)$ and substituting the exact identity
$$\langle \nabla f(x), x - x_\beta\rangle + \Psi(x) - \Psi(x_\beta) = \frac{1}{2\beta}P_\beta(x) + \frac{\beta}{2}\|x - x_\beta\|_2^2 = \frac{1}{2\beta}P_\beta(x) + \frac{1}{2\beta}\|G_\beta(x)\|_2^2$$
yields both inequalities in (1.5) directly. Setting $\beta = L$ and using $\|G_L(x)\|_2^2 \le P_L(x)$ from (1.3) yields (1.6). $\square$

**Lemma 1.4 (Step-Size Scaling of $P_\beta$ and Universal Ceiling $\mu_{\mathrm{PL}} \le L$).**
1. *For any $0 < \beta_1 \le \beta_2$ and $x \in \mathrm{dom}\,\Psi$:*
   $$P_{\beta_1}(x) \;\le\; P_{\beta_2}(x) \;\le\; \frac{\beta_2}{\beta_1} P_{\beta_1}(x). \tag{1.7}$$
2. *If $F$ is non-constant on $\mathrm{dom}\,\Psi$ and satisfies $\mathrm{PPL}(L, \mu_{\mathrm{PL}})$, then necessarily $\mu_{\mathrm{PL}} \le L$.*

*Proof.*
1. For the right inequality of (1.7): since $\beta_2 \ge \beta_1$, $q_{\beta_2, x}(y) \ge q_{\beta_1, x}(y)$ for all $y \in \mathrm{dom}\,\Psi$, hence $-\frac{1}{2\beta_2}P_{\beta_2}(x) = q_{\beta_2, x}(T_{\beta_2}(x)) \ge q_{\beta_1, x}(T_{\beta_2}(x)) \ge q_{\beta_1, x}(T_{\beta_1}(x)) = -\frac{1}{2\beta_1}P_{\beta_1}(x)$, so $P_{\beta_2}(x) \le \frac{\beta_2}{\beta_1}P_{\beta_1}(x)$.
   For the left inequality of (1.7): set $t := \beta_1 / \beta_2 \in (0, 1]$ and $y_t := (1 - t)x + t T_{\beta_1}(x) \in \mathrm{dom}\,\Psi$. By convexity of $\Psi$, $\Psi(y_t) - \Psi(x) \le t(\Psi(T_{\beta_1}(x)) - \Psi(x))$, so
   $$-\frac{1}{2\beta_2}P_{\beta_2}(x) \le q_{\beta_2, x}(y_t) \le t\langle \nabla f(x), T_{\beta_1}(x) - x\rangle + \frac{\beta_2 t^2}{2}\|T_{\beta_1}(x) - x\|_2^2 + t\bigl(\Psi(T_{\beta_1}(x)) - \Psi(x)\bigr) = t\,q_{\beta_1, x}(T_{\beta_1}(x)) = -\frac{1}{2\beta_2}P_{\beta_1}(x).$$
   Multiplying by $-2\beta_2$ yields $P_{\beta_2}(x) \ge P_{\beta_1}(x)$.
2. By the left inequality of (1.6), for every $x \in \mathrm{dom}\,\Psi$, $\frac{1}{2L}P_L(x) \le F(x) - F(x^+) \le F(x) - F^\star$, hence $\frac{1}{2}P_L(x) \le L(F(x) - F^\star)$. Picking any $x \in \mathrm{dom}\,\Psi$ with $F(x) > F^\star$ forces $\mu_{\mathrm{PL}} \le L$. $\square$

---

## 1.2 Affirmative Resolution of Lin Xiao's Conjecture with Exact Constants

**Theorem 1.1 (Resolution of Lin Xiao's Conjecture — Sharp Global Equivalence).**
*Assume (H1)–(H3) with smoothness constant $L > 0$. Then Strong Gradient-Mapping Domination (75) and the Proximal-PL condition (77) imply each other globally on $\mathrm{dom}\,\Psi$ with exact, unimprovable constants:*

1. **($\mathrm{PPL} \implies \mathrm{SGMD}$, Sharp).** *Suppose $F$ satisfies $\mathrm{PPL}(L, \mu_{\mathrm{PL}})$ with $\mu_{\mathrm{PL}} > 0$.*
   - *If $\mu_{\mathrm{PL}} \in (0, L)$, then $F$ satisfies $\mathrm{SGMD}(L, \mu_{\mathrm{GM}})$ with*
     $$\mu_{\mathrm{GM}} \ge \frac{\mu_{\mathrm{PL}}}{4}. \tag{1.8}$$
   - *If $\mu_{\mathrm{PL}} = L$, then $F(T_L(x)) = F^\star$ for every $x \in \mathrm{dom}\,\Psi$, so $\mathrm{SGMD}(L, \mu_{\mathrm{GM}})$ holds for every $\mu_{\mathrm{GM}} \in (0, \infty)$.*
   - **Tightness:** *For every $L > 0$ and every $\mu_{\mathrm{PL}} \in (0, L)$, there exist $f \in C^{1,1}(\mathbb{R})$ (globally $L$-smooth) and proper, convex, closed $\Psi$ on $\mathbb{R}$ attaining exact Proximal-PL constant $\mu_{\mathrm{PL}}$, exact $\mathrm{KL}_{1/2}$ constant $\mu_{\mathrm{PL}}$, and exact SGMD constant $\mu_{\mathrm{GM}} = \frac{\mu_{\mathrm{PL}}}{4}$.*

2. **($\mathrm{SGMD} \implies \mathrm{PPL}$, Sharp).** *Suppose $F$ satisfies $\mathrm{SGMD}(L, \mu_{\mathrm{GM}})$ with $\mu_{\mathrm{GM}} > 0$. Then $F$ satisfies $\mathrm{PPL}(L, \mu_{\mathrm{PL}})$ with*
   $$\mu_{\mathrm{PL}} \ge \frac{L\mu_{\mathrm{GM}}}{L + 3\mu_{\mathrm{GM}}}. \tag{1.9}$$
   *(In the limiting case $F(T_L(x)) \equiv F^\star$, i.e., $\mu_{\mathrm{GM}} = +\infty$, this gives $\mu_{\mathrm{PL}} \ge L/3$.)*
   - **Tightness:** *For every $L > 0$ and every $\mu_{\mathrm{GM}} \in (0, \infty]$, there exist $f \in C^{1,1}(\mathbb{R})$ (globally $L$-smooth) and proper, convex, closed indicator $\Psi = \iota_{[1, b]}$ attaining exact SGMD constant $\mu_{\mathrm{GM}}$ and exact Proximal-PL constant $\mu_{\mathrm{PL}} = \frac{L\mu_{\mathrm{GM}}}{L + 3\mu_{\mathrm{GM}}}$ (and $L/3$ at $\mu_{\mathrm{GM}} = \infty$).*

### Proof of Theorem 1.1

#### Part (1): $\mathrm{PPL} \implies \mathrm{SGMD}$
Let $x \in \mathrm{dom}\,\Psi$ and $x^+ := T_L(x) \in \mathrm{dom}\,\Psi$.
- *General case $\mu_{\mathrm{PL}} \in (0, L]$:* Applying $\mathrm{PPL}(L, \mu_{\mathrm{PL}})$ at $x^+$ and Lemma 1.2 (Eq. (1.4) at $\beta = L$) gives
  $$\mu_{\mathrm{PL}}\bigl(F(x^+) - F^\star\bigr) \le \frac{1}{2}P_L(x^+) \le \frac{1}{2}\cdot 4\|G_L(x)\|_2^2 = 2\|G_L(x)\|_2^2,$$
  hence $\frac{1}{2}\|G_L(x)\|_2^2 \ge \frac{\mu_{\mathrm{PL}}}{4}(F(x^+) - F^\star)$, proving (1.8).
- *Boundary case $\mu_{\mathrm{PL}} = L$:* By the left inequality of (1.6) and $\mathrm{PPL}(L, L)$ at $x$,
  $$F(x) - F(x^+) \ge \frac{1}{2L}P_L(x) \ge F(x) - F^\star \implies F(x^+) \le F^\star.$$
  Since $F(x^+) \ge F^\star$ by definition of $F^\star$, we have $F(x^+) = F^\star$ for every $x \in \mathrm{dom}\,\Psi$, so (SGMD) holds for every $\mu_{\mathrm{GM}} > 0$.

#### Tightness Witness 1 (Exactness of $\mu_{\mathrm{GM}} = \mu_{\mathrm{PL}}/4$)
Fix any $L > 0$ and $\mu \in (0, L)$, write $\lambda := \mu / L \in (0, 1)$, and set $M := \frac{3 + \lambda}{1 - \lambda} = \frac{3L + \mu}{L - \mu} > 3$. Define $f : \mathbb{R} \to \mathbb{R}$ and $\Psi : \mathbb{R} \to \mathbb{R} \cup \{+\infty\}$ by
$$f(y) := \begin{cases} -\frac{L}{2}y^2, & y \le 1, \\ -\frac{L}{2} - L(y - 1) + \frac{\mu}{2}(y - 1)^2, & y > 1, \end{cases} \qquad \Psi(y) := \iota_{[0, \infty)}(y) + \max\bigl\{-LM(y - 1),\, -L(y - 1)\bigr\}.$$
1. *$L$-smoothness of $f$ and regularity of $\Psi$:* We have $f'(y) = -Ly$ for $y \le 1$ and $f'(y) = -L + \mu(y - 1)$ for $y > 1$, continuous at $y = 1$ ($f'(1^-) = f'(1^+) = -L$) with piecewise derivative $f'' \in \{-L, \mu\} \subset [-L, L]$. Thus $f \in C^{1,1}(\mathbb{R})$ is globally $L$-smooth. Since $M > 1$, $\Psi$ is proper, convex, and closed with $\mathrm{dom}\,\Psi = [0, \infty)$.
2. *Global minimum $F^\star$:* On $[0, 1]$, $F(y) = -\frac{L}{2}y^2 + LM(1 - y) \ge -\frac{L}{2}$. On $[1, \infty)$, $F(y) = -\frac{L}{2} - 2L(y - 1) + \frac{\mu}{2}(y - 1)^2$ is $\mu$-strongly convex with unique minimizer $x^\star = 1 + \frac{2L}{\mu} > 3$ and $F^\star = -\frac{L}{2} - \frac{2L^2}{\mu}$.
3. *Exact Proximal-PL constant equals $\mu$:*
   - For $x \ge 1$: On $[1, \infty)$, $q_{L, x}'(y) = -2L + \mu(x - 1) + L(y - x)$, vanishing at $y^\star(x) = 1 + (1 - \lambda)(x - 1) + 2 \ge 3 > 1$. Hence $T_L(x) = y^\star(x) > 1$, giving $G_L(x) = \mu(x - 1) - 2L$ and
     $$\frac{1}{2}P_L(x) = \frac{1}{2}G_L(x)^2 = \frac{1}{2}\bigl(\mu(x - 1) - 2L\bigr)^2 = \mu\bigl(F(x) - F^\star\bigr).$$
     Equality holds identically on $[1, \infty)$ (in particular at $x = 1$, where $F(1) - F^\star = \frac{2L^2}{\mu} > 0$, ruling out any $\mu' > \mu$).
   - For $x \in [0, 1]$: Since $M > 3$, $T_L(x) = 1 + 2x \ge 1$, $G_L(x) = -L(1 + x)$, and
     $$\frac{1}{2}P_L(x) - \mu\bigl(F(x) - F^\star\bigr) = L(1 - x)\left[(L - \mu)M - \frac{L(5 + x) + \mu(1 + x)}{2}\right] \ge 0$$
     because $(L - \mu)M = 3L + \mu \ge \frac{L(5+x) + \mu(1+x)}{2}$ for all $x \in [0, 1]$. Thus $\mu_{\mathrm{PL}} = \mu$ exactly.
4. *Exact SGMD constant equals $\mu/4$ and exact $\mathrm{KL}_{1/2}$ constant equals $\mu$:*
   - By Part (1), $\mathrm{SGMD}(L, \mu/4)$ holds globally. At $x = 0$: $T_L(0) = 1$, $G_L(0) = -L$, $\frac{1}{2}\|G_L(0)\|_2^2 = \frac{L^2}{2}$, and $F(1) - F^\star = \frac{2L^2}{\mu}$, so $\frac{\frac{1}{2}\|G_L(0)\|_2^2}{F(T_L(0)) - F^\star} = \frac{\mu}{4}$, ruling out any $\mu' > \mu/4$.
   - By Lemma 1.2, $\mathrm{KL}_{1/2}(\mu)$ holds globally; at $x = 1$, $-2L \in \partial F(1)$ satisfies $\frac{1}{2}(-2L)^2 = 2L^2 = \mu(F(1) - F^\star)$, ruling out any $\mu' > \mu$.

#### Part (2): $\mathrm{SGMD} \implies \mathrm{PPL}$
Assume $\mathrm{SGMD}(L, \mu_{\mathrm{GM}})$ holds. For every $x \in \mathrm{dom}\,\Psi$, combining Lemma 1.3 (Eq. (1.6)), $\mathrm{SGMD}$, and $\|G_L(x)\|_2^2 \le P_L(x)$ from Lemma 1.2 (Eq. (1.3)) gives
$$\begin{aligned}
F(x) - F^\star &= \bigl(F(x) - F(x^+)\bigr) + \bigl(F(x^+) - F^\star\bigr) \\
&\le \frac{3}{2L}P_L(x) + \frac{1}{2\mu_{\mathrm{GM}}}\|G_L(x)\|_2^2 \\
&\le \left(\frac{3}{2L} + \frac{1}{2\mu_{\mathrm{GM}}}\right)P_L(x) = \frac{L + 3\mu_{\mathrm{GM}}}{2L\mu_{\mathrm{GM}}} P_L(x).
\end{aligned}$$
Rearranging yields $\frac{1}{2}P_L(x) \ge \frac{L\mu_{\mathrm{GM}}}{L + 3\mu_{\mathrm{GM}}}(F(x) - F^\star)$, proving (1.9). If $F(x^+) \equiv F^\star$, the second term vanishes and $F(x) - F^\star \le \frac{3}{2L}P_L(x)$ gives $\mu_{\mathrm{PL}} \ge L/3$.

#### Tightness Witness 2 (Exactness of $\mu_{\mathrm{PL}} = \frac{L\mu_{\mathrm{GM}}}{L + 3\mu_{\mathrm{GM}}}$ and $L/3$)
Fix any $L > 0$ and $\mu_{\mathrm{GM}} \in (0, \infty)$. Set $b := 2 + \frac{L}{4\mu_{\mathrm{GM}}} > 2$, and define
$$f(y) := \begin{cases} -\frac{L}{2}y^2, & y \le 2, \\ -2L - 2L(y - 2), & y > 2, \end{cases} \qquad \Psi(y) := \iota_{[1, b]}(y).$$
1. *$L$-smoothness and minimum:* $f'(y) = -Ly$ ($y \le 2$) and $f'(y) = -2L$ ($y > 2$), continuous at $y = 2$ with $f'' \in \{-L, 0\} \subset [-L, L]$, so $f \in C^{1,1}(\mathbb{R})$ is globally $L$-smooth. $F^\star = f(b) = -2L - \frac{L^2}{2\mu_{\mathrm{GM}}}$, attained uniquely at $x^\star = b$.
2. *Exact SGMD constant equals $\mu_{\mathrm{GM}}$:* For all $x \in [1, b]$, $T_L(x) = \min(b, x - \frac{1}{L}f'(x))$.
   - On $[1, 2]$: $x - \frac{1}{L}f'(x) = 2x$. If $2x \ge b$, $F(T_L(x)) - F^\star = 0$. If $2x < b$, $T_L(x) = 2x$, $G_L(x) = -Lx$, and $F(2x) - F^\star = \frac{L^2}{2\mu_{\mathrm{GM}}} - 4L(x - 1)$, giving $\frac{\frac{1}{2}L^2 x^2}{\frac{L^2}{2\mu_{\mathrm{GM}}} - 4L(x - 1)} \ge \mu_{\mathrm{GM}}$ with equality at $x = 1$.
   - On $(2, b]$: $x - \frac{1}{L}f'(x) = x + 2$. If $x + 2 \ge b$, $F(T_L(x)) - F^\star = 0$. If $x + 2 < b$ (possible only when $b > 4$), $G_L(x) = -2L$, $\frac{1}{2}\|G_L(x)\|_2^2 = 2L^2$, while $\mu_{\mathrm{GM}}(F(x + 2) - F^\star) = 2L\mu_{\mathrm{GM}}(b - x - 2) < \frac{L^2}{2} - 4L\mu_{\mathrm{GM}} < 2L^2$.
   Thus $\mathrm{SGMD}(L, \mu_{\mathrm{GM}})$ holds and no $\mu' > \mu_{\mathrm{GM}}$ holds (checked at $x = 1$).
3. *Exact Proximal-PL constant equals $\frac{L\mu_{\mathrm{GM}}}{L + 3\mu_{\mathrm{GM}}}$:* By Part (2), $\mathrm{PPL}(L, \frac{L\mu_{\mathrm{GM}}}{L + 3\mu_{\mathrm{GM}}})$ holds. At $x = 1$, $T_L(1) = 2 < b$, so $\frac{1}{2}P_L(1) = \frac{L^2}{2}$ while $F(1) - F^\star = \frac{L(L + 3\mu_{\mathrm{GM}})}{2\mu_{\mathrm{GM}}}$, attaining equality identically.
4. *Limiting case $\mu_{\mathrm{GM}} = +\infty$:* Take $b = 2$ with the same $f$ on $[1, 2]$. Then $2x \ge 2 \implies T_L(x) = 2 = x^\star$ for all $x \in [1, 2]$, so $F(T_L(x)) \equiv F^\star$. At $x = 1$, $\frac{1}{2}P_L(1) = \frac{L^2}{2}$ and $F(1) - F^\star = \frac{3L}{2}$, attaining $\mu_{\mathrm{PL}} = \frac{L}{3}$ identically. $\square$

---

## 1.3 Complete Global 3-Way Equivalence, Step-Size Invariance, and Unconstrained Refinements

**Theorem 1.2 (Complete Global 3-Way Equivalence with $\mathrm{KL}_{1/2}$ and Arbitrary Step Sizes $\beta > 0$).**
*Assume (H1)–(H3). Then the following conditions are mutually equivalent globally on $\mathrm{dom}\,\Psi$, with explicit quantitative constants:*

1. **$\mathrm{PPL}(\beta, \mu_{\mathrm{PL}}) \implies \mathrm{KL}_{1/2}(\tilde{\mu})$** *with* $\tilde{\mu} = \mu_{\mathrm{PL}}$ *(exact).*
2. **$\mathrm{KL}_{1/2}(\tilde{\mu}) \implies \mathrm{SGMD}(\beta, \mu_{\mathrm{GM}})$** *with* $\mu_{\mathrm{GM}} = \frac{\tilde{\mu}}{(1 + L/\beta)^2}$ *(exact at $\beta = L$: $\mu_{\mathrm{GM}} = \frac{\tilde{\mu}}{4}$, tight on Witness 1).*
3. **$\mathrm{SGMD}(\beta, \mu_{\mathrm{GM}}) \implies \mathrm{PPL}(\beta, \mu_{\mathrm{PL}})$** *with* $\mu_{\mathrm{PL}} = \frac{\beta^2\mu_{\mathrm{GM}}}{\beta^2 + (2\beta + L)\mu_{\mathrm{GM}}}$.
4. **$\mathrm{KL}_{1/2}(\tilde{\mu}) \implies \mathrm{PPL}(L, \mu_{\mathrm{PL}})$ directly (optimized single-step $\beta^\star = L\sqrt{1 + \tilde{\mu}/L}$):**
   $$\mu_{\mathrm{PL}} \ge \frac{L\tilde{\mu}}{2\bigl(\tilde{\mu} + L + \sqrt{L(L + \tilde{\mu})}\bigr)} \;>\; \frac{L\tilde{\mu}}{4L + 3\tilde{\mu}}, \tag{1.10}$$
   *strictly improving the two-step composition via $\beta = L$ for every $\tilde{\mu} > 0$, without any compactness or Kurdyka–Łojasiewicz trajectory assumptions.*
5. **Step-size invariance:** *For all $\beta_1, \beta_2 > 0$, $\mathrm{PPL}(\beta_1) \iff \mathrm{PPL}(\beta_2)$ and $\mathrm{SGMD}(\beta_1) \iff \mathrm{SGMD}(\beta_2)$.*
6. **Unconstrained Refinements ($\Psi \equiv 0$ on $E$, so $P_L(x) = \|G_L(x)\|_2^2 = \|\nabla f(x)\|_2^2$):**
   - *$\mathrm{PPL}(L, \mu_{\mathrm{PL}}) \implies \mathrm{SGMD}(L, \mu_{\mathrm{GM}})$ improves from $\frac{\mu_{\mathrm{PL}}}{4}$ to $\mu_{\mathrm{GM}} \ge \frac{L\mu_{\mathrm{PL}}}{L - \mu_{\mathrm{PL}}} > \mu_{\mathrm{PL}}$ (for $\mu_{\mathrm{PL}} \in (0, L)$).*
   - *$\mathrm{SGMD}(L, \mu_{\mathrm{GM}}) \implies \mathrm{PPL}(L, \mu_{\mathrm{PL}})$ improves for $\mu_{\mathrm{GM}} > L$ from $\frac{L\mu_{\mathrm{GM}}}{L + 3\mu_{\mathrm{GM}}}$ to $\mu_{\mathrm{PL}} \ge \left(\frac{1}{\sqrt{L}} + \frac{1}{\sqrt{\mu_{\mathrm{GM}}}}\right)^{-2}$ (recovering $\mu_{\mathrm{PL}} = L$ as $\mu_{\mathrm{GM}} \to \infty$).*

*Proof.*
- *(1)* Immediate from the right inequality of (1.3): $\frac{1}{2}\|s\|_2^2 \ge \frac{1}{2}P_\beta(x) \ge \mu_{\mathrm{PL}}(F(x) - F^\star)$ for every $s \in \partial F(x)$.
- *(2)* Apply $\mathrm{KL}_{1/2}(\tilde{\mu})$ at $x_\beta = T_\beta(x) \in \mathrm{dom}\,\Psi$ using $v_\beta \in \partial F(x_\beta)$ from Lemma 1.1: $\tilde{\mu}(F(x_\beta) - F^\star) \le \frac{1}{2}\|v_\beta\|_2^2 \le \frac{1}{2}(1 + L/\beta)^2\|G_\beta(x)\|_2^2$.
- *(3)* By Lemma 1.3 (Eq. (1.5)), $\mathrm{SGMD}(\beta, \mu_{\mathrm{GM}})$, and $\|G_\beta(x)\|_2^2 \le P_\beta(x)$:
  $$F(x) - F^\star \le \frac{1}{2\beta}P_\beta(x) + \left(\frac{\beta + L}{2\beta^2} + \frac{1}{2\mu_{\mathrm{GM}}}\right)\|G_\beta(x)\|_2^2 \le \left(\frac{2\beta + L}{2\beta^2} + \frac{1}{2\mu_{\mathrm{GM}}}\right)P_\beta(x),$$
  giving $\frac{1}{2}P_\beta(x) \ge \frac{\beta^2\mu_{\mathrm{GM}}}{\beta^2 + (2\beta + L)\mu_{\mathrm{GM}}}(F(x) - F^\star)$.
- *(4)* Set $t := \sqrt{1 + \tilde{\mu}/L} \ge 1$ and $\beta := tL \ge L$. By Lemma 1.4(1), $P_\beta(x) \le t P_L(x)$. Applying (1.5), $\|G_\beta(x)\|_2^2 \le P_\beta(x) \le t P_L(x)$, and (2):
  $$F(x) - F^\star = \bigl(F(x) - F(x_\beta)\bigr) + \bigl(F(x_\beta) - F^\star\bigr) \le \left(\frac{2t + 1}{2tL} + \frac{(t + 1)^2}{2t\tilde{\mu}}\right)P_L(x) = \frac{\tilde{\mu} + L + L t}{L\tilde{\mu}}\,P_L(x).$$
  Since $Lt = \sqrt{L(L + \tilde{\mu})}$, rearranging establishes (1.10). Strict inequality over $\frac{L\tilde{\mu}}{4L + 3\tilde{\mu}}$ holds because $(2L + \tilde{\mu})^2 - 4L(L + \tilde{\mu}) = \tilde{\mu}^2 > 0$.
- *(5)* Follows directly from Lemma 1.4(1) and (1)–(3).
- *(6)* When $\Psi \equiv 0$ on $E$, $x^+ = x - \frac{1}{L}\nabla f(x)$ and $P_L(x) = \|G_L(x)\|_2^2 = \|\nabla f(x)\|_2^2$.
  - If $\mathrm{PPL}(L, \mu_{\mathrm{PL}})$ holds with $\mu_{\mathrm{PL}} < L$: using $f(x) - f(x^+) \ge \frac{1}{2L}\|\nabla f(x)\|_2^2$,
    $$f(x^+) - f^\star = \bigl(f(x) - f^\star\bigr) - \bigl(f(x) - f(x^+)\bigr) \le \left(\frac{1}{2\mu_{\mathrm{PL}}} - \frac{1}{2L}\right)\|\nabla f(x)\|_2^2 = \frac{L - \mu_{\mathrm{PL}}}{2L\mu_{\mathrm{PL}}}\|G_L(x)\|_2^2.$$
  - If $\mathrm{SGMD}(L, \mu_{\mathrm{GM}})$ holds: expanding $f$ around $x^+$ by $L$-smoothness gives $f(x) - f(x^+) \le \langle \nabla f(x^+), x - x^+\rangle + \frac{L}{2}\|x - x^+\|_2^2 \le \frac{1}{L}\|\nabla f(x^+)\|_2\|\nabla f(x)\|_2 + \frac{1}{2L}\|\nabla f(x)\|_2^2$. By unconstrained $L$-smoothness (one step from $x^+$), $\|\nabla f(x^+)\|_2^2 \le 2L(f(x^+) - f^\star) \le \frac{L}{\mu_{\mathrm{GM}}}\|\nabla f(x)\|_2^2$. Substituting gives
    $$f(x) - f^\star \le \left(\frac{1}{2L} + \frac{1}{\sqrt{L\mu_{\mathrm{GM}}}} + \frac{1}{2\mu_{\mathrm{GM}}}\right)\|\nabla f(x)\|_2^2 = \frac{1}{2}\left(\frac{1}{\sqrt{L}} + \frac{1}{\sqrt{\mu_{\mathrm{GM}}}}\right)^2 P_L(x). \qquad \square$$

---

## 1.4 Exact Exponent Trichotomy for General KL Exponents $\theta \in (0, 1]$ (Including Weak GMD)

Xiao's Section 3.1 (Definition 3, Eq. (34)) introduces **Weak Gradient-Mapping Domination (WGMD)** corresponding to KL exponent $\theta = 1$. For general $\theta \in (0, 1]$, define on a subset $S \subseteq \mathrm{dom}\,\Psi$:
- $\mathrm{PPL}_\theta(c_{\mathrm{PL}})$: $\frac{1}{2}P_L(x) \ge c_{\mathrm{PL}}(F(x) - F^\star)^{2\theta}$,
- $\mathrm{KL}_\theta(c_{\mathrm{KL}})$: $\inf_{s \in \partial F(x)}\frac{1}{2}\|s\|_2^2 \ge c_{\mathrm{KL}}(F(x) - F^\star)^{2\theta}$,
- $\mathrm{GMD}_\theta(c_{\mathrm{GM}})$: $\frac{1}{2}\|G_L(x)\|_2^2 \ge c_{\mathrm{GM}}(F(T_L(x)) - F^\star)^{2\theta}$.
(At $\theta = 1/2$, $2\theta = 1$ recovers SGMD/PPL/KL-$1/2$; at $\theta = 1$, $2\theta = 2$ with $c_{\mathrm{GM}} = \omega$ is Xiao's WGMD Eq. (34).)

**Theorem 1.3 (Exact Exponent Trichotomy).** *Assume (H1)–(H3) with $L > 0$.*
1. **(Forward direction holds globally for all $\theta > 0$):** *$\mathrm{PPL}_\theta(c_{\mathrm{PL}}) \implies \mathrm{KL}_\theta(c_{\mathrm{PL}}) \implies \mathrm{GMD}_\theta(c_{\mathrm{PL}}/4)$ globally on $\mathrm{dom}\,\Psi$.*
2. **($\theta = 1/2$, Critical Exponent):** *Full global equivalence holds on $\mathrm{dom}\,\Psi$ (Theorem 1.1).*
3. **($\theta \in (1/2, 1]$, Super-Critical Regime — including Xiao's WGMD at $\theta = 1$):**
   - *Global converse **fails**:* $F(x) = \frac{L}{2}x^2$ ($\Psi \equiv 0$, $x \in \mathbb{R}$) satisfies $\mathrm{GMD}_\theta(c_{\mathrm{GM}})$ globally for **every** $c_{\mathrm{GM}} > 0$ (since $T_L(x) \equiv 0 \implies F(T_L(x)) - F^\star \equiv 0$), yet fails both global $\mathrm{PPL}_\theta$ and global $\mathrm{KL}_\theta$ because $\frac{\frac{1}{2}P_L(x)}{(F(x) - F^\star)^{2\theta}} = L(\frac{L}{2}x^2)^{1 - 2\theta} \to 0$ as $|x| \to \infty$.
   - *Sublevel-set equivalence **holds**:* On any sublevel set $\mathcal{S}_\Delta := \{x \in \mathrm{dom}\,\Psi : F(x) - F^\star \le \Delta\}$ ($\Delta > 0$)—in particular, globally for bounded-objective problems such as tabular MDPs—$\mathrm{GMD}_\theta(c_{\mathrm{GM}})$ implies $\mathrm{PPL}_\theta(c_{\mathrm{PL}})$ on $\mathcal{S}_\Delta$ with
     $$c_{\mathrm{PL}} \ge \frac{1}{2}\left(\frac{3}{2L}(2L\Delta)^{1 - \frac{1}{2\theta}} + (2c_{\mathrm{GM}})^{-\frac{1}{2\theta}}\right)^{-2\theta}. \tag{1.11}$$
     *In particular, for Xiao's Weak GMD ($\theta = 1$, $c_{\mathrm{GM}} = \omega$),*
     $$\frac{1}{2}P_L(x) \ge \frac{L\omega}{\bigl(3\sqrt{\omega\Delta} + \sqrt{L}\bigr)^2}\bigl(F(x) - F^\star\bigr)^2, \qquad \forall x \in \mathcal{S}_\Delta. \tag{1.12}$$
4. **($\theta \in (0, 1/2)$, Sub-Critical Regime):**
   - *Converse **fails even locally** in every neighborhood $B(0, r)$ of $x^\star = 0$:* The same function $F(x) = \frac{L}{2}x^2$ ($\Psi \equiv 0$) satisfies $\mathrm{GMD}_\theta(c_{\mathrm{GM}})$ globally for every $c_{\mathrm{GM}} > 0$, yet $\frac{\frac{1}{2}P_L(x)}{(F(x)-F^\star)^{2\theta}} = L(\frac{L}{2}x^2)^{1 - 2\theta} \to 0$ as $x \to 0$.

*Proof.*
1. Identical to Theorem 1.1(1) and Theorem 1.2(1)–(2): Lemma 1.2 gives $\frac{1}{2}\|s\|_2^2 \ge \frac{1}{2}P_L(x)$ and $2\|G_L(x)\|_2^2 \ge \frac{1}{2}\|v_L\|_2^2 \ge \frac{1}{2}P_L(x^+)$, independent of $\theta$.
2. Theorem 1.1.
3. For $F(x) = \frac{L}{2}x^2$, $T_L(x) = x - \frac{1}{L}(Lx) = 0$. For the sublevel-set converse on $\mathcal{S}_\Delta$ when $\theta \in (1/2, 1]$, Lemma 1.3 gives $\frac{1}{2L}P_L(x) \le F(x) - F(x^+) \le F(x) - F^\star \le \Delta$, hence $P_L(x) \le 2L\Delta$. If $P_L(x) = 0$, Lemma 1.3 and $\mathrm{GMD}_\theta$ force $F(x) = F^\star$. Otherwise $P_L(x) > 0$, and since $1 - \frac{1}{2\theta} > 0$, $P_L(x) \le (2L\Delta)^{1 - \frac{1}{2\theta}} P_L(x)^{\frac{1}{2\theta}}$. Combining with Lemma 1.3, $\mathrm{GMD}_\theta(c_{\mathrm{GM}})$, and $\|G_L(x)\|_2^2 \le P_L(x)$:
   $$F(x) - F^\star \le \frac{3}{2L}P_L(x) + \left(\frac{1}{2c_{\mathrm{GM}}}P_L(x)\right)^{\frac{1}{2\theta}} \le \left(\frac{3}{2L}(2L\Delta)^{1 - \frac{1}{2\theta}} + (2c_{\mathrm{GM}})^{-\frac{1}{2\theta}}\right) P_L(x)^{\frac{1}{2\theta}}.$$
   Raising to the $2\theta$ power and dividing by $2$ gives (1.11); setting $\theta = 1$, $c_{\mathrm{GM}} = \omega$ simplifies to $\frac{L\omega}{(3\sqrt{\omega\Delta} + \sqrt{L})^2}$, proving (1.12).
4. For $\theta \in (0, 1/2)$, $1 - 2\theta > 0$, so for every $r > 0$ and $c > 0$, picking $u = \min\bigl((c/(2L))^{1/(1-2\theta)}, \frac{L}{2}(r/2)^2\bigr)$ and $x = \sqrt{2u/L} \in (0, r)$ violates both $\mathrm{PPL}_\theta(c)$ and $\mathrm{KL}_\theta(c)$ inside $B(0, r)$. $\square$

---

# Part II: Quantitative Finite-Horizon Policy Gradient Dominance

*The results in Part II (Lemmas 2.1–2.2, Theorems 2.1–2.3, and Example 8 inventory control) are proved analytically below and verified symbolically and numerically; they are outside the Lean 4 formalization scope of `lean/Solution.lean` (see [scope audit](review/scope.md)).*

## 2.0 Exact Finite-Horizon Setup and Scale-Invariant Embedding

Following Bhandari & Russo (`arXiv:1906.01786v3`, Sections 2, 5.1, 5.4, and Appendix D.2), we unify their discounted embedding $\gamma \in (0, 1)$ with the undiscounted finite-horizon problem $\gamma = 1$.

- **Condition 3 (Layered finite-horizon MDP & product policy class):** The state space partitions into $H + 1$ disjoint stages $\mathcal{S} = \mathcal{S}_1 \cup \dots \cup \mathcal{S}_H \cup \mathcal{S}_{H+1}$, where for every $h \in \{1, \dots, H\}$, $s \in \mathcal{S}_h$, and $a \in \mathcal{A}_s$, $P(\mathcal{S}_{h+1} \mid s, a) = 1$; and $\mathcal{S}_{H+1} = \{\tau\}$ is a single costless absorbing state ($P(\{\tau\} \mid \tau, a) = 1$, $g(\tau, a) = 0$). The parameter space is a convex product set $\Theta = \Theta_1 \times \dots \times \Theta_H \subset \mathbb{R}^{d_1} \times \dots \times \mathbb{R}^{d_H}$, and for $s \in \mathcal{S}_h$, $\pi_\theta(s) = \pi_{\theta_h}(s)$ depends only on $\theta_h$.
- **Unnormalized vs. Discounted-Average Objectives ($\gamma \in (0, 1]$):** Let $\rho$ be an initial state distribution supported on $\mathcal{S}_1 \cup \dots \cup \mathcal{S}_H$, with restriction $\rho_h(M) := \rho(M \cap \mathcal{S}_h)$ to stage $h$. For any policy $\pi$ and $\gamma \in (0, 1]$, define the **finite-horizon expected cost** and **unnormalized stagewise visitation measures**:
  $$L(\pi) := \mathbb{E}_{s_0 \sim \rho}\bigl[J_\pi(s_0)\bigr] = \sum_{h=1}^H \int_{\mathcal{S}_h} J_\pi(s)\,\rho_h(ds), \tag{2.1}$$
  $$\nu_{\pi, h}(M) := \mathbb{E}^\pi_\rho\!\left[\sum_{t=0}^{H-1} \gamma^t \mathbf{1}(s_t \in M)\right], \qquad M \subseteq \mathcal{S}_h, \; h = 1, \dots, H. \tag{2.2}$$
  For $\gamma \in (0, 1)$, Bhandari & Russo's discounted average objective $\ell(\pi) = (1-\gamma)L(\pi)$ and discounted occupancy measure $\eta_\pi|_{\mathcal{S}_h} = (1-\gamma)\nu_{\pi, h}$ differ from $(L, \nu_\pi)$ solely by the positive scalar $(1 - \gamma)$. All results below hold for **all $\gamma \in (0, 1]$** (eliminating any artificial $(1-\gamma)^{-1}$ singularity as $\gamma \to 1$), and immediately translate to $\ell(\pi)$ for $\gamma \in (0, 1)$ with all dimensionless constants $D_h, C_h^\star, \Lambda_h, C_{\mathrm{FH}}, K_{\mathrm{FH}}$ identically invariant.
- **Stagewise Bellman Objectives & Policy Gradient:** For any measure $\nu = (\nu_1, \dots, \nu_H)$ on $\mathcal{S}_1 \cup \dots \cup \mathcal{S}_H$ and value function $J$, define $\mathcal{B}_h(\bar\theta_h \mid \nu, J) := \int_{\mathcal{S}_h} (T_{\pi_{\bar\theta_h}} J)(s)\,\nu_h(ds)$. Under Condition 0 (differentiability), Bhandari–Russo Lemma 6 gives for every $h \in \{1, \dots, H\}$:
  $$g_h(\theta) := \nabla_{\theta_h} L(\theta) = \nabla_{\bar\theta_h}\mathcal{B}_h(\bar\theta_h \mid \nu_{\pi_\theta}, J_{\pi_\theta})\Big|_{\bar\theta_h = \theta_h}. \tag{2.3}$$
- **Definition 2 (Bhandari–Russo $(c, \mu)$-Gradient Dominance):** A differentiable function $\phi : X \to \mathbb{R}$ on a convex set $X \subseteq \mathbb{R}^d$ is $(c, \mu)$-gradient dominated ($c > 0, \mu \ge 0$) if for all $x \in X$:
  $$\phi(x) - \inf_{x' \in X} \phi(x') \;\le\; -\inf_{v \in X}\left\{c\langle \nabla \phi(x), v - x\rangle + \frac{\mu}{2}\|v - x\|_2^2\right\}. \tag{2.4}$$

---

## 2.1 Exact Finite-Horizon Structural Identities

**Lemma 2.1 (Exact Visitation Recursion, PDL Identity, and Value-Error Control).**
*Assume Condition 3 and $\gamma \in (0, 1]$. For every policy $\pi = \pi_\theta$:*
1. *(Exact forward balance)* $\nu_{\pi, 1} = \rho_1$, and for $1 \le h \le H - 1$ and every measurable $M \subseteq \mathcal{S}_{h+1}$:
   $$\nu_{\pi, h+1}(M) = \rho_{h+1}(M) + \gamma \int_{\mathcal{S}_h} P(M \mid s, \pi_h(s))\,\nu_{\pi, h}(ds) \;\ge\; \max\!\left\{\rho_{h+1}(M),\, \gamma (P^{\pi_h}_* \nu_{\pi, h})(M)\right\}. \tag{2.5}$$
2. *(Exact Performance Difference Identities)* For any optimal policy $\pi^\star$,
   $$L(\pi) - L(\pi^\star) = \sum_{h=1}^H \int_{\mathcal{S}_h} \bigl(J_\pi(s) - (T_{\pi^\star} J_\pi)(s)\bigr)\,\nu_{\pi^\star, h}(ds) = \sum_{h=1}^H \int_{\mathcal{S}_h} \bigl(Q^\star(s, \pi_h(s)) - J^\star(s)\bigr)\,\nu_{\pi, h}(ds). \tag{2.6}$$
3. *(Zero-constant backward value-error recursion)* Define $e_h(\theta) := \int_{\mathcal{S}_h} (J_{\pi_\theta}(s) - J^\star(s))\,\nu_{\pi_\theta, h}(ds) \ge 0$ (with $e_{H+1}(\theta) := 0$) and $\delta_h^\star(\theta) := \int_{\mathcal{S}_h} (Q^\star(s, \pi_{\theta_h}(s)) - J^\star(s))\,\nu_{\pi_\theta, h}(ds) \ge 0$. Then
   $$e_h(\theta) \;\le\; \delta_h^\star(\theta) + e_{h+1}(\theta) \quad (\forall h = 1, \dots, H), \tag{2.7}$$
   *and consequently, with zero distribution-mismatch constant:*
   $$0 \;\le\; e_h(\theta) \;\le\; \sum_{j=h}^H \delta_j^\star(\theta) \;\le\; \sum_{j=1}^H \delta_j^\star(\theta) = L(\pi_\theta) - L(\pi^\star), \qquad \forall h = 1, \dots, H. \tag{2.8}$$

*Proof.*
1. By Condition 3, a trajectory visits $\mathcal{S}_{h+1}$ at step $t = 0$ (weight $\rho_{h+1}$) or at step $t \ge 1$ immediately after visiting $\mathcal{S}_h$ at step $t - 1$ (weight $\gamma P^{\pi_h}_* \nu_{\pi, h}$), yielding (2.5).
2. Telescoping $J_\pi(s) - J_{\pi^\star}(s) = (T_\pi J_{\pi^\star} - J_{\pi^\star})(s) + \gamma (P^{\pi}(J_\pi - J_{\pi^\star}))(s)$ along $\pi$ (and symmetrically along $\pi^\star$) with $J_\pi(\tau) = J^\star(\tau) = 0$ yields both equalities in (2.6).
3. For every $s \in \mathcal{S}_h$, $J_{\pi_\theta}(s) - J^\star(s) = (Q^\star(s, \pi_{\theta_h}(s)) - J^\star(s)) + \gamma \int_{\mathcal{S}_{h+1}} (J_{\pi_\theta}(s') - J^\star(s'))\,P(ds' \mid s, \pi_{\theta_h}(s))$. Integrating against $\nu_{\pi_\theta, h}$ and using $\gamma P^{\pi_{\theta_h}}_* \nu_{\pi_\theta, h} \preceq \nu_{\pi_\theta, h+1}$ from (2.5) gives (2.7). Unrolling from $h = H$ down to $1$ and using $\delta_j^\star \ge 0$ with (2.6) gives (2.8). $\square$

**Lemma 2.2 (Telescoping Product Identity).**
*For any nonnegative scalars $\alpha_1, \dots, \alpha_{H-1} \ge 0$ and any $j \in \{1, \dots, H\}$:*
$$1 + \sum_{h=1}^{j-1} \alpha_h \prod_{k=h+1}^{j-1}(1 + \alpha_k) \;=\; \prod_{k=1}^{j-1}(1 + \alpha_k). \tag{2.9}$$

*Proof.* Set $\Pi_m := \prod_{k=m}^{j-1}(1 + \alpha_k)$ for $1 \le m \le j$ ($\Pi_j = 1$). Then $\Pi_h - \Pi_{h+1} = \alpha_h \Pi_{h+1}$, so $1 + \sum_{h=1}^{j-1}\alpha_h \Pi_{h+1} = \Pi_j + (\Pi_1 - \Pi_j) = \Pi_1$. $\square$

---

## 2.2 Regime A: Closed / Policy-Complete Finite-Horizon Classes

**Theorem 2.1 (Sharp Finite-Horizon Gradient Dominance for Closed Non-Stationary Classes).**
*Assume Condition 3 ($\gamma \in (0, 1]$), Condition 0, Condition 1 (closure under policy improvement: $\min_{\theta'_h \in \Theta_h} \mathcal{B}_h(\theta'_h \mid \nu_\pi, J_\pi) = \int_{\mathcal{S}_h} (T J_\pi)\,d\nu_{\pi, h}$), and stagewise Condition 2.B (for every $\pi \in \Pi_\Theta$ and $h$, $\bar\theta_h \mapsto \mathcal{B}_h(\bar\theta_h \mid \nu_\pi, J_\pi)$ is $(c_h, \mu_h)$-gradient dominated on $\Theta_h$). Define*
$$D_h(\theta) := \left\|\frac{d\nu_{\pi^\star, h}}{d\nu_{\pi_\theta, h}}\right\|_\infty \;\le\; \left\|\frac{d\nu_{\pi^\star, h}}{d\rho_h}\right\|_\infty =: C_h^\star, \qquad C^\star := \max_{1 \le h \le H} C_h^\star.$$
*Then for every $\theta \in \Theta$:*
$$L(\pi_\theta) - L(\pi^\star) \;\le\; \sum_{h=1}^H D_h(\theta)\left(-\inf_{v_h \in \Theta_h}\left\{c_h\langle \nabla_{\theta_h} L(\theta), v_h - \theta_h\rangle + \frac{\mu_h}{2}\|v_h - \theta_h\|_2^2\right\}\right). \tag{2.10}$$
*In particular, if $C^\star < \infty$, then $L(\cdot)$ is **$(C^\star c_{\max},\, C^\star \mu_{\min})$-gradient dominated** on $\Theta$ (with $c_{\max} := \max_h c_h$, $\mu_{\min} := \min_h \mu_h$), for **all $\gamma \in (0, 1]$ including $\gamma = 1$**.*

*Proof.* By Lemma 2.1(2) (first equality of (2.6)), $T_{\pi^\star} J_{\pi_\theta} \succeq T J_{\pi_\theta}$, $J_{\pi_\theta} - T J_{\pi_\theta} \succeq 0$, Radon–Nikodym, and Condition 1:
$$L(\pi_\theta) - L(\pi^\star) \le \sum_{h=1}^H D_h(\theta)\Bigl(\mathcal{B}_h(\theta_h \mid \nu_{\pi_\theta}, J_{\pi_\theta}) - \min_{\theta'_h \in \Theta_h}\mathcal{B}_h(\theta'_h \mid \nu_{\pi_\theta}, J_{\pi_\theta})\Bigr).$$
Applying stagewise $(c_h, \mu_h)$-gradient dominance with (2.3) proves (2.10). At any $v_h \in \Theta_h$ achieving nonnegative $c_h\langle g_h, \theta_h - v_h\rangle - \frac{\mu_h}{2}\|v_h - \theta_h\|_2^2 \ge 0$, necessarily $\langle g_h, \theta_h - v_h\rangle \ge 0$, so replacing $(c_h, \mu_h)$ by $(c_{\max}, \mu_{\min})$ can only increase the supremum. Bounding $D_h(\theta) \le C^\star$ (via $\nu_{\pi_\theta, h} \succeq \rho_h$ from (2.5)) and using separability of $\Theta = \Theta_1 \times \dots \times \Theta_H$ completes the proof. $\square$

**Corollary 2.1 (Horizon Scaling & Tabular Direct Parameterization).**
1. *Stage-exploratory $\rho = \frac{1}{H}\sum_{h=1}^H \tilde\rho_h$ (each $\tilde\rho_h \in \Delta(\mathcal{S}_h)$):* Since $\nu_{\pi^\star, h}(\mathcal{S}_h) \le h/H$ while $\rho_h(\mathcal{S}_h) = 1/H$, $C_h^\star \le h \max_{1 \le j \le h}\|d(P^{\pi^\star}_{j \to h}\tilde\rho_j)/d\tilde\rho_h\|_\infty = O(H)$—completely free of $(1-\gamma)^{-1}$ even as $\gamma \to 1$.
2. *Tabular direct parameterization ($\Theta_h = \Delta(\mathcal{A})^{\mathcal{S}_h}$):* Each $\mathcal{B}_h(\cdot \mid \nu_\pi, J_\pi)$ is linear ($(1, 0)$-GD), so $L(\cdot)$ is $(C^\star, 0)$-GD on $\Theta$ with $\operatorname{diam}(\Theta) \le \sqrt{2\sum_{h=1}^H |\mathcal{S}_h|}$. Combining Theorem 2.1 with Xiao's Lemma 5 and Theorem 4 (`2201.07443v2`) yields global $O(1/T)$ convergence of projected policy gradient with polynomial $H$-dependence and zero $(1-\gamma)^{-1}$ blow-up.

---

## 2.3 Regime B: Non-Closed Policy Classes under Optimal-Value Regularity Only

In the core setting of Bhandari & Russo Section 5.4 (Theorem 3, pp. 17–18), $\Pi_\Theta$ is **not** closed under policy improvement (only $\pi^\star = \pi_{\theta^\star} \in \Pi_\Theta$ is assumed) and regularity is imposed **only** on $\mathcal{B}_h(\cdot \mid \nu, J^\star)$.

- **Condition 4' (Quantitative Optimal-Value Gradient Dominance):** For each $h \in \{1, \dots, H\}$, there exist constants $c_h > 0, \mu_h \ge 0$ such that for every $\pi \in \Pi_\Theta$, the map $\bar\theta_h \mapsto \mathcal{B}_h(\bar\theta_h \mid \nu_\pi, J^\star)$ is $(c_h, \mu_h)$-gradient dominated on $\Theta_h$.
- **Condition 5 (Kernel-Gradient Sensitivity, KGS):** For each $h \in \{1, \dots, H - 1\}$, there exists $\Lambda_h \ge 0$ such that for every $\theta \in \Theta$ and every nonnegative measurable function $w : \mathcal{S}_{h+1} \to [0, \infty)$,
  $$\left\|\left.\nabla_{\bar\theta_h}\right|_{\bar\theta_h = \theta_h}\!\left[\int_{\mathcal{S}_h}\int_{\mathcal{S}_{h+1}} w(s')\,P(ds' \mid s, \pi_{\bar\theta_h}(s))\,\nu_{\pi_\theta, h}(ds)\right]\right\|_2 \;\le\; \Lambda_h \int_{\mathcal{S}_{h+1}} w(s')\,\nu_{\pi_\theta, h+1}(ds'). \tag{KGS}$$

#### Verification of (KGS) and Condition 4' in Concrete Policy Classes
1. *Tabular direct parameterization ($\pi_{\theta_h}(a \mid s) = \theta_{h, s, a}$):* Since $\nu_{\pi_\theta, h}(\mathcal{S}_h) \le 1$, $\Lambda_h \le \frac{\sqrt{|\mathcal{A}|}}{\min_{s'} \rho_{h+1}(s')}$, explicitly $\theta$-independent.
2. *Score-function / softmax policies with $\|\nabla_{\theta_h}\log \pi_{\theta_h}(a \mid s)\|_2 \le B_h$:* Using $\gamma P^{\pi_{\theta_h}}_* \nu_{\pi_\theta, h} \preceq \nu_{\pi_\theta, h+1}$ and the triangle inequality gives **$\Lambda_h \le B_h / \gamma$**, completely independent of $|\mathcal{S}|$ and $\rho$.
3. *Finite-horizon inventory control with base-stock policies (Bhandari–Russo Example 8):* Consider $\pi_{\theta_h}(x) = \max(0, \theta_h - x)$ on $\Theta_h = [0, 2w_{\max}]$, state interval $I = [-w_{\max}, 2w_{\max}]$ with exploratory density $\rho_{h+1}$ bounded away from $0$ on $I$, and demand $W$ supported on $[0, w_{\max}]$ with density $f_W \in C^1(\mathbb{R})$ (equivalently $f_W \in C^1([0, w_{\max}])$ with $f_W(0) = f_W(w_{\max}) = 0$, e.g. $\mathrm{Beta}(3, 3)$).
   - *(KGS):* Splitting the outer integral at $x = \theta_h$ cancels Leibniz boundary terms at $x = \theta_h$, while $f_W(0) = f_W(w_{\max}) = 0$ eliminates boundary terms in $x'$ (which would otherwise blow up in $L^1(\nu_{\pi_\theta, h+1})$ for discontinuous densities like $\mathrm{Uniform}[0, 1]$), yielding $\Lambda_h \le \sup_{x' \in I,\, \theta_h \in \Theta_h} \frac{|f'_W(\theta_h - x')|}{\rho_{h+1}(x')} < \infty$.
   - *(Condition 4'):* Let $G_h(y) := c y + \mathbb{E}[b(y - W)_+ + p(W - y)_+ + \gamma J^\star_{h+1}(y - W)]$ (convex and $C^1$ with minimizer $\theta_h^\star \in \Theta_h$). Then $\mathcal{B}'_h(\bar\theta_h \mid \nu_\pi, J^\star) = \nu_{\pi, h}([-w_{\max}, \bar\theta_h])\,G'_h(\bar\theta_h)$ and $\mathcal{B}_h(\bar\theta_h \mid \nu_\pi, J^\star) - \mathcal{B}_h(\theta_h^\star \mid \nu_\pi, J^\star) \le W_h(\bar\theta_h)(G_h(\bar\theta_h) - G_h(\theta_h^\star))$ where $W_h(\bar\theta_h) := \nu_{\pi, h}([-w_{\max}, \max(\bar\theta_h, \theta_h^\star)]) \le 1$. By convexity of $G_h$ and $\nu_{\pi, h}([-w_{\max}, \bar\theta_h]) \ge \rho_h([-w_{\max}, 0]) > 0$, global degree-1 Condition 4' holds with $c_h = \frac{1}{\rho_h([-w_{\max}, 0])}$, $\mu_h = 0$. On any interval around $\theta_h^\star$ where $G_h$ is $\alpha_h$-strongly convex (e.g. from $G''_h(y) \ge (b+p)f_W(y)$), degree-2 Condition 4' holds with $c_h = \frac{1}{\rho_h([-w_{\max}, 0])}$ and $\mu_h = \rho_h([-w_{\max}, 0])\alpha_h$.

**Theorem 2.2 (Finite-Horizon Gradient Dominance without Policy-Improvement Closure).**
*Assume Condition 3 ($\gamma \in (0, 1]$), Condition 0, $\pi^\star \in \Pi_\Theta$, Condition 4', and Condition 5 (KGS). Define*
$$s_h(\theta) := \sup_{v_h \in \Theta_h} \langle \nabla_{\theta_h} L(\theta), \theta_h - v_h\rangle, \qquad \sigma_h(\theta; c, \mu) := -\inf_{v_h \in \Theta_h}\left\{c\langle \nabla_{\theta_h} L(\theta), v_h - \theta_h\rangle + \frac{\mu}{2}\|v_h - \theta_h\|_2^2\right\}.$$

1. **(Degree-1 Global Gradient Dominance: $\mu_h = 0$, $R_h := \operatorname{diam}(\Theta_h) < \infty$).**
   *For every $\theta \in \Theta$:*
   $$L(\pi_\theta) - L(\pi^\star) \;\le\; \sum_{j=1}^H \left(\prod_{k=1}^{j-1}(1 + \gamma c_k R_k \Lambda_k)\right) c_j s_j(\theta). \tag{2.11}$$
   *Hence $L(\cdot)$ is $(C_{\mathrm{FH}}, 0)$-gradient dominated on $\Theta$ with*
   $$C_{\mathrm{FH}} := \max_{1 \le j \le H} c_j \prod_{k=1}^{j-1}\bigl(1 + \gamma c_k R_k \Lambda_k\bigr). \tag{2.12}$$

2. **(Degree-2 Global Bounded-Gap & Horizon-Free Local PL: $\mu_h > 0$).**
   *Fix any $\lambda \in (0, 1)$ and any sublevel set $\mathcal{S}_{\Delta_{\max}} := \{\theta \in \Theta : L(\pi_\theta) - L(\pi^\star) \le \Delta_{\max}\}$. Set $\beta_k := \frac{\gamma^2 c_k^2 \Lambda_k^2}{2\lambda \mu_k}\Delta_{\max}$ for $k = 1, \dots, H - 1$ and $K_{\mathrm{FH}} := \prod_{k=1}^{H-1}(1 + \beta_k)$. Then for every $\theta \in \mathcal{S}_{\Delta_{\max}}$:*
   $$L(\pi_\theta) - L(\pi^\star) \;\le\; \sum_{j=1}^H \left(\prod_{k=1}^{j-1}(1 + \beta_k)\right)\sigma_j\bigl(\theta; c_j, (1-\lambda)\mu_j\bigr), \tag{2.13}$$
   *so $L(\cdot)$ is $(K_{\mathrm{FH}} c_{\max}, K_{\mathrm{FH}}(1-\lambda)\mu_{\min})$-gradient dominated on $\mathcal{S}_{\Delta_{\max}}$.*
   - **Horizon-Free Local PL Basin:** *With $\lambda = \frac{1}{2}$, $H \ge 2$, and $\Gamma := \max_{1 \le k \le H-1} \frac{\gamma^2 c_k^2 \Lambda_k^2}{\mu_k} > 0$ (if $H = 1$ or $\Gamma = 0$, $K_{\mathrm{FH}} = 1$ globally), inside*
     $$\mathcal{S}_{\Delta_0} := \left\{\theta \in \Theta : L(\pi_\theta) - L(\pi^\star) \le \Delta_0 := \frac{1}{H\Gamma}\right\}, \tag{2.14}$$
     *we have $\beta_k \le \frac{1}{H}$ and hence $K_{\mathrm{FH}} \le (1 + \frac{1}{H})^{H-1} < e$. Thus $L(\cdot)$ is $(e c_{\max}, \frac{e\mu_{\min}}{2})$-gradient dominated on $\mathcal{S}_{\Delta_0}$, with amplification factor $e < 2.72$ independent of $H$.*

*Proof.* Set $g_h^\star(\theta) := \nabla_{\bar\theta_h}\mathcal{B}_h(\bar\theta_h \mid \nu_{\pi_\theta}, J^\star)\big|_{\bar\theta_h = \theta_h}$ and $\Delta_h(\theta) := g_h(\theta) - g_h^\star(\theta)$. Since $\pi^\star \in \Pi_\Theta$, $\mathcal{B}_h(\theta_h \mid \nu_{\pi_\theta}, J^\star) - \min_{\theta'_h \in \Theta_h}\mathcal{B}_h(\theta'_h \mid \nu_{\pi_\theta}, J^\star) = \delta_h^\star(\theta)$. By (2.3) and Condition 5 (KGS) applied to $w(s') := J_{\pi_\theta}(s') - J^\star(s') \ge 0$,
$$\|\Delta_h(\theta)\|_2 \;\le\; \gamma \Lambda_h e_{h+1}(\theta) \qquad (1 \le h \le H - 1), \qquad \Delta_H(\theta) = 0. \tag{2.15}$$
- *Part (1):* Condition 4', Cauchy–Schwarz, $\operatorname{diam}(\Theta_h) = R_h$, and (2.15) yield $\delta_h^\star(\theta) \le c_h s_h(\theta) + \alpha_h e_{h+1}(\theta)$ with $\alpha_h := \gamma c_h R_h \Lambda_h$. Substituting into Lemma 2.1(3) (Eq. (2.7)) gives $e_h(\theta) \le c_h s_h(\theta) + (1 + \alpha_h) e_{h+1}(\theta)$ ($e_{H+1} = 0$). Unrolling from $h = H$ down to $1$, substituting into $\delta_h^\star(\theta)$, and summing over $h = 1, \dots, H$ via Lemma 2.1(2) and Lemma 2.2 yields (2.11)–(2.12).
- *Part (2):* Completing the square in $v_h - \theta_h$ splits $-c_h\langle g_h^\star, v_h - \theta_h\rangle - \frac{\mu_h}{2}\|v_h - \theta_h\|_2^2 \le \sigma_h(\theta; c_h, (1-\lambda)\mu_h) + \frac{c_h^2}{2\lambda\mu_h}\|\Delta_h(\theta)\|_2^2$. Applying (2.15) and Lemma 2.1(3) ($0 \le e_{h+1}(\theta) \le \Delta_{\max}$ on $\mathcal{S}_{\Delta_{\max}}$) gives $\delta_h^\star(\theta) \le \sigma_h(\theta; c_h, (1-\lambda)\mu_h) + \beta_h e_{h+1}(\theta)$. The identical backward unrolling and telescoping sum give (2.13), and setting $\lambda = \frac{1}{2}$, $\Delta_{\max} = \frac{1}{H\Gamma}$ yields $\beta_k \le \frac{1}{H}$ and $K_{\mathrm{FH}} \le (1 + \frac{1}{H})^{H-1} < e$. $\square$

---

## 2.4 Matching Exponential-in-$H$ Lower Bounds

**Theorem 2.3 (Sharp Exponential-in-$H$ Lower Bounds).**
1. **(Necessity of Stage-Exploratory $\rho$, even for Closed Tabular MDPs).** *For any $\alpha \in (0, 1)$ and every horizon $H \ge 2$, there exists a 2-state-per-stage undiscounted ($\gamma = 1$) tabular finite-horizon MDP ($\mathcal{S}_h = \{0_h, 1_h\}$, $\Theta_h = [0, 1]$, per-stage costs in $[0, 2/\alpha]$, closed under policy improvement, linear $\mathcal{B}_h$) with episodic start distribution $\rho(1_1) = 1$, such that at $\theta = (1, \dots, 1)$:*
   $$\frac{L(\theta) - L(\theta^\star)}{\max_{v \in \Theta}\langle \nabla L(\theta), \theta - v\rangle} \;\ge\; \frac{1}{2}\left(\frac{1}{1 - \alpha}\right)^{H-1}. \tag{2.16}$$
2. **(Intrinsic Exponential Blow-up without Policy-Improvement Closure, even under Full-Support Stage-Exploratory $\rho$).** *Fix any $\gamma \in (0, 1]$, any $\Lambda > 1/\gamma$, and any $r \in (\frac{1}{\gamma\Lambda}, 1)$. For every horizon $H \ge 2$, there exists an explicit 3-state-per-stage layered MDP ($\mathcal{S}_h = \{A_h, B_h, 0_h\}$) with bounded per-stage costs $g \in [0, 1]$, full-support stage-exploratory initial distribution $\rho_h(0_h) = \frac{1}{2H}$, $\rho_h(A_h) = \frac{\varepsilon}{2H}$, $\rho_h(B_h) = \frac{1-\varepsilon}{2H}$ ($\varepsilon := \frac{1}{\Lambda + 1}$) strictly satisfying Assumption 3 ($\eta_\pi \ll \rho$) with*
   $$\left\|\frac{d\nu_\pi}{d\rho}\right\|_\infty \le \max\!\left(\Lambda + 1,\; \min\!\left(2H,\, \frac{2}{1 - \gamma}\right)\right)$$
   *(strictly $H$-independent for $\gamma < 1$, linear in $H$ at $\gamma = 1$, and $\nu_{\pi, h}(s)/\rho_h(s) \le \Lambda + 1$ uniformly on $\{A_h, B_h\}$), state-shared product class $\Theta = [0, 1]^H$ ($R_h = 1$) containing $\theta^\star = 0$ ($L(\theta^\star) = 0$), linear $\mathcal{B}_h(\cdot \mid \nu, J^\star)$ ($c_h = 1, \mu_h = 0$), and uniform KGS $\Lambda_h \le \Lambda$ for all $\gamma \in (0, 1]$, such that at $\theta = (1, \dots, 1)$, $s_h(\theta) = 0$ for all $h < H$ and*
   $$\frac{L(\theta) - L(\theta^\star)}{\max_{v \in \Theta}\langle \nabla L(\theta), \theta - v\rangle} \;=\; \frac{1 - r^H}{(1 - r) r^{H-1}} \;\xrightarrow{r \downarrow (\gamma\Lambda)^{-1}}\; \frac{(\gamma\Lambda)^H - 1}{\gamma\Lambda - 1} = \Omega\bigl((\gamma\Lambda)^{H-1}\bigr). \tag{2.17}$$
   *Moreover, for any $\mu_0 > 0$ with $\gamma\Lambda > \frac{1+\mu_0}{1+\mu_0/2}$ and any $r \in (\frac{1+\mu_0}{\gamma\Lambda(1+\mu_0/2)}, 1)$, replacing $g(A_h, \theta_h)$ by the normalized strongly convex cost $\frac{r^{h-1}}{1+\mu_0/2}(\theta_h + \frac{\mu_0}{2}\theta_h^2) \in [0, 1]$ (with stagewise strong-convexity modulus $\mu_h = \Theta(r^{h-1}/H)$) yields a degree-2 global gradient-dominance lower bound of $\Omega\bigl(H(\gamma\Lambda\frac{1+\mu_0/2}{1+\mu_0})^{2(H-1)}\bigr)$ as $r \downarrow \frac{1+\mu_0}{\gamma\Lambda(1+\mu_0/2)}$ (recovering $\Omega(H(\gamma\Lambda)^{2(H-1)})$ when $\mu_0 = O(1/H)$).*

*Proof.*
1. *Part (1):* Let $0_h$ be costless absorbing ($0_h \to 0_{h+1}$). At $1_h$, policy $\theta_h \in [0, 1]$ incurs cost $\theta_h$ ($h < H$) and $\frac{2}{\alpha}\theta_H$ ($h = H$), transitioning to $1_{h+1}$ with probability $1 - \alpha\theta_h$ and to $0_{h+1}$ with probability $\alpha\theta_h$. At $\theta = (1, \dots, 1)$, $J_\theta(1_h) = \frac{1}{\alpha} + (1-\alpha)^{H-h}\frac{1}{\alpha} > \frac{1}{\alpha}$, so $\frac{\partial L}{\partial \theta_h} = \nu_{\theta, h}(1_h)(1 - \alpha J_\theta(1_{h+1})) < 0$ for all $h < H$, forcing $s_h(\theta) = 0$ for $h < H$. Meanwhile $s_H(\theta) = \frac{2}{\alpha}(1-\alpha)^{H-1}$ and $L(\theta) = J_\theta(1_1) > \frac{1}{\alpha}$, yielding (2.16).
2. *Part (2):* Let $0_h$ be costless absorbing ($0_h \to 0_{h+1}$). At $A_h$, $\theta_h \in [0, 1]$ incurs cost $g(A_h, \theta_h) = r^{h-1}\theta_h \in [0, 1]$ and transitions deterministically to $0_{h+1}$. At $B_h$ ($h < H$), cost is $0$, transitioning to $A_{h+1}$ with probability $1 - \theta_h$ and to $0_{h+1}$ with probability $\theta_h$ ($B_H \to \tau$ with cost $0$). Then $\theta^\star = 0$ gives $J^\star \equiv 0$, $\nu_{\theta, h}(B_h) = \frac{1-\varepsilon}{2H}$, $\nu_{\theta, h}(A_h) \in [\frac{\varepsilon}{2H}, \frac{\varepsilon + \gamma(1-\varepsilon)}{2H}]$, and $\nu_{\theta, h}(0_h) \le \nu_{\theta, h}(\mathcal{S}_h) \le \frac{1}{H}\min(H, \frac{1}{1-\gamma})$, proving the full-state density-ratio bound. For any $w : \mathcal{S}_{h+1} \to [0, \infty)$, $|w(0_{h+1}) - w(A_{h+1})| \le \max(w(0_{h+1}), w(A_{h+1}))$ gives KGS with $\Lambda_h \le \max(\frac{1-\varepsilon}{\varepsilon}, 1 - \varepsilon) = \Lambda$ for all $\gamma \in (0, 1]$. At $\theta = (1, \dots, 1)$, $\frac{\partial L}{\partial \theta_h} = \frac{r^{h-1}}{2H}(\varepsilon - \gamma(1-\varepsilon)r) < 0$ for all $h < H$ (since $r > \frac{1}{\gamma\Lambda}$), forcing $s_h(\theta) = 0$ ($h < H$), while $s_H(\theta) = \frac{\varepsilon}{2H}r^{H-1}$ and $L(\theta) = \frac{\varepsilon(1-r^H)}{2H(1-r)}$, proving (2.17). Under the normalized strongly convex modification $g(A_h, \theta_h) = \frac{r^{h-1}}{1+\mu_0/2}(\theta_h + \frac{\mu_0}{2}\theta_h^2)$, $\frac{\partial L}{\partial \theta_h} < 0$ still forces $\sigma_h(\theta; c, \mu) = 0$ for all $h < H$, while $\sigma_H(\theta; c, \mu) \le \frac{c^2}{2\mu}(\frac{\varepsilon}{2H}r^{H-1}\frac{1+\mu_0}{1+\mu_0/2})^2$ yields $\frac{L(\theta) - L(\theta^\star)}{\sum_h \sigma_h(\theta; c, \mu)} \ge \frac{4\mu}{c^2\varepsilon(1-r)}(\frac{1+\mu_0/2}{1+\mu_0})^2 H\frac{1-r^H}{r^{2(H-1)}}$. $\square$
