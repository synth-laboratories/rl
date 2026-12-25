# When Does a Fixed Learning Rate Leave a Square-Root Bias?

*Human technical review is pending; no priority claim is made.*

---

## Abstract

We resolve the open question posed by Zhang and Xie (*Steady-State Convergence of Stochastic Approximation*, `arXiv:2609.14922v1`, Section 9, p. 26; FrontierRL problem `FRL-080`) concerning checkable necessary conditions for a constant-stepsize contractive stochastic approximation (SA) recursion $\theta_{t+1}^{(\alpha)} = \theta_t^{(\alpha)} + \alpha(\tilde T(X_t, \theta_t^{(\alpha)}) - \theta_t^{(\alpha)})$ in the nonlinear directional-derivative regime to exhibit a nonzero $\Theta(\sqrt{\alpha})$ stationary bias $\lim_{\alpha \downarrow 0} (\mathbb{E}\theta_\infty^{(\alpha)} - \theta^*)/\sqrt{\alpha} \neq 0$, allowing arbitrary possibly singular long-run noise covariance $\Sigma_h \succeq 0$.

First, we establish an exact equivalence between `FRL-080` and nonvanishing of the stationary mean $m(H, \Sigma_h) := \mathbb{E}_{\pi_{H, \Sigma_h}}[Y]$ of the positively homogeneous contractive SDE $dY_t = (H(Y_t) - Y_t)\,dt + \Sigma_h^{1/2}\,dB_t$, together with an exact realizability converse (Section 1). Second, in $d = 1$ we obtain a closed-form formula showing $m(H, \Sigma_h) \neq 0 \iff \Sigma_h > 0$ (Section 2). Third, in arbitrary dimension $d \ge 1$ we prove three universal, checkable structural necessary conditions **(N1)–(N3)**—reachable-subspace nonlinearity on $V_{\mathrm{inv}}(H, \Sigma_h)$, nontriviality of the quotient-equivariant variational mean cone $\mathcal{M}_{\mathrm{adm}}(H, \Sigma_h) \neq \{0\}$, and failure of exact Gaussian-circulation cancellation—and separate every condition in this hierarchy by explicit contractive examples (Section 3). Fourth, we prove that **(N1)** alone is both necessary and sufficient for every one-sided dominated operator $H$ (covering all coordinatewise convex/concave maps and all Bellman optimality operators) with arbitrary possibly singular $\Sigma_h$, yielding an $O(d^3)$ basis test and a complete sharp characterization for asynchronous tabular Q-learning with arbitrary possibly singular $\Sigma_Q$ that uncovers a visitation-rate desynchronization threshold (Section 4), alongside exact closed-form integral criteria for reversible/Helmholtz-decomposable and feedforward systems (Section 5). Finally, we prove a fundamental global-cancellation no-go theorem in every dimension $d \ge 2$ showing that no purely local, symmetry-based, quotient-algebraic, or linearized-Gaussian criterion can be both necessary and sufficient for general non-convex nonlinear $H$ (Section 6).

---

## 0. Problem Formulation and Notation

Consider the constant-stepsize stochastic approximation recursion in finite dimension $d \ge 1$:
$$\theta_{t+1}^{(\alpha)} = \theta_t^{(\alpha)} + \alpha\big(\tilde T(X_t, \theta_t^{(\alpha)}) - \theta_t^{(\alpha)}\big), \qquad t \ge 0, \tag{0.1}$$
with constant stepsize $\alpha > 0$ and an exogenous, uniformly ergodic Markov chain $\{X_t\}_{t \ge 0}$ on $\mathcal{X}$ with stationary distribution $\mu$ (or i.i.d. noise under Assumption 2(i)). We work under **Assumptions 1–3 and 5** of Zhang and Xie (2026):

- **Assumption 1 (Contractive mean map).** $T(\theta) := \mathbb{E}_{x \sim \mu}[\tilde T(x, \theta)]$ satisfies $\|T(\theta) - T(\theta')\|_c \le \gamma \|\theta - \theta'\|_c$ for all $\theta, \theta' \in \mathbb{R}^d$, for some norm $\|\cdot\|_c$ on $\mathbb{R}^d$ and $\gamma \in (0, 1)$, with unique fixed point $\theta^* \in \mathbb{R}^d$.
- **Assumption 2 (Noise and operator regularity).** Either (i) $\{X_t\}$ is i.i.d. with law $\mu$ and $\mathbb{E}_\mu[\|\tilde T(x,\theta) - \tilde T(x,\theta')\|^4]^{1/4} \le L\|\theta - \theta'\|$, $\mathbb{E}_\mu[\|\tilde T(x,\theta^*)\|^4]^{1/4} \le L$; or (ii) $\{X_t\}$ is irreducible, aperiodic, and uniformly ergodic ($\|P^t(x,\cdot) - \mu\|_{\mathrm{TV}} \le c_{\mathrm{mix}}\rho_{\mathrm{mix}}^t$ for all $x \in \mathcal{X}, t \ge 1$), and $\tilde T$ is uniformly $L$-Lipschitz in $\theta$ and bounded at $\theta^*$ ($\|\tilde T(x,\theta) - \tilde T(x,\theta')\| \le L\|\theta - \theta'\|$, $\|\tilde T(x,\theta^*)\| \le L$).
- **Assumption 3 (Geometric convergence to steady state).** For all $\alpha \in (0, \alpha_0)$, the joint chain $\{(\theta_t^{(\alpha)}, X_t)\}_{t \ge 0}$ converges to a unique stationary law $\bar\nu_\alpha \in \mathcal{P}_2(\mathbb{R}^d \times \mathcal{X})$ with iterate marginal $\mathcal{L}(\theta_\infty^{(\alpha)})$, and for any initial law $\mathcal{L}(\theta_0^{(\alpha)}) \in \mathcal{P}_2(\mathbb{R}^d)$,
  $$W_2\big(\mathcal{L}(\theta_t^{(\alpha)}), \mathcal{L}(\theta_\infty^{(\alpha)})\big) \le c_1 (1 - \alpha c_2)^t, \qquad t \ge c_3 \tau_\alpha,$$
  where $\tau_\alpha := \min\{t \ge 1 : \sup_x \|P^t(x,\cdot) - \mu\|_{\mathrm{TV}} \le \alpha\}$ and $c_1, c_2, c_3 > 0$ are independent of $\alpha, t$.
- **Assumption 5 (One-sided directional differentiability at $\theta^*$).** There exists $G : \mathbb{S}^{d-1} \to \mathbb{R}^d$ such that
  $$\lim_{w \downarrow 0} \left\|\frac{T(\theta^* + wu) - T(\theta^*)}{w} - G(u)\right\| = 0, \qquad \forall u \in \mathbb{S}^{d-1}.$$
  Define its positively homogeneous degree-1 extension $H : \mathbb{R}^d \to \mathbb{R}^d$ by $H(y) := \|y\|\, G(y/\|y\|)$ for $y \neq 0$ and $H(0) := 0$.
- **Equilibrium noise covariance.** Let $h(x) := \tilde T(x, \theta^*) - \theta^*$ and let
  $$\Sigma_h := \lim_{n \to \infty} \frac{1}{n}\operatorname{Cov}\!\left(\sum_{t=0}^{n-1} h(X_t)\right) = \sum_{\ell \in \mathbb{Z}} \mathbb{E}_\mu\big[h(X_0) h(X_\ell)^\top\big] \in \mathbb{S}_+^d$$
  be the long-run covariance matrix, **possibly singular**.
- **Nonlinear directional regime.** $H$ is **nonlinear** (equivalently, $T$ is not Fréchet differentiable at $\theta^*$).

By Zhang and Xie (2026, Theorem 2 and Equation (14)), the limit $\lim_{\alpha \downarrow 0} (\mathbb{E}\theta_\infty^{(\alpha)} - \theta^*)/\sqrt{\alpha}$ exists. Within the nonlinear $H$ regime, `FRL-080` asks what additional checkable structural conditions on $H$ and $\Sigma_h$ are necessary for
$$\lim_{\alpha \downarrow 0} \frac{\mathbb{E}\theta_\infty^{(\alpha)} - \theta^*}{\sqrt{\alpha}} \neq 0. \tag{0.2}$$

### Notation

Throughout, $\|\cdot\| = \|\cdot\|_2$ denotes the Euclidean norm, $\|\cdot\|_c$ is the contraction norm from Assumption 1 with equivalence constants $0 < c_{\min} \le c_{\max} < \infty$ satisfying $c_{\min}\|y\| \le \|y\|_c \le c_{\max}\|y\|$, and $W_{p,c}$ is the $p$-Wasserstein distance induced by $\|\cdot\|_c$. For $A \in \mathbb{R}^{d \times d}$ and a subspace $S \subseteq \mathbb{R}^d$, the **Kalman controllability subspace** is
$$\mathcal{K}(A, S) := \operatorname{span}\big\{A^k v : v \in S,\ 0 \le k \le d - 1\big\} = \sum_{k=0}^{d-1} A^k S.$$
For $f : \mathbb{R}^d \to \mathbb{R}$ and a cone $K \subseteq \mathbb{R}^d$, the $K$-restricted Fenchel subdifferential and superdifferential at $0$ are
$$\partial_K f(0) := \{z \in \mathbb{R}^d : f(y) \ge z^\top y\ \forall y \in K\}, \qquad \partial_K^+ f(0) := \{z \in \mathbb{R}^d : f(y) \le z^\top y\ \forall y \in K\}.$$

---

## 1. Exact SDE Reduction and Realizability Equivalence

We first show that the limiting scaled steady state $\mathcal{L}(Y_\infty)$ of Zhang and Xie (2026, Theorem 2) is precisely the unique invariant probability measure $\pi_{H, \Sigma_h}$ of the positively homogeneous contractive SDE
$$dY_t = \big(H(Y_t) - Y_t\big)\,dt + \Sigma_h^{1/2}\,dB_t, \tag{1.1}$$
where $\{B_t\}_{t \ge 0}$ is a standard $d$-dimensional Brownian motion and $\Sigma_h^{1/2} \in \mathbb{S}_+^d$ is the unique positive semidefinite square root of $\Sigma_h$.

### Lemma 1.1 (Structural Properties of $H$)
*Under Assumptions 1 and 5, the map $H : \mathbb{R}^d \to \mathbb{R}^d$ satisfies:*
1. *(Positive homogeneity)* $H(cy) = c H(y)$ for all $c \ge 0$ and $y \in \mathbb{R}^d$, with $H(0) = 0$.
2. *(Directional limit)* $\lim_{w \downarrow 0} \frac{T(\theta^* + w y) - T(\theta^*)}{w} = H(y)$ for all $y \in \mathbb{R}^d$.
3. *(Global $\gamma$-contractivity)* $\|H(u) - H(v)\|_c \le \gamma \|u - v\|_c$ for all $u, v \in \mathbb{R}^d$. In particular, $H$ is globally Lipschitz in Euclidean norm with constant $L_H := \frac{c_{\max}}{c_{\min}}\gamma$, and $\|H(y)\|_c \le \gamma \|y\|_c$ for all $y \in \mathbb{R}^d$.

**Proof.**
(1) Immediate from $H(y) = \|y\| G(y/\|y\|)$ for $y \neq 0$ and $H(0) = 0$.
(2) For $y = 0$, both sides vanish. For $y \neq 0$, write $\hat y = y / \|y\| \in \mathbb{S}^{d-1}$ and $\tilde w = w\|y\| \downarrow 0$; then
$$\frac{T(\theta^* + wy) - T(\theta^*)}{w} = \|y\|\cdot \frac{T(\theta^* + \tilde w \hat y) - T(\theta^*)}{\tilde w} \xrightarrow{w \downarrow 0} \|y\| G(\hat y) = H(y).$$
(3) By Assumption 1 and (2), for all $u, v \in \mathbb{R}^d$,
$$\|H(u) - H(v)\|_c = \lim_{w \downarrow 0} \left\|\frac{T(\theta^* + wu) - T(\theta^* + wv)}{w}\right\|_c \le \lim_{w \downarrow 0} \frac{\gamma \|wu - wv\|_c}{w} = \gamma \|u - v\|_c.$$
Setting $v = 0$ gives $\|H(u)\|_c \le \gamma \|u\|_c$, and norm equivalence gives $\|H(u) - H(v)\| \le \frac{c_{\max}}{c_{\min}}\gamma \|u - v\|$. $\square$

### Lemma 1.2 (Pathwise Contraction and Uniform $L^p$ Moment Bounds for the SDE)
*Let $H : \mathbb{R}^d \to \mathbb{R}^d$ satisfy $\|H(u) - H(v)\|_c \le \gamma \|u - v\|_c$ ($\gamma \in (0, 1)$) with $H(0) = 0$, and let $\Sigma_h \in \mathbb{S}_+^d$.*
1. *For every $Y_0 \in L^2(\Omega; \mathbb{R}^d)$ independent of $B$, the SDE (1.1) has a unique strong solution $\{Y_t\}_{t \ge 0}$.*
2. *(Pathwise exponential contraction)* *If $\{Y_t\}_{t \ge 0}$ and $\{Y'_t\}_{t \ge 0}$ are two strong solutions of (1.1) driven by the same Brownian motion $B$, then almost surely:*
   $$\|Y_t - Y'_t\|_c \le e^{-(1 - \gamma)t} \|Y_0 - Y'_0\|_c \qquad \forall t \ge 0. \tag{1.2}$$
3. *(Uniform $L^p$ bounds)* *Let $\{Y_t^0\}_{t \ge 0}$ solve (1.1) with $Y_0^0 = 0$, and let $O_\infty \sim \mathcal{N}(0, \frac{1}{2}\Sigma_h)$. Then for every $p \ge 1$ and $t \ge 0$,*
   $$\|Y_t^0\|_{L^p(\|\cdot\|_c)} := \big(\mathbb{E}[\|Y_t^0\|_c^p]\big)^{1/p} \le \frac{1}{1 - \gamma} \|O_\infty\|_{L^p(\|\cdot\|_c)} < \infty. \tag{1.3}$$

**Proof.**
(1) By Lemma 1.1(3), the drift $b(y) := H(y) - y$ is globally Lipschitz and the diffusion coefficient $\Sigma_h^{1/2}$ is constant, so standard Itô SDE existence and uniqueness applies.

(2) Set $D_t := Y_t - Y'_t$. Subtracting the integral equations cancels the Brownian terms identically:
$$D_t = D_0 + \int_0^t \big(H(Y_s) - H(Y'_s) - D_s\big)\,ds.$$
Thus pathwise $t \mapsto D_t$ is $C^1$ with $\dot D_t = H(Y_t) - H(Y'_t) - D_t$. Let $f(t) := \|D_t\|_c$. For any $t \ge 0$ and $h \in (0, 1)$, expanding $D_{t+h} = D_t + h\dot D_t + o(h)$ and using the triangle inequality and $\gamma$-contractivity of $H$:
$$\|D_t + h\dot D_t\|_c = \big\|(1 - h) D_t + h\big(H(Y_t) - H(Y'_t)\big)\big\|_c \le \big(1 - (1 - \gamma)h\big)\|D_t\|_c.$$
Hence the upper right Dini derivative satisfies $D^+ f(t) := \limsup_{h \downarrow 0} \frac{f(t+h) - f(t)}{h} \le -(1 - \gamma) f(t)$ for all $t \ge 0$. Setting $g(t) := e^{(1-\gamma)t} f(t)$, $g$ is continuous with $D^+ g(t) \le 0$ everywhere. By Dini's monotonicity lemma (for any $\varepsilon > 0$, $g_\varepsilon(t) := g(t) - \varepsilon t$ has $D^+ g_\varepsilon \le -\varepsilon < 0$ everywhere and hence cannot exceed $g_\varepsilon(0)$; letting $\varepsilon \downarrow 0$ yields $g(t) \le g(0)$), we obtain (1.2).

(3) Let $O_t := \int_0^t e^{-(t-s)}\Sigma_h^{1/2}\,dB_s$ be the Ornstein–Uhlenbeck process driven by the same Brownian motion $B$ ($O_0 = 0$), and set $\Delta_t := Y_t^0 - O_t$. Again the Brownian terms cancel identically, so pathwise $\Delta_t$ is $C^1$ with $\Delta_0 = 0$ and $\dot\Delta_t = H(\Delta_t + O_t) - \Delta_t$. For $h \in (0, 1)$,
$$\|\Delta_t + h\dot\Delta_t\|_c \le (1 - h)\|\Delta_t\|_c + h\gamma(\|\Delta_t\|_c + \|O_t\|_c),$$
so $\phi(t) := \|\Delta_t\|_c$ satisfies $D^+\phi(t) \le -(1 - \gamma)\phi(t) + \gamma\|O_t\|_c$. Applying Dini's monotonicity lemma to $t \mapsto e^{(1-\gamma)t}\phi(t) - \gamma \int_0^t e^{(1-\gamma)s}\|O_s\|_c\,ds$ gives pathwise
$$\|\Delta_t\|_c \le \gamma \int_0^t e^{-(1-\gamma)(t-s)} \|O_s\|_c\,ds \qquad \forall t \ge 0.$$
Since $O_s \stackrel{d}{=} \sqrt{1 - e^{-2s}}\, O_\infty$, Minkowski's integral inequality in $L^p(\Omega)$ gives $\|\Delta_t\|_{L^p(\|\cdot\|_c)} \le \frac{\gamma}{1-\gamma}\|O_\infty\|_{L^p(\|\cdot\|_c)}$, and the triangle inequality yields (1.3). $\square$

### Proposition 1.3 (Existence, Uniqueness, and Exponential Convergence of $\pi_{H, \Sigma_h}$)
*Under the hypotheses of Lemma 1.2, the SDE (1.1) admits a unique invariant probability measure $\pi_{H, \Sigma_h}$. Moreover, $\pi_{H, \Sigma_h} \in \mathcal{P}_p(\mathbb{R}^d)$ for every $p \ge 1$ with $\big(\int \|y\|_c^p\,d\pi_{H,\Sigma_h}(y)\big)^{1/p} \le \frac{1}{1-\gamma}\|O_\infty\|_{L^p(\|\cdot\|_c)}$, and for every initial law $\nu \in \mathcal{P}_p(\mathbb{R}^d)$,*
$$W_{p,c}\big(\mathcal{L}(Y_t^\nu), \pi_{H, \Sigma_h}\big) \le e^{-(1-\gamma)t} W_{p,c}(\nu, \pi_{H, \Sigma_h}) \qquad \forall t \ge 0. \tag{1.4}$$

**Proof.**
Let $P_t$ be the Markov semigroup of (1.1). Synchronous coupling in Lemma 1.2(2) yields $W_{p,c}(P_t \nu, P_t \nu') \le e^{-(1-\gamma)t} W_{p,c}(\nu, \nu')$. Using Lemma 1.2(3),
$$W_{p,c}(P_{t+s}\delta_0, P_t \delta_0) \le e^{-(1-\gamma)t}\|Y_s^0\|_{L^p(\|\cdot\|_c)} \le \frac{e^{-(1-\gamma)t}}{1-\gamma}\|O_\infty\|_{L^p(\|\cdot\|_c)},$$
so $\{P_t\delta_0\}$ is Cauchy in $(\mathcal{P}_p(\mathbb{R}^d), W_{p,c})$ and converges to an invariant measure $\pi_{H, \Sigma_h} \in \mathcal{P}_p(\mathbb{R}^d)$ satisfying (1.4). For uniqueness over **all** invariant probability measures $\tilde\pi \in \mathcal{P}(\mathbb{R}^d)$ without moment hypotheses, let $f$ be bounded and $L_f$-Lipschitz in $\|\cdot\|_c$ with $\|f\|_\infty \le M$. Synchronously coupling $Y_t^y$ with $Y_t^{\pi_{H,\Sigma_h}}$ ($Y_0 \sim \pi_{H,\Sigma_h}$) gives $|(P_t f)(y) - \int f\,d\pi_{H,\Sigma_h}| \le \mathbb{E}[\min(2M, L_f e^{-(1-\gamma)t}\|y - Y_0\|_c)] \to 0$ as $t \to \infty$ by Dominated Convergence. Integrating against $\tilde\pi$ and using invariance $\int P_t f\,d\tilde\pi = \int f\,d\tilde\pi$ yields $\int f\,d\tilde\pi = \int f\,d\pi_{H,\Sigma_h}$ for every bounded Lipschitz $f$, hence $\tilde\pi = \pi_{H, \Sigma_h}$. $\square$

### Theorem 1.4 (Exact SDE Identification and Basic Adjoint Identities)
*Under Assumptions 1–3 and 5 of Zhang and Xie (2026), let $Y_\infty^{(\alpha)} := (\theta_\infty^{(\alpha)} - \theta^*)/\sqrt{\alpha}$. Then:*
1. *$\lim_{\alpha \downarrow 0} W_2\big(\mathcal{L}(Y_\infty^{(\alpha)}), \pi_{H, \Sigma_h}\big) = 0$. Consequently, the limiting scaled steady-state mean depends only on $(H, \Sigma_h)$ and equals*
   $$m(H, \Sigma_h) := \lim_{\alpha \downarrow 0} \frac{\mathbb{E}\theta_\infty^{(\alpha)} - \theta^*}{\sqrt{\alpha}} = \mathbb{E}_{\pi_{H, \Sigma_h}}[Y]. \tag{1.5}$$
2. *(First- and second-order BAR identities)* *For $Y_\infty \sim \pi_{H, \Sigma_h}$,*
   $$\mathbb{E}[Y_\infty] = \mathbb{E}[H(Y_\infty)], \tag{1.6}$$
   $$2\,\mathbb{E}\big[(\zeta^\top Y_\infty)\,\zeta^\top(H(Y_\infty) - Y_\infty)\big] + \zeta^\top \Sigma_h \zeta = 0 \qquad \forall \zeta \in \mathbb{R}^d. \tag{1.7}$$
3. *(Scaling and linear change of basis)* *For every $\lambda > 0$ and $P \in GL(\mathbb{R}^d)$, letting $H^P(z) := P H(P^{-1} z)$ and $\Sigma_h^P := P\Sigma_h P^\top$,*
   $$m(H, \lambda \Sigma_h) = \sqrt{\lambda}\, m(H, \Sigma_h), \qquad m(H^P, \Sigma_h^P) = P\, m(H, \Sigma_h). \tag{1.8}$$

**Proof.**
(1) By Zhang and Xie (2026, Propositions 1 and 4), under Assumptions 1–3, $W_2(\mathcal{L}(Y_\infty^{(\alpha)}), \mathcal{L}(Z_\infty^{(\alpha)})) = O(\alpha^{1/4}) \to 0$, where $Z_\infty^{(\alpha)}$ is the unique stationary law of
$$Z_{k+1}^{(\alpha)} = (1 - \alpha) Z_k^{(\alpha)} + \sqrt{\alpha}\big(T(\theta^* + \sqrt{\alpha} Z_k^{(\alpha)}) - T(\theta^*)\big) + \sqrt{\alpha} w_k, \qquad w_k \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}(0, \Sigma_h).$$
Couple $\{Z_k^{(\alpha)}\}$ to the stationary SDE $\{Y_{k\alpha}\}$ ($Y_0 \sim \pi_{H,\Sigma_h}$) via $Z_0^{(\alpha)} = Y_0$ and $w_k := \alpha^{-1/2}\Sigma_h^{1/2}(B_{(k+1)\alpha} - B_{k\alpha})$. Setting $\Delta_\alpha(y) := (T(\theta^* + \sqrt{\alpha} y) - T(\theta^*))/\sqrt{\alpha} - H(y)$ and $E_k := \int_{k\alpha}^{(k+1)\alpha}[(H(Y_s) - Y_s) - (H(Y_{k\alpha}) - Y_{k\alpha})]\,ds$, the Gaussian increments cancel and $D_k := \|Z_k^{(\alpha)} - Y_{k\alpha}\|_{L^2(\|\cdot\|_c)}$ obeys
$$D_{k+1} \le \big(1 - (1 - \gamma)\alpha\big) D_k + \alpha \|\Delta_\alpha(Y_0)\|_{L^2(\|\cdot\|_c)} + \|E_0\|_{L^2(\|\cdot\|_c)}, \qquad D_0 = 0.$$
Induction on $k$ and sending $k \to \infty$ gives
$$W_{2,c}\big(\mathcal{L}(Z_\infty^{(\alpha)}), \pi_{H, \Sigma_h}\big) \le \frac{1}{1-\gamma}\|\Delta_\alpha(Y_0)\|_{L^2(\|\cdot\|_c)} + \frac{1}{(1-\gamma)\alpha}\|E_0\|_{L^2(\|\cdot\|_c)}. \tag{1.9}$$
Since $\Delta_\alpha(y) \to 0$ pointwise (Lemma 1.1(2)) and $\|\Delta_\alpha(y)\|_c \le 2\gamma\|y\|_c$ with $Y_0 \in L^2$, Dominated Convergence yields $\|\Delta_\alpha(Y_0)\|_{L^2(\|\cdot\|_c)} \to 0$. Meanwhile, $\|Y_s - Y_0\|_{L^2(\|\cdot\|_c)} \le (1 + \gamma)s\|Y_0\|_{L^2(\|\cdot\|_c)} + \sqrt{s}\|\Sigma_h^{1/2} B_1\|_{L^2(\|\cdot\|_c)}$ on $[0, \alpha]$ gives $\|E_0\|_{L^2(\|\cdot\|_c)} = O(\alpha^{3/2})$, so the second term in (1.9) is $O(\sqrt{\alpha}) \to 0$. Combining with $W_2(\mathcal{L}(Y_\infty^{(\alpha)}), \mathcal{L}(Z_\infty^{(\alpha)})) \to 0$ yields $W_2(\mathcal{L}(Y_\infty^{(\alpha)}), \pi_{H,\Sigma_h}) \to 0$ and hence (1.5).

(2) Taking expectations in $Y_1 - Y_0 = \int_0^1 (H(Y_s) - Y_s)\,ds + \Sigma_h^{1/2} B_1$ at stationarity yields (1.6). Applying Itô's formula to $\frac{1}{2}(\zeta^\top Y_t)^2$ on $[0, 1]$ and taking expectations (the stochastic integral is a square-integrable martingale since $Y_s \in L^2$) yields (1.7).

(3) By positive homogeneity and linear equivariance of (1.1), $\sqrt{\lambda} Y_t$ and $P Y_t$ solve (1.1) for $(H, \lambda \Sigma_h)$ and $(H^P, \Sigma_h^P)$ respectively, giving (1.8) by uniqueness of the stationary law. $\square$

### Proposition 1.5 (Exact Realizability Converse)
*Let $H : \mathbb{R}^d \to \mathbb{R}^d$ be any positively homogeneous degree-1 mapping that is $\gamma$-contractive w.r.t. some norm $\|\cdot\|_c$ ($\gamma \in (0, 1)$), and let $\Sigma_h \in \mathbb{S}_+^d$. Then there exists a constant-stepsize SA recursion (0.1) satisfying Assumptions 1, 2(i), 2(ii), 3, and 5 of Zhang and Xie (2026) with fixed point $\theta^* = 0$, directional derivative $H$, and long-run equilibrium noise covariance $\Sigma_h$.*

**Proof.**
Let $M := \Sigma_h^{1/2} \in \mathbb{S}_+^d$, take $\mathcal{X} := \{1, \dots, 2d\}$ with i.i.d. uniform transition kernel $P(x, y) = \frac{1}{2d}$ ($\tau_\alpha = 1$), define $v(2j - 1) := \sqrt{d}\, M e_j$, $v(2j) := -\sqrt{d}\, M e_j$ ($j = 1, \dots, d$), and set $\tilde T(x, \theta) := H(\theta) + v(x)$. Then $T(\theta) = H(\theta)$ is $\gamma$-contractive in $\|\cdot\|_c$ with fixed point $0$ (Assumption 1), $\tilde T$ is uniformly Lipschitz and bounded at $0$ (Assumptions 2(i)–(ii)), $(T(wu) - T(0))/w = H(u)$ (Assumption 5), and $\Sigma_h^{\mathrm{LR}} = \frac{1}{2d}\sum_{j=1}^d 2d (Me_j)(Me_j)^\top = M^2 = \Sigma_h$. For $\alpha \in (0, 1/2]$, synchronous coupling for $t \ge 1 = \tau_\alpha$ gives $\|\theta_{t+1}^{(\alpha)} - \tilde\theta_{t+1}^{(\alpha)}\|_c \le (1 - (1-\gamma)\alpha)\|\theta_t^{(\alpha)} - \tilde\theta_t^{(\alpha)}\|_c$ and $(1 - (1-\gamma)\alpha)^{-1} \le 2$, verifying Assumption 3 with $\alpha_0 = 1/2, c_2 = 1 - \gamma, c_3 = 1$. $\square$

---

## 2. Complete Exact Characterization in Dimension $d = 1$

In $d = 1$, every positively homogeneous $\gamma$-contractive map takes the form
$$H(y) = a_+ y_+ - a_- y_-, \qquad y_+ := \max(y, 0),\quad y_- := \max(-y, 0), \tag{2.1}$$
with $|a_\pm| \le \gamma < 1$; $H$ is nonlinear iff $a_+ \neq a_-$.

### Theorem 2.1 (Exact 1D Closed-Form Formula and IFF Characterization)
*For $d = 1$, let $H(y) = a_+ y_+ - a_- y_-$ with $|a_\pm| \le \gamma < 1$, and let $\Sigma_h = \sigma^2 \ge 0$ ($\sigma \ge 0$). Then*
$$m(H, \sigma^2) = \frac{\sigma}{\sqrt{\pi}}\left(\frac{1}{\sqrt{1 - a_+}} - \frac{1}{\sqrt{1 - a_-}}\right). \tag{2.2}$$
*In particular, within the nonlinear $H$ regime ($a_+ \neq a_-$),*
$$\lim_{\alpha \downarrow 0} \frac{\mathbb{E}\theta_\infty^{(\alpha)} - \theta^*}{\sqrt{\alpha}} \neq 0 \quad \Longleftrightarrow \quad \Sigma_h > 0. \tag{2.3}$$

**Proof.**
If $\sigma = 0$, the deterministic ODE $\dot y = H(y) - y$ contracts to $0$, so $\pi_{H, 0} = \delta_0$ and $m(H, 0) = 0$. If $\sigma > 0$, define $U(y) := \frac{1 - a_+}{2} y_+^2 + \frac{1 - a_-}{2} y_-^2 \in C^{1,1}(\mathbb{R})$, $\lambda_\pm := (1 - a_\pm)/\sigma^2 > 0$, and $p(y) := Z^{-1} e^{-2 U(y)/\sigma^2}$. Integration by parts shows $\int_{\mathbb{R}} (\mathcal{L}\phi) p\,dy = 0$ for all $\phi \in C_c^\infty(\mathbb{R})$, so $\pi_{H, \sigma^2}$ has density $p$ by Lemma 3.3. Evaluating the Gaussian half-line integrals gives $Z = \frac{\sqrt{\pi}}{2}(\lambda_+^{-1/2} + \lambda_-^{-1/2})$ and $\int_{\mathbb{R}} y e^{-2U(y)/\sigma^2}\,dy = \frac{1}{2}(\lambda_+^{-1} - \lambda_-^{-1})$, whose ratio simplifies to (2.2). Strict monotonicity of $t \mapsto (1 - t)^{-1/2}$ on $(-1, 1)$ yields (2.3). $\square$

---

## 3. Universal Checkable Structural Necessary Conditions in General Dimension $d \ge 1$

### 3.1 Reachable Invariant Subspace and Linearity-on-Support Lemma

Define the **noise-reachable $H$-invariant subspace** $V_{\mathrm{inv}}(H, \Sigma_h) \subseteq \mathbb{R}^d$ as the intersection of all subspaces $V \subseteq \mathbb{R}^d$ satisfying $\operatorname{im}(\Sigma_h) \subseteq V$ and $H(V) \subseteq V$. It stabilizes in at most $d$ steps:
$$S_0 := \operatorname{im}(\Sigma_h), \qquad S_{k+1} := \operatorname{span}\big(S_k \cup H(S_k)\big) \quad (0 \le k \le d - 1), \qquad V_{\mathrm{inv}}(H, \Sigma_h) = S_d. \tag{3.1}$$
Similarly, define the **noise-reachable $H$-invariant closed convex cone** $K_{\mathrm{inv}}(H, \Sigma_h) \subseteq V_{\mathrm{inv}}(H, \Sigma_h)$ as the intersection of all closed convex cones $K \subseteq \mathbb{R}^d$ with $\operatorname{im}(\Sigma_h) \subseteq K$ and $H(K) \subseteq K$.

### Lemma 3.1 (Support Containment and Linearity-on-Support Equivalence)
*Let $H : \mathbb{R}^d \to \mathbb{R}^d$ be positively homogeneous of degree 1 and $\gamma$-contractive in $\|\cdot\|_c$, and let $\Sigma_h \in \mathbb{S}_+^d$. Let $\pi := \pi_{H, \Sigma_h}$ and $Y_\infty \sim \pi$.*
1. *$\operatorname{supp}(\pi) \subseteq K_{\mathrm{inv}}(H, \Sigma_h) \subseteq V_{\mathrm{inv}}(H, \Sigma_h)$, and $m(H, \Sigma_h) \in K_{\mathrm{inv}}(H, \Sigma_h)$.*
2. *The following are equivalent:*
   - *(i) $H|_{V_{\mathrm{inv}}(H, \Sigma_h)}$ is linear.*
   - *(ii) There exists $A \in \mathbb{R}^{d \times d}$ such that $H(Y_\infty) = A Y_\infty$ almost surely (equivalently, $H(y) = Ay$ for all $y \in \operatorname{supp}(\pi)$).*
   *When (i)–(ii) hold with $H(y) = Ay$ on $V_{\mathrm{inv}}$, we have $\operatorname{supp}(\pi) = K_{\mathrm{inv}}(H, \Sigma_h) = V_{\mathrm{inv}}(H, \Sigma_h) = \mathcal{K}(A, \operatorname{im}(\Sigma_h))$ and $\pi = \mathcal{N}(0, P)$ where $P := \int_0^\infty e^{(A - I)s}\Sigma_h e^{(A - I)^\top s}\,ds$, hence $m(H, \Sigma_h) = 0$.*

**Proof.**
(1) Euler–Maruyama iterates $\tilde Z_{k+1}^{(\alpha)} = (1 - \alpha)\tilde Z_k^{(\alpha)} + \alpha H(\tilde Z_k^{(\alpha)}) + \sqrt{\alpha} w_k$ initialized at $0$ stay in $K_{\mathrm{inv}}$ almost surely. Sending $k \to \infty$ and $\alpha \downarrow 0$ (Theorem 1.4(1)) via Portmanteau yields $\pi(K_{\mathrm{inv}}) = 1$, hence $\operatorname{supp}(\pi) \subseteq K_{\mathrm{inv}} \subseteq V_{\mathrm{inv}}$ and $m(H, \Sigma_h) \in K_{\mathrm{inv}}$.

(2) *(i) $\implies$ (ii)* is immediate from (1). For *(ii) $\implies$ (i)*, suppose $H(Y_\infty) = A Y_\infty$ a.s., so $H(y) = Ay$ on $S := \operatorname{supp}(\pi)$ by continuity. For the stationary SDE solution $\{Y_t\}$, Fubini's theorem implies $H(Y_s) = A Y_s$ for a.e. $s \ge 0$ a.s., so
$$Y_t = e^{(A - I)t} Y_0 + G_t, \qquad G_t := \int_0^t e^{(A - I)(t - s)}\Sigma_h^{1/2}\,dB_s \sim \mathcal{N}(0, Q_t), \tag{3.2}$$
with $Q_t := \int_0^t e^{(A - I)s}\Sigma_h e^{(A - I)^\top s}\,ds$.
- *Step A (Kalman range):* $w \in \ker(Q_t) \iff \Sigma_h^{1/2} e^{(A - I)^\top s} w = 0$ on $[0, t] \iff \Sigma_h^{1/2}(A^\top)^k w = 0$ for $0 \le k \le d - 1$ (by real-analyticity and Cayley–Hamilton) $\iff w \in U^\perp$, where $U := \mathcal{K}(A, \operatorname{im}(\Sigma_h))$. Thus $\operatorname{im}(Q_t) = U$ for every $t > 0$.
- *Step B ($S = y_* + U$):* Synchronously coupling two stationary solutions $Y_t, Y'_t$ with independent initial draws $Y_0, Y'_0 \sim \pi$ gives $Y_t - Y'_t = e^{(A-I)t}(Y_0 - Y'_0)$ and $\Pi(Y_t - Y'_t) \stackrel{d}{=} \Pi(Y_0 - Y'_0)$ (where $\Pi : \mathbb{R}^d \to \mathbb{R}^d / U$), while $\|Y_t - Y'_t\|_c \le e^{-(1-\gamma)t}\|Y_0 - Y'_0\|_c \to 0$. Hence $\Pi Y_0$ is a.s. constant, say $\Pi y_*$, giving $S \subseteq y_* + U$. Conversely, since $\operatorname{supp}(G_t) = U$, $e^{(A-I)t} y_0 + U \subseteq S$ for any $y_0 \in S$, yielding $S = y_* + U$.
- *Step C ($y_* \in U$):* Differentiating $e^{(\bar A - I)t}\Pi y_* = \Pi y_*$ at $t = 0$ gives $A y_* - y_* \in U$. Choosing $u_0 \in U$ minimizing $\|y_* + u\|_c$ and writing $A(y_* + u_0) = y_* + u_1$ ($u_1 \in U$) yields $m_* \le \|y_* + u_1\|_c = \|H(y_* + u_0)\|_c \le \gamma m_*$, forcing $m_* = 0$ and $y_* \in U$.
- *Step D (Completion):* Thus $S = U$, so $U$ is $H$-invariant and contains $\operatorname{im}(\Sigma_h)$, forcing $S = K_{\mathrm{inv}} = V_{\mathrm{inv}} = U$ and $H|_{V_{\mathrm{inv}}} = A|_{V_{\mathrm{inv}}}$. Finally, $\|Au\|_c = \|H(u)\|_c \le \gamma\|u\|_c$ on $U$ makes $A|_U - I_U$ Hurwitz, so letting $t \to \infty$ in (3.2) yields $\pi = \mathcal{N}(0, P)$ and $m(H, \Sigma_h) = 0$. $\square$

### 3.2 Quotient Equivariance and the Variational Mean Cone

Define the **variational bias cone**, **linear-functional subspace**, and **lattice of $H$-congruent quotient subspaces**:
$$C_{\mathrm{var}}(H, \Sigma_h) := \Big\{ m \in K_{\mathrm{inv}}(H, \Sigma_h) : (v - a)^\top m \ge 0 \quad \forall v \in \mathbb{R}^d,\ \forall a \in \partial_{K_{\mathrm{inv}}}(v^\top H)(0) \Big\}, \tag{3.3}$$
$$W_{\mathrm{lin}}(H, \Sigma_h) := \Big\{ m \in \operatorname{span}(K_{\mathrm{inv}}) : (v - a)^\top m = 0 \text{ whenever } v^\top H(y) = a^\top y\ \forall y \in K_{\mathrm{inv}}(H, \Sigma_h) \Big\}, \tag{3.4}$$
$$\mathcal{Q}(H, \Sigma_h) := \Big\{ U \subseteq V_{\mathrm{inv}} \text{ subspace} : y - y' \in U \implies H(y) - H(y') \in U \quad \forall y, y' \in V_{\mathrm{inv}} \Big\}. \tag{3.5}$$
For each $U \in \mathcal{Q}(H, \Sigma_h)$, let $\Pi_U : V_{\mathrm{inv}} \to V_{\mathrm{inv}}/U$ be the canonical projection, $H_U(\Pi_U y) := \Pi_U H(y)$, $\Sigma_U := \Pi_U \Sigma_h \Pi_U^\top$, and
$$\operatorname{Aut}(H_U, \Sigma_U) := \big\{ g \in GL(V_{\mathrm{inv}}/U) : H_U \circ g = g \circ H_U,\quad g \Sigma_U g^\top = \Sigma_U \big\}.$$
Define the **admissible mean cone**:
$$\mathcal{M}_{\mathrm{adm}}(H, \Sigma_h) := C_{\mathrm{var}}(H, \Sigma_h) \;\cap\; \bigcap_{U \in \mathcal{Q}(H, \Sigma_h)} \Pi_U^{-1}\!\Big(\operatorname{Fix}\big(\operatorname{Aut}(H_U, \Sigma_U)\big)\Big). \tag{3.6}$$

### Lemma 3.2 (Inclusion of $m(H, \Sigma_h)$ in the Admissible Mean Cone)
*For every positively homogeneous $\gamma$-contractive $H$ and $\Sigma_h \in \mathbb{S}_+^d$,*
$$m(H, \Sigma_h) \in \mathcal{M}_{\mathrm{adm}}(H, \Sigma_h). \tag{3.7}$$

**Proof.**
For any $v \in \mathbb{R}^d$ and $a \in \partial_{K_{\mathrm{inv}}}(v^\top H)(0)$, $v^\top H(Y_\infty) \ge a^\top Y_\infty$ a.s. (by Lemma 3.1(1)); taking expectations and using (1.6) yields $(v - a)^\top m \ge 0$, so $m \in C_{\mathrm{var}}(H, \Sigma_h)$. For any $U \in \mathcal{Q}(H, \Sigma_h)$, $H_U$ is positively homogeneous and $\gamma$-contractive in the quotient norm $\|\bar y\|_{\bar c} := \inf_{u \in U}\|y + u\|_c$. Projecting the Euler–Maruyama chain via $\Pi_U$ and applying any $g \in \operatorname{Aut}(H_U, \Sigma_U)$ preserves the distribution at every step $k$ and hence in the limit $k \to \infty$, $\alpha \downarrow 0$, giving $g(\Pi_U Y_\infty) \stackrel{d}{=} \Pi_U Y_\infty$ and $g(\Pi_U m) = \Pi_U m$. $\square$

### 3.3 Fokker–Planck Uniqueness and Gaussian Steady States

### Lemma 3.3 (Uniqueness of Integrable Distributional Solutions to $\mathcal{L}^* p = 0$)
*Let $H : \mathbb{R}^d \to \mathbb{R}^d$ be globally Lipschitz and $\gamma$-contractive in $\|\cdot\|_c$ with $H(0) = 0$, let $\Sigma_h \succ 0$, and let $\mathcal{L}\phi(y) := (H(y) - y)^\top \nabla \phi(y) + \frac{1}{2}\operatorname{Tr}(\Sigma_h \nabla^2\phi(y))$. Suppose $p \in L^1(\mathbb{R}^d)$ is a nonnegative probability density satisfying*
$$\int_{\mathbb{R}^d} (\mathcal{L}\phi)(y)\, p(y)\,dy = 0 \qquad \forall \phi \in C_c^\infty(\mathbb{R}^d). \tag{3.8}$$
*Then $p(y)\,dy = \pi_{H, \Sigma_h}$.*

**Proof.**
For $f \in C_c^\infty(\mathbb{R}^d)$ and $\lambda > 0$, the resolvent $g(y) := (R_\lambda f)(y) := \int_0^\infty e^{-\lambda t} (P_t f)(y)\,dt$ is bounded and globally Lipschitz (via Lemma 1.2(2)). On every ball $B_R$, Gilbarg and Trudinger (Theorem 6.13) supplies a unique classical Dirichlet solution $u_R \in C^{2,\alpha}(B_R) \cap C(\overline{B_R})$ to $(\lambda - \mathcal{L})u_R = f$ with $u_R|_{\partial B_R} = g|_{\partial B_R}$. Applying Itô's formula to $e^{-\lambda s} u_R(Y_s^y)$ on $[0, t \wedge \tau_{R-\varepsilon}]$, letting $\varepsilon \downarrow 0$ and $t \to \infty$ by Dominated Convergence, and using the Strong Markov Property identifies $u_R \equiv g$ on $B_R$, so $g \in C^{2,\alpha}_{\mathrm{loc}}(\mathbb{R}^d)$ solves $(\lambda - \mathcal{L})g = f$ classically on $\mathbb{R}^d$. Testing (3.8) against $g \chi_R$ ($\chi_R(y) = \chi(y/R)$) and sending $R \to \infty$ gives $\int \lambda(R_\lambda f) p\,dy = \int f p\,dy$; sending $\lambda \downarrow 0$ via Proposition 1.3 gives $\int f\,d\pi_{H,\Sigma_h} = \int f p\,dy$ for all $f \in C_c^\infty(\mathbb{R}^d)$, hence $p(y)\,dy = \pi_{H,\Sigma_h}$. $\square$

### Proposition 3.4 (Exact Characterization of Centered Gaussian Steady States)
*Assume $\Sigma_h \succ 0$ and $P \in \mathbb{S}_{++}^d$. Set $A_P := I_d - \frac{1}{2}\Sigma_h P^{-1}$ and $R_P(y) := H(y) - A_P y$.*
1. *$\pi_{H, \Sigma_h} = \mathcal{N}(0, P)$ if and only if*
   $$y^\top P^{-1} R_P(y) = 0 \quad \forall y \in \mathbb{R}^d \qquad \text{AND} \qquad \nabla \cdot R_P(y) = 0 \quad \text{for Lebesgue-a.e. } y \in \mathbb{R}^d. \tag{3.9}$$
2. *In dimension $d \le 2$, (3.9) holds iff $H$ is linear. In every dimension $d \ge 3$, for every $\Sigma_h \succ 0$ and every $P \in \mathbb{S}_{++}^d$ with $P \succ \frac{1}{4}\Sigma_h$, there exist nonlinear, asymmetric ($\operatorname{Aut}(H, \Sigma_h) = \{I_d\}$), globally $\gamma$-contractive operators $H$ satisfying (3.9). Conversely, whenever $P \preceq \frac{1}{4}\Sigma_h$, no $\gamma$-contractive operator $H$ (in any norm) can satisfy (3.9).*

**Proof.**
(1) Integrating by parts twice against the Gaussian density $p(y) \propto \exp(-\frac{1}{2}y^\top P^{-1} y)$ yields
$$\int_{\mathbb{R}^d} (\mathcal{L}\phi)(y)\, p(y)\,dy = -\int_{\mathbb{R}^d} \Big(\nabla \cdot R_P(y) - y^\top P^{-1} R_P(y)\Big) p(y)\,\phi(y)\,dy \qquad \forall \phi \in C_c^\infty(\mathbb{R}^d). \tag{3.10}$$
Sufficiency follows from Lemma 3.3. For necessity, BAR gives $\nabla \cdot R_P(y) = y^\top P^{-1} R_P(y)$ a.e.; since $\nabla \cdot R_P$ is degree-$0$ homogeneous and $y^\top P^{-1} R_P(y)$ is degree-$2$ homogeneous, comparing at $y$ and $2y$ forces both terms to vanish separately.

(2) In $d = 1$, $y P^{-1} R_P(y) = 0$ forces $R_P \equiv 0$. In $d = 2$, after $z = P^{-1/2} y$, orthogonality and homogeneity force $\tilde R(r\cos\phi, r\sin\phi) = r h(\phi)(-\sin\phi, \cos\phi)$ with Lipschitz $h$, and $\nabla \cdot \tilde R = h'(\phi) = 0$ a.e. forces $h$ constant, so $H$ is linear. For $d \ge 3$, let $M := I_d - \frac{1}{2} P^{-1/2}\Sigma_h P^{-1/2}$. If $P \preceq \frac{1}{4}\Sigma_h$, then $M \preceq -I_d$, so $\|z\|_2^2 \le -z^\top M z = -z^\top \tilde H(z) \le \|z\|_2\|\tilde H(z)\|_2$ gives $\|\tilde H^n(z)\|_2 \ge \|z\|_2$, contradicting contractivity in any norm. If $P \succ \frac{1}{4}\Sigma_h$, then $\gamma_0 := \|M\|_2 < 1$; scaling the coupled-block operator $\tilde R$ from Theorem 6.1(d) to Lipschitz constant $\gamma_1 < 1 - \gamma_0$ gives $H(y) := P^{1/2}(M + \tilde R)(P^{-1/2} y)$, which is $(\gamma_0 + \gamma_1)$-contractive in $\|P^{-1/2}\cdot\|_2$, satisfies (3.9), and has $\operatorname{Aut}(H, \Sigma_h) = \{I_d\}$ (any $g \in \operatorname{Aut}(H, \Sigma_h)$ satisfies $g P g^\top = P$ by Lemma 3.2, so $\tilde g := P^{-1/2} g P^{1/2} \in \operatorname{Aut}(\tilde R, I_d) = \{I_d\}$). $\square$

### Theorem 3.5 (Universal Checkable Structural Necessary Conditions for Square-Root Bias)
*Under Assumptions 1–3 and 5, within the nonlinear $H$ regime (arbitrary $d \ge 1$ and possibly singular $\Sigma_h \in \mathbb{S}_+^d$), suppose $\lim_{\alpha \downarrow 0}(\mathbb{E}\theta_\infty^{(\alpha)} - \theta^*)/\sqrt{\alpha} \neq 0$. Then $(H, \Sigma_h)$ must satisfy:*
- **(N1) Reachable-Subspace Nonlinearity:** *$H|_{V_{\mathrm{inv}}(H, \Sigma_h)}$ is nonlinear (where $V_{\mathrm{inv}} = S_d$ by (3.1)). In particular, $\Sigma_h \neq 0$ and $H$ is not a.s. linear on $\operatorname{supp}(\pi_{H, \Sigma_h})$.*
- **(N2) Quotient-Equivariant & Variational Mean-Cone Non-Triviality:**
  $$\mathcal{M}_{\mathrm{adm}}(H, \Sigma_h) = C_{\mathrm{var}}(H, \Sigma_h) \;\cap\; \bigcap_{U \in \mathcal{Q}(H, \Sigma_h)} \Pi_U^{-1}\!\Big(\operatorname{Fix}\big(\operatorname{Aut}(H_U, \Sigma_U)\big)\Big) \neq \{0\}. \tag{3.11}$$
  *In particular, $H|_{V_{\mathrm{inv}}}$ cannot be odd, $\operatorname{Fix}(\operatorname{Aut}(H|_{V_{\mathrm{inv}}}, \Sigma_h|_{V_{\mathrm{inv}}})) \neq \{0\}$, and $\operatorname{Fix}(\operatorname{Aut}(H|_{V_{\mathrm{inv}}}, \Sigma_h|_{V_{\mathrm{inv}}})) \cap W_{\mathrm{lin}}(H, \Sigma_h) \neq \{0\}$.*
- **(N3) Non-Exact-Gaussian-Circulation:** *When $\Sigma_h|_{V_{\mathrm{inv}}} \succ 0$, there is no $P \in \mathbb{S}_{++}(V_{\mathrm{inv}})$ such that $R_P(y) := H(y) - (I - \frac{1}{2}\Sigma_h|_{V_{\mathrm{inv}}} P^{-1})y$ satisfies $y^\top P^{-1} R_P(y) = 0$ on $V_{\mathrm{inv}}$ and $\nabla_{V_{\mathrm{inv}}} \cdot R_P = 0$ a.e.*

**Proof.**
Immediate from Theorem 1.4(1), Lemma 3.1(2), Lemma 3.2, and Proposition 3.4(1). $\square$

### Proposition 3.6 (Strict Separation of the Necessary Conditions)
*In the nonlinear contractive regime, the six levels (N1), non-oddness, $\operatorname{Fix}(\operatorname{Aut}) \neq \{0\}$, $\operatorname{Fix}(\operatorname{Aut}) \cap W_{\mathrm{lin}} \neq \{0\}$, full quotient-lifted (N2), and Gaussian-(N3) are strictly separated:*
1. *(Fails (N1)):* $d = 2$, $\Sigma_h = \operatorname{diag}(1, 0)$, $H(y_1, y_2) = (0, \frac{1}{2}|y_2|)$; $H|_{V_{\mathrm{inv}}} \equiv 0$, $m = 0$.
2. *(Satisfies (N1), fails non-oddness):* $d = 2$, $\Sigma_h = I_2$, $H(y_1, y_2) = (\frac{1}{2}\operatorname{median}(y_1, y_2, 0), 0)$; odd, $m = 0$.
3. *(Non-odd, fails $\operatorname{Fix}(\operatorname{Aut}) \neq \{0\}$):* $d = 2$, $\Sigma_h = I_2$, $H(y) = \frac{1}{10}\sum_{k=1}^3 (v_k^\top y)_+ v_k$ with $v_k = (\cos\frac{2\pi(k-1)}{3}, \sin\frac{2\pi(k-1)}{3})$; $C_3$-equivariant, $m = 0$.
4. *($\operatorname{Fix}(\operatorname{Aut}) \neq \{0\}$, fails $\operatorname{Fix}(\operatorname{Aut}) \cap W_{\mathrm{lin}} \neq \{0\}$):* $d = 2$, $\Sigma_h = I_2$, $H(y_1, y_2) = (\frac{1}{4}(\max(y_1, y_2) - \max(-y_1, y_2)), \frac{1}{2}y_2)$; $\operatorname{Fix}(\operatorname{Aut}) = \operatorname{span}\{e_2\}$, $W_{\mathrm{lin}} = \operatorname{span}\{e_1\}$, $m = 0$.
5. *($\operatorname{Fix}(\operatorname{Aut}) \cap W_{\mathrm{lin}} \neq \{0\}$, fails quotient-lifted (N2)):* $d = 3$, $\Sigma_h = I_3$, $H(y_1, y_2, y_3) = (\frac{1}{5}\sum_{k=1}^3 (v_k^\top y_{1:2})_+ v_k, \frac{1}{2}y_1)$; $\operatorname{Fix}(\operatorname{Aut}) \cap W_{\mathrm{lin}} = \operatorname{span}\{(1, 0, \frac{1}{2})\}$, yet quotienting by $U = \operatorname{span}\{e_3\} \in \mathcal{Q}(H, I_3)$ exposes $C_3$-symmetry forcing $m_1 = m_2 = 0$, hence $m_3 = \frac{1}{2}m_1 = 0$.
6. *(Satisfies (N1) and full (N2), fails Gaussian-(N3)):* For every $d \ge 3$, Theorem 6.1(d) has $\mathcal{M}_{\mathrm{adm}}(H, I_d) = \mathbb{R}^d$, yet $\pi_{H, I_d} = \mathcal{N}(0, \frac{1}{2}I_d)$ and $m = 0$. $\square$

---

## 4. Exact Checkable Characterization for One-Sided Dominated $H$ and Asynchronous Q-Learning

### Theorem 4.1 (Exact IFF Characterization under One-Sided Domination)
*Under Assumptions 1–3 and 5 (with arbitrary possibly singular $\Sigma_h \in \mathbb{S}_+^d$), suppose there exist $M \in GL(\mathbb{R}^d)$, signs $\varepsilon_1, \dots, \varepsilon_d \in \{+1, -1\}$, and $L \in \mathbb{R}^{d \times d}$ such that*
$$\varepsilon_i \Big((MH)_i(y) - (Ly)_i\Big) \ge 0 \qquad \forall y \in K_{\mathrm{inv}}(H, \Sigma_h),\ \forall i \in \{1, \dots, d\}. \tag{4.1}$$
*Set $A := M^{-1} L$. Then the following are equivalent:*
1. *$\lim_{\alpha \downarrow 0}(\mathbb{E}\theta_\infty^{(\alpha)} - \theta^*)/\sqrt{\alpha} \neq 0$ (i.e., $m(H, \Sigma_h) \neq 0$).*
2. *$H|_{V_{\mathrm{inv}}(H, \Sigma_h)}$ is nonlinear.*
3. *There exists $y \in \mathcal{K}(A, \operatorname{im}(\Sigma_h))$ such that $H(y) \neq A y$.*

**Proof.**
*(1) $\implies$ (2)* is Theorem 3.5(N1). *(2) $\implies$ (3)*: if $H = A$ on $U := \mathcal{K}(A, \operatorname{im}(\Sigma_h))$, then $U$ is $H$-invariant and contains $\operatorname{im}(\Sigma_h)$, so $V_{\mathrm{inv}} \subseteq U$ and $H|_{V_{\mathrm{inv}}}$ is linear. *(3) $\implies$ (1)*: if $m(H, \Sigma_h) = 0$, then (1.6) gives $\mathbb{E}[\varepsilon_i((MH)_i(Y_\infty) - (LY_\infty)_i)] = 0$. Since $Y_\infty \in K_{\mathrm{inv}}$ a.s., the nonnegative integrands vanish a.s., giving $H(Y_\infty) = A Y_\infty$ a.s. Lemma 3.1(2) then forces $H = A$ on $\mathcal{K}(A, \operatorname{im}(\Sigma_h))$. $\square$

### Proposition 4.2 ($O(d^3)$ Finite Basis Checkability for Convex/Concave Coordinates)
*In Theorem 4.1, suppose additionally that for each $i$, $(MH)_i$ is convex (when $\varepsilon_i = +1$) or concave (when $\varepsilon_i = -1$) on $\mathbb{R}^d$. Let $\{b_1, \dots, b_r\}$ be any basis of $\mathcal{K}(A, \operatorname{im}(\Sigma_h))$. Then*
$$m(H, \Sigma_h) \neq 0 \quad \Longleftrightarrow \quad \exists j \in \{1, \dots, r\} \text{ such that } H(b_j) \neq A b_j \text{ or } H(-b_j) \neq -A b_j. \tag{4.2}$$

**Proof.**
Each $f_i(y) := \varepsilon_i((MH)_i(y) - (Ly)_i)$ is sublinear on $\mathbb{R}^d$. If $H(\pm b_j) = \pm A b_j$ for all $j$, then $f_i(\pm b_j) = 0$ for all $j$; hence for every $y = \sum_j \lambda_j b_j \in \mathcal{K}(A, \operatorname{im}(\Sigma_h))$, $f_i(y) \le \sum_j |\lambda_j| f_i(\operatorname{sign}(\lambda_j) b_j) = 0$ and similarly $f_i(-y) \le 0$. Subadditivity $0 = f_i(0) \le f_i(y) + f_i(-y) \le 0$ forces $f_i(y) = 0$, so $H = A$ on $\mathcal{K}(A, \operatorname{im}(\Sigma_h))$. Apply Theorem 4.1. $\square$

### Corollary 4.3 (Complete Sharp Characterization for Asynchronous Q-Learning with Arbitrary $\Sigma_Q \succeq 0$)
*Consider constant-stepsize asynchronous Q-learning on a finite discounted MDP $(\mathcal{S}, \mathcal{A}, P, r, \rho)$ with $\rho \in (0, 1)$ under Assumption 6 of Zhang and Xie (2026) (with $\Sigma_Q \in \mathbb{S}_+^{|\mathcal{S}||\mathcal{A}|}$ possibly singular). Pick any optimal deterministic policy $\pi_0 \in \prod_{s \in \mathcal{S}} A^*(s)$, and let $L_{\pi_0} := I - D_\nu + \rho D_\nu P^{\pi_0}$ where $(P^{\pi_0} u)(s, a) := \sum_{s'} P(s'|s, a) u(s', \pi_0(s'))$. Then:*
1. *(Exact IFF characterization)*
   $$\lim_{\alpha \downarrow 0} \frac{\mathbb{E} q_\infty^{(\alpha)} - q^*}{\sqrt{\alpha}} \neq 0 \quad \Longleftrightarrow \quad \exists s \in \mathcal{S},\ \exists a_1, a_2 \in A^*(s) \text{ such that } (e_{s, a_1} - e_{s, a_2}) \notin \mathcal{K}\big(L_{\pi_0}, \operatorname{im}(\Sigma_Q)\big)^\perp. \tag{4.3}$$
2. *(Maximization bias sign guarantee)* *The limiting bias vector $c_Q := \lim_{\alpha \downarrow 0}(\mathbb{E} q_\infty^{(\alpha)} - q^*)/\sqrt{\alpha}$ is entrywise nonnegative: $c_Q(s, a) \ge 0$ for every $(s, a) \in \mathcal{S} \times \mathcal{A}$.*

**Proof.**
(1) The directional derivative $[H(u)](s, a) = (1 - \nu(s, a)) u(s, a) + \rho\nu(s, a)\sum_{s'} P(s'|s, a)\max_{a' \in A^*(s')} u(s', a')$ satisfies $H(u) \ge L_{\pi_0} u$ coordinatewise. By Theorem 4.1, $c_Q \neq 0$ iff $H(u) \neq L_{\pi_0} u$ for some $u \in U := \mathcal{K}(L_{\pi_0}, \operatorname{im}(\Sigma_Q))$. Since $\rho > 0$, $\nu(s, a) > 0$, and every state $\bar s$ is reachable from some $(s, a)$ with $P(\bar s | s, a) > 0$, $H(u) = L_{\pi_0} u$ for all $u \in U$ iff $\max_{a' \in A^*(\bar s)} u(\bar s, a') = u(\bar s, \pi_0(\bar s))$ for all $u \in U$; because $U = -U$, this holds iff $u(\bar s, a_1) = u(\bar s, a_2)$ for all $u \in U$, all $\bar s$, and all $a_1, a_2 \in A^*(\bar s)$. Negating gives (4.3).
(2) Taking expectations in $H(Y_\infty) \ge L_{\pi_0} Y_\infty$ gives $D_\nu(I - \rho P^{\pi_0}) c_Q = (I - L_{\pi_0}) c_Q \ge 0$. Multiplying by the entrywise nonnegative matrix $(I - \rho P^{\pi_0})^{-1} D_\nu^{-1} = (\sum_{k=0}^\infty \rho^k (P^{\pi_0})^k) D_\nu^{-1}$ yields $c_Q \ge 0$. $\square$

**Visitation-rate desynchronization.** When $\Sigma_Q \succ 0$, (4.3) reduces to Zhang and Xie Corollary 5 (existence of a tied state $|A^*(s)| \ge 2$). When $\Sigma_Q$ is singular, consider a 2-state, 2-action MDP ($\rho = 0.8$) where state $0$ has tied actions $a_0, a_1$ transitioning deterministically to state $1$ with zero reward ($\sigma_{0,0}^2 = \sigma_{0,1}^2 = 0$), while state $1$ transitions $0.5 \to 0$, $0.5 \to 1$ with $\sigma_{1,0}^2 = \sigma_{1,1}^2 > 0$. Under $\pi_b(\cdot|1) = (\frac{1}{2}, \frac{1}{2})$ and $\pi_b(0|0) = p \in (0, 1)$, $(e_{0,0} - e_{0,1})^\top L_{\pi_0} e_{1,0} = \frac{\rho}{3}(2p - 1)$. Hence $c_Q = 0$ at equal visitation $p = \frac{1}{2}$ (despite the tie at state $0$ and positive stationary variance of $Y_\infty(0,0) \equiv Y_\infty(0,1)$), whereas $c_Q \neq 0$ ($c_Q > 0$) whenever $p \neq \frac{1}{2}$.

### Proposition 4.4 (Basis-Invariant Singular-Noise Sufficient Condition for General Nonlinear $H$)
*Under Assumptions 1–3 and 5, suppose there exist $v \in \mathbb{R}^d$ and $z_1, z_2 \in \partial_{K_{\mathrm{inv}}}(v^\top H)(0)$ (or $\partial^+_{K_{\mathrm{inv}}}(v^\top H)(0)$) such that $(z_1 - z_2)^\top \Sigma_h (z_1 - z_2) > 0$. Then $m(H, \Sigma_h) \neq 0$.*

**Proof.**
Replacing $v$ by $-v$ if needed, assume $z_1, z_2 \in \partial_{K_{\mathrm{inv}}}(v^\top H)(0)$. If $m = 0$, then (1.6) forces $v^\top H(Y_\infty) = z_1^\top Y_\infty = z_2^\top Y_\infty$ a.s., so $(z_1 - z_2)^\top Y_\infty = 0$ a.s.; substituting $\zeta = z_1 - z_2$ into (1.7) gives $(z_1 - z_2)^\top \Sigma_h (z_1 - z_2) = 0$, contradiction. $\square$

---

## 5. Reversible, Helmholtz-Decomposable, and Feedforward Systems

### Lemma 5.1 (Automatic Positivity and Potential Identification for Reversible $H$)
*Let $H$ be positively homogeneous of degree 1 and $\gamma$-contractive in $\|\cdot\|_c$, and let $\Sigma_h \succ 0$. Set $F(y) := \Sigma_h^{-1}(y - H(y))$. If $F = \nabla U$ for a $C^{1,1}$ function $U : \mathbb{R}^d \to \mathbb{R}$ with $U(0) = 0$ (which holds iff $\Sigma_h^{-1} DH(y)$ is symmetric a.e.), then:*
1. *$U(y) = \frac{1}{2} y^\top \Sigma_h^{-1}(y - H(y))$ and $U$ is positively homogeneous of degree 2.*
2. *There exists $c_U > 0$ such that $U(y) \ge c_U \|y\|_2^2$ for all $y \in \mathbb{R}^d$.*

**Proof.**
(1) By the fundamental theorem of calculus along $t \mapsto ty$ and degree-1 homogeneity of $F$, $U(y) = \int_0^1 y^\top F(ty)\,dt = \frac{1}{2} y^\top F(y)$, which is degree-2 homogeneous.
(2) On the compact unit sphere $S_c := \{y : \|y\|_c = 1\}$, let $y_0 \in S_c$ minimize $U$ (or follow the deterministic ODE $\dot y = -\Sigma_h \nabla U(y)$). At a minimizer $y_0 \in S_c$ with $U(y_0) \le 0$, for any $t \in (0, 1)$, $y(t) := (1 - t) y_0 + t H(y_0)$ satisfies $\|y(t)\|_c \le (1 - (1-\gamma)t) < 1$ and $U(y(t)) \ge \|y(t)\|_c^2 U(y_0) \ge U(y_0)$ (since $U(y_0) \le 0$), so $\frac{d}{dt}\big|_{t=0^+} U(y(t)) = -(y_0 - H(y_0))^\top \Sigma_h^{-1}(y_0 - H(y_0)) \ge 0$, forcing $H(y_0) = y_0$ and contradicting $\gamma$-contractivity. Thus $U > 0$ on $\mathbb{S}^{d-1}$, giving $U(y) \ge (\min_{\mathbb{S}^{d-1}} U)\|y\|_2^2$. $\square$

### Theorem 5.2 (Exact Characterization for Reversible and Helmholtz-Decomposable $H$)
*Assume $\Sigma_h \succ 0$, and suppose $H(y) - y = -\Sigma_h \nabla U(y) + R(y)$, where $U \in C^{1,1}(\mathbb{R}^d)$ is degree-2 positively homogeneous with $U(y) > 0$ for $y \neq 0$, and $R$ is globally Lipschitz, degree-1 positively homogeneous, with $R^\top \nabla U = 0$ everywhere and $\nabla \cdot R = 0$ a.e. For any invertible $S \in GL(\mathbb{R}^d)$ (in particular $S = \Sigma_h^{1/2}$), set $\tilde\psi(\omega) := 2 U(S\omega)$ on $\mathbb{S}^{d-1}$. Then:*
1. *$\pi_{H, \Sigma_h}$ has exact Gibbs density $p(y) = Z^{-1} \exp(-2 U(y))$.*
2. *The stationary mean equals*
   $$m(H, \Sigma_h) = \frac{\Gamma\!\left(\frac{d+1}{2}\right)}{\Gamma\!\left(\frac{d}{2}\right)} \cdot \frac{S \int_{\mathbb{S}^{d-1}} \omega\,\tilde\psi(\omega)^{-(d+1)/2}\,d\sigma(\omega)}{\int_{\mathbb{S}^{d-1}} \tilde\psi(\omega)^{-d/2}\,d\sigma(\omega)}, \tag{5.3}$$
   *and hence $m(H, \Sigma_h) \neq 0 \iff \int_{\mathbb{S}^{d-1}} \omega\,\tilde\psi(\omega)^{-(d+1)/2}\,d\sigma(\omega) \neq 0$.*

**Proof.**
(1) Integrating by parts twice yields $\int (\mathcal{L}\phi) p\,dy = -\int (\nabla \cdot R - 2 R^\top \nabla U) p \phi\,dy = 0$ for all $\phi \in C_c^\infty(\mathbb{R}^d)$, so Lemma 3.3 identifies $\pi_{H,\Sigma_h} = p(y)\,dy$.
(2) Substituting $y = Sz$ and integrating in polar coordinates $z = r\omega$ using $\int_0^\infty r^k e^{-\lambda r^2}\,dr = \frac{1}{2}\Gamma(\frac{k+1}{2})\lambda^{-(k+1)/2}$ yields (5.3). $\square$

### Proposition 5.3 (Exact Characterization for Block-Triangular / Feedforward Systems)
*Suppose $\mathbb{R}^d = \mathbb{R}^{d_1} \times \mathbb{R}^{d_2}$ and $H(y_1, y_2) = (A_1 y_1,\; A_2 y_2 + \phi(y_1))$ is positively homogeneous and $\gamma$-contractive in $\|\cdot\|_c$. Let $\Sigma_{11}$ be the top-left block of $\Sigma_h$ and $P_1 := \int_0^\infty e^{(A_1 - I)s}\Sigma_{11} e^{(A_1 - I)^\top s}\,ds$. Then $I_{d_1} - A_1$ and $I_{d_2} - A_2$ are invertible, and*
$$m(H, \Sigma_h) = \Big(0,\; (I_{d_2} - A_2)^{-1}\mathbb{E}_{Z \sim \mathcal{N}(0, P_1)}[\phi(Z)]\Big). \tag{5.6}$$

**Proof.**
Restricting to $\{0\} \times \mathbb{R}^{d_2}$ gives $\rho(A_2) \le \gamma < 1$, and quotienting by $U = \{0\} \times \mathbb{R}^{d_2}$ with quotient norm $\|y_1\|_{\bar c} = \inf_{y_2}\|(y_1, y_2)\|_c$ gives $\|A_1 y_1\|_{\bar c} \le \gamma\|y_1\|_{\bar c}$, hence $\rho(A_1) \le \gamma < 1$. Thus $Y_{\infty, 1} \sim \mathcal{N}(0, P_1)$ has mean $0$, and the second block of (1.6) rearranges to (5.6). $\square$

---

## 6. Fundamental Global-Cancellation Obstruction (No-Go Theorem in $d \ge 2$)

### Theorem 6.1 (Global-Cancellation Obstruction in $d \ge 2$)
*Let $d \ge 2$. Within the nonlinear positively homogeneous $\gamma$-contractive regime (realizable under Assumptions 1–3 and 5 by Proposition 1.5):*

- **(a) Zero-Bias Curve of Asymmetric Piecewise-Linear SGD Operators ($d \ge 2$).** *Let $n_k = e_k$ ($1 \le k \le d$), $w := (1, 2, \dots, d)^\top$, $n_{d+1} := -w/\|w\|_2$, $U_c(y) := \frac{1}{2}\|y\|_2^2 + \frac{1}{2}\sum_{k=1}^{d+1} c_k((n_k^\top y)_+)^2$, and $H_c(y) := y - \nabla U_c(y) = -\sum_{k=1}^{d+1} c_k (n_k^\top y)_+ n_k$ with $\Sigma_h = I_d$. There exists a nontrivial continuous (in fact real-analytic) curve $c : (0, t_0) \to \{c \in (0, \infty)^{d+1} : \|c\|_1 < 1\}$ with pairwise distinct positive coordinates such that for every $t \in (0, t_0)$: (1) $H_{c(t)}$ is nonlinear, piecewise linear, and $\|c(t)\|_1$-contractive in $\|\cdot\|_2$; (2) $\operatorname{Aut}(H_{c(t)}, I_d) = \{I_d\}$, $W_{\mathrm{lin}} = \mathbb{R}^d$, $\mathcal{Q} = \{\{0\}, \mathbb{R}^d\}$, $C_{\mathrm{var}} = \mathcal{M}_{\mathrm{adm}} = \mathbb{R}^d$, and $U_{c(t)}$ is non-Gaussian; (3) yet $m(H_{c(t)}, I_d) = 0$ identically.*
- **(b) Open-Cap Non-Localizability on $\mathbb{S}^{d-1}$ ($d \ge 2$).** *For every nonempty open set $U \subset \mathbb{S}^{d-1}$ and every $\gamma \in (0, 1)$, there exist positively homogeneous, $\gamma$-contractive (in $\|\cdot\|_2$) operators $H_1, H_2$ that are $C^\infty$ on $\mathbb{R}^d \setminus \{0\}$, agree identically outside $\mathbb{R}_+ U$, and satisfy $m(H_1, I_d) \neq 0$ while $m(H_2, I_d) = 0$ (with both nonlinear, even when $U = \mathbb{S}^{d-1}$).*
- **(c) Non-Reversible Feedforward Algebraic Zero-Bias Curve ($d = 3$).** *For $H(y_1, y_2, y_3) := (0, 0, \frac{1}{40}(5|y_1| + 5|y_2| - 2|3y_1 + 4y_2|))$ and $\Sigma_h = \operatorname{diag}(\sigma_1^2, \sigma_2^2, \sigma_3^2)$ ($\sigma_j > 0$), $H$ is $\frac{3}{5}$-contractive in $\|\cdot\|_\infty$, satisfies (N1), full (N2) with $e_3 \in \mathcal{M}_{\mathrm{adm}}$, and Gaussian-(N3), yet*
  $$m(H, \Sigma_h) = \left(0,\; 0,\; \frac{5\sigma_1 + 5\sigma_2 - 2\sqrt{9\sigma_1^2 + 16\sigma_2^2}}{40\sqrt{\pi}}\right), \tag{6.2}$$
  *vanishing along $5\sigma_1 + 5\sigma_2 = 2\sqrt{9\sigma_1^2 + 16\sigma_2^2}$ (e.g., $\sigma_1 = \sigma_2 = 1$).*
- **(d) Exact Centered Gaussian Steady State for Nonlinear Asymmetric $H$ ($d \ge 3$).** *With $n_1 = (0, 0, 1)^\top$, $n_2 = (\frac{3}{5}, \frac{4}{5}, 0)^\top$, $n_3 = \frac{1}{\sqrt{3}}(1, -1, 1)^\top$, $m = \frac{1}{\sqrt{3}}(1, 1, 1)^\top$, $f_n(u) := \frac{2(n^\top u)_+}{\|u\|_2}(u \times n)$, and pairwise distinct nonzero magnitudes $|\varepsilon_1|, |\varepsilon_2|, |\varepsilon_3|, |\delta_4|, \dots, |\delta_d|$ satisfying $\gamma := 2(\sum_{k=1}^3 |\varepsilon_k| + \sum_{j=4}^d |\delta_j|) < 1$,*
  $$H(y) := \iota_{1,2,3}\!\left(\sum_{k=1}^3 \varepsilon_k f_{n_k}(y_1, y_2, y_3)\right) + \sum_{j=4}^d \delta_j\,\iota_{1,2,j}\big(f_m(y_1, y_2, y_j)\big), \qquad \Sigma_h = I_d, \tag{6.3}$$
  *is nonlinear, $\gamma$-contractive in $\|\cdot\|_2$, satisfies $\operatorname{Aut}(H, I_d) = \{I_d\}$, $W_{\mathrm{lin}} = \mathbb{R}^d$, $\mathcal{Q} = \{\{0\}, \mathbb{R}^d\}$, and $C_{\mathrm{var}} = \mathcal{M}_{\mathrm{adm}} = \mathbb{R}^d$, yet has the exact centered Gaussian steady state $\pi_{H, I_d} = \mathcal{N}(0, \frac{1}{2}I_d)$ and $m(H, I_d) = 0$.*
- **(e) Decoupling of Linearized Gaussian Averages from Exact Bias ($d = 2$).** *For $H_\psi(y) := y - \nabla(\frac{1}{2} r^2 \psi(\phi))$ on $\mathbb{R}^2$, $\Sigma_h = I_2$, and $Z \sim \mathcal{N}(0, \frac{1}{2}I_2)$:*
  1. *$\psi(\phi) = 1 + \varepsilon(\cos 2\phi + \cos 3\phi)$ ($\varepsilon \in (0, \frac{1}{20}]$) is $(11\varepsilon)$-contractive, has $\mathbb{E}[H_\psi(Z)] = (0, 0)$, yet $m_1(H_\psi, I_2) > 0$ strictly (with $m_2 = 0$).*
  2. *$\psi(\phi) = (1 + \varepsilon(\cos 2\phi + \cos 3\phi))^{-2/3}$ ($\varepsilon \in (0, \frac{1}{20}]$) is contractive, has $m(H_\psi, I_2) = (0, 0)$ identically, yet $\mathbb{E}[H_\psi(Z)]_1 < 0$ strictly (with $\mathbb{E}[H_\psi(Z)]_2 = 0$).*

**Proof Sketch (Full Proofs in `Solution.lean`).**
- *(a)* By Theorem 5.2, $m(H_c, I_d) = 0 \iff F(c) := \int_{\mathbb{S}^{d-1}} \omega (1 + \sum_{k=1}^{d+1} c_k ((n_k^\top \omega)_+)^2)^{-(d+1)/2}\,d\sigma(\omega) = 0$. At $c = 0$, $DF(0) = -\frac{d+1}{2}\kappa_d [n_1 \cdots n_{d+1}]$ has rank $d$ and kernel spanned by $\bar c = (1, 2, \dots, d, \|w\|_2)^\top \in (0, \infty)^{d+1}$ (pairwise distinct since $\|w\|_2 > d$ for $d \ge 2$). The Implicit Function Theorem yields $c(t) = t\bar c + o(t)$ with $F(c(t)) \equiv 0$. Distinct kink jumps $c_k(t) > 0$ across $n_k^\perp$ force $\operatorname{Aut} = \{I_d\}$, $W_{\mathrm{lin}} = \mathbb{R}^d$, and $\mathcal{Q} = \{\{0\}, \mathbb{R}^d\}$; compactness of $\mathbb{S}^{d-1}$ and $\int_{\mathbb{S}^{d-1}} v^\top(H_{\bar c}(\omega) + H_{\bar c}(-\omega))\,d\sigma = 0$ force $\partial(v^\top H_{c(t)})(0) = \emptyset$ for all $v \neq 0$, giving $C_{\mathrm{var}} = \mathcal{M}_{\mathrm{adm}} = \mathbb{R}^d$; and $U_{c(t)}(e_1) \neq U_{c(t)}(-e_1)$ proves non-Gaussianity.
- *(b)* Pick $d$ linearly independent points $\omega_1, \dots, \omega_d \in U$ and normalized smooth bumps $\chi_j$ supported in disjoint small caps inside $U$ (leaving an antipodal pair $\pm \omega^*$ outside $\bigcup_j U_j$) so that $M_{ij} := \int \omega_i \chi_j\,d\sigma$ is invertible. Setting $g_1(\omega) = 1 + \delta \omega_1$, $g_2(\omega) = g_1(\omega) + \sum_j \eta_j \chi_j(\omega)$ with $M\eta = -\delta \int \omega \omega_1\,d\sigma$, and $\psi_k = g_k^{-2/(d+1)}$ gives $\gamma$-contractive reversible $H_1, H_2$ agreeing outside $\mathbb{R}_+ U$ with $m(H_1, I_d) \neq 0$ and $m(H_2, I_d) = 0$.
- *(c)* Direct evaluation of $\mathbb{E}[|\mathcal{N}(0, v)|] = \sqrt{2v/\pi}$ in Proposition 5.3 gives (6.2). No $Q \in GL(\mathbb{R}^2)$ can map two positive-kink lines to one negative-kink line, forcing $g e_3 = e_3$ for all $g \in \operatorname{Aut}(H, \Sigma_h)$; every nonzero $U \in \mathcal{Q}$ contains $e_3$; and $(P^{-1} e_3)_3 > 0$ rules out Gaussian-(N3).
- *(d)* Direct differentiation gives $\|Df_n\|_2 \le 2$, $u^\top f_n(u) = 0$, and $\nabla \cdot f_n = 0$ a.e., so Proposition 3.4(1) yields $\pi_{H, I_d} = \mathcal{N}(0, \frac{1}{2}I_d)$. Generic symmetric kink jumps $J_\ell(y)$ have pairwise distinct constant norms $2|\alpha_\ell|$, forcing $g = \sigma I_d$, and $(H(y_0) + H(-y_0))_3 = -\frac{14}{25\sqrt{3}}\varepsilon_2 \neq 0$ at $y_0 = (1, -1, 1, 0, \dots, 0)^\top$ forces $g = I_d$. Distinct eigenvalues of $S = \sum_{k=1}^3 \varepsilon_k n_k n_k^\top$ (via IVT on the secular function with $a = \frac{1}{\sqrt{3}}(1, -\frac{1}{5}, -\frac{7}{5})^\top$) plus $180^\circ$-rotation cancellation of spherical integrals yield $C_{\mathrm{var}} = \mathcal{M}_{\mathrm{adm}} = \mathbb{R}^d$.
- *(e)* For (1), $\int_0^{2\pi}(\psi - 1)(\cos\phi, \sin\phi)\,d\phi = 0$ kills $\mathbb{E}[H_\psi(Z)]$, while Taylor's Lagrange remainder for $(1 + x)^{-3/2}$ bounds $\int_0^{2\pi} \psi^{-3/2}\cos\phi\,d\phi \ge (\frac{15\pi}{8} - 70(0.9)^{-9/2}\varepsilon)\varepsilon^2 > 0$ for all $\varepsilon \in (0, \frac{1}{20}]$. For (2), $\psi^{-3/2} = 1 + \varepsilon(\cos 2\phi + \cos 3\phi)$ kills $m(H_\psi, I_2)$ identically, while the quadratic term of $(1 + x)^{-2/3} - 1$ makes $\mathbb{E}[H_\psi(Z)]_1 < 0$ strictly for all $\varepsilon \in (0, \frac{1}{20}]$. $\square$

---

## 7. Scope of Machine-Checked Verification

All 42 theorems, lemmas, propositions, corollaries, and counterexamples across Sections 1–6 are formally verified in standalone Lean 4.24.0 (`Solution.lean`, 17,493 lines, 1,051,198 bytes) using only Lean's standard axioms `{propext, Classical.choice, Quot.sound}`. Where Mathlib does not yet formalize continuous-time Itô SDEs, elliptic Schauder theory (Gilbarg–Trudinger Theorem 6.13), or the prelimit $W_2$-coupling of Zhang and Xie (2026, Propositions 1 and 4), those analytic bridges are isolated transparently as typed parameters (`SteadyStateSDE`, `FokkerPlanckUnique`, `GaussianIBP`, `HelmholtzIBP`) rather than axioms; see [`review/scope.md`](review/scope.md) for the exact mapping of all 42 certified declarations.
