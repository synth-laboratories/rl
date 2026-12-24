# Matching the Iterated-Logarithm Rate in Harmonic Contractive Stochastic Approximation

**Yes.** Every unaveraged harmonic stochastic approximation recursion governed by a $\kappa$-contraction in an arbitrary vector norm on $\mathbb{R}^d$ and driven by a general Markov chain admitting a uniformly Lipschitz, bounded-at-$\theta_*$ Poisson solution achieves the classical law-of-the-iterated-logarithm upper rate
$$
\limsup_{n\to\infty}\frac{n\|\theta_n - \theta_*\|^2}{\log\log n} \le C_* < \infty \qquad \text{almost surely,}
$$
for every gain $a > 0$ satisfying the strict supercritical margin $2a(1-\kappa) > 1$. The finite constant $C_*$ is deterministic and independent of the deterministic initialization $\theta_0$, the initial Markov law $\mu_0$, and the trajectory. Neither linearity nor differentiability of the contraction operator, nor Euclidean geometry, nor a mixing rate for the Markov chain is required beyond the uniform Poisson equation.

This resolves the second open question in Section 6 of Liu, Xie, and Zhang (`arXiv:2605.07104v3`, p. 10), as frozen in [FRL-455 v1](statement.md). Sections 1–7 below are verified end-to-end with zero prose bridge in [Solution.lean](Solution.lean) (Lean 4.24.0 + Mathlib, checked in `FrontierRL.HarmonicSA455.Certificate.checkedHarmonicSALIL`; see [review/scope.md](review/scope.md)). Section 8 presents supplementary written analysis of the sharpened constant, the 1D Markov phase transition at $2a(1-\kappa) = 1$, and exact calibration against the classical LIL. Prior work and coverage boundaries are documented in [review/literature.md](review/literature.md).

---

## 1. Setting and Main Theorem

Let $d \ge 1$ be an integer (the $d = 0$ case holds trivially with $\theta_n = \theta_* = 0$), and let $\|\cdot\|$ be an arbitrary vector norm on $\mathbb{R}^d$. Let $(\mathcal{Y}, \mathcal{F})$ be a measurable space — with no topological, countable, or Polish assumptions — and let $P : \mathcal{Y} \times \mathcal{F} \to [0, 1]$ be a Markov transition kernel possessing a unique invariant probability measure $\pi$ on $(\mathcal{Y}, \mathcal{F})$. Let $(Y_n)_{n \ge 0}$ be a Markov chain on a probability space $(\Omega, \mathcal{A}, \mathbb{P})$ with transition kernel $P$ and an arbitrary initial probability law $\mu_0$ on $(\mathcal{Y}, \mathcal{F})$. Write $\mathcal{G}_n := \sigma(Y_0, \dots, Y_n)$ for $n \ge 0$, so that $\mathbb{P}(Y_{n+1} \in B \mid \mathcal{G}_n) = P(Y_n, B)$ almost surely for every $n \ge 0$ and $B \in \mathcal{F}$.

Suppose $F : \mathbb{R}^d \times \mathcal{Y} \to \mathbb{R}^d$ and $H : \mathbb{R}^d \times \mathcal{Y} \to \mathbb{R}^d$ (writing $H_\theta(y) := H(\theta, y)$) satisfy the following four hypotheses:

1. **Joint measurability.** $F$ and $H$ are $(\mathcal{B}(\mathbb{R}^d) \otimes \mathcal{F}, \mathcal{B}(\mathbb{R}^d))$-measurable.
2. **Contractive mean field.** There exist $\kappa \in (0, 1)$, $\theta_* \in \mathbb{R}^d$, and constants $L_F, B_F \ge 0$ such that
   $$
   \|F(\theta, y) - F(\theta', y)\| \le L_F\|\theta - \theta'\| \quad (\forall \theta, \theta' \in \mathbb{R}^d,\;\forall y \in \mathcal{Y}),
   \qquad \|F(\theta_*, y)\| \le B_F \quad (\forall y \in \mathcal{Y}).
   $$
   Consequently $f(\theta) := \int_{\mathcal{Y}} F(\theta, y)\,\pi(dy)$ is well-defined (Bochner integrable), and $T(\theta) := \theta + f(\theta)$ is $\kappa$-contractive in $\|\cdot\|$ with fixed point $\theta_*$:
   $$
   \|T(\theta) - T(\theta')\| \le \kappa \|\theta - \theta'\| \quad (\forall \theta, \theta' \in \mathbb{R}^d),
   \qquad T(\theta_*) = \theta_* \;\;(\text{equivalently } f(\theta_*) = 0).
   $$
   Neither linearity nor smoothness of $T$ is assumed.
3. **Uniform Poisson solution.** There exist constants $L_H, B_H \ge 0$ such that
   $$
   \|H_\theta(y) - H_{\theta'}(y)\| \le L_H\|\theta - \theta'\| \quad (\forall \theta, \theta' \in \mathbb{R}^d,\;\forall y \in \mathcal{Y}),
   \qquad \|H_{\theta_*}(y)\| \le B_H \quad (\forall y \in \mathcal{Y}),
   $$
   and at every $(\theta, y) \in \mathbb{R}^d \times \mathcal{Y}$,
   $$
   H_\theta(y) - (PH_\theta)(y) = F(\theta, y) - f(\theta),
   \qquad (PH_\theta)(y) := \int_{\mathcal{Y}} H_\theta(y')\,P(y, dy').
   $$
4. **Harmonic recursion with strict gain margin.** Fix $a > 0$ satisfying
   $$
   2a(1 - \kappa) > 1,
   $$
   and an arbitrary deterministic initialization $\theta_0 \in \mathbb{R}^d$. Define $(\theta_n)_{n \ge 0}$ by
   $$
   \theta_{n+1} = \theta_n + \alpha_n F(\theta_n, Y_n), \qquad \alpha_n := \frac{a}{n + 1} \qquad (n \ge 0).
   $$

*(Remark on generality: the proof below uses $\pi$ solely as a probability measure entering $f(\theta) = \int F(\theta, y)\,\pi(dy)$ and the everywhere Poisson equation; uniqueness and $P$-invariance of $\pi$ are not even needed separately.)*

**Theorem 1 (Iterated-logarithm rate for harmonic contractive SA).** *Under Hypotheses 1–4, there exists a finite deterministic constant $C_* > 0$ — explicitly $C_* = 8q^2/\gamma$ with $q$ and $\gamma$ defined in Sections 3 and 6, depending only on $(\kappa, a, B_H, L_H)$ and independent of $\theta_0$, $\mu_0$, and the trajectory — such that*
$$
\limsup_{n\to\infty}\frac{n\|\theta_n - \theta_*\|^2}{\log\log n} \le C_* < \infty \qquad \mathbb{P}\text{-a.s.}
$$
*In particular, for every admissible instance and every $a > 0$ with $2a(1-\kappa) > 1$, $\limsup_{n\to\infty} \frac{n\|\theta_n - \theta_*\|^2}{\log\log n} < \infty$ almost surely.*

### Architecture of the proof

The argument links five elementary modules:

1. **Moreau smoothing (Section 3):** Convolve $g(v) = \frac{1}{2}\|v\|^2$ with $\frac{1}{2\mu}\|\cdot\|_2^2$ for $\mu > 0$ tuned explicitly so that the induced contraction factor $\kappa_\mu = \kappa\sqrt{1+u^2\mu}$ still obeys $c = 2a(1-\kappa_\mu) > 1$.
2. **Perturbed-iterate Poisson reduction (Section 4):** Define $z_n := (\theta_n - \theta_*) + \alpha_n H_{\theta_n}(Y_n)$. The Poisson equation removes Markovian bias algebraically, leaving an exact martingale difference plus an $O(\alpha_n^2(1+\|z_n\|))$ remainder and a scalar Lyapunov recursion for $V_n := M(z_n)$ with $|\xi_{n+1}| \le \frac{B}{n+1}\sqrt{V_n}$ on $\{V_n \le 1\}$.
3. **Almost-sure convergence (Section 5):** Shift $V_n$ by the convergent $O(n^{-2})$ tail sum to obtain a nonnegative supermartingale; Doob's convergence theorem and divergence of the harmonic series give $V_n \to 0$ a.s.
4. **Zero-absorbing localization & uniform exponential moments (Section 6):** Stopping at $\tau_m := \inf\{n \ge m : V_n > 1\}$ and setting $\widetilde{V}_n := V_n\mathbf{1}_{\{\tau_m > n\}}$ forces $|\widetilde{\xi}_{n+1}| \le \frac{B}{n+1}\sqrt{\widetilde{V}_n}$ everywhere without breaking the upper-bound recursion across exits. In $\mathbb{E}[\exp(\gamma(n+1)\widetilde{V}_{n+1}) \mid \mathcal{G}_n]$, the factor $(n+1)$ cancels identically inside conditional Hoeffding's lemma, giving a quadratic exponent linear in $\widetilde{V}_n$ that is absorbed by the strict margin $c' - 1 > 0$. Concave Jensen yields $\sup_{n \ge m}\mathbb{E}[\exp(\gamma n \widetilde{V}_n)] \le e^{M_m}$.
5. **Dyadic-block Ville & Borel–Cantelli (Section 7):** On each dyadic block $[2^k, 2^{k+1}]$, the harmonic drift sum is strictly below $1$, yielding a positive supermartingale whose maximal tail probability is $O(k^{-2})$. Borel–Cantelli, countable delocalization over $m \ge m_0$ (via $V_n \to 0$ a.s.), and removal of the $O(1/n)$ Poisson shift complete the proof.

---

## 2. Normalization and Finite-Horizon Boundedness

Translate $\theta_*$ to the origin by setting, for $x \in \mathbb{R}^d$ and $y \in \mathcal{Y}$,
$$
x_n := \theta_n - \theta_*, \qquad F_0(x, y) := F(\theta_* + x, y), \qquad f_0(x) := f(\theta_* + x),
$$
$$
T_0(x) := T(\theta_* + x) - \theta_* = x + f_0(x), \qquad H_0(x, y) := H_{\theta_* + x}(y).
$$
Then $x_0 = \theta_0 - \theta_*$ is deterministic, $x_{n+1} = x_n + \alpha_n F_0(x_n, Y_n)$, $T_0(0) = 0$, $f_0(0) = 0$, and for all $x, x' \in \mathbb{R}^d$ and $y \in \mathcal{Y}$:
- $\|T_0(x) - T_0(x')\| \le \kappa\|x - x'\|$, $\|T_0(x)\| \le \kappa\|x\|$, $\|f_0(x) - f_0(x')\| \le (1 + \kappa)\|x - x'\|$, and $\|f_0(x)\| \le (1 + \kappa)\|x\|$;
- $\|F_0(x, y)\| \le B_F + L_F\|x\|$;
- $\|H_0(x, y) - H_0(x', y)\| \le L_H\|x - x'\|$ and $\|H_0(x, y)\| \le B_H + L_H\|x\|$;
- $H_0(x, y) - (PH_0(x, \cdot))(y) = F_0(x, y) - f_0(x)$.

**Bochner inequality in an arbitrary norm.** For any probability measure $\rho$ on $(\mathcal{Y}, \mathcal{F})$ and any Bochner-integrable $g : \mathcal{Y} \to \mathbb{R}^d$, write $v := \int_{\mathcal{Y}} g\,d\rho$. If $v = 0$, then $\|v\| = 0 \le \int \|g\|\,d\rho$. If $v \neq 0$, the Hahn–Banach extension theorem yields a linear functional $\varphi : \mathbb{R}^d \to \mathbb{R}$ satisfying $\varphi(v) = \|v\|$ and $\varphi(w) \le \|w\|$ for all $w \in \mathbb{R}^d$ (hence $|\varphi(w)| \le \|w\|$, so $\varphi$ is continuous). Commuting $\varphi$ with the Bochner integral gives
$$
\left\|\int_{\mathcal{Y}} g\,d\rho\right\| = \varphi\!\left(\int_{\mathcal{Y}} g\,d\rho\right) = \int_{\mathcal{Y}} \varphi(g)\,d\rho \le \int_{\mathcal{Y}} \|g\|\,d\rho.
$$
Applying this to $y' \mapsto H_0(x, y')$ under $\rho = P(y, \cdot)$ (which is bounded and measurable, hence Bochner integrable) gives
$$
\|(PH_0(x, \cdot))(y)\| \le B_H + L_H\|x\| \qquad (\forall x \in \mathbb{R}^d,\;\forall y \in \mathcal{Y}).
$$

**Deterministic finite-horizon bound.** Define the deterministic nonnegative sequence $(U_n)_{n \ge 0}$ recursively by
$$
U_0 := \|x_0\|, \qquad U_{n+1} := (1 + \alpha_n L_F) U_n + \alpha_n B_F.
$$
By induction on $n \ge 0$, using $x_{n+1} = x_n + \alpha_n F_0(x_n, Y_n)$ and joint measurability of $F_0$, each $x_n$ is $\mathcal{G}_n$-measurable and satisfies $\|x_n(\omega)\| \le U_n < \infty$ for every $\omega \in \Omega$.

---

## 3. Moreau-Envelope Smoothing of an Arbitrary Norm

Let $\langle \cdot, \cdot \rangle$ and $\|\cdot\|_2$ denote the standard Euclidean inner product and norm on $\mathbb{R}^d$. Since $\mathbb{R}^d$ is finite-dimensional, compactness of the Euclidean unit sphere yields constants $0 < \ell \le u < \infty$ such that
$$
\ell\|x\|_2 \le \|x\| \le u\|x\|_2 \qquad (\forall x \in \mathbb{R}^d).
$$
Since $2a(1 - \kappa) > 1$ and $\kappa \in (0, 1)$, we have $\kappa < 1 - \frac{1}{2a} < 1$. Define
$$
\kappa_* := \frac{1}{2}\!\left(\kappa + 1 - \frac{1}{2a}\right) \in \left(\kappa,\; 1 - \frac{1}{2a}\right),
\qquad \mu := \frac{(\kappa_*/\kappa)^2 - 1}{u^2} > 0,
\qquad q := \sqrt{1 + u^2\mu} = \frac{\kappa_*}{\kappa} > 1.
$$
Then $\kappa_\mu := \kappa q = \kappa_* \in (0, 1)$ and the effective contraction parameter preserves the strict supercritical margin:
$$
c := 2a(1 - \kappa_\mu) = 2a(1 - \kappa_*) = a(1 - \kappa) + \frac{1}{2} > 1.
$$

Set $g(v) := \frac{1}{2}\|v\|^2$ and define the Euclidean Moreau envelope $M : \mathbb{R}^d \to [0, \infty)$ by
$$
M(z) := \inf_{v \in \mathbb{R}^d} \phi_z(v), \qquad \phi_z(v) := \frac{1}{2}\|v\|^2 + \frac{1}{2\mu}\|z - v\|_2^2.
$$

**Lemma 1 (Moreau envelope properties).** *The function $M$ satisfies:*
1. *For every $z \in \mathbb{R}^d$, $\phi_z$ attains its infimum at a unique point $p(z) \in \mathbb{R}^d$, and $G(z) := \frac{1}{\mu}(z - p(z))$ is $\frac{1}{\mu}$-Lipschitz in $\|\cdot\|_2$ (hence continuous and Borel measurable).*
2. *For all $z, w \in \mathbb{R}^d$,*
   $$
   0 \le M(w) - M(z) - \langle G(z), w - z \rangle \le \frac{1}{2\mu}\|w - z\|_2^2.
   $$
   *Hence $M$ is convex and everywhere Fréchet differentiable with $\nabla M(z) = G(z)$.*
3. *For all $\lambda \in \mathbb{R}$ and $z \in \mathbb{R}^d$, $M(\lambda z) = \lambda^2 M(z)$ and $\langle \nabla M(z), z \rangle = 2 M(z)$.*
4. *For all $z \in \mathbb{R}^d$,*
   $$
   \frac{1}{2q^2}\|z\|^2 \le M(z) \le \frac{1}{2}\|z\|^2.
   $$
5. *For all $z, w \in \mathbb{R}^d$,*
   $$
   |\langle \nabla M(z), w \rangle| \le 2\sqrt{M(z)M(w)} \le \sqrt{2M(z)}\,\|w\|,
   $$
   *and*
   $$
   \langle \nabla M(z), f_0(z) \rangle \le -2(1 - \kappa_\mu) M(z).
   $$

*Proof.*
**(1)–(2)** Fix $z \in \mathbb{R}^d$. Put $R := \sqrt{\mu\|z\|^2} + 1$. Whenever $\|v - z\|_2 > R$, we have $\phi_z(v) \ge \frac{1}{2\mu}\|z - v\|_2^2 \ge \frac{1}{2}\|z\|^2 = \phi_z(z)$. By continuity of $\phi_z$ on the compact closed Euclidean ball $\overline{B}_2(z, R)$, $\phi_z$ attains its global minimum at some $p(z) \in \overline{B}_2(z, R)$. If $p_1, p_2$ are both minimizers, convexity of $g$ and the parallelogram law at $m = \frac{1}{2}(p_1 + p_2)$ yield
$$
\phi_z(m) \le \frac{1}{2}\phi_z(p_1) + \frac{1}{2}\phi_z(p_2) - \frac{1}{8\mu}\|p_1 - p_2\|_2^2,
$$
forcing $\|p_1 - p_2\|_2 = 0$, i.e., $p_1 = p_2$.

Evaluating $\phi_w$ at $v = p(z)$ immediately gives the upper quadratic bound:
$$
M(w) \le g(p(z)) + \frac{1}{2\mu}\|w - p(z)\|_2^2 = M(z) + \langle G(z), w - z \rangle + \frac{1}{2\mu}\|w - z\|_2^2.
$$
For the lower bound, take any $v \in \mathbb{R}^d$ and $t \in (0, 1)$, and set $v_t := (1 - t)p(z) + t v$. Convexity of $g$ and optimality of $p(z)$ yield
$$
0 \le \frac{\phi_z(v_t) - \phi_z(p(z))}{t} \le g(v) - g(p(z)) - \langle G(z), v - p(z) \rangle + \frac{t}{2\mu}\|v - p(z)\|_2^2.
$$
Letting $t \downarrow 0$ yields the variational inequality
$$
\langle G(z), v - p(z) \rangle \le g(v) - g(p(z)) \qquad (\forall v \in \mathbb{R}^d). \tag{1}
$$
Applying (1) at $v = p(w)$ together with $\frac{1}{2\mu}(\|a\|_2^2 - \|b\|_2^2) \ge \frac{1}{\mu}\langle b, a - b \rangle$ for $a = w - p(w)$ and $b = z - p(z)$ gives
$$
M(w) - M(z) \ge \langle G(z), p(w) - p(z) \rangle + \langle G(z), (w - p(w)) - (z - p(z)) \rangle = \langle G(z), w - z \rangle,
$$
proving (2). Moreover, adding (1) for $(z_1, v = p(z_2))$ and $(z_2, v = p(z_1))$ yields $\langle G(z_1) - G(z_2), p(z_1) - p(z_2) \rangle \ge 0$. Since $z_1 - z_2 = (p(z_1) - p(z_2)) + \mu(G(z_1) - G(z_2))$, expanding the squared Euclidean norm yields $\mu^2\|G(z_1) - G(z_2)\|_2^2 \le \|z_1 - z_2\|_2^2$, proving (1).

**(3)** Clearly $M(0) = 0$. For $\lambda \neq 0$, substituting $v = \lambda \tilde{v}$ in $\phi_{\lambda z}(v)$ gives $\phi_{\lambda z}(\lambda \tilde{v}) = \lambda^2 \phi_z(\tilde{v})$, so $M(\lambda z) = \lambda^2 M(z)$. Applying the lower bound in (2) to $w = (1 + \varepsilon)z$ gives $0 \le \varepsilon(2 M(z) - \langle \nabla M(z), z \rangle) + \varepsilon^2 M(z)$ for every $\varepsilon \in \mathbb{R}$, which forces $\langle \nabla M(z), z \rangle = 2 M(z)$.

**(4)** Setting $v = z$ gives $M(z) \le \phi_z(z) = \frac{1}{2}\|z\|^2$. Conversely, for every $v \in \mathbb{R}^d$,
$$
\|z\| \le \|v\| + \|z - v\| \le \|v\| + u\|z - v\|_2 = 1 \cdot \|v\| + (u\sqrt{\mu})\cdot \frac{\|z - v\|_2}{\sqrt{\mu}}.
$$
By Cauchy–Schwarz, $\|z\|^2 \le (1 + u^2\mu)\bigl(\|v\|^2 + \mu^{-1}\|z - v\|_2^2\bigr) = 2q^2 \phi_z(v)$. Taking the infimum over $v$ yields $\frac{1}{2q^2}\|z\|^2 \le M(z)$.

**(5)** By (2) and (3), for all $z, w \in \mathbb{R}^d$ and $\lambda \in \mathbb{R}$,
$$
0 \le M(\lambda w) - M(z) - \langle \nabla M(z), \lambda w - z \rangle = \lambda^2 M(w) - \lambda \langle \nabla M(z), w \rangle + M(z).
$$
If $M(w) = 0$, then $w = 0$ by (4) and the inequality is trivial; if $M(w) > 0$, evaluating at $\lambda = \langle \nabla M(z), w \rangle / (2M(w))$ gives $\langle \nabla M(z), w \rangle^2 \le 4 M(z)M(w)$. Taking square roots and using $M(w) \le \frac{1}{2}\|w\|^2$ gives $|\langle \nabla M(z), w \rangle| \le 2\sqrt{M(z)M(w)} \le \sqrt{2M(z)}\,\|w\|$.

Finally, by (4) and $\|T_0(z)\| \le \kappa\|z\|$,
$$
M(T_0(z)) \le \frac{1}{2}\|T_0(z)\|^2 \le \frac{\kappa^2}{2}\|z\|^2 \le \kappa^2 q^2 M(z) = \kappa_\mu^2 M(z).
$$
Using $f_0(z) = T_0(z) - z$ and (3),
$$
\langle \nabla M(z), f_0(z) \rangle = \langle \nabla M(z), T_0(z) \rangle - 2 M(z) \le 2\sqrt{M(z)M(T_0(z))} - 2 M(z) \le -2(1 - \kappa_\mu) M(z). \qquad \square
$$

---

## 4. Perturbed-Iterate Poisson Reduction and One-Step Lyapunov Drift

For each $n \ge 0$, define the perturbed iterate, Lyapunov value, martingale difference, projected martingale increment, and remainder:
$$
z_n := x_n + \alpha_n H_0(x_n, Y_n), \qquad V_n := M(z_n),
$$
$$
M_{n+1} := H_0(x_n, Y_{n+1}) - (PH_0(x_n, \cdot))(Y_n), \qquad \xi_{n+1} := \alpha_n \langle \nabla M(z_n), M_{n+1} \rangle,
$$
$$
r_{n+1} := \alpha_n\bigl(f_0(x_n) - f_0(z_n)\bigr) + (\alpha_{n+1} - \alpha_n) H_0(x_n, Y_{n+1}) + \alpha_{n+1}\bigl(H_0(x_{n+1}, Y_{n+1}) - H_0(x_n, Y_{n+1})\bigr).
$$
Substituting the Poisson equation $x_{n+1} - x_n = \alpha_n f_0(x_n) + \alpha_n H_0(x_n, Y_n) - \alpha_n (PH_0(x_n, \cdot))(Y_n)$ cancels $\pm \alpha_n H_0(x_n, Y_n)$ identically:
$$
z_{n+1} - z_n = \alpha_n f_0(z_n) + \alpha_n M_{n+1} + r_{n+1} =: \Delta_n. \tag{2}
$$

**Lemma 2 (Martingale property and one-step Moreau–Lyapunov recursion).** *For every $n \ge 0$, $z_n$, $V_n$, and $\nabla M(z_n)$ are $\mathcal{G}_n$-measurable and deterministically bounded, and $\mathbb{E}[\xi_{n+1} \mid \mathcal{G}_n] = 0$ almost surely. Moreover, with the explicit deterministic constants $c' := \frac{c+1}{2} > 1$, $K \ge 0$, $B \ge 1$, and $N_1 \ge 1$ defined below, we have pointwise everywhere for all $n \ge N_1$:*
$$
V_{n+1} \le \left(1 - \frac{c'}{n+1}\right) V_n + \frac{K}{(n+1)^2} + \xi_{n+1}, \tag{3}
$$
*and whenever $V_n \le 1$,*
$$
|\xi_{n+1}| \le \frac{B}{n+1}\sqrt{V_n}. \tag{4}
$$

*Proof.*
*Measurability and martingale property.* Since $\|x_n(\omega)\| \le U_n$ everywhere and $H_0, M, \nabla M$ are measurable and bounded on norm balls (by Lemma 1(1)), $z_n$, $V_n$, and $\nabla M(z_n)$ are $\mathcal{G}_n$-measurable and deterministically bounded. For each coordinate $i \in \{1, \dots, d\}$, the truncated map $h_n^{(i)}(x, y') := H_0^{(i)}(x, y')\mathbf{1}_{\{\|x\| \le U_n\}}$ is bounded and $(\mathcal{B}(\mathbb{R}^d) \otimes \mathcal{F})$-measurable. For every measurable rectangle $A \times B \in \mathcal{B}(\mathbb{R}^d) \times \mathcal{F}$, the Markov property yields
$$
\mathbb{E}[\mathbf{1}_A(x_n)\mathbf{1}_B(Y_{n+1}) \mid \mathcal{G}_n] = \mathbf{1}_A(x_n) P(Y_n, B) \qquad \text{a.s.}
$$
Because measurable rectangles form a $\pi$-system generating $\mathcal{B}(\mathbb{R}^d) \otimes \mathcal{F}$, a $\pi$–$\lambda$ and simple-function/monotone-convergence argument extends this identity to every bounded jointly measurable function, hence to each $h_n^{(i)}$. Since $\|x_n\| \le U_n$ everywhere, $h_n^{(i)}(x_n, y') = H_0^{(i)}(x_n, y')$, proving $\mathbb{E}[M_{n+1} \mid \mathcal{G}_n] = 0$ a.s. Pulling out the bounded $\mathcal{G}_n$-measurable vector $\nabla M(z_n)$ yields $\mathbb{E}[\xi_{n+1} \mid \mathcal{G}_n] = 0$ a.s.

*Pointwise bounds.* Put $N_0 := \max(1, \lceil 2a L_H \rceil)$. For all $n \ge N_0$, $\alpha_n L_H \le \frac{1}{2}$ and $\alpha_n \le a$, so
$$
\|x_n\| \le \|z_n\| + \alpha_n\|H_0(x_n, Y_n)\| \le \|z_n\| + \alpha_n B_H + \frac{1}{2}\|x_n\|.
$$
Rearranging and using $\|z_n\| \le q\sqrt{2 V_n}$ (Lemma 1(4)) gives
$$
\|x_n\| \le 2\|z_n\| + 2\alpha_n B_H \le 2a B_H + A_1\sqrt{V_n}, \qquad A_1 := 2\sqrt{2}\,q.
$$
Consequently, for all $n \ge N_0$:
1. $\|M_{n+1}\| \le \|H_0(x_n, Y_{n+1})\| + \|(PH_0(x_n, \cdot))(Y_n)\| \le 2(B_H + L_H\|x_n\|) \le M_0 + M_1\sqrt{V_n}$, with
   $$
   M_0 := 2(B_H + 2a B_H L_H), \qquad M_1 := 2 L_H A_1.
   $$
2. Since $|\alpha_{n+1} - \alpha_n| = \frac{a}{(n+1)(n+2)} \le \frac{1}{a}\alpha_n^2$ and $\alpha_{n+1} \le \alpha_n$,
   $$
   \begin{aligned}
   \|r_{n+1}\| &\le \alpha_n(1+\kappa)\|z_n - x_n\| + \frac{1}{a}\alpha_n^2(B_H + L_H\|x_n\|) + \alpha_n L_H\|x_{n+1} - x_n\| \\
   &\le \alpha_n^2\left[\left(1 + \kappa + \frac{1}{a}\right)(B_H + L_H\|x_n\|) + L_H(B_F + L_F\|x_n\|)\right] \le \alpha_n^2(R_0 + R_1\sqrt{V_n}),
   \end{aligned}
   $$
   with $R_{\mathrm{const}} := (1 + \kappa + a^{-1})B_H + L_H B_F$, $R_{\mathrm{lin}} := (1 + \kappa + a^{-1})L_H + L_H L_F$, $R_0 := R_{\mathrm{const}} + 2a B_H R_{\mathrm{lin}}$, and $R_1 := R_{\mathrm{lin}} A_1$.
3. Using $\|f_0(z_n)\| \le (1 + \kappa)q\sqrt{2 V_n}$ and $\alpha_n \le a$,
   $$
   \|\Delta_n\| \le \alpha_n\|f_0(z_n)\| + \alpha_n\|M_{n+1}\| + \|r_{n+1}\| \le \alpha_n(E_0 + E_1\sqrt{V_n}),
   $$
   where $E_0 := M_0 + a R_0$ and $E_1 := (1 + \kappa)q\sqrt{2} + M_1 + a R_1$.

Applying Lemma 1(2) and Lemma 1(5) to $V_{n+1} = M(z_n + \Delta_n)$ gives
$$
V_{n+1} \le V_n - \frac{c}{n+1} V_n + \xi_{n+1} + \langle \nabla M(z_n), r_{n+1} \rangle + \frac{1}{2\mu}\|\Delta_n\|_2^2.
$$
By Lemma 1(5) and $\sqrt{2 V_n} \le \frac{1}{2} + V_n$,
$$
|\langle \nabla M(z_n), r_{n+1} \rangle| \le \sqrt{2 V_n}\,\|r_{n+1}\| \le \alpha_n^2\!\left(\frac{R_0}{2} + (R_0 + \sqrt{2}R_1) V_n\right).
$$
By $\|\Delta_n\|_2 \le \ell^{-1}\|\Delta_n\|$ and $(E_0 + E_1\sqrt{V_n})^2 \le 2(E_0^2 + E_1^2 V_n)$,
$$
\frac{1}{2\mu}\|\Delta_n\|_2^2 \le \frac{\alpha_n^2}{\mu\ell^2}(E_0^2 + E_1^2 V_n).
$$
Set
$$
C_{\mathrm{const}} := a^2\!\left(\frac{R_0}{2} + \frac{E_0^2}{\mu\ell^2}\right),
\qquad C_{\mathrm{lin}} := a^2\!\left(R_0 + \sqrt{2}R_1 + \frac{E_1^2}{\mu\ell^2}\right),
\qquad K := \max(C_{\mathrm{const}}, C_{\mathrm{lin}}) \ge 0.
$$
Then for all $n \ge N_0$,
$$
V_{n+1} \le \left(1 - \frac{c}{n+1} + \frac{K}{(n+1)^2}\right) V_n + \frac{K}{(n+1)^2} + \xi_{n+1}.
$$
Put $c' := \frac{c+1}{2} > 1$, $\delta := \frac{c-1}{2} > 0$, and $N_1 := \max\bigl(N_0,\; \lceil K/\delta \rceil,\; \lceil c' \rceil + 1\bigr)$. For every $n \ge N_1$, $\frac{K}{n+1} \le \delta$, establishing (3) pointwise everywhere. Finally, by Lemma 1(5), whenever $V_n \le 1$ and $n \ge N_1$,
$$
|\xi_{n+1}| = \alpha_n |\langle \nabla M(z_n), M_{n+1} \rangle| \le \frac{a}{n+1}\sqrt{2 V_n}\,(M_0 + M_1) \le \frac{B}{n+1}\sqrt{V_n},
$$
with $B := \max\bigl(a\sqrt{2}(M_0 + M_1),\; 1\bigr) \ge 1$, proving (4). $\square$

---

## 5. Almost-Sure Convergence

**Lemma 3.** *$V_n \to 0$ almost surely as $n \to \infty$.*

*Proof.* For $n \ge N_1$, define
$$
W_n := V_n + K \sum_{j=n}^{\infty} \frac{1}{(j+1)^2} \ge 0.
$$
Each $W_n$ is $\mathcal{G}_n$-measurable and deterministically bounded, and taking conditional expectations in (3) yields
$$
\mathbb{E}[W_{n+1} \mid \mathcal{G}_n] \le W_n - \frac{c'}{n+1} V_n \le W_n \qquad \text{a.s.}
$$
Thus $(W_n)_{n \ge N_1}$ is a nonnegative supermartingale. By Doob's supermartingale convergence theorem, $W_n$ converges almost surely to a finite nonnegative random variable $W_\infty$; since $\sum_{j=n}^\infty (j+1)^{-2} \to 0$, $V_n \to W_\infty$ a.s. Taking expectations and telescoping from $N_1$ to $N$ gives
$$
c'\sum_{n=N_1}^{N} \frac{\mathbb{E}[V_n]}{n+1} \le \mathbb{E}[W_{N_1}] - \mathbb{E}[W_{N+1}] \le \mathbb{E}[W_{N_1}] < \infty.
$$
By the monotone convergence theorem, $\mathbb{E}\!\left[\sum_{n=N_1}^\infty \frac{V_n}{n+1}\right] < \infty$, so $\sum_{n=N_1}^\infty \frac{V_n}{n+1} < \infty$ a.s. Since $\sum_{n=N_1}^\infty \frac{1}{n+1} = \infty$ and $V_n \to W_\infty \ge 0$ a.s., we must have $W_\infty = 0$ a.s., i.e., $V_n \to 0$ a.s. $\square$

---

## 6. Zero-Absorbing Localization and Uniform Exponential Moments

Define the deterministic positive constants
$$
\gamma := \frac{c' - 1}{B^2} > 0, \qquad \eta := \frac{c' - 1}{2} > 0, \qquad m_0 := \max\bigl(N_1,\; \lceil \eta \rceil + 2\bigr).
$$
Then $m_0 \ge 2$ and $0 < \frac{\eta}{n} < 1$ for every $n \ge m_0$.

Fix an arbitrary integer $m \ge m_0$, define the stopping time $\tau_m := \inf\{n \ge m : V_n > 1\} \in \{m, m+1, \dots, \infty\}$ (with $\inf \emptyset := \infty$), and define the zero-absorbing truncated process for $n \ge m$:
$$
\widetilde{V}_n := V_n \mathbf{1}_{\{\tau_m > n\}}, \qquad \widetilde{\xi}_{n+1} := \xi_{n+1}\mathbf{1}_{\{\tau_m > n\}}.
$$

**Lemma 4 (Localized conditional MGF contraction).** *For every $n \ge m$:*
1. *$0 \le \widetilde{V}_n \le 1$ everywhere, $\widetilde{V}_n$ is $\mathcal{G}_n$-measurable, and $\mathbb{E}[\widetilde{\xi}_{n+1} \mid \mathcal{G}_n] = 0$ a.s.*
2. *Pointwise everywhere,*
   $$
   \widetilde{V}_{n+1} \le \left(1 - \frac{c'}{n+1}\right)\widetilde{V}_n + \frac{K}{(n+1)^2} + \widetilde{\xi}_{n+1},
   \qquad |\widetilde{\xi}_{n+1}| \le \frac{B}{n+1}\sqrt{\widetilde{V}_n}.
   $$
3. *Almost surely,*
   $$
   \mathbb{E}\!\left[\exp\!\bigl(\gamma(n+1)\widetilde{V}_{n+1}\bigr) \;\middle|\; \mathcal{G}_n\right]
   \le \exp\!\left(\left(1 - \frac{\eta}{n}\right)\gamma n \widetilde{V}_n + \frac{\gamma K}{n+1}\right). \tag{5}
   $$

*Proof.*
**(1)** Since $\{\tau_m > n\} = \bigcap_{j=m}^n \{V_j \le 1\} \in \mathcal{G}_n$, $\widetilde{V}_n$ is $\mathcal{G}_n$-measurable with $0 \le \widetilde{V}_n \le 1$ everywhere, and $\mathbb{E}[\widetilde{\xi}_{n+1} \mid \mathcal{G}_n] = \mathbf{1}_{\{\tau_m > n\}}\mathbb{E}[\xi_{n+1} \mid \mathcal{G}_n] = 0$ a.s.

**(2)** On $\{\tau_m \le n\}$, we also have $\tau_m \le n + 1$, so $\widetilde{V}_n = \widetilde{V}_{n+1} = \widetilde{\xi}_{n+1} = 0$, and both inequalities hold trivially since $K \ge 0$. On $\{\tau_m > n\}$, we have $V_n \le 1$, $\widetilde{V}_n = V_n$, $\widetilde{\xi}_{n+1} = \xi_{n+1}$, and $\widetilde{V}_{n+1} = V_{n+1}\mathbf{1}_{\{\tau_m > n+1\}} \le V_{n+1}$ (because $V_{n+1} \ge 0$, even when $\tau_m = n + 1$). Thus (3) and (4) give both inequalities.

**(3)** First recall the symmetric conditional Hoeffding bound: if $X$ is bounded with $\mathbb{E}[X \mid \mathcal{G}_n] = 0$ a.s. and $|X| \le b$ everywhere for a bounded $\mathcal{G}_n$-measurable $b \ge 0$, then $\mathbb{E}[e^X \mid \mathcal{G}_n] \le e^{b^2/2}$ a.s. Indeed, on $\{b = 0\}$, $X = 0$; on $\{b > 0\}$, convexity of $t \mapsto e^t$ on $[-b, b]$ gives
$$
e^X \le \frac{b + X}{2b} e^b + \frac{b - X}{2b} e^{-b} = \cosh(b) + \frac{\sinh(b)}{b} X.
$$
Because $s(b) := \frac{\sinh(b)}{b}\mathbf{1}_{\{b>0\}}$ is bounded and $\mathcal{G}_n$-measurable, taking conditional expectations yields $\mathbb{E}[e^X \mid \mathcal{G}_n] \le \cosh(b)$ a.s., and $(2j)! \ge 2^j j!$ yields $\cosh(b) = \sum_{j=0}^\infty \frac{b^{2j}}{(2j)!} \le \sum_{j=0}^\infty \frac{b^{2j}}{2^j j!} = e^{b^2/2}$.

Now multiply the recursion in (2) by $\gamma(n + 1)$, exponentiate, and take conditional expectation given $\mathcal{G}_n$:
$$
\mathbb{E}\!\left[\exp\!\bigl(\gamma(n+1)\widetilde{V}_{n+1}\bigr) \;\middle|\; \mathcal{G}_n\right]
\le \exp\!\left(\gamma(n + 1 - c')\widetilde{V}_n + \frac{\gamma K}{n+1}\right)
\mathbb{E}\!\left[\exp\!\bigl(\gamma(n+1)\widetilde{\xi}_{n+1}\bigr) \;\middle|\; \mathcal{G}_n\right].
$$
Apply the conditional Hoeffding bound to $X := \gamma(n+1)\widetilde{\xi}_{n+1}$ with $b := \gamma B\sqrt{\widetilde{V}_n} \le \gamma B$. Because $(n+1)$ cancels identically in $|X| \le b$, we obtain $\mathbb{E}[e^X \mid \mathcal{G}_n] \le \exp\bigl(\frac{1}{2}\gamma^2 B^2 \widetilde{V}_n\bigr)$ a.s. By our choices $\gamma = \frac{c'-1}{B^2}$ and $\eta = \frac{c'-1}{2}$,
$$
\gamma(n + 1 - c') + \frac{1}{2}\gamma^2 B^2 = \gamma n - \gamma\!\left(c' - 1 - \frac{c'-1}{2}\right) = \gamma n - \gamma\eta = \left(1 - \frac{\eta}{n}\right)\gamma n,
$$
establishing (5). $\square$

**Lemma 5 (Uniform exponential moment bound).** *With $M_m := \max\!\bigl(\log \mathbb{E}[\exp(\gamma m \widetilde{V}_m)],\; \frac{\gamma K}{\eta}\bigr) < \infty$,*
$$
\sup_{n \ge m} \mathbb{E}\!\left[\exp(\gamma n \widetilde{V}_n)\right] \le e^{M_m}.
$$

*Proof.* Put $Z_n := \exp(\gamma n \widetilde{V}_n)$ and $L_n := \log \mathbb{E}[Z_n]$ for $n \ge m$. Since $1 \le Z_n \le e^{\gamma n}$, $L_n \in [0, \gamma n]$ is finite. Because $r_n := 1 - \frac{\eta}{n} \in (0, 1)$ for all $n \ge m \ge m_0$, weighted AM–GM (equivalently concave Jensen for $u \mapsto u^{r_n}$) gives $\mathbb{E}[Z_n^{r_n}] \le (\mathbb{E}[Z_n])^{r_n}$. Taking expectations in (5) and then logarithms yields
$$
L_{n+1} \le \left(1 - \frac{\eta}{n}\right) L_n + \frac{\gamma K}{n+1} \le \left(1 - \frac{\eta}{n}\right) L_n + \frac{\gamma K}{n} \qquad (\forall n \ge m).
$$
By induction on $n \ge m$: $L_m \le M_m$ by definition, and if $L_n \le M_m$, then since $1 - \frac{\eta}{n} > 0$,
$$
L_{n+1} \le \left(1 - \frac{\eta}{n}\right) M_m + \frac{\gamma K}{n} = M_m - \frac{\eta}{n}\!\left(M_m - \frac{\gamma K}{\eta}\right) \le M_m.
$$
Thus $\mathbb{E}[\exp(\gamma n \widetilde{V}_n)] = e^{L_n} \le e^{M_m}$ for every $n \ge m$. $\square$

---

## 7. Dyadic-Block Ville Inequality, Borel–Cantelli, and Proof of Theorem 1

**Lemma 6 (LIL upper bound for $\widetilde{V}_n$).** *For every fixed integer $m \ge m_0$,*
$$
\limsup_{n\to\infty}\frac{n\widetilde{V}_n}{\log\log n} \le \frac{2}{\gamma} \qquad \text{a.s.}
$$

*Proof.* For any integer $k \ge 1$ with $2^k \ge m$, define for $n \in \{2^k, 2^k + 1, \dots, 2^{k+1}\}$:
$$
S_n := \exp\!\left(\gamma n \widetilde{V}_n - \gamma K \sum_{j=2^k}^{n-1} \frac{1}{j+1}\right),
$$
with the empty sum at $n = 2^k$ equal to $0$. Each $S_n$ is strictly positive, bounded, and $\mathcal{G}_n$-measurable. Because $\eta > 0$ and $\gamma n \widetilde{V}_n \ge 0$, (5) implies $\mathbb{E}[\exp(\gamma(n+1)\widetilde{V}_{n+1}) \mid \mathcal{G}_n] \le \exp(\gamma n \widetilde{V}_n + \frac{\gamma K}{n+1})$ a.s.; multiplying by $\exp\bigl(-\gamma K \sum_{j=2^k}^n \frac{1}{j+1}\bigr)$ gives $\mathbb{E}[S_{n+1} \mid \mathcal{G}_n] \le S_n$ a.s.

By finite-horizon Ville's maximal inequality (equivalently optional stopping at $\sigma := \min(\{n \in [2^k, 2^{k+1}] : S_n \ge \lambda\} \cup \{2^{k+1}\})$, or direct induction on disjoint first-hitting events), for every $\lambda > 0$:
$$
\lambda\,\mathbb{P}\!\left(\max_{2^k \le n \le 2^{k+1}} S_n \ge \lambda\right) \le \mathbb{E}[S_{2^k}] = \mathbb{E}\!\left[\exp(\gamma 2^k \widetilde{V}_{2^k})\right] \le e^{M_m},
$$
using Lemma 5 at $n = 2^k \ge m$. On every dyadic block,
$$
\sum_{j=2^k}^{n-1} \frac{1}{j+1} \le \sum_{j=2^k}^{2^{k+1}-1} \frac{1}{j+1} \le \frac{2^k}{2^k + 1} < 1,
$$
so $S_n \ge e^{-\gamma K}\exp(\gamma n \widetilde{V}_n)$. Choosing $\lambda := \exp(\gamma t_k - \gamma K)$ with $t_k := \frac{2}{\gamma}\log k$ yields
$$
\mathbb{P}\!\left(\max_{2^k \le n \le 2^{k+1}} n\widetilde{V}_n \ge \frac{2}{\gamma}\log k\right) \le \frac{e^{M_m + \gamma K}}{k^2}.
$$
Because $\sum_{k : 2^k \ge m} k^{-2} < \infty$, the first Borel–Cantelli lemma gives an event $\Omega_m$ of probability $1$ on which there exists $k_0(\omega)$ with $2^{k_0(\omega)} \ge \max(m, 16)$ such that $n\widetilde{V}_n(\omega) \le \frac{2}{\gamma}\log k$ for all $k \ge k_0(\omega)$ and all $n \in [2^k, 2^{k+1}]$. For any $n \ge 2^{k_0(\omega)}$, set $k := \lfloor \log_2 n \rfloor \ge k_0(\omega)$. Then $n \in [2^k, 2^{k+1}]$, $\log\log n \ge \log\log 16 > 1 > 0$, and $k \le \frac{\log n}{\log 2}$, whence $\log k \le \log\log n + \log(1/\log 2)$ and
$$
\frac{n\widetilde{V}_n(\omega)}{\log\log n} \le \frac{2}{\gamma}\!\left(1 + \frac{\log(1/\log 2)}{\log\log n}\right) \xrightarrow{n\to\infty} \frac{2}{\gamma}. \qquad \square
$$

*Proof of Theorem 1.* For each integer $m \ge m_0$, let $E_m := \{\tau_m = \infty\} = \{\forall n \ge m,\; V_n \le 1\}$ and let $\Omega_m$ be the probability-$1$ event of Lemma 6. On $E_m \cap \Omega_m$, $\widetilde{V}_n = V_n$ for all $n \ge m$, so $\limsup_{n\to\infty} \frac{n V_n}{\log\log n} \le \frac{2}{\gamma}$. By Lemma 3 ($V_n \to 0$ a.s.), $\mathbb{P}\bigl(\bigcup_{m=m_0}^\infty E_m\bigr) = 1$. Intersecting with the countable probability-$1$ intersection $\bigcap_{m=m_0}^\infty \Omega_m$ yields
$$
\limsup_{n\to\infty}\frac{n V_n}{\log\log n} \le \frac{2}{\gamma} \qquad \text{a.s.}
$$

Finally, return from $V_n = M(z_n)$ to $\|x_n\|^2 = \|\theta_n - \theta_*\|^2$. By Lemma 1(4), $\|z_n\|^2 \le 2q^2 V_n$. For all $n \ge N_0$, $\alpha_n L_H \le \frac{1}{2}$ and $(1 - \alpha_n L_H)\|x_n\| \le \|z_n\| + \alpha_n B_H$. Squaring both sides and applying $(p + s)^2 \le 2p^2 + 2s^2$ gives
$$
(1 - \alpha_n L_H)^2 \|x_n\|^2 \le 2\|z_n\|^2 + 2\alpha_n^2 B_H^2 \le 4q^2 V_n + 2\alpha_n^2 B_H^2.
$$
As $n \to \infty$, $(1 - \alpha_n L_H)^2 \to 1$ and $\frac{2n\alpha_n^2 B_H^2}{\log\log n} = \frac{2na^2 B_H^2}{(n+1)^2 \log\log n} \to 0$. Therefore,
$$
\limsup_{n\to\infty}\frac{n\|\theta_n - \theta_*\|^2}{\log\log n}
= \limsup_{n\to\infty}\frac{n\|x_n\|^2}{\log\log n}
\le 4q^2 \limsup_{n\to\infty}\frac{n V_n}{\log\log n}
\le \frac{8q^2}{\gamma} < \infty \qquad \text{a.s.} \qquad \blacksquare
$$

---

## 8. Sharpness, Phase Transition, and Scope Remarks

*(This section provides written exposition outside the Lean certificate.)*

### 8.1 Sharpened deterministic constant

In Theorem 1, replacing $(p + s)^2 \le 2p^2 + 2s^2$ with $(p + s)^2 \le (1 + \varepsilon)p^2 + (1 + \varepsilon^{-1})s^2$ and replacing $t_k = \frac{2}{\gamma}\log k$ with $t_k = \frac{1 + \varepsilon}{\gamma}\log k$ (still summable since $\sum_k k^{-(1+\varepsilon)} < \infty$ for every $\varepsilon > 0$), then intersecting over $\varepsilon = 1/j \downarrow 0$, sharpens the deterministic upper bound from $8q^2/\gamma$ to $2q^2/\gamma$. Moreover, Lemma 4(3) holds for every $\gamma \in (0, 2(c'-1)/B^2)$ with $\eta = c' - 1 - \frac{1}{2}\gamma B^2 > 0$.

### 8.2 Exact calibration on the 1D symmetric Markov benchmark

Consider $d = 1$, $\|\cdot\| = |\cdot|$ ($u = \ell = 1$), $F(\theta, y) = -(1-\kappa)\theta + y$, and a 2-state Markov chain $Y_n \in \{\pm 1\}$ with stay probability $p \in [0, 1)$ and flip probability $1 - p$. Its unique invariant law is $\pi = (\frac{1}{2}, \frac{1}{2})$, $f(\theta) = -(1-\kappa)\theta$, $\theta_* = 0$, and the exact Poisson solution is $H_\theta(y) = \frac{y}{2(1-p)}$ ($B_H = \frac{1}{2(1-p)}$, $L_H = 0$). The martingale difference $M_{n+1} = H(Y_{n+1}) - (PH)(Y_n)$ takes values $Y_n$ (prob. $p$) and $-\frac{p}{1-p} Y_n$ (prob. $1-p$), with exact conditional variance
$$
\sigma_M^2 = \mathbb{E}[M_{n+1}^2 \mid Y_n] = \frac{p}{1 - p}.
$$
Put $\beta := a(1 - \kappa)$. Three regimes emerge sharply across the threshold $2\beta = 2a(1 - \kappa) = 1$:

- **Supercritical ($2a(1-\kappa) > 1$):** By the martingale law of the iterated logarithm applied to $S_n = \sum_{k=1}^n k^{\beta - 1} M_k$ (whose predictable quadratic variation is $\langle S \rangle_n \sim \frac{\sigma_M^2}{2\beta - 1} n^{2\beta - 1}$),
  $$
  \limsup_{n\to\infty}\frac{n\theta_n^2}{\log\log n} = \frac{2a^2\sigma_M^2}{2a(1-\kappa) - 1} = \frac{2a^2 p}{(1 - p)(2a(1-\kappa) - 1)} \qquad \text{a.s.}
  $$
  In the i.i.d. Rademacher case ($p = 1/2$, $|M_{n+1}| = 1$), taking $\mu \downarrow 0$ ($q \to 1$, $c' \uparrow 2a(1-\kappa)$), $B = a\sqrt{2}$ (from $|\xi_{n+1}| = \frac{a}{n+1}|z_n||M_{n+1}| \le \frac{a\sqrt{2}}{n+1}\sqrt{V_n}$), and $\gamma \uparrow \frac{2(c'-1)}{B^2} = \frac{2a(1-\kappa)-1}{a^2}$ sends our sharpened upper bound $2q^2/\gamma$ to the exact classical constant $\frac{2a^2}{2a(1-\kappa)-1}$. At the non-mixing period-2 corner ($p = 0$), $M_{n+1} \equiv 0$, so $n\theta_n^2 = O(1/n) \to 0$, illustrating why no mixing assumption beyond the Poisson equation is needed.
- **Critical ($2a(1-\kappa) = 1$):** Here $\langle S \rangle_n \sim \sigma_M^2 \log n$, so $\operatorname{Var}(\theta_n) \sim \frac{a^2 p}{1-p}\frac{\log n}{n}$ and $\limsup_{n\to\infty}\frac{n\theta_n^2}{\log n \cdot \log\log\log n} = \frac{2a^2 p}{1-p}$ a.s., strictly violating $O(\log\log n / n)$ whenever $p > 0$.
- **Subcritical ($0 < 2a(1-\kappa) < 1$):** Even with zero noise ($Y_n \equiv 0$) and $\theta_0 \neq 0$, the exact product $\theta_n = \theta_0 \prod_{j=0}^{n-1}(1 - \frac{\beta}{j+1}) = \theta_0 \frac{\Gamma(n+1-\beta)}{\Gamma(1-\beta)\Gamma(n+1)} \sim \frac{\theta_0}{\Gamma(1-\beta)} n^{-\beta}$ gives $n\theta_n^2 \sim \frac{\theta_0^2}{\Gamma(1-\beta)^2} n^{1 - 2\beta} \to \infty$.

### 8.3 Dimension-invariance of the asymptotic constant and open directions

Notably, the certified asymptotic bound $C_* = 8q^2/\gamma$ depends only on $(\kappa, a, B_H, L_H)$ and is independent of the ambient dimension $d$ and the norm condition number $u/\ell$ (which enter only the finite-time burn-in $N_1$ via $K \propto 1/(\mu\ell^2) \propto u^2/\ell^2$). This matches the $d$-dimensional $\ell_\infty$ benchmark with $d$ independent Rademacher coordinates, where $\limsup_{n\to\infty}\max_{1 \le i \le d} \frac{n(\theta_n^{(i)})^2}{\log\log n} = \max_{1 \le i \le d}\limsup_{n\to\infty}\frac{n(\theta_n^{(i)})^2}{\log\log n} = \frac{2a^2}{2a(1-\kappa)-1}$ a.s., independent of $d$.

Establishing a matching almost-sure lower bound or an exact limiting cluster set for general nonlinear, nonsmooth contractions in arbitrary norms (for example, Q-learning at tied optimal actions where $T$ is nondifferentiable at $\theta_*$) remains open.
