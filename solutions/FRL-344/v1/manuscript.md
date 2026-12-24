# Independent Symmetric Perturbation Reproducing Two-Arm Half-Tsallis Exploration

## 1. Introduction and Main Result

In online learning and multi-armed bandits, **Follow-the-Regularized-Leader (FTRL)** and **Follow-the-Perturbed-Leader (FTPL)** are two classical mechanisms for turning cumulative reward estimates into randomized exploration policies. For Shannon entropy regularization, the two paradigms coincide exactly across any number of arms via i.i.d. Gumbel perturbations (the multinomial logit / softmax correspondence). By contrast, for the half-Tsallis entropy regularizer—famous for achieving optimal *Best-of-Both-Worlds* regret bounds in both stochastic and adversarial bandits (Zimmert and Seldin, 2021)—Kim and Tewari (2019) proved that no i.i.d. perturbation distribution can reproduce half-Tsallis FTRL when the number of arms satisfies $K \ge 4$, while identifying a heavy-tailed Fréchet-type candidate for the difference law in the two-arm setting ($K = 2$).

Lee, Honda, Ito, and Oh (2025, Section 5.1, Conjecture 5.2) clarified that even in the two-arm setting, the existence of an i.i.d. symmetric scalar perturbation distribution reproducing exact half-Tsallis FTRL choice probabilities remained open: the required difference law is uniquely determined and heavy-tailed (Fréchet index $2$), and numerical Fourier calculations suggested a positive realizing density, but an analytical existence proof was missing.

We settle this question in the affirmative, establishing existence, uniqueness, smoothness, full support, finite first absolute moment, and infinite divisibility.

Consider two arms with arbitrary estimated cumulative reward scores $s_1, s_2 \in \mathbb{R}$ (absorbing any positive learning-rate scale into the scores). The **half-Tsallis FTRL rule** selects arm 1 with probability $p^\star(s_1, s_2) \in [0, 1]$ maximizing
$$g(p) := s_1 p + s_2(1 - p) + 2\bigl(\sqrt{p} + \sqrt{1 - p}\bigr) \qquad (p \in [0, 1]).$$
The **two-arm FTPL rule** with a fixed Borel probability distribution $D$ on $\mathbb{R}$ draws independent $X, Y \sim D$ (independent of $(s_1, s_2)$) and selects arm 1 if $s_1 + X \ge s_2 + Y$.

**Theorem 1 (Existence, Uniqueness, and Complete Bernstein Structure).** *There exists a unique Borel probability distribution $D$ on $\mathbb{R}$ that is symmetric about zero and satisfies*
$$\Pr\bigl(Y - X \le (1 - p)^{-1/2} - p^{-1/2}\bigr) = p \qquad \text{for all } p \in (0, 1)$$
*when $X, Y \stackrel{\mathrm{i.i.d.}}{\sim} D$. This distribution $D$ is fixed independently of $(s_1, s_2)$, is symmetric about zero, is absolutely continuous with an even bounded $C^\infty$ Lebesgue density $f_D$ satisfying $0 < f_D(x) \le f_D(0)$ for every $x \in \mathbb{R}$ (hence fully supported on $\mathbb{R}$ and tie-free), and has finite first absolute moment*
$$\mathbb{E}_{X \sim D}[|X|] \le 4(\sqrt{2} - 1) < \infty.$$
*Consequently, the two-arm FTPL rule with i.i.d. perturbations $X, Y \sim D$ reproduces the exact choice probabilities of two-arm half-Tsallis FTRL for every pair of scores $(s_1, s_2) \in \mathbb{R}^2$. Moreover, both $D$ and the difference law $Z = Y - X$ are infinitely divisible normal variance mixtures.*

### Proof Architecture

Let $q(p) := (1 - p)^{-1/2} - p^{-1/2}$ for $p \in (0, 1)$, and let $Z$ be a real random variable with quantile function $q$, i.e., $\Pr(Z \le q(p)) = p$ for all $p \in (0, 1)$.

1. **Exact algebraic density and normal variance mixture (Lemmas 1–2).** Using the symmetric invariant $w = p(1 - p)$, we obtain the closed-form Lebesgue density
   $$f_Z(z) = H(z^2), \qquad H(u) := \frac{2}{\sqrt{1 + u}\,\bigl(1 + \sqrt{1 + u}\bigr)^{3/2}\,\bigl(3 + \sqrt{1 + u}\bigr)^{1/2}} \quad (u \ge 0).$$
   Because $H$ is the composition of a product of elementary completely monotone powers with the Bernstein function $u \mapsto \sqrt{1 + u}$, $H$ is completely monotone on $(0, \infty)$. By Bernstein's theorem, $Z \stackrel{d}{=} \sqrt{V}\,N$ for a unique positive random variable $V > 0$ independent of $N \sim \mathcal{N}(0, 1)$, so its characteristic function satisfies $\varphi_Z(t) = \mathcal{L}_V(t^2/2) > 0$ for all $t \in \mathbb{R}$, where $\mathcal{L}_V(s) := \mathbb{E}[e^{-sV}]$.
2. **Branch-cut representation and algebraic collapse (Lemma 3).** Deforming $\varphi_Z(t) = \int_{-\infty}^\infty e^{itz} H(z^2)\,dz$ around the branch cut $[i, i\infty)$ gives $\varphi_Z(t) = \int_0^\infty e^{-t(1+s)} B(s)\,ds$. Setting $z = 1 + s$ and $v = z + \sqrt{z^2 + 8}$ collapses $B(s)$ and its antiderivative $P(s) = \int_s^\infty B(\sigma)\,d\sigma$ to the single-radical rational expressions
   $$P(s) = 1 - \frac{v^3 \sqrt{v^2 - 16}}{(v^2 - 8)^2}, \qquad B(s) = \frac{32 v^4 (24 - v^2)}{\sqrt{v^2 - 16}\,(v^2 - 8)^3 (v^2 + 8)}.$$
3. **Contour rotation and uniform asymptotics (Lemma 4).** Rotating the $s$-contour through the fourth quadrant gives both a uniform large-$|t|$ asymptotic $\varphi_Z(t) = \sqrt{\frac{8\pi}{3t}}\,e^{-t}(1 + O(|t|^{-1}))$ on the entire closed right half-plane $\overline{\mathbb{H}_R} = \{\operatorname{Re} t \ge 0\}$, and a non-oscillatory real-exponential Laplace representation on the positive imaginary axis:
   $$\Psi(y) := e^{iy}\varphi_Z(iy) = \int_0^\infty e^{-y\tau} W(\tau)\,d\tau \qquad (y \ge 0),$$
   with $W(\tau) := -i B(-i\tau)$ and exact antiderivative $\Phi(\tau) := P(-i\tau) = \int_\tau^\infty W(\sigma)\,d\sigma$.
4. **Positivity on the imaginary axis via exact integer Bernstein certificates (Lemmas 5–6).** Parameterizing the ray $z = 1 - i\tau$ ($\tau > 0$) by $u \in (1, 3)$ via $y_*(u) := \sqrt{\frac{9 - u^2}{u^2 - 1}}$ and $\tau(u) := u\,y_*(u)$ yields $v = (u + 1)(1 - i y_*(u))$. Five single-interval positive-coefficient Bernstein polynomial identities (with exact integer coefficients and zero subdivisions) together with exact rational sign checks at $u = \frac{11}{4}$ and $u = \frac{59}{20}$ establish two global inequalities for all $y > 0$:
   $$\operatorname{Re}\Psi(y) > 0 \qquad \text{and} \qquad y\operatorname{Re}\Psi(y) - \operatorname{Im}\Psi(y) > 0.$$
   These immediately imply $\varphi_Z(iy) \neq 0$ for all $y \ge 0$, and that the continuous branch $\theta(y) := -\arg\varphi_Z(iy) = y - \arctan\bigl(\frac{\operatorname{Im}\Psi(y)}{\operatorname{Re}\Psi(y)}\bigr)$ satisfies $\theta(y) > 0$ for all $y > 0$ and $|\theta(y) - y| < \frac{\pi}{2}$ for all $y \ge 0$.
5. **Zero-freeness, Cauchy–Stieltjes formula, and infinite divisibility (Lemma 7 & Proof of Theorem 1).** By the Argument Principle on an indented quarter-disk, $\varphi_Z$ has no zeros in $\overline{\mathbb{H}_R}$. Hence $h(z) := -\log\varphi_Z(\sqrt{2z})$ is holomorphic on $\mathbb{C} \setminus (-\infty, 0]$ with $O(|z|^{1/2})$ bounds at both $0$ and $\infty$. Cauchy's integral formula on a keyhole contour around $(-\infty, 0]$ yields the explicit Complete Bernstein Function representation
   $$h(s) = -\log\mathcal{L}_V(s) = \frac{4}{\pi}\int_0^\infty \frac{s}{y^2 + 2s}\cdot\frac{\theta(y)}{y}\,dy \qquad (s > 0).$$
   Differentiating under the integral sign shows $h'$ is completely monotone on $(0, \infty)$. Thus $\psi(s) := e^{-\frac{1}{2} h(s)} = \sqrt{\mathcal{L}_V(s)}$ is completely monotone on $(0, \infty)$ with $\psi(0^+) = 1$ and $\psi(\infty) = 0$. By Bernstein's theorem, $\psi = \mathcal{L}_{V_1}$ for a probability law $\nu$ on $(0, \infty)$ satisfying $V_1 + V_2 \stackrel{d}{=} V$ for i.i.d. $V_1, V_2 \sim \nu$. Taking $D$ to be the law of $X = \sqrt{V_1}\,N_1$ satisfies every condition of Theorem 1.

Throughout, $\sqrt{w}$ on $\mathbb{C} \setminus (-\infty, 0]$ denotes the principal square root $\sqrt{w} = |w|^{1/2} e^{i\operatorname{Arg}(w)/2}$ with $\operatorname{Arg}(w) \in (-\pi, \pi)$, and similarly $w^\beta := \exp(\beta(\log|w| + i\operatorname{Arg}(w)))$ for $\beta \in \mathbb{R}$.

---

## 2. FTRL–FTPL Equivalence and Normal Variance Mixture Structure

### Lemma 1 (FTRL–FTPL Equivalence, Closed-Form Density of $Z$, and First Moment)

*Let $q(p) := (1 - p)^{-1/2} - p^{-1/2}$ for $p \in (0, 1)$, and let $Z$ be a real random variable with cumulative distribution function $F_Z = q^{-1}$. Then:*
1. *For every $(s_1, s_2) \in \mathbb{R}^2$, the objective $g(p) := s_1 p + s_2(1 - p) + 2(\sqrt{p} + \sqrt{1 - p})$ has a unique maximizer $p^\star(s_1, s_2) = q^{-1}(s_1 - s_2) \in (0, 1)$ over $p \in [0, 1]$.*
2. *For any Borel probability distribution $D$ on $\mathbb{R}$ and independent $X, Y \sim D$, the FTPL rule matches the FTRL choice probability for all $(s_1, s_2) \in \mathbb{R}^2$ if and only if $\Pr(Y - X \le q(p)) = p$ for all $p \in (0, 1)$, equivalently $Y - X \stackrel{d}{=} Z$. Moreover, if $D$ is absolutely continuous with respect to Lebesgue measure, then $\Pr(X = Y) = 0$ (and more generally $\Pr(s_1 + X = s_2 + Y) = 0$ for all $(s_1, s_2) \in \mathbb{R}^2$).*
3. *$Z$ is symmetric about zero, has finite first absolute moment $\mathbb{E}[|Z|] = 4(\sqrt{2} - 1)$, and has Lebesgue density $f_Z(z) = H(z^2)$ for all $z \in \mathbb{R}$, where*
   $$H(u) := \frac{2}{\sqrt{1 + u}\,\bigl(1 + \sqrt{1 + u}\bigr)^{3/2}\,\bigl(3 + \sqrt{1 + u}\bigr)^{1/2}} \qquad (u \ge 0).$$

**Proof.**
1. On $(0, 1)$, $q$ is $C^\infty$ with $q'(p) = \frac{1}{2}\bigl((1 - p)^{-3/2} + p^{-3/2}\bigr) > 0$, $\lim_{p \to 0^+} q(p) = -\infty$, and $\lim_{p \to 1^-} q(p) = +\infty$. Thus $q: (0, 1) \to \mathbb{R}$ is a strictly increasing $C^\infty$ diffeomorphism. The objective $g$ is continuous on $[0, 1]$ and differentiable on $(0, 1)$ with $g'(p) = (s_1 - s_2) - q(p)$. Letting $p^\star := q^{-1}(s_1 - s_2) \in (0, 1)$, we have $g'(p) > 0$ on $(0, p^\star)$ and $g'(p) < 0$ on $(p^\star, 1)$, so $p^\star$ is the unique maximizer of $g$ on $[0, 1]$.
2. The FTPL rule chooses arm 1 iff $s_1 + X \ge s_2 + Y$, i.e., $Y - X \le s_1 - s_2$. Because $s_1 - s_2 = q(p^\star)$ ranges over all of $\mathbb{R}$ as $(s_1, s_2)$ varies over $\mathbb{R}^2$, we have $\Pr(Y - X \le s_1 - s_2) = p^\star(s_1, s_2)$ for all $(s_1, s_2) \in \mathbb{R}^2$ iff $\Pr(Y - X \le q(p)) = p = F_Z(q(p))$ for all $p \in (0, 1)$, i.e., iff the cumulative distribution function of $Y - X$ coincides with $F_Z$ everywhere, equivalently $Y - X \stackrel{d}{=} Z$. If $D \ll \mathrm{Leb}$, Tonelli's theorem gives $\Pr(s_1 + X = s_2 + Y) = \int_{\mathbb{R}} D(\{x + s_1 - s_2\})\,D(dx) = 0$ for every $(s_1, s_2) \in \mathbb{R}^2$ (in particular $\Pr(X = Y) = 0$).
3. Since $q(1 - p) = -q(p)$, $Z$ is symmetric about zero. If $U \sim \mathrm{Uniform}(0, 1)$, then $q(U) \stackrel{d}{=} Z$, so
   $$\mathbb{E}[|Z|] = \int_0^1 \bigl|(1 - p)^{-1/2} - p^{-1/2}\bigr|\,dp = 2\int_{1/2}^1 \bigl((1 - p)^{-1/2} - p^{-1/2}\bigr)\,dp = 2\Bigl[-2\sqrt{1 - p} - 2\sqrt{p}\Bigr]_{1/2}^1 = 4(\sqrt{2} - 1).$$
   For the density, differentiating $F_Z(q(p)) = p$ gives $f_Z(z) = 1/q'(p) = \frac{2}{(1 - p)^{-3/2} + p^{-3/2}}$ where $p = F_Z(z) \in (0, 1)$ satisfies $z = (1 - p)^{-1/2} - p^{-1/2}$. Set $w := p(1 - p) \in (0, 1/4]$. Then $(1 - p)^{-1} + p^{-1} = w^{-1}$ and
   $$z^2 = (1 - p)^{-1} + p^{-1} - 2\bigl(p(1 - p)\bigr)^{-1/2} = w^{-1} - 2w^{-1/2} = \bigl(w^{-1/2} - 1\bigr)^2 - 1.$$
   Since $w \le 1/4$, we have $w^{-1/2} \ge 2$, hence $w^{-1/2} - 1 \ge 1 > 0$. Setting $r := \sqrt{1 + z^2} \ge 1$, it follows that $w^{-1/2} = r + 1$. Let $a := (1 - p)^{-1/2} > 0$ and $b := p^{-1/2} > 0$, so $ab = w^{-1/2} = r + 1$ and $a^2 + b^2 = w^{-1} = (r + 1)^2$. Therefore
   $$(a + b)^2 = a^2 + b^2 + 2ab = (r + 1)^2 + 2(r + 1) = (r + 1)(r + 3),$$
   so $a + b = (r + 1)^{1/2}(r + 3)^{1/2}$, and $a^2 - ab + b^2 = (r + 1)^2 - (r + 1) = r(r + 1)$. Multiplying gives
   $$(1 - p)^{-3/2} + p^{-3/2} = a^3 + b^3 = (a + b)(a^2 - ab + b^2) = r (r + 1)^{3/2} (r + 3)^{1/2}.$$
   Substituting $r = \sqrt{1 + z^2}$ yields $f_Z(z) = H(z^2)$ for all $z \in \mathbb{R}$. $\square$

---

### Lemma 2 (Complete Monotonicity of $H$ and Normal Variance Mixture Representation of $Z$)

*Recall that $f \in C^\infty(0, \infty)$ is **completely monotone** if $(-1)^n f^{(n)}(u) \ge 0$ for all $n \ge 0$ and $u > 0$.*
1. *(Closure rules.) If $f_1, f_2$ are completely monotone on $(0, \infty)$, then $f_1 f_2$ is completely monotone on $(0, \infty)$. If $G$ is completely monotone on $(0, \infty)$ and $\psi \in C^\infty(0, \infty)$ satisfies $\psi > 0$ and $\psi'$ is completely monotone on $(0, \infty)$, then $G \circ \psi$ is completely monotone on $(0, \infty)$.*
2. *The function $H$ from Lemma 1 is completely monotone on $(0, \infty)$ and continuous on $[0, \infty)$.*
3. *There exists a unique Borel probability measure $\rho$ on $(0, \infty)$ (the law of a positive random variable $V$) such that*
   $$f_Z(z) = \int_{(0, \infty)} \frac{1}{\sqrt{2\pi v}}\, e^{-z^2/(2v)}\,\rho(dv) \qquad (z \in \mathbb{R}),$$
   *i.e., $Z \stackrel{d}{=} \sqrt{V}\,N$ with $N \sim \mathcal{N}(0, 1)$ independent of $V$. Consequently, the characteristic function $\varphi_Z(t) := \mathbb{E}[e^{itZ}]$ and Laplace transform $\mathcal{L}_V(s) := \mathbb{E}[e^{-sV}]$ satisfy*
   $$\varphi_Z(t) = \mathcal{L}_V(t^2/2) = \int_{(0, \infty)} e^{-t^2 v / 2}\,\rho(dv) > 0 \qquad \text{for all } t \in \mathbb{R},$$
   *and $\sqrt{\frac{2}{\pi}}\,\mathbb{E}[\sqrt{V}] = \mathbb{E}[|Z|] = 4(\sqrt{2} - 1)$.*

**Proof.**
1. By Leibniz's rule, $(-1)^n(f_1 f_2)^{(n)} = \sum_{k=0}^n \binom{n}{k} \bigl((-1)^k f_1^{(k)}\bigr)\bigl((-1)^{n-k} f_2^{(n-k)}\bigr) \ge 0$. For the composition $G \circ \psi$, we prove by induction on $n \ge 0$ that $(-1)^n (G \circ \psi)^{(n)}(u)$ is a nonnegative-coefficient finite sum of products of the form
   $$T(u) = \bigl((-1)^k G^{(k)}(\psi(u))\bigr)\prod_{j=1}^m \bigl((-1)^{r_j - 1} \psi^{(r_j)}(u)\bigr)$$
   with integers $k \ge 0$, $m \ge 0$, and $r_j \ge 1$. For $n = 0$ this is $G(\psi(u)) \ge 0$. Differentiating such a term $T(u)$ and multiplying by $-1$ produces
   $$-T'(u) = \bigl((-1)^{k+1} G^{(k+1)}(\psi(u))\bigr)\,\psi'(u)\prod_{j=1}^m (-1)^{r_j - 1}\psi^{(r_j)}(u) + \sum_{\ell=1}^m \bigl((-1)^k G^{(k)}(\psi(u))\bigr)\bigl((-1)^{r_\ell}\psi^{(r_\ell + 1)}(u)\bigr)\prod_{j \neq \ell} (-1)^{r_j - 1}\psi^{(r_j)}(u).$$
   Every factor in every resulting term again has the same form and is nonnegative (since $\psi'$ is completely monotone, $(-1)^{r-1}\psi^{(r)} = (-1)^{r-1}(\psi')^{(r-1)} \ge 0$ for all $r \ge 1$). This completes the induction.
2. For any $a \ge 0$ and $\beta > 0$, $r \mapsto (a + r)^{-\beta}$ is completely monotone on $(0, \infty)$ because $(-1)^n \frac{d^n}{dr^n}(a + r)^{-\beta} = \beta(\beta + 1)\cdots(\beta + n - 1)(a + r)^{-\beta - n} > 0$. Applying part 1, the product $G(r) := 2 r^{-1}(1 + r)^{-3/2}(3 + r)^{-1/2}$ is completely monotone on $(0, \infty)$. Moreover, $\psi(u) := (1 + u)^{1/2} > 0$ has derivative $\psi'(u) = \frac{1}{2}(1 + u)^{-1/2}$, which is completely monotone on $(0, \infty)$. Hence $H = G \circ \psi$ is completely monotone on $(0, \infty)$ and continuous on $[0, \infty)$.
3. By Bernstein's theorem on completely monotone functions (Widder, 1941, Theorem IV.12a; Feller, 1971, Vol. II, Section XIII.4, Theorem 1), there exists a unique finite Borel measure $\mu$ on $[0, \infty)$ such that $H(u) = \int_{[0, \infty)} e^{-\lambda u}\,\mu(d\lambda)$ for all $u \ge 0$. Since $\lim_{u \to \infty} H(u) = 0$, the Dominated Convergence Theorem gives $\mu(\{0\}) = \lim_{u \to \infty} H(u) = 0$, so $\mu$ is supported on $(0, \infty)$. Define the Borel measure $\rho$ on $(0, \infty)$ by
   $$\rho(E) := \int_{\{\lambda > 0 : (2\lambda)^{-1} \in E\}} \sqrt{\frac{\pi}{\lambda}}\,\mu(d\lambda) \qquad \text{for every Borel set } E \subset (0, \infty).$$
   Then $\rho$ is $\sigma$-finite on $(0, \infty)$, since for every integer $n \ge 1$,
   $$\rho((0, n)) = \int_{((2n)^{-1}, \infty)} \sqrt{\frac{\pi}{\lambda}}\,\mu(d\lambda) \le \sqrt{2\pi n}\,\mu((0, \infty)) < \infty.$$
   For every $z \in \mathbb{R}$, changing variables $v = (2\lambda)^{-1}$ gives
   $$\int_{(0, \infty)} \frac{1}{\sqrt{2\pi v}}\,e^{-z^2/(2v)}\,\rho(dv) = \int_{(0, \infty)} \sqrt{\frac{\lambda}{\pi}}\,e^{-\lambda z^2}\sqrt{\frac{\pi}{\lambda}}\,\mu(d\lambda) = H(z^2) = f_Z(z).$$
   Integrating over $z \in \mathbb{R}$ and applying Tonelli's theorem yields
   $$\rho((0, \infty)) = \int_{(0, \infty)} \left(\int_{-\infty}^\infty \frac{1}{\sqrt{2\pi v}}\,e^{-z^2/(2v)}\,dz\right)\rho(dv) = \int_{-\infty}^\infty f_Z(z)\,dz = 1,$$
   so $\rho$ is a probability measure on $(0, \infty)$. Applying Tonelli's theorem similarly to $|z| f_Z(z)$ gives $\sqrt{\frac{2}{\pi}}\int_{(0,\infty)} \sqrt{v}\,\rho(dv) = \int_{\mathbb{R}} |z| f_Z(z)\,dz = 4(\sqrt{2} - 1) < \infty$. For every $t \in \mathbb{R}$, Fubini's theorem yields
   $$\varphi_Z(t) = \int_{-\infty}^\infty e^{itz} f_Z(z)\,dz = \int_{(0, \infty)} \left(\int_{-\infty}^\infty \frac{e^{itz - z^2/(2v)}}{\sqrt{2\pi v}}\,dz\right)\rho(dv) = \int_{(0, \infty)} e^{-t^2 v/2}\,\rho(dv) = \mathcal{L}_V(t^2/2) > 0.$$
   Finally, $\rho$ is unique: if $\rho'$ is any Borel probability measure on $(0, \infty)$ representing $f_Z(z)$ as a normal variance mixture, the same Fubini computation yields $\int_{(0,\infty)} e^{-sv}\,\rho'(dv) = \varphi_Z(\sqrt{2s}) = \int_{(0,\infty)} e^{-sv}\,\rho(dv)$ for all $s \ge 0$, whence $\rho' = \rho$ by uniqueness of Laplace transforms on $[0, \infty)$. $\square$

---

## 3. Branch-Cut Representation, Algebraic Collapse, and Contour Rotation

### Lemma 3 (Branch-Cut Representation of $\varphi_Z$ and Exact Algebraic Collapse)

*For $s > 0$, set $z := 1 + s > 1$, $v := z + \sqrt{z^2 + 8} > 4$, and define*
$$P(s) := 1 - \frac{v^3 \sqrt{v^2 - 16}}{(v^2 - 8)^2}, \qquad B(s) := \frac{32 v^4 (24 - v^2)}{\sqrt{v^2 - 16}\,(v^2 - 8)^3 (v^2 + 8)}.$$
*Then:*
1. *$P \in C^\infty(0, \infty)$ satisfies $P'(s) = -B(s)$ for all $s > 0$, $\lim_{s \to 0^+} P(s) = 1$, and $\lim_{s \to \infty} P(s) = 0$.*
2. *$B(s) = \sqrt{\frac{8}{3s}} + O(s^{1/2})$ as $s \to 0^+$ and $B(s) = -4 s^{-3} + O(s^{-4})$ as $s \to \infty$; in particular, $(1 + s)|B(s)| \in L^1(0, \infty)$, and*
   $$\int_0^\infty (1 + s)\,B(s)\,ds = 0.$$
3. *For every $t > 0$,*
   $$\varphi_Z(t) = \int_0^\infty e^{-t(1 + s)} B(s)\,ds.$$
   *Consequently, $\varphi_Z$ extends continuously to the closed right half-plane $\overline{\mathbb{H}_R} := \{t \in \mathbb{C} : \operatorname{Re} t \ge 0\}$ and holomorphically to $\mathbb{H}_R := \{t \in \mathbb{C} : \operatorname{Re} t > 0\}$, satisfying $\varphi_Z(\bar{t}) = \overline{\varphi_Z(t)}$ and $|\varphi_Z(t) - 1| \le C_1 |t|$ for all $t \in \overline{\mathbb{H}_R}$, where $C_1 := \int_0^\infty (1 + s)|B(s)|\,ds < \infty$.*

**Proof.**
**Branch-cut deformation.** On the doubly slit plane $\Omega := \mathbb{C} \setminus \bigl([i, i\infty) \cup (-i\infty, -i]\bigr)$, define
$$g(z) := \sqrt{1 - iz}\,\sqrt{1 + iz}.$$
Since $1 - iz = (1 + \operatorname{Im} z) - i\operatorname{Re} z \in (-\infty, 0] \iff z \in (-i\infty, -i]$ and $1 + iz = (1 - \operatorname{Im} z) + i\operatorname{Re} z \in (-\infty, 0] \iff z \in [i, i\infty)$, $g$ is holomorphic on $\Omega$ with $g(z)^2 = 1 + z^2$ and $g(x) = \sqrt{1 + x^2} > 0$ for all $x \in \mathbb{R}$. We check $\operatorname{Re} g(z) > 0$ everywhere on $\Omega$. For $z = x + iy \in \Omega$ with $y \ge 0$:
- if $x > 0$, then $\operatorname{Im}(1 + iz) = x > 0$ gives $\operatorname{Arg}(1 + iz) \in (0, \pi)$, while $\operatorname{Re}(1 - iz) = 1 + y \ge 1 > 0$ and $\operatorname{Im}(1 - iz) = -x < 0$ give $\operatorname{Arg}(1 - iz) \in (-\pi/2, 0)$, so $\operatorname{Arg}(g(z)) = \frac{1}{2}(\operatorname{Arg}(1 + iz) + \operatorname{Arg}(1 - iz)) \in (-\pi/4, \pi/2)$ and thus $\operatorname{Re} g(z) > 0$;
- if $x < 0$, then $g(-\bar{z}) = \overline{g(z)}$ gives $\operatorname{Re} g(z) > 0$;
- if $x = 0$ and $0 \le y < 1$, then $g(iy) = \sqrt{1 - y^2} > 0$.
By $g(\bar{z}) = \overline{g(z)}$, $\operatorname{Re} g(z) > 0$ on all of $\Omega$. Hence $\operatorname{Re}(1 + g(z)) > 1$ and $\operatorname{Re}(3 + g(z)) > 3$ on $\Omega$, so
$$F(z) := \frac{2}{g(z)\,(1 + g(z))^{3/2}\,(3 + g(z))^{1/2}}$$
is holomorphic on $\Omega$ and coincides with $f_Z(x) = H(x^2)$ on $\mathbb{R}$.

For $z \in \Omega$ with $|z| = R \ge 2$, $|g(z)| = |1 + z^2|^{1/2} \ge \sqrt{R^2 - 1} \ge \frac{\sqrt{3}}{2} R$, and since $\operatorname{Re} g(z) > 0$, $|1 + g(z)| \ge |g(z)|$ and $|3 + g(z)| \ge |g(z)|$; thus $|F(z)| \le \frac{2}{|g(z)|^3} \le \frac{16}{3\sqrt{3} R^3}$. Near $z = i$, for $|z - i| = \delta \in (0, 1/2)$, $|g(z)| = |z - i|^{1/2}|z + i|^{1/2} \ge \sqrt{\delta}$ and $|1 + g(z)| \ge 1$, $|3 + g(z)| \ge 3$, so $|F(z)| \le \frac{2}{\sqrt{3\delta}}$. Along the two sides of $[i, i\infty)$, for $s > 0$ and $\varepsilon \to 0^+$, letting $r := \sqrt{s(s + 2)} > 0$:
- on the right lip $z = i(1 + s) + \varepsilon$: $1 + iz = -s + i\varepsilon \to s e^{+i\pi}$ and $1 - iz = (2 + s) - i\varepsilon \to 2 + s$, so $g(i(1 + s) + 0) = +ir$;
- on the left lip $z = i(1 + s) - \varepsilon$: $1 + iz = -s - i\varepsilon \to s e^{-i\pi}$ and $1 - iz \to 2 + s$, so $g(i(1 + s) - 0) = -ir$.
Moreover, for all $s > 0$ and $\varepsilon \in (0, 1)$, $|1 + i(i(1 + s) \pm \varepsilon)| = |-s \pm i\varepsilon| \ge s$ and $|1 - i(i(1 + s) \pm \varepsilon)| = |(2 + s) \mp i\varepsilon| \ge 2 + s$, so $|g(i(1 + s) \pm \varepsilon)| \ge r$; since $\operatorname{Re} g(z) > 0$, $|c + g(z)|^2 = c^2 + 2c\operatorname{Re} g(z) + |g(z)|^2 > c^2 + r^2$ for $c \in \{1, 3\}$, giving $|F(i(1 + s) \pm \varepsilon)| \le \frac{2}{r(1 + r^2)^{3/4}(9 + r^2)^{1/4}} \in L^1(0, \infty)$.

Fix $t > 0$ and choose parameters $0 < \varepsilon < \delta < \frac{1}{2} < 2 < R$. Set $R_\varepsilon := \sqrt{R^2 - \varepsilon^2}$ and $\delta_\varepsilon := \sqrt{\delta^2 - \varepsilon^2}$, so that the vertical lines $\operatorname{Re} z = \pm\varepsilon$ intersect $|z| = R$ at $i R_\varepsilon \pm \varepsilon$ and intersect $|z - i| = \delta$ at $i(1 + \delta_\varepsilon) \pm \varepsilon$. Since $|e^{itz}| = e^{-t\operatorname{Im} z} \le 1$ on $\{\operatorname{Im} z \ge 0\}$, apply Cauchy's theorem to $e^{itz} F(z)$ on the closed upper-half-plane keyhole contour from $-R$ to $+R$ along $\mathbb{R}$, counterclockwise along $|z| = R$ to $i R_\varepsilon + \varepsilon$, down the right lip to $i(1 + \delta_\varepsilon) + \varepsilon$, clockwise around $|z - i| = \delta$ to $i(1 + \delta_\varepsilon) - \varepsilon$, up the left lip to $i R_\varepsilon - \varepsilon$, and counterclockwise along $|z| = R$ back to $-R$. Letting $\varepsilon \to 0^+$ first at fixed $\delta, R$ (along the lips by Dominated Convergence via the $L^1$ bound above, while the excluded circular arcs have length $O(\varepsilon)$) yields
$$\int_{-R}^{R} e^{itz} F(z)\,dz = \int_{\delta}^{R - 1} e^{-t(1 + s)} \bigl[F(i(1 + s) + 0) - F(i(1 + s) - 0)\bigr]\,i\,ds + E_R + E_\delta,$$
where $|E_R| \le \frac{16\pi}{3\sqrt{3} R^2}$ and $|E_\delta| \le \frac{4\pi\sqrt{\delta}}{\sqrt{3}}$. Letting $\delta \to 0^+$ and $R \to \infty$ gives
$$\varphi_Z(t) = \int_{-\infty}^\infty e^{itz} F(z)\,dz = \int_0^\infty e^{-t(1 + s)} \widetilde{B}(s)\,ds,$$
where
$$\widetilde{B}(s) := \frac{2}{r}\left[\frac{1}{(1 + ir)^{3/2}(3 + ir)^{1/2}} + \frac{1}{(1 - ir)^{3/2}(3 - ir)^{1/2}}\right] \qquad \bigl(s > 0,\; r = \sqrt{s(s + 2)}\bigr).$$

**Algebraic collapse $\widetilde{B}(s) = B(s)$ and proof of Part 1.** Fix $s > 0$, $z = 1 + s > 1$, $r = \sqrt{z^2 - 1} > 0$, $w_1 := 1 + ir$, $w_2 := 1 - ir = \overline{w_1}$. Note $w_1 + w_2 = 2$ and $w_1 w_2 = 1 + r^2 = z^2$. Since
$$\operatorname{Im}\!\left(1 - \frac{4}{w_1^2}\right) = \operatorname{Im}\!\left(\frac{-4(1 - ir)^2}{(1 + r^2)^2}\right) = \frac{8r}{(1 + r^2)^2} > 0,$$
the principal square root $u_1 := \sqrt{1 - 4/w_1^2}$ lies in the open first quadrant ($\operatorname{Arg}(u_1) \in (0, \pi/2)$), and $u_2 := \overline{u_1} = \sqrt{1 - 4/w_2^2}$ lies in the open fourth quadrant. Observe that
$$(w_1 u_1)^2 = w_1^2 - 4 = (w_1 - 2)(w_1 + 2) = -(1 - ir)(3 + ir) = -w_2(3 + ir) = \bigl(i w_2^{1/2}(3 + ir)^{1/2}\bigr)^2.$$
Now $\operatorname{Arg}(w_1 u_1) = \operatorname{Arg}(w_1) + \operatorname{Arg}(u_1) \in (0, \pi)$, while $\operatorname{Arg}(w_2^{1/2}) = -\frac{1}{2}\operatorname{Arg}(w_1) \in (-\pi/4, 0)$ and $\operatorname{Arg}((3 + ir)^{1/2}) \in (0, \pi/4)$, so $\operatorname{Arg}\bigl(i w_2^{1/2}(3 + ir)^{1/2}\bigr) \in (\pi/4, 3\pi/4) \subset (0, \pi)$. Since both numbers lie in the open upper half-plane and have the same square, $w_1 u_1 = i w_2^{1/2}(3 + ir)^{1/2}$. Also $z = \sqrt{w_1 w_2} = w_1^{1/2} w_2^{1/2}$ and $\frac{dw_1}{ds} = i\frac{dr}{ds} = i\frac{z}{r}$. Differentiating $u_1$ gives
$$\frac{du_1}{ds} = \frac{1}{2 u_1}\cdot\frac{8}{w_1^3}\cdot\frac{iz}{r} = \frac{4 i\, w_1^{1/2} w_2^{1/2}}{r\, w_1^2 \cdot i w_2^{1/2}(3 + ir)^{1/2}} = \frac{4}{r\, w_1^{3/2}(3 + ir)^{1/2}},$$
and by conjugation $\frac{du_2}{ds} = \frac{4}{r\, w_2^{3/2}(3 - ir)^{1/2}}$. Defining $\widetilde{P}(s) := 1 - \frac{u_1 + u_2}{2}$, we have $\widetilde{P}'(s) = -\frac{1}{2}(u_1' + u_2') = -\widetilde{B}(s)$.

Now simplify $u_1 + u_2 = 2\operatorname{Re}(u_1) > 0$. Using $w_1^2 + w_2^2 = (w_1 + w_2)^2 - 2 w_1 w_2 = 4 - 2z^2$:
$$u_1^2 + u_2^2 = 2 - 4\frac{4 - 2z^2}{z^4} = 2 + \frac{8}{z^2} - \frac{16}{z^4},$$
$$(u_1 u_2)^2 = \left(1 - \frac{4}{w_1^2}\right)\left(1 - \frac{4}{w_2^2}\right) = 1 - 4\frac{4 - 2z^2}{z^4} + \frac{16}{z^4} = 1 + \frac{8}{z^2}.$$
Because $u_1 u_2 = |u_1|^2 > 0$, we obtain $u_1 u_2 = \frac{\sqrt{z^2 + 8}}{z}$. Hence
$$(u_1 + u_2)^2 = u_1^2 + u_2^2 + 2 u_1 u_2 = \left(1 + \frac{\sqrt{z^2 + 8}}{z}\right)^2 - \frac{16}{z^4} = \frac{v^2 z^2 - 16}{z^4},$$
where $v := z + \sqrt{z^2 + 8} > 4$. From $v - z = \sqrt{z^2 + 8}$ we have $v^2 - 2vz = 8$, i.e.,
$$z = \frac{v^2 - 8}{2v}, \qquad \sqrt{z^2 + 8} = \frac{v^2 + 8}{2v}, \qquad \frac{dz}{dv} = \frac{v^2 + 8}{2v^2}.$$
Therefore $v^2 z^2 - 16 = \frac{(v^2 - 8)^2 - 64}{4} = \frac{v^2(v^2 - 16)}{4}$ and $z^2 = \frac{(v^2 - 8)^2}{4v^2}$. Taking positive square roots gives
$$\frac{u_1 + u_2}{2} = \frac{1}{2}\cdot\frac{v\sqrt{v^2 - 16}}{2 z^2} = \frac{v^3 \sqrt{v^2 - 16}}{(v^2 - 8)^2},$$
so $\widetilde{P}(s) = P(s)$ identically for all $s > 0$. Differentiating with respect to $v$ gives
$$\frac{dP}{dv} = -\frac{3v^2(v^2 - 16)(v^2 - 8) + v^4(v^2 - 8) - 4 v^4(v^2 - 16)}{\sqrt{v^2 - 16}\,(v^2 - 8)^3} = -\frac{16 v^2(24 - v^2)}{\sqrt{v^2 - 16}\,(v^2 - 8)^3},$$
and dividing by $\frac{dz}{dv} = \frac{v^2 + 8}{2v^2}$ yields
$$\widetilde{B}(s) = -P'(s) = -\frac{dP/dv}{dz/dv} = \frac{32 v^4(24 - v^2)}{\sqrt{v^2 - 16}\,(v^2 - 8)^3(v^2 + 8)} = B(s).$$
As $s \to 0^+$, $v \to 4^+$, so $P(s) \to 1$; as $s \to \infty$, $v \to \infty$, so $\frac{v^3\sqrt{v^2 - 16}}{(v^2 - 8)^2} \to 1$ and $P(s) \to 0$.

**Proof of Part 2 and completion of Part 3.** As $s \to 0^+$, $z = 1 + s$, $v(1) = 4$, $v'(1) = 1 + \frac{1}{3} = \frac{4}{3}$, so $v^2 - 16 = \frac{32}{3} s(1 + O(s))$ and $B(s) = \sqrt{\frac{8}{3s}} + O(s^{1/2})$. As $s \to \infty$, $v = 2s + O(1)$, so $B(s) = -\frac{32}{v^3}(1 + O(v^{-2})) = -4 s^{-3} + O(s^{-4})$. Hence $(1 + s)|B(s)| \in L^1(0, \infty)$. Changing variables to $v \in (4, \infty)$ ($1 + s = \frac{v^2 - 8}{2v}$, $ds = \frac{v^2 + 8}{2v^2}\,dv$),
$$\int_0^\infty (1 + s)B(s)\,ds = \int_4^\infty \frac{8v(24 - v^2)}{\sqrt{v^2 - 16}\,(v^2 - 8)^2}\,dv = \left[\frac{8\sqrt{v^2 - 16}}{v^2 - 8}\right]_4^\infty = 0 - 0 = 0,$$
since $\frac{d}{dv}\left(\frac{8\sqrt{v^2 - 16}}{v^2 - 8}\right) = \frac{8v(v^2 - 8) - 16v(v^2 - 16)}{\sqrt{v^2 - 16}\,(v^2 - 8)^2} = \frac{8v(24 - v^2)}{\sqrt{v^2 - 16}\,(v^2 - 8)^2}$.

Because $B \in L^1(0, \infty)$ and $|e^{-t(1 + s)}| \le 1$ on $\overline{\mathbb{H}_R}$, the integral $\varphi_Z(t) = \int_0^\infty e^{-t(1 + s)} B(s)\,ds$ defines a continuous function on $\overline{\mathbb{H}_R}$, holomorphic on $\mathbb{H}_R$ (by Morera's and Fubini's theorems), with $\varphi_Z(\bar{t}) = \overline{\varphi_Z(t)}$ (since $B$ is real). Since $P'(s) = -B(s)$ with $P(0^+) = 1$ and $P(\infty) = 0$, we have $\int_0^\infty B(s)\,ds = P(0^+) - P(\infty) = 1 = \varphi_Z(0)$. Finally, for all $t \in \overline{\mathbb{H}_R}$ and $s > 0$, $\operatorname{Re}(t(1 + s)) \ge 0$ implies $|e^{-t(1 + s)} - 1| = \bigl|\int_0^1 -t(1 + s)e^{-\lambda t(1 + s)}\,d\lambda\bigr| \le |t|(1 + s)$, so
$$|\varphi_Z(t) - 1| = \left|\int_0^\infty \bigl(e^{-t(1 + s)} - 1\bigr) B(s)\,ds\right| \le |t| \int_0^\infty (1 + s)|B(s)|\,ds = C_1 |t|. \qquad \square$$

---

### Lemma 4 (Analytic Continuation to $Q_4$, Contour Rotation, and Uniform Asymptotics)

*Let $Q_4 := \{s \in \mathbb{C} : \operatorname{Re} s > 0,\, \operatorname{Im} s < 0\}$ and $\overline{Q_4} := \{s \in \mathbb{C} : \operatorname{Re} s \ge 0,\, \operatorname{Im} s \le 0\}$, and let $Q_1 := \{t \in \mathbb{C} : \operatorname{Re} t > 0,\, \operatorname{Im} t > 0\}$ and $\overline{Q_1} := \{t \in \mathbb{C} : \operatorname{Re} t \ge 0,\, \operatorname{Im} t \ge 0\}$. Then:*
1. *For $s \in \overline{Q_4} \setminus \{0\}$, setting $z := 1 + s$, $\zeta(z) := \sqrt{z^2 + 8}$, $v(z) := z + \zeta(z)$, and $S(z) := \sqrt{v(z) - 4}\,\sqrt{v(z) + 4}$ (principal square roots), the formulas*
   $$P(s) = 1 - \frac{v^3 S}{(v^2 - 8)^2} = 1 - \frac{v S}{4 z^2}, \qquad B(s) = \frac{32 v^4 (24 - v^2)}{S\,(v^2 - 8)^3 (v^2 + 8)} = \frac{2(24 - v^2)}{S\, z^3\, \zeta}$$
   *define holomorphic continuations to an open connected neighborhood $U \supset \overline{Q_4} \setminus \{0\}$ satisfying $P'(s) = -B(s)$ on $U$. Moreover, there exists a constant $C_0 > 0$ such that for all $s \in \overline{Q_4} \setminus \{0\}$,*
   $$\left|B(s) - \sqrt{\frac{8}{3 s}}\right| \le C_0 |s|^{1/2} \quad (|s| \le 1), \qquad |B(s)| \le C_0 |s|^{-3} \quad (|s| \ge 1).$$
2. *For every $t = R e^{i\alpha} \in \overline{Q_1} \setminus \{0\}$ ($R > 0$, $\alpha \in [0, \pi/2]$),*
   $$e^t \varphi_Z(t) = \int_0^\infty e^{-R\tau}\, e^{-i\alpha} B(e^{-i\alpha}\tau)\,d\tau.$$
3. *(Uniform asymptotics.) There exists a constant $C_2 > 0$ such that for all $t \in \overline{\mathbb{H}_R} \setminus \{0\}$,*
   $$\left|e^t \varphi_Z(t) - \sqrt{\frac{8\pi}{3 t}}\right| \le \frac{C_2}{|t|^{3/2}}.$$
4. *(Laplace representation on the imaginary axis and continuation past it.) Define for $\tau > 0$*
   $$W(\tau) := -i B(-i\tau) = \frac{2 i (v^2 - 24)}{S\, z^3\, \zeta}\Big|_{z = 1 - i\tau}, \qquad \Phi(\tau) := P(-i\tau) = 1 - \frac{v S}{4 z^2}\Big|_{z = 1 - i\tau}.$$
   *Then $W \in L^1(0, \infty)$, $\Phi'(\tau) = -W(\tau)$ for all $\tau > 0$, $\Phi(\tau) = \int_\tau^\infty W(\sigma)\,d\sigma$ for all $\tau \ge 0$ with $\Phi(0) = 1$ and $\lim_{\tau\to\infty}\Phi(\tau) = 0$. Furthermore, the formula*
   $$\varphi_Z(t) = e^{-t} \int_0^\infty e^{i t \tau} W(\tau)\,d\tau$$
   *extends $\varphi_Z$ holomorphically to the entire open upper half-plane $\{\operatorname{Im} t > 0\}$, and for all $y \ge 0$,*
   $$\Psi(y) := e^{iy}\varphi_Z(iy) = \int_0^\infty e^{-y\tau} W(\tau)\,d\tau.$$

**Proof.**
1. Write $z = 1 + s = a - ib$ with $a \ge 1$, $b \ge 0$, and $(a, b) \neq (1, 0)$. Then $z^2 + 8 = (a^2 - b^2 + 8) - 2iab$. If $b > 0$, then $\operatorname{Im}(z^2 + 8) = -2ab < 0$, so $z^2 + 8 \notin (-\infty, 0]$; if $b = 0$, then $z^2 + 8 = a^2 + 8 \ge 9 > 0$. Thus $\zeta(z) = \sqrt{z^2 + 8}$ is holomorphic on $Q_4$ and continuous on $\overline{Q_4}$ with $\operatorname{Re}\zeta > 0$ and $\operatorname{Im}\zeta \le 0$ (strictly $< 0$ when $b > 0$). Moreover,
   $$(a^2 - b^2 + 8)^2 + 4a^2 b^2 - (a^2 + b^2 - 8)^2 = 32 a^2 > 0,$$
   so $|z^2 + 8| > a^2 + b^2 - 8$, hence
   $$(\operatorname{Re}\zeta)^2 = \frac{|z^2 + 8| + (a^2 - b^2 + 8)}{2} > \frac{(a^2 + b^2 - 8) + (a^2 - b^2 + 8)}{2} = a^2 \ge 1.$$
   Thus $\operatorname{Re}\zeta > a \ge 1$, so $\operatorname{Re} v = a + \operatorname{Re}\zeta > 2a \ge 2$ on all of $\overline{Q_4}$, and $\operatorname{Im} v = -b + \operatorname{Im}\zeta < 0$ whenever $b > 0$. Consequently, on $\overline{Q_4} \setminus \{0\}$:
   - $v + 4$ has $\operatorname{Re}(v + 4) > 6 > 0$;
   - $v - 4$ satisfies $\operatorname{Im}(v - 4) < 0$ when $b > 0$, and $v - 4 = a + \sqrt{a^2 + 8} - 4 > 0$ when $b = 0, a > 1$; hence $v - 4 \notin (-\infty, 0]$;
   - $v^2 - 8 = 2vz \neq 0$ (since $|v| > 2$ and $|z| \ge 1$) and $v^2 + 8 = 2v\zeta \neq 0$ (since $|\zeta| > 1$).
   Because the conditions $z^2 + 8 \notin (-\infty, 0]$, $v + 4 \notin (-\infty, 0]$, $v - 4 \notin (-\infty, 0]$, $z \neq 0$, and $\zeta \neq 0$ are open conditions holding at every point of the connected set $\overline{Q_4} \setminus \{0\}$, let $U$ be the connected component containing $\overline{Q_4} \setminus \{0\}$ of the open set where all of these conditions hold. Then $S(z) = \sqrt{v - 4}\sqrt{v + 4}$ is nonvanishing and holomorphic on $U$, and both equivalent algebraic forms of $P(s)$ and $B(s)$ (using $v^2 - 8 = 2vz$ and $v^2 + 8 = 2v\zeta$) are holomorphic on $U$. Since $(0, \infty) \subset U$ and $P'(s) = -B(s)$ on $(0, \infty)$ by Lemma 3(1), the identity principle yields $P'(s) = -B(s)$ on all of $U$.

   For $|s| \le 1$ in $\overline{Q_4}$: $z \mapsto v(z)$ is holomorphic in a neighborhood of $z = 1$ with $v(1) = 4$ and $v'(1) = \frac{4}{3}$, so $v(1 + s) - 4 = \frac{4}{3} s(1 + h_1(s))$ where $h_1$ is holomorphic near $0$ with $h_1(0) = 0$. Therefore $\sqrt{v - 4} = \sqrt{\frac{4}{3} s}\,(1 + O(|s|))$ and all remaining factors in $B(s)$ are holomorphic and nonvanishing near $s = 0$, giving $B(s) = \sqrt{\frac{8}{3s}}(1 + O(|s|)) = \sqrt{\frac{8}{3s}} + O(|s|^{1/2})$ uniformly on $\{s \in \overline{Q_4} \setminus \{0\} : |s| \le 1\}$. For $|s| \ge 1$ in $\overline{Q_4}$: $|z|^2 = (1 + \operatorname{Re} s)^2 + (\operatorname{Im} s)^2 \ge 1 + |s|^2 > |s|^2$ gives $|z| > |s|$, whence $|\zeta| = |z^2 + 8|^{1/2} \asymp |z|$, $|v| \ge \frac{1}{\sqrt{2}}(\operatorname{Re} v + |\operatorname{Im} v|) \ge \frac{1}{\sqrt{2}}(\operatorname{Re} z + |\operatorname{Im} z|) \ge \frac{|z|}{\sqrt{2}} > \frac{|s|}{\sqrt{2}}$ (since $\operatorname{Re}\zeta > 0$ and $\operatorname{Im}\zeta \le 0$ match the signs of $\operatorname{Re} z$ and $\operatorname{Im} z$), and $|S| = |v^2 - 16|^{1/2} \asymp |v|$ for large $|s|$ (with boundedness on the compact annulus $\{s \in \overline{Q_4} : 1 \le |s| \le M_0\}$ by continuity), yielding $|B(s)| \le C_0 |s|^{-3}$.
2. Fix $t = R e^{i\alpha} \in \overline{Q_1} \setminus \{0\}$. For $0 < \delta < M < \infty$, the closed sector bounded by $[\delta, M]$, the circular arc $s = M e^{-i\theta}$ ($\theta \in [0, \alpha]$), the ray $s = \tau e^{-i\alpha}$ ($\tau \in [\delta, M]$), and the circular arc $s = \delta e^{-i\theta}$ ($\theta \in [0, \alpha]$) lies inside the open domain $U$ on which $e^{-ts} B(s)$ is holomorphic. On both circular arcs, $\operatorname{Re}(t s) = R\rho \cos(\alpha - \theta) \ge 0$ (since $0 \le \alpha - \theta \le \pi/2$), so $|e^{-ts}| \le 1$. By part 1, the inner arc integral is $O(\delta^{1/2}) \to 0$ as $\delta \to 0^+$ and the outer arc integral is $O(M^{-2}) \to 0$ as $M \to \infty$. By Cauchy's theorem, letting $\delta \to 0^+$ and $M \to \infty$ gives
   $$e^t \varphi_Z(t) = \int_0^\infty e^{-ts} B(s)\,ds = \int_0^\infty e^{-R\tau}\, e^{-i\alpha} B(e^{-i\alpha}\tau)\,d\tau.$$
3. From part 1, $\bigl|B(s) - \sqrt{\frac{8}{3s}}\bigr| \le C_0' |s|^{1/2}$ for all $s \in \overline{Q_4} \setminus \{0\}$ (with $C_0' := \max(C_0, C_0 + \sqrt{8/3})$). For any $t = R e^{i\alpha} \in \overline{Q_1} \setminus \{0\}$,
   $$\int_0^\infty e^{-R\tau} e^{-i\alpha} \sqrt{\frac{8}{3 e^{-i\alpha}\tau}}\,d\tau = \sqrt{\frac{8}{3}} e^{-i\alpha/2} \int_0^\infty e^{-R\tau} \tau^{-1/2}\,d\tau = \sqrt{\frac{8\pi}{3 R e^{i\alpha}}} = \sqrt{\frac{8\pi}{3 t}}.$$
   Subtracting from part 2 gives
   $$\left|e^t \varphi_Z(t) - \sqrt{\frac{8\pi}{3 t}}\right| \le C_0' \int_0^\infty e^{-R\tau} \tau^{1/2}\,d\tau = \frac{C_0'\sqrt{\pi}}{2 R^{3/2}} = \frac{C_2}{|t|^{3/2}}, \qquad C_2 := \frac{C_0'\sqrt{\pi}}{2}.$$
   By conjugation $\varphi_Z(\bar{t}) = \overline{\varphi_Z(t)}$, the same inequality holds for all $t \in \overline{\mathbb{H}_R} \setminus \{0\}$.
4. By part 1, $|W(\tau)| = |B(-i\tau)|$ is $O(\tau^{-1/2})$ near $0$ and $O(\tau^{-3})$ near $\infty$, so $W \in L^1(0, \infty)$. Since $-i(0, \infty) \subset U$ and $P'(s) = -B(s)$ on $U$, the chain rule gives $\Phi'(\tau) = -i P'(-i\tau) = i B(-i\tau) = -W(\tau)$ for all $\tau > 0$. As $\tau \to 0^+$, $v \to 4$ and $S \to 0$, so $\Phi(0^+) = 1$. As $\tau \to \infty$, $z = 1 - i\tau \sim -i\tau$, $\zeta \sim -i\tau$, $v \sim -2i\tau$, and since $\operatorname{Arg}(v \pm 4) \to -\pi/2$, both $\sqrt{v - 4}$ and $\sqrt{v + 4}$ behave as $\sqrt{2\tau}\,e^{-i\pi/4}$, giving $S \sim -2i\tau \sim v$ and $\frac{vS}{4z^2} \sim \frac{(-2i\tau)^2}{4(-i\tau)^2} = 1$, hence $\lim_{\tau\to\infty}\Phi(\tau) = 0$. By the Fundamental Theorem of Calculus, $\Phi(\tau) = \int_\tau^\infty W(\sigma)\,d\sigma$ for all $\tau \ge 0$, and $\int_0^\infty W(\sigma)\,d\sigma = \Phi(0) = 1$.

   Setting $\alpha = \pi/2$ in part 2 gives $\Psi(y) = e^{iy}\varphi_Z(iy) = \int_0^\infty e^{-y\tau} W(\tau)\,d\tau$ for all $y > 0$ (and at $y = 0$ by $\int_0^\infty W = 1 = \Psi(0)$). Moreover, for any $t \in \mathbb{C}$ with $\operatorname{Im} t > 0$, $|e^{it\tau}| = e^{-(\operatorname{Im} t)\tau} \le 1$, so $t \mapsto e^{-t}\int_0^\infty e^{it\tau} W(\tau)\,d\tau$ is holomorphic on $\{\operatorname{Im} t > 0\}$. For every $t = R e^{i\alpha} \in Q_1$, rotating the $s$-contour in $e^t\varphi_Z(t) = \int_0^\infty e^{-ts} B(s)\,ds$ from $[0, \infty)$ all the way to $-i[0, \infty)$ is justified by the same sector estimate as in part 2, because $\alpha \in (0, \pi/2)$ and $\theta \in [0, \pi/2]$ satisfy $|\alpha - \theta| \le \pi/2$, whence $\operatorname{Re}(t \cdot \rho e^{-i\theta}) = R\rho\cos(\alpha - \theta) \ge 0$. Hence both representations agree on $Q_1$, so $\varphi_Z$ extends holomorphically to $\mathbb{H}_R \cup \{\operatorname{Im} t > 0\}$. $\square$

---

## 4. Exact Integer Bernstein Certificates and Imaginary-Axis Positivity

### Lemma 5 (Curve Parameterization, Exact Polynomial Reductions, and Bernstein Certificates)

*For $u \in (1, 3)$, define*
$$y(u) := \sqrt{\frac{9 - u^2}{u^2 - 1}} > 0, \qquad \tau(u) := u\,y(u) = u\sqrt{\frac{9 - u^2}{u^2 - 1}} > 0.$$
*Then:*
1. *$u \mapsto \tau(u)$ is a strictly decreasing $C^\infty$ diffeomorphism from $(1, 3)$ onto $(0, \infty)$, with $\lim_{u \to 3^-} \tau(u) = 0$ and $\lim_{u \to 1^+} \tau(u) = +\infty$. At $z = 1 - i\tau(u)$, the quantities from Lemma 4 take the exact forms*
   $$z = 1 - i u y, \qquad \zeta = u - i y, \qquad v = (u + 1)(1 - i y),$$
   *and $v^2 - 16 = \alpha(u) - i\beta(u)$ lies strictly in the open third quadrant for every $u \in (1, 3)$, with*
   $$\alpha(u) := -\frac{2(3 - u)(u^2 + 4u - 1)}{u - 1} < 0, \qquad \beta(u) := 2(u + 1)^2 y(u) > 0.$$
   *In particular, $S = \sqrt{v - 4}\sqrt{v + 4} = a_S(u) - i b_S(u)$ lies in the open fourth quadrant with $a_S(u) > 0$, $b_S(u) > 0$, and $W(\tau(u)) \neq 0$ for all $u \in (1, 3)$.*
2. *Define the three integer polynomials*
   $$\begin{aligned}
   Q_{16}(u) &:= u^{16} + 10 u^{15} + 2 u^{14} - 232 u^{13} - 276 u^{12} + 2318 u^{11} + 2694 u^{10} - 12860 u^9 - 10862 u^8 \\
   &\quad + 36006 u^7 - 4338 u^6 - 29648 u^5 + 1172 u^4 + 26242 u^3 - 14038 u^2 + 1716 u + 45, \\
   P_{10}(u) &:= u^{10} - 2 u^9 - 27 u^8 + 48 u^7 + 234 u^6 - 324 u^5 - 646 u^4 + 512 u^3 - 75 u^2 + 22 u + 1, \\
   P_{28}(u) &:= u^{28} - 2 u^{27} - 61 u^{26} + 130 u^{25} + 1534 u^{24} - 3484 u^{23} - 20318 u^{22} + 49164 u^{21} \\
   &\quad + 150763 u^{20} - 386454 u^{19} - 636663 u^{18} + 1659750 u^{17} + 1803972 u^{16} - 3894632 u^{15} \\
   &\quad - 5593268 u^{14} + 7983560 u^{13} + 12543943 u^{12} - 18732046 u^{11} - 3719131 u^{10} + 8490030 u^9 \\
   &\quad + 26789358 u^8 - 28962108 u^7 - 4837390 u^6 + 13216108 u^5 - 4290259 u^4 + 655846 u^3 \\
   &\quad - 172241 u^2 + 1194 u - 144.
   \end{aligned}$$
   *Writing $K(\tau) := W(\tau) + i\bigl(1 - \Phi(\tau)\bigr)$, the following exact identities hold for all $u \in (1, 3)$:*
   $$\begin{aligned}
   \operatorname{Im}\!\left(\frac{W'(\tau)}{W(\tau)}\right) &= \frac{100663296\,(3 - u)(u + 1)\bigl(-Q_{16}(u)\bigr)}{(u - 1)^9 \, |D_W(u)|^2}, \\
   \operatorname{Im}\!\Bigl(\bigl(1 - \Phi(\tau)\bigr)^2\Bigr) &= \frac{-y(u)\, P_{10}(u)}{2\,(u - 1)^2\, |z|^8}, \\
   \operatorname{Im}\!\Bigl(K(\tau)^2\Bigr) &= \frac{-8192\, y(u)\, P_{28}(u)}{(u - 1)^7 (u + 1)^3\, |v^2 - 16|^2\, |4 z^3 \zeta|^4},
   \end{aligned}$$
   *where $D_W(u) := (v - 4)(v + 4)(v^2 - 24)(v^2 - 8)(v^2 + 8)^2 \neq 0$.*
3. *(Exact Bernstein sign certificates.) Every polynomial inequality below holds strictly on the stated closed interval:*
   - *(C1) $Q_{16}(u) < 0$ for all $u \in [1, 3]$;*
   - *(C2) $P_{10}(u) < 0$ for all $u \in \bigl[1, \frac{11}{4}\bigr]$;*
   - *(C3) $P_{10}(u) > 0$ for all $u \in \bigl[\frac{59}{20}, 3\bigr]$;*
   - *(C4) $P_{28}(u) > 0$ for all $u \in \bigl[1, \frac{11}{4}\bigr]$;*
   - *(C5) $P_{28}'(u) < 0$ for all $u \in \bigl[\frac{11}{4}, \frac{59}{20}\bigr]$.*
4. *(Exact rational point signs.)*
   - *At $u = \frac{11}{4}$: $\operatorname{Re} W < 0$, $\operatorname{Im} W > 0$, $\operatorname{Re}(1 - \Phi) > 0$, and $\operatorname{Im}\Phi < 0$.*
   - *At $u = \frac{59}{20}$: $\operatorname{Re} W > 0$, $\operatorname{Im} W > 0$, $\operatorname{Re}(1 - \Phi) > 0$, and $\operatorname{Im}\Phi > 0$.*

**Proof.**
1. Write $\tau(u)^2 = \frac{u^2(9 - u^2)}{u^2 - 1} = -(u^2 - 1) + 7 + \frac{8}{u^2 - 1}$. Its derivative is $-2u - \frac{16u}{(u^2 - 1)^2} < 0$ on $(1, 3)$, so $\tau$ is strictly decreasing with $\tau(3^-) = 0$ and $\tau(1^+) = +\infty$. Next, $(u - iy)^2 = u^2 - y^2 - 2iuy$ and $z^2 + 8 = 9 - u^2 y^2 - 2iuy$; they are equal because $u^2 - y^2 = 9 - u^2 y^2 \iff (u^2 - 1)y^2 = 9 - u^2$, which holds by definition of $y(u)$. Since $\operatorname{Re}(u - iy) = u > 0$, $\zeta = \sqrt{z^2 + 8} = u - iy$. Hence $v = z + \zeta = (u + 1)(1 - iy)$. Expanding $v^2 - 16$:
   $$\operatorname{Re}(v^2 - 16) = (u + 1)^2(1 - y^2) - 16 = (u + 1)^2\frac{2u^2 - 10}{u^2 - 1} - 16 = \frac{2(u + 1)(u^2 - 5) - 16(u - 1)}{u - 1} = -\frac{2(3 - u)(u^2 + 4u - 1)}{u - 1} = \alpha(u) < 0,$$
   since $u \in (1, 3) \implies u^2 + 4u - 1 > 4 > 0$; and $\operatorname{Im}(v^2 - 16) = -2(u + 1)^2 y = -\beta(u) < 0$. Hence $v^2 - 16$ lies in the open third quadrant. Now $\operatorname{Im}(v - 4) = -(u + 1)y < 0$ implies $\operatorname{Arg}(\sqrt{v - 4}) \in (-\pi/2, 0)$, while $\operatorname{Re}(v + 4) = u + 5 > 6$ and $\operatorname{Im}(v + 4) < 0$ imply $\operatorname{Arg}(\sqrt{v + 4}) \in (-\pi/4, 0)$; thus $\operatorname{Arg}(\sqrt{v - 4}) + \operatorname{Arg}(\sqrt{v + 4}) \in (-3\pi/4, 0) \subset (-\pi, 0)$, so $S = \sqrt{v - 4}\sqrt{v + 4}$ lies in the open lower half-plane $\{\operatorname{Im} < 0\}$. Because $S^2 = v^2 - 16$ lies in the open third quadrant, its two square roots have arguments in $(\pi/2, 3\pi/4)$ and $(-\pi/2, -\pi/4)$; lying in $\{\operatorname{Im} < 0\}$ therefore forces $S$ into the open fourth quadrant with $\operatorname{Arg}(S) \in (-\pi/2, -\pi/4)$. Since $\operatorname{Im}(v^2 - 24) = -\beta(u) < 0$, $v^2 - 24 \neq 0$, hence $W(\tau(u)) \neq 0$.

2. **Identity for $Q_{16}$:** Recall $W(\tau) = \frac{32 i v^4 (v^2 - 24)}{S\,(v^2 - 8)^3(v^2 + 8)}$, so logarithmically differentiating with respect to $v$ gives
   $$\frac{d}{dv}\log W = \frac{4}{v} + \frac{2v}{v^2 - 24} - \frac{v}{v^2 - 16} - \frac{6v}{v^2 - 8} - \frac{2v}{v^2 + 8} = -\frac{3(v^8 - 40v^6 + 192v^4 + 512v^2 + 32768)}{v(v - 4)(v + 4)(v^2 - 24)(v^2 - 8)(v^2 + 8)}.$$
   Since $z = 1 - i\tau = \frac{v^2 - 8}{2v}$, $\frac{dz}{dv} = \frac{v^2 + 8}{2v^2}$ and $\frac{dz}{d\tau} = -i$, whence $\frac{dv}{d\tau} = \frac{-2iv^2}{v^2 + 8}$. Multiplying gives
   $$\frac{W'(\tau)}{W(\tau)} = \frac{6 i v (v^8 - 40 v^6 + 192 v^4 + 512 v^2 + 32768)}{(v - 4)(v + 4)(v^2 - 24)(v^2 - 8)(v^2 + 8)^2} = \frac{N_W(v)}{D_W(v)}.$$
   Evaluating $\operatorname{Im}\bigl(N_W(v)\overline{D_W(v)}\bigr) / |D_W(v)|^2$, substituting $v = (u + 1)(1 - iy)$, noting that the resulting imaginary part is an even polynomial in $y$, and substituting $y^2 = \frac{9 - u^2}{u^2 - 1}$ yields the exact rational-function identity
   $$\operatorname{Im}\bigl(N_W(v)\overline{D_W(v)}\bigr) = \frac{100663296\,(u - 3)(u + 1)\, Q_{16}(u)}{(u - 1)^9} = \frac{100663296\,(3 - u)(u + 1)\bigl(-Q_{16}(u)\bigr)}{(u - 1)^9}.$$

   **Identity for $P_{10}$:** Since $1 - \Phi = \frac{v S}{4 z^2}$, we have $(1 - \Phi)^2 = \frac{v^2(v^2 - 16)}{16 z^4} = \frac{v^2(v^2 - 16)\bar{z}^4}{16 |z|^8}$. Substituting $v = (u + 1)(1 - iy)$ and $\bar{z} = 1 + i u y$, factoring out $y$, and reducing $y^2 = \frac{9 - u^2}{u^2 - 1}$ yields the exact identity
   $$\operatorname{Im}\bigl(v^2(v^2 - 16)\bar{z}^4\bigr) = \frac{-8\, y\, P_{10}(u)}{(u - 1)^2},$$
   whence $\operatorname{Im}\bigl((1 - \Phi)^2\bigr) = \frac{-y\,P_{10}(u)}{2(u - 1)^2|z|^8}$.

   **Identity for $P_{28}$:** From $W = \frac{2i(v^2 - 24)}{S z^3 \zeta}$ and $i(1 - \Phi) = \frac{i v S}{4 z^2} = \frac{i v z \zeta (v^2 - 16)}{4 S z^3 \zeta}$, we obtain
   $$K(\tau) = W(\tau) + i\bigl(1 - \Phi(\tau)\bigr) = \frac{i\bigl[8(v^2 - 24) + v z \zeta (v^2 - 16)\bigr]}{4 S z^3 \zeta} =: \frac{N_K}{S \cdot D_K},$$
   where $D_K := 4 z^3 \zeta$. Thus $K^2 = \frac{N_K^2 \overline{(v^2 - 16)}\,\overline{D_K}^2}{|v^2 - 16|^2 |D_K|^4}$. Substituting $v = (u + 1)(1 - iy)$, $z = 1 - iuy$, $\zeta = u - iy$, factoring out $y$, and substituting $y^2 = \frac{9 - u^2}{u^2 - 1}$ yields the exact identity
   $$\operatorname{Im}\Bigl(N_K^2 \overline{(v^2 - 16)}\,\overline{D_K}^2\Bigr) = \frac{-8192\, y\, P_{28}(u)}{(u - 1)^7 (u + 1)^3},$$
   giving the stated identity for $\operatorname{Im}(K^2)$.

3. **Proof of (C1)–(C5) via exact integer Bernstein basis expansions.** For any polynomial $p(u)$ of degree $d$ and interval $[a, b]$, reparameterizing $u = a + (b - a)t$ ($t \in [0, 1]$) expresses $p(a + (b - a)t)$ uniquely in the Bernstein basis as
   $$M \cdot p\bigl(a + (b - a)t\bigr) = \sum_{k=0}^{d} c_k\, t^k (1 - t)^{d - k},$$
   where $M \in \mathbb{Z}_{>0}$ clears denominators. Whenever every coefficient satisfies $c_k > 0$, the sum is strictly positive for all $t \in [0, 1]$ (because $t^k(1 - t)^{d - k} \ge 0$ and $\sum_{k=0}^d \binom{d}{k} t^k(1 - t)^{d - k} = 1$, so at least one basis monomial is strictly positive at every $t \in [0, 1]$). The five exact integer coefficient lists $(c_0, \dots, c_d)$ satisfying these polynomial identities identically are strictly positive:

   - **(C1) $-Q_{16}(1 + 2t)$ on $[0, 1]$** ($d = 16$, $M = 1$):
     $$\begin{aligned}
     (c_0, \dots, c_{16}) = \bigl(&2048,\; 75776,\; 1239040,\; 12105728,\; 79964160,\; 380073984,\; 1341995008,\; 3571968000, \\
     &7201949696,\; 10996119552,\; 12684081152,\; 11029948416,\; 7209072640,\; 3481348096, \\
     &1154050048,\; 206862336,\; 6082560\bigr) > 0.
     \end{aligned}$$

   - **(C2) $-P_{10}\bigl(1 + \frac{7}{4}t\bigr)$ on $[0, 1]$** ($d = 10$, $M = 2^{20} = 1048576$):
     $$\begin{aligned}
     (c_0, \dots, c_{10}) = \bigl(&268435456,\; 5033164800,\; 39384514560,\; 168971730944,\; 436694286336, \\
     &700845981696,\; 693054509056,\; 404917400064,\; 129224947200,\; 20220095776,\; 1079205423\bigr) > 0.
     \end{aligned}$$

   - **(C3) $P_{10}\bigl(\frac{59}{20} + \frac{1}{20}t\bigr)$ on $[0, 1]$** ($d = 10$, $M = 2^{20}\cdot 5^{10} = 10240000000000$):
     $$\begin{aligned}
     (c_0, \dots, c_{10}) = \bigl(&84335170113041,\; 3424204568130640,\; 26982534587841600,\; 102705110327744000, \\
     &233348063825920000,\; 344105725440000000,\; 339948500992000000,\; 224528138240000000, \\
     &95502336000000000,\; 23724032000000000,\; 2621440000000000\bigr) > 0.
     \end{aligned}$$

   - **(C4) $P_{28}\bigl(1 + \frac{7}{4}t\bigr)$ on $[0, 1]$** ($d = 28$, $M = 2^{56} = 72057594037927936$):
     $$\begin{aligned}
     (c_0, \dots, c_{28}) = \bigl(&151115727451828646838272,\; 7470783775899778728067072,\; 173456062690664220932964352, \\
     &2523385314500998104531075072,\; 25881617720494992549612617728,\; 199608909594666435813409030144, \\
     &1205234082080268613530435977216,\; 5855321412438072012756062568448,\; 23338817503370048639898031751168, \\
     &77420044017663851495185696423936,\; 216009079370961014498701613203456,\; 510892216311494854453085268344832, \\
     &1030039307411972084577144976441344,\; 1776784379460560415617619870089216,\; 2627026570635068424555118614020096, \\
     &3329003030024641585790328206524416,\; 3607948723816515171721434250608640,\; 3329544479602726064803705243303936, \\
     &2598212568828291032588414798004224,\; 1698027017061156400364173561692160,\; 917891425614619016247529481175040, \\
     &404168483194837898235616800276480,\; 142318034541005837724197136171008,\; 39187593368780151940617318219776, \\
     &8194555096068126004341212389376,\; 1246389180780415372433506944128,\; 128347936761449691933126053616, \\
     &7835566923800320158813016504,\; 209366071602313274108337385\bigr) > 0.
     \end{aligned}$$

   - **(C5) $-P_{28}'\bigl(\frac{11}{4} + \frac{1}{5}t\bigr)$ on $[0, 1]$** ($d = 27$, $M = 2^{52}\cdot 5^{27} = 33554432000000000000000000000000000$):
     $$\begin{aligned}
     (c_0, \dots, c_{27}) = \bigl(&525084169564382434897010274231433868408203125,\; 14424935662305245556900424258410930633544921875, \\
     &190470021807608258378167515504062175750732421875,\; 1609333919322996225930650619057476520538330078125, \\
     &9772537734137914302297675136501669883728027343750,\; 45410478354451554881414284965147080421447753906250, \\
     &167866646186239587251552902704974926948547363281250,\; 506670985944863471170815833010221676445007324218750, \\
     &1271623536125768131826833664989249977169036865234375,\; 2688764866866686336254077449288027027683258056640625, \\
     &4835325813744223804643664233758786993656158447265625,\; 7445811339915692588981557060034398187457122802734375, \\
     &9862927045129892538904537349014995747996704101562500,\; 11269599143746759781762184177168280080733569335937500, \\
     &11120187159241201935540653150748134963062377929687500,\; 9471834681397765449152225269200760096230918945312500, \\
     &6950382308741578713070806112479840899700722607421875,\; 4377582757342903579753487105069605270012740439453125, \\
     &2353256941846482632027375725857307785960938408203125,\; 1071166112527354633312944151414217081710552654296875, \\
     &408362742831244376164947058510529765229534593593750,\; 128453614492704286208283920883211697554249583656250, \\
     &32657940170004649013205478208682214044081738531250,\; 6516857400713886815161176887014345947908850008750, \\
     &977114406213393334057685110527859918479050400625,\; 102632830300081632291790814005016778605808133975, \\
     &6643030519753685775468613188707634634494516575,\; 194618303651010589799880296230287219771994337\bigr) > 0.
     \end{aligned}$$

4. **Proof of exact point signs.** For any rational $u \in (1, 3)$, write $S = a_S - i b_S$ with $a_S = \sqrt{\frac{M + \alpha}{2}} > 0$, $b_S = \sqrt{\frac{M - \alpha}{2}} > 0$, and $M := \sqrt{\alpha^2 + \beta^2} > |\alpha| = -\alpha > 0$. Expanding
   $$A_\Phi := v \bar{z}^2 = p_\Phi + i q_\Phi, \qquad A_W := 2i(v^2 - 24)\bar{z}^3\bar{\zeta} = p_W + i q_W,$$
   the positive-denominator representations $1 - \Phi = \frac{A_\Phi S}{4 |z|^4}$ and $W = \frac{A_W \bar{S}}{|S|^2 |z|^6 |\zeta|^2}$ show that
   $$\begin{aligned}
   \operatorname{sgn}\operatorname{Re}(1 - \Phi) &= \operatorname{sgn}(p_\Phi a_S + q_\Phi b_S), & \operatorname{sgn}\operatorname{Im}\Phi &= \operatorname{sgn}(-q_\Phi a_S + p_\Phi b_S), \\
   \operatorname{sgn}\operatorname{Re} W &= \operatorname{sgn}(p_W a_S - q_W b_S), & \operatorname{sgn}\operatorname{Im} W &= \operatorname{sgn}(q_W a_S + p_W b_S).
   \end{aligned}$$
   For any real $X, Y$ with $X^2, Y^2 \in \mathbb{Q}$ and opposite signs, comparing $|X| a_S$ against $|Y| b_S$ is equivalent to comparing $X^2(M + \alpha)$ against $Y^2(M - \alpha)$, i.e., determining the sign of $D_1 M + D_2$ where $D_1 := X^2 - Y^2 \in \mathbb{Q}$ and $D_2 := (X^2 + Y^2)\alpha < 0$. When $D_1 > 0$, $\operatorname{sgn}(D_1 M + D_2) = \operatorname{sgn}\bigl(D_1^2(\alpha^2 + \beta^2) - D_2^2\bigr)$, a pure rational comparison.

   - **At $u = \frac{11}{4}$:** $y^2 = \frac{23}{105}$, $\alpha = -\frac{281}{56}$, $\beta^2 = \frac{77625}{448}$, $\alpha^2 + \beta^2 = \frac{9724}{49}$, and
     $$p_\Phi = \frac{921}{448} > 0, \qquad \frac{q_\Phi}{y} = \frac{10343}{448} > 0, \qquad \frac{p_W}{y} = -\frac{125040821}{250880} < 0, \qquad q_W = \frac{3350415809}{8780800} > 0.$$
     - $\operatorname{Re} W < 0$: both $p_W a_S < 0$ and $-q_W b_S < 0$.
     - $\operatorname{Re}(1 - \Phi) > 0$: both $p_\Phi a_S > 0$ and $q_\Phi b_S > 0$.
     - $\operatorname{Im} W > 0$: with $X = q_W > 0$ and $Y = p_W < 0$, we have $D_1 = X^2 - Y^2 = \frac{10544758355963185219}{115653672960000} > 0$ and $D_1^2(\alpha^2 + \beta^2) - D_2^2 = \frac{1002635124473220291766554955554735512527}{1560506741399507435520000000} > 0$, so $X a_S > |Y| b_S$.
     - $\operatorname{Im}\Phi < 0$: with $X = -q_\Phi < 0$ and $Y = p_\Phi > 0$, we have $D_1 = X^2 - Y^2 = \frac{1185710311}{10536960} > 0$ and $D_1^2(\alpha^2 + \beta^2) - D_2^2 = \frac{1322689815986638923}{616819589120} > 0$, so $|X| a_S > Y b_S$.

   - **At $u = \frac{59}{20}$:** $y^2 = \frac{119}{3081}$, $\alpha = -\frac{7801}{7800}$, $\beta^2 = \frac{58671641}{1560000}$, $\alpha^2 + \beta^2 = \frac{1468156}{38025}$, and
     $$p_\Phi = \frac{1099001}{312000} > 0, \qquad \frac{q_\Phi}{y} = \frac{6452999}{312000} > 0, \qquad \frac{p_W}{y} = \frac{762584795482721}{1922544000000} > 0, \qquad q_W = \frac{365881503897754601}{5923358064000000} > 0.$$
     - $\operatorname{Im} W > 0$: both $q_W a_S > 0$ and $p_W b_S > 0$.
     - $\operatorname{Re}(1 - \Phi) > 0$: both $p_\Phi a_S > 0$ and $q_\Phi b_S > 0$.
     - $\operatorname{Re} W > 0$: with $X = p_W > 0$ and $Y = -q_W < 0$, we have $D_1 = \frac{39672172532630482063425512730215599}{17543085377176914048000000000000} > 0$ and $D_1^2(\alpha^2 + \beta^2) - D_2^2 = \frac{31516406253622859400003928869293691378206256686224045406078579174713373}{316525156579267412352628833863998156800000000000000000000000000} > 0$, so $X a_S > |Y| b_S$.
     - $\operatorname{Im}\Phi > 0$: with $X = -q_\Phi < 0$ and $Y = p_\Phi > 0$, we have $D_1 = \frac{617030341072519}{149958432000000} > 0$ and $D_1^2(\alpha^2 + \beta^2) - D_2^2 = -\frac{326382472102642188208443074719}{1779076845561600000000000000} < 0$, so $|X| a_S < Y b_S$. $\square$

---

### Lemma 6 (Positivity of $\operatorname{Re}\Psi(y)$ and $\theta(y) = -\arg\varphi_Z(iy)$ on the Imaginary Axis)

*For $\Psi(y) = e^{iy}\varphi_Z(iy)$:*
1. *$\operatorname{Re}\Psi(y) > 0$ for all $y \ge 0$.*
2. *$y\operatorname{Re}\Psi(y) - \operatorname{Im}\Psi(y) > 0$ for all $y > 0$.*
3. *Consequently, $\varphi_Z(iy) \neq 0$ for all $y \ge 0$, and the continuous branch of $\theta(y) := -\arg\varphi_Z(iy)$ normalized by $\theta(0) = 0$ is given explicitly by*
   $$\theta(y) = y - \arctan\!\left(\frac{\operatorname{Im}\Psi(y)}{\operatorname{Re}\Psi(y)}\right)$$
   *and satisfies $\theta(y) > 0$ for all $y > 0$ and $|\theta(y) - y| < \frac{\pi}{2}$ for all $y \ge 0$.*

**Proof.**
**Part 1.** Set $f(\tau) := \operatorname{Re} W(\tau)$ for $\tau > 0$. By Lemma 5(1), $W(\tau) \neq 0$ for all $\tau > 0$, so $W(\tau) = |W(\tau)| e^{i\omega(\tau)}$ for a unique $C^\infty$ function $\omega: (0, \infty) \to \mathbb{R}$ once its limit at $0^+$ is fixed. As $\tau \to 0^+$, Lemma 4(1) gives $W(\tau) = -i B(-i\tau) \sim -i \sqrt{\frac{8}{3(-i\tau)}} = \sqrt{\frac{8}{3\tau}}\,e^{-i\pi/4}$, so fix $\omega$ by $\lim_{\tau \to 0^+} \omega(\tau) = -\frac{\pi}{4}$.

We compute $\lim_{\tau \to \infty} \omega(\tau)$ by tracking each factor of $W(\tau) = \frac{2i(v^2 - 24)}{S\,z^3\,\zeta}$ as $u$ decreases from $3^-$ to $1^+$ (so $y(u)$ increases from $0$ to $+\infty$):
- $z = 1 - i\tau$ stays in $\{\operatorname{Re} > 0, \operatorname{Im} < 0\}$, so $\arg z = -\arctan\tau$ changes by $-\frac{\pi}{2}$, hence $\Delta\arg(z^3) = -\frac{3\pi}{2}$.
- $\zeta = u - iy$ stays in $\{\operatorname{Re} > 0, \operatorname{Im} < 0\}$, so $\arg\zeta = -\arctan(y/u)$ changes by $-\frac{\pi}{2}$.
- $v^2 - 16 = \alpha(u) - i\beta(u)$ stays in the open third quadrant, with $\frac{\alpha(u)}{\beta(u)} \to 0$ as $u \to 3^-$ (since $\alpha(u) = O(3 - u) = O(y^2)$ while $\beta(u) \sim 32y$) and $\frac{\alpha(u)}{\beta(u)} \to -\infty$ as $u \to 1^+$ (since $y(u)^2 = \frac{9 - u^2}{(u - 1)(u + 1)} \sim \frac{4}{u - 1}$ gives $\alpha(u) \sim -\frac{16}{u - 1} \sim -4y^2$ while $\beta(u) \sim 8y$); thus $\arg(v^2 - 16)$ decreases from $-\frac{\pi}{2}$ to $-\pi$, and $\arg S = \frac{1}{2}\arg(v^2 - 16)$ changes by $-\frac{\pi}{4}$.
- $v^2 - 24$ satisfies $\operatorname{Im}(v^2 - 24) = -\beta(u) < 0$ for all $u \in (1, 3)$, so $v^2 - 24$ remains in the open lower half-plane $(-\pi, 0)$; it approaches $-8 - i0^+$ as $u \to 3^-$ (angle $-\pi$) and $-4y^2 - 8iy$ as $u \to 1^+$ (angle $-\pi$), so $\Delta\arg(v^2 - 24) = 0$.

Summing these changes yields
$$\lim_{\tau \to \infty} \omega(\tau) = -\frac{\pi}{4} + 0 - \left(-\frac{\pi}{4}\right) - \left(-\frac{3\pi}{2}\right) - \left(-\frac{\pi}{2}\right) = 2\pi.$$
By Lemma 5(2) and certificate (C1), $\omega'(\tau) = \operatorname{Im}\bigl(W'(\tau)/W(\tau)\bigr) > 0$ for all $\tau > 0$. Therefore $\omega$ increases strictly from $-\frac{\pi}{4}$ to $2\pi$ on $(0, \infty)$. Consequently, $f(\tau) = |W(\tau)|\cos(\omega(\tau))$ vanishes at **precisely two points** $0 < a < b < \infty$, defined by $\omega(a) = \frac{\pi}{2}$ and $\omega(b) = \frac{3\pi}{2}$, with $f(\tau) > 0$ on $(0, a)$, $f(\tau) < 0$ on $(a, b)$, and $f(\tau) > 0$ on $(b, \infty)$.

By Lemma 5(4), at $u = \frac{11}{4}$ we have $\operatorname{Re} W < 0$ and $\operatorname{Im} W > 0$. Since the only angles in $(-\frac{\pi}{4}, 2\pi)$ lying in the open second quadrant are in $(\frac{\pi}{2}, \pi)$, we have $\omega\bigl(\tau(\frac{11}{4})\bigr) \in (\frac{\pi}{2}, \pi)$. By strict monotonicity of $\omega$, this gives $a < \tau(\frac{11}{4}) < b$, so the preimage $u_b := \tau^{-1}(b)$ lies in $(1, \frac{11}{4})$. By Lemma 5(2) and certificate (C2), $\operatorname{Im}\bigl((1 - \Phi)^2\bigr) > 0$ for all $u \in (1, \frac{11}{4}]$, which implies $\operatorname{Re}(1 - \Phi) \neq 0$ on $(1, \frac{11}{4}]$ (since $\operatorname{Im}(Z^2) = 2\operatorname{Re}(Z)\operatorname{Im}(Z)$). Because $\operatorname{Re}(1 - \Phi) > 0$ at $u = \frac{11}{4}$ (Lemma 5(4)), continuity gives $\operatorname{Re}(1 - \Phi) > 0$ on all of $(1, \frac{11}{4}]$, and in particular
$$1 - \operatorname{Re}\Phi(b) = \operatorname{Re}\bigl(1 - \Phi(b)\bigr) > 0.$$
Now for every $y \ge 0$, using $e^{-y\tau} \ge e^{-ya}$ on $(0, a)$ (where $f > 0$), $e^{-y\tau} \le e^{-ya}$ on $(a, b)$ (where $f < 0$), and $e^{-y\tau} f(\tau) > 0$ on $(b, \infty)$:
$$\operatorname{Re}\Psi(y) = \int_0^\infty e^{-y\tau} f(\tau)\,d\tau \ge \int_0^a e^{-ya} f(\tau)\,d\tau + \int_a^b e^{-ya} f(\tau)\,d\tau + 0 = e^{-ya} \int_0^b f(\tau)\,d\tau = e^{-ya}\bigl(1 - \operatorname{Re}\Phi(b)\bigr) > 0,$$
where we used $\int_0^b f(\tau)\,d\tau = \operatorname{Re}\bigl(\Phi(0) - \Phi(b)\bigr) = 1 - \operatorname{Re}\Phi(b)$.

**Part 2.** Set $G(\tau) := \operatorname{Im}\Phi(\tau) = \int_\tau^\infty \operatorname{Im} W(\sigma)\,d\sigma$. Then $G(0) = \operatorname{Im}\Phi(0) = 0$, $G(\infty) = 0$, and $G'(\tau) = -\operatorname{Im} W(\tau) \in L^1(0, \infty)$. Integrating by parts for any $y > 0$ gives
$$\operatorname{Im}\Psi(y) = \int_0^\infty e^{-y\tau}\bigl(-G'(\tau)\bigr)\,d\tau = \Bigl[-e^{-y\tau} G(\tau)\Bigr]_0^\infty - y \int_0^\infty e^{-y\tau} G(\tau)\,d\tau = -y \int_0^\infty e^{-y\tau} G(\tau)\,d\tau.$$
Hence, defining $k(\tau) := f(\tau) + G(\tau) = \operatorname{Re} W(\tau) + \operatorname{Im}\Phi(\tau) = \operatorname{Re}\bigl(W(\tau) + i(1 - \Phi(\tau))\bigr) = \operatorname{Re} K(\tau)$, we have for all $y > 0$:
$$\frac{y\operatorname{Re}\Psi(y) - \operatorname{Im}\Psi(y)}{y} = \int_0^\infty e^{-y\tau} k(\tau)\,d\tau.$$
Note that $k \in L^1(0, \infty)$, because $|W(\tau)|$ is $O(\tau^{-1/2})$ near $0$ and $O(\tau^{-3})$ near $\infty$, while $|\Phi(\tau)| = \bigl|\int_\tau^\infty W(\sigma)\,d\sigma\bigr|$ is $O(1)$ near $0$ and $O(\tau^{-2})$ near $\infty$. We verify $\int_0^\infty k(\tau)\,d\tau = 0$: by Dominated Convergence as $y \to 0^+$,
$$\int_0^\infty k(\tau)\,d\tau = \lim_{y \to 0^+} \left(\operatorname{Re}\Psi(y) - \frac{\operatorname{Im}\Psi(y)}{y}\right).$$
We have $\lim_{y \to 0^+} \operatorname{Re}\Psi(y) = \operatorname{Re}\Psi(0) = 1$. On the other hand, from $\Psi(y) = e^{iy}\varphi_Z(iy)$ and Lemma 3(3),
$$\frac{\operatorname{Im}\Psi(y)}{y} = \frac{\sin y}{y}\operatorname{Re}\varphi_Z(iy) - \cos(y)\int_0^\infty \frac{\sin\bigl(y(1 + s)\bigr)}{y} B(s)\,ds.$$
Since $\bigl|\frac{\sin(y(1 + s))}{y} B(s)\bigr| \le (1 + s)|B(s)| \in L^1(0, \infty)$ and $\int_0^\infty (1 + s)B(s)\,ds = 0$ by Lemma 3(2), Dominated Convergence gives $\lim_{y \to 0^+} \frac{\operatorname{Im}\Psi(y)}{y} = 1 \cdot 1 - 1 \cdot 0 = 1$, and therefore $\int_0^\infty k(\tau)\,d\tau = 1 - 1 = 0$.

Next we determine the exact sign of $k(\tau(u))$ for $u \in (1, 3)$:
- **On $(1, \frac{11}{4}]$:** By Lemma 5(2) and certificate (C4), $\operatorname{Im}(K^2) < 0$ on $(1, \frac{11}{4}]$, so $k = \operatorname{Re} K$ never vanishes on $(1, \frac{11}{4}]$. At $u = \frac{11}{4}$, Lemma 5(4) gives $k = \operatorname{Re} W + \operatorname{Im}\Phi < 0 + 0 = 0$. By continuity, $k(\tau(u)) < 0$ for all $u \in (1, \frac{11}{4}]$.
- **On $[\frac{59}{20}, 3)$:** At $u = \frac{59}{20}$, Lemma 5(4) gives $\operatorname{Re} W > 0$ and $\operatorname{Im} W > 0$. Since the only angles in $(-\frac{\pi}{4}, 2\pi)$ in the open first quadrant lie in $(0, \frac{\pi}{2})$, we have $\omega\bigl(\tau(\frac{59}{20})\bigr) \in (0, \frac{\pi}{2})$. By monotonicity of $\omega$, $\omega(\tau(u)) \in (-\frac{\pi}{4}, \frac{\pi}{2})$ for all $u \in [\frac{59}{20}, 3)$, hence $\operatorname{Re} W > 0$ on $[\frac{59}{20}, 3)$. Likewise, by Lemma 5(2) and certificate (C3), $\operatorname{Im}\bigl((1 - \Phi)^2\bigr) < 0$ on $[\frac{59}{20}, 3)$, so $\operatorname{Im}\Phi = -\operatorname{Im}(1 - \Phi)$ never vanishes on $[\frac{59}{20}, 3)$; since $\operatorname{Im}\Phi > 0$ at $u = \frac{59}{20}$ (Lemma 5(4)), $\operatorname{Im}\Phi > 0$ on all of $[\frac{59}{20}, 3)$. Adding the two inequalities yields $k(\tau(u)) = \operatorname{Re} W + \operatorname{Im}\Phi > 0$ for all $u \in [\frac{59}{20}, 3)$.
- **On $(\frac{11}{4}, \frac{59}{20})$:** Every zero of $k = \operatorname{Re} K$ is a zero of $\operatorname{Im}(K^2) = 2\operatorname{Re}(K)\operatorname{Im}(K)$, hence a zero of $P_{28}(u)$ by Lemma 5(2). By certificate (C5), $P_{28}'(u) < 0$ on $[\frac{11}{4}, \frac{59}{20}]$, so $P_{28}$ has at most one root in $[\frac{11}{4}, \frac{59}{20}]$. Since $k(\tau(\frac{11}{4})) < 0 < k(\tau(\frac{59}{20}))$, the Intermediate Value Theorem gives a unique $u_c \in (\frac{11}{4}, \frac{59}{20})$ with $k(\tau(u_c)) = 0$.

Setting $c := \tau(u_c) \in (0, \infty)$, we have $k(\tau) > 0$ for all $\tau \in (0, c)$ and $k(\tau) < 0$ for all $\tau \in (c, \infty)$. Since $\int_0^\infty k(\tau)\,d\tau = 0$, for every $y > 0$:
$$\frac{y\operatorname{Re}\Psi(y) - \operatorname{Im}\Psi(y)}{y} = \int_0^\infty e^{-y\tau} k(\tau)\,d\tau = \int_0^\infty \bigl(e^{-y\tau} - e^{-yc}\bigr) k(\tau)\,d\tau > 0,$$
because both factors $(e^{-y\tau} - e^{-yc})$ and $k(\tau)$ are strictly positive on $(0, c)$ and strictly negative on $(c, \infty)$. Multiplying by $y > 0$ yields $y\operatorname{Re}\Psi(y) - \operatorname{Im}\Psi(y) > 0$.

**Part 3.** Since $\operatorname{Re}\Psi(y) > 0$ for all $y \ge 0$, $\varphi_Z(iy) = e^{-iy}\Psi(y) \neq 0$, and the unique continuous argument of $\Psi(y)$ with $\arg\Psi(0) = 0$ is $\arctan\bigl(\frac{\operatorname{Im}\Psi(y)}{\operatorname{Re}\Psi(y)}\bigr) \in (-\frac{\pi}{2}, \frac{\pi}{2})$. Thus $\theta(y) := -\arg\varphi_Z(iy) = y - \arctan\bigl(\frac{\operatorname{Im}\Psi(y)}{\operatorname{Re}\Psi(y)}\bigr)$ satisfies $|\theta(y) - y| < \frac{\pi}{2}$ for all $y \ge 0$. Moreover, for every $y > 0$, part 2 gives $\frac{\operatorname{Im}\Psi(y)}{\operatorname{Re}\Psi(y)} < y$; using $\arctan(x) < x$ for $x > 0$ and $\arctan(x) \le 0 < y$ for $x \le 0$, we conclude $\arctan\bigl(\frac{\operatorname{Im}\Psi(y)}{\operatorname{Re}\Psi(y)}\bigr) < y$, i.e., $\theta(y) > 0$. $\square$

---

## 5. Zero-Freeness, Complete Bernstein Representation, and Proof of Theorem 1

### Lemma 7 (Zero-Freeness of $\varphi_Z$ on $\overline{\mathbb{H}_R}$ and Complete Bernstein Representation of $-\log\mathcal{L}_V$)

1. *$\varphi_Z(t) \neq 0$ for every $t \in \overline{\mathbb{H}_R} = \{t \in \mathbb{C} : \operatorname{Re} t \ge 0\}$.*
2. *Let $L(t) := -\log\varphi_Z(t)$ be the unique continuous logarithm on $\overline{\mathbb{H}_R}$ holomorphic on $\mathbb{H}_R$ with $L(0) = 0$, and define $h(z) := L(\sqrt{2z})$ on $\mathbb{C} \setminus (-\infty, 0]$ (so $h(s) = -\log\mathcal{L}_V(s)$ for $s > 0$). Then for every $s > 0$,*
   $$h(s) = \frac{4}{\pi}\int_0^\infty \frac{s}{y^2 + 2s}\cdot\frac{\theta(y)}{y}\,dy.$$
3. *$h \in C^\infty(0, \infty)$ satisfies $h > 0$, $\lim_{s \to 0^+} h(s) = 0$, and $(-1)^{k-1} h^{(k)}(s) > 0$ for all $k \ge 1$ and $s > 0$ (i.e., $h'$ is completely monotone on $(0, \infty)$).*

**Proof.**
1. By Lemma 2(3), $\varphi_Z(t) > 0$ for all $t \ge 0$; by Lemma 6(3), $\varphi_Z(iy) \neq 0$ for all $y \ge 0$. By Lemma 4(4), $\varphi_Z$ is holomorphic on $\mathbb{H}_R \cup \{\operatorname{Im} t > 0\}$, which contains the closed indented quarter-disk $\overline{Q_1(\varepsilon, R)} := \{r e^{i\alpha} : \varepsilon \le r \le R,\; 0 \le \alpha \le \pi/2\}$ in its interior for every $0 < \varepsilon < R$.

   Fix any $t_0 \in Q_1$. Choose $\varepsilon \in (0, |t_0|)$ small enough that $C_1 \varepsilon < \frac{1}{2}$ (with $C_1$ from Lemma 3(3)), and $R > |t_0|$ large enough that $\sqrt{\frac{3}{8\pi}} \frac{C_2}{R} < \frac{1}{2}$ (with $C_2$ from Lemma 4(3)). On $\partial Q_1(\varepsilon, R)$, $\varphi_Z$ never vanishes:
   - on $[\varepsilon, R]$: $\varphi_Z(t) > 0$;
   - on $[i\varepsilon, iR]$: $\varphi_Z(iy) \neq 0$ by Lemma 6(3);
   - on the inner arc $|t| = \varepsilon$: $|\varphi_Z(t) - 1| \le C_1\varepsilon < \frac{1}{2}$;
   - on the outer arc $|t| = R$: writing $e^t \varphi_Z(t) = \sqrt{\frac{8\pi}{3t}}\bigl(1 + E(t)\bigr)$, Lemma 4(3) gives $|E(t)| \le \sqrt{\frac{3}{8\pi}} \frac{C_2}{R} < \frac{1}{2}$.

   By the Argument Principle, the number $N(\varepsilon, R) \in \mathbb{Z}_{\ge 0}$ of zeros of $\varphi_Z$ in $Q_1(\varepsilon, R)$ satisfies $2\pi N(\varepsilon, R) = \Delta_1 + \Delta_2 + \Delta_3 + \Delta_4$, the sum of the net argument changes along the four counterclockwise boundary segments of $\partial Q_1(\varepsilon, R)$:
   - along $[\varepsilon, R]$: $\Delta_1 = 0$;
   - along $t = R e^{i\alpha}$ ($\alpha: 0 \to \frac{\pi}{2}$): $\varphi_Z(R e^{i\alpha}) = \sqrt{\frac{8\pi}{3R}} e^{-R\cos\alpha} e^{-i(R\sin\alpha + \alpha/2)} (1 + E(R e^{i\alpha}))$, so
     $$\Delta_2 = -\left(R + \frac{\pi}{4}\right) + \bigl(\operatorname{Arg}(1 + E(iR)) - \operatorname{Arg}(1 + E(R))\bigr) \in \left(-R - \frac{\pi}{4} - \frac{\pi}{3},\; -R - \frac{\pi}{4} + \frac{\pi}{3}\right)$$
     (since $|\operatorname{Arg}(1 + w)| \le \arcsin(1/2) = \frac{\pi}{6}$ whenever $|w| < \frac{1}{2}$);
   - down $[iR, i\varepsilon]$: $\Delta_3 = \arg\varphi_Z(i\varepsilon) - \arg\varphi_Z(iR) = \theta(R) - \theta(\varepsilon)$, where $|\theta(R) - R| < \frac{\pi}{2}$ by Lemma 6(3), and $|\theta(\varepsilon)| \le \arcsin(C_1\varepsilon) < \frac{\pi}{6}$ (for all $y \in [0, \varepsilon]$, Lemma 3(3) gives $|\varphi_Z(iy) - 1| \le C_1\varepsilon < \frac{1}{2}$, so $y \mapsto -\operatorname{Arg}(\varphi_Z(iy))$ is a continuous branch of $-\arg\varphi_Z(iy)$ on $[0, \varepsilon]$ vanishing at $0$, which agrees with $\theta(y)$ on $[0, \varepsilon]$ by uniqueness of continuous arguments);
   - clockwise along $t = \varepsilon e^{i\alpha}$ ($\alpha: \frac{\pi}{2} \to 0$): since $|\varphi_Z(t) - 1| < \frac{1}{2}$, $|\Delta_4| \le 2\arcsin(1/2) = \frac{\pi}{3}$.

   Summing these bounds yields
   $$2\pi N(\varepsilon, R) = \Delta_1 + \Delta_2 + \Delta_3 + \Delta_4 \in \left(-\frac{3\pi}{4} - \frac{5\pi}{6},\; +\frac{\pi}{4} + \frac{5\pi}{6}\right) = \left(-\frac{19\pi}{12},\; +\frac{13\pi}{12}\right) \subset (-2\pi,\; 2\pi).$$
   Since $N(\varepsilon, R)$ is an integer, $N(\varepsilon, R) = 0$. In particular, $\varphi_Z(t_0) \neq 0$. As $t_0 \in Q_1$ was arbitrary, $\varphi_Z$ has no zeros in $\overline{Q_1}$; by $\varphi_Z(\bar{t}) = \overline{\varphi_Z(t)}$, $\varphi_Z$ has no zeros in $\overline{\mathbb{H}_R}$.

2. Because $\mathbb{H}_R$ is simply connected and $\varphi_Z$ is nonvanishing on $\overline{\mathbb{H}_R}$ with $\varphi_Z(0) = 1$, there exists a unique continuous $L: \overline{\mathbb{H}_R} \to \mathbb{C}$, holomorphic on $\mathbb{H}_R$, such that $e^{-L(t)} = \varphi_Z(t)$ and $L(0) = 0$. By uniqueness, $L(\bar{t}) = \overline{L(t)}$ on $\overline{\mathbb{H}_R}$, $L(t) = -\log\varphi_Z(t) \in \mathbb{R}$ for $t \ge 0$, and $\operatorname{Im} L(iy) = -\arg\varphi_Z(iy) = \theta(y)$ for all $y \ge 0$. Moreover, $L$ extends holomorphically across $i(0, \infty)$ and $-i(0, \infty)$.

   We establish $O(|t|)$ bounds on $|L(t)|$ both near $0$ and near $\infty$ in $\overline{\mathbb{H}_R}$:
   - For $|t| \le (2 C_1)^{-1}$: $|\varphi_Z(t) - 1| \le C_1 |t| \le \frac{1}{2}$, so $|L(t)| = |-\log(1 + (\varphi_Z(t) - 1))| \le 2|\varphi_Z(t) - 1| \le 2 C_1 |t|$.
   - For $|t| \ge R_0 := \max\bigl(1, \sqrt{\frac{3}{8\pi}} \cdot 2 C_2\bigr)$: on the connected set $\{t \in \overline{\mathbb{H}_R} : |t| \ge R_0\}$, the continuous function $G(t) := t + \frac{1}{2}\log\bigl(\frac{3t}{8\pi}\bigr) - \log(1 + E(t))$ satisfies $e^{-G(t)} = \varphi_Z(t) = e^{-L(t)}$ and agrees with $L(t)$ on $[R_0, \infty)$ (both are real there), so the integer-valued continuous function $(G(t) - L(t))/(2\pi i)$ vanishes identically, i.e., $L(t) = G(t)$ on $\{t \in \overline{\mathbb{H}_R} : |t| \ge R_0\}$. Hence $|L(t)| \le C_3 |t|$ for all $|t| \ge R_0$ (for an explicit constant $C_3 > 0$).

   Since $z \mapsto \sqrt{2z}$ maps $\mathbb{C} \setminus (-\infty, 0]$ holomorphically onto $\mathbb{H}_R$, $h(z) := L(\sqrt{2z})$ is holomorphic on $\mathbb{C} \setminus (-\infty, 0]$, extends continuously to both sides of $(-\infty, 0)$ with boundary values
   $$h(-u \pm i0) = L(\pm i\sqrt{2u}), \qquad h(-u + i0) - h(-u - i0) = 2i\,\theta(\sqrt{2u}) \quad (u > 0),$$
   and satisfies $|h(z)| \le C_4 |z|^{1/2}$ for all $z \in \mathbb{C} \setminus (-\infty, 0]$ (combining the small-$|t|$, large-$|t|$, and compact-annulus bounds on $|L(t)|/|t|$).

   Fix $s > 0$, choose $0 < \varepsilon < s < R$, and let $\delta \in (0, \varepsilon/2)$. Apply Cauchy's integral formula to $z \mapsto \frac{h(z)}{z}$ on the positively oriented keyhole contour bounding $\{z \in \mathbb{C} : \varepsilon < |z| < R\} \setminus \{x + iy : x \le 0,\, |y| \le \delta\}$:
   $$\frac{h(s)}{s} = \frac{1}{2\pi i}\left(\int_{\Gamma_R} + \int_{\gamma_\varepsilon} + \int_{\varepsilon_1}^{R_1} \frac{h(-u + i\delta)\,du}{(-u + i\delta)(-u + i\delta - s)} - \int_{\varepsilon_1}^{R_1} \frac{h(-u - i\delta)\,du}{(-u - i\delta)(-u - i\delta - s)}\right),$$
   where $\varepsilon_1 := \sqrt{\varepsilon^2 - \delta^2}$, $R_1 := \sqrt{R^2 - \delta^2}$, $\Gamma_R$ is the counterclockwise arc of $|z| = R$, and $\gamma_\varepsilon$ is the clockwise arc of $|z| = \varepsilon$. Letting $\delta \to 0^+$ yields
   $$\frac{h(s)}{s} = \frac{1}{2\pi i}\int_{\Gamma_R} \frac{h(z)\,dz}{z(z - s)} + \frac{1}{2\pi i}\int_{\gamma_\varepsilon} \frac{h(z)\,dz}{z(z - s)} + \frac{1}{\pi}\int_\varepsilon^R \frac{\theta(\sqrt{2u})}{u(u + s)}\,du.$$
   Using $|h(z)| \le C_4 |z|^{1/2}$:
   - $\left|\frac{1}{2\pi i}\int_{\Gamma_R} \frac{h(z)\,dz}{z(z - s)}\right| \le \frac{C_4 R^{1/2}}{R - s} \to 0$ as $R \to \infty$;
   - $\left|\frac{1}{2\pi i}\int_{\gamma_\varepsilon} \frac{h(z)\,dz}{z(z - s)}\right| \le \frac{C_4 \varepsilon^{1/2}}{s - \varepsilon} \to 0$ as $\varepsilon \to 0^+$;
   - $0 < \frac{\theta(\sqrt{2u})}{u(u + s)} \le \frac{C_4 \sqrt{u}}{u(u + s)} = \frac{C_4}{u^{1/2}(u + s)} \in L^1(0, \infty)$.
   Letting $\varepsilon \to 0^+$ and $R \to \infty$ gives $\frac{h(s)}{s} = \frac{1}{\pi}\int_0^\infty \frac{\theta(\sqrt{2u})}{u(u + s)}\,du$. Substituting $u = y^2/2$ ($du = y\,dy$) produces
   $$h(s) = \frac{4}{\pi}\int_0^\infty \frac{s}{y^2 + 2s}\cdot\frac{\theta(y)}{y}\,dy \qquad (s > 0).$$

3. Because $0 < \theta(y) \le |L(iy)| = |h(-y^2/2 + i0)| \le C_4' y$ for all $y > 0$ (where $C_4' := C_4 / \sqrt{2}$), for every $k \ge 1$ and $s \ge s_0 > 0$:
   $$\frac{\partial^k}{\partial s^k}\!\left(\frac{s}{y^2 + 2s}\right) = \frac{\partial^k}{\partial s^k}\!\left(\frac{1}{2} - \frac{y^2}{2(y^2 + 2s)}\right) = (-1)^{k-1} k!\, 2^{k-1} \frac{y^2}{(y^2 + 2s)^{k+1}},$$
   and the integrand is dominated uniformly on $[s_0, \infty)$ by
   $$\frac{y^2}{(y^2 + 2s_0)^{k+1}}\cdot\frac{\theta(y)}{y} \le \frac{C_4' y^2}{(y^2 + 2s_0)^{k+1}} \le \frac{C_4'}{(2s_0)^{k-1}(y^2 + 2s_0)} \in L^1(0, \infty).$$
   By differentiation under the integral sign, $h \in C^\infty(0, \infty)$ and
   $$(-1)^{k-1} h^{(k)}(s) = \frac{2^{k+1} k!}{\pi}\int_0^\infty \frac{y\,\theta(y)}{(y^2 + 2s)^{k+1}}\,dy > 0 \qquad \text{for all } k \ge 1,\; s > 0.$$
   Also $h(s) = -\log\mathcal{L}_V(s) > 0$ for $s > 0$ and $\lim_{s\to 0^+} h(s) = L(0) = 0$. $\square$

---

### Proof of Theorem 1

**Step 1: Construction of the mixing distribution $\nu$.** Define $\psi(s) := \exp\bigl(-\frac{1}{2} h(s)\bigr) = \sqrt{\mathcal{L}_V(s)}$ for $s > 0$, and $\psi(0) := 1$. By Lemma 7(3), $\frac{1}{2} h > 0$ on $(0, \infty)$ with completely monotone derivative $\frac{1}{2} h'$, and $x \mapsto e^{-x}$ is completely monotone on $(0, \infty)$. By Lemma 2(1), $\psi$ is completely monotone on $(0, \infty)$ and continuous on $[0, \infty)$. By Bernstein's theorem, there exists a unique Borel probability measure $\nu$ on $[0, \infty)$ such that
$$\psi(s) = \int_{[0, \infty)} e^{-s v}\,\nu(dv) \qquad \text{for all } s \ge 0,$$
with total mass $\nu([0, \infty)) = \psi(0) = 1$. Since $\lim_{s \to \infty} \psi(s) = \lim_{s \to \infty} \sqrt{\varphi_Z(\sqrt{2s})} = 0$ (by Lemma 4(3)), Dominated Convergence yields $\nu(\{0\}) = 0$, so $\nu((0, \infty)) = 1$.

**Step 2: Construction of $D$ and verification of all required properties.** Define $f_D: \mathbb{R} \to (0, \infty]$ by
$$f_D(x) := \int_{(0, \infty)} \frac{1}{\sqrt{2\pi v}}\,e^{-x^2/(2v)}\,\nu(dv) \qquad (x \in \mathbb{R}).$$
By Tonelli's theorem and Lemma 4(3) (which implies $\psi(t^2/2) = \sqrt{\varphi_Z(t)} = O(t^{-1/4} e^{-t/2})$ as $t \to \infty$, hence $\psi(t^2/2) \in L^1(0, \infty)$):
$$\sqrt{\frac{\pi}{2}} \int_{(0, \infty)} v^{-1/2}\,\nu(dv) = \int_{(0, \infty)} \left(\int_0^\infty e^{-t^2 v/2}\,dt\right)\nu(dv) = \int_0^\infty \psi(t^2/2)\,dt < \infty.$$
Hence $0 < f_D(x) \le f_D(0) = (2\pi)^{-1/2}\int_{(0,\infty)} v^{-1/2}\,\nu(dv) < \infty$ for all $x \in \mathbb{R}$. By Tonelli's theorem,
$$\int_{-\infty}^\infty f_D(x)\,dx = \int_{(0, \infty)} \left(\int_{-\infty}^\infty \frac{1}{\sqrt{2\pi v}}\,e^{-x^2/(2v)}\,dx\right)\nu(dv) = \nu((0, \infty)) = 1.$$
Let $D$ be the Borel probability measure on $\mathbb{R}$ with Lebesgue density $f_D$. Then:

1. **Fixed in advance:** $D$ depends only on the universal half-Tsallis regularizer and not on $(s_1, s_2)$.
2. **Symmetric about zero:** $f_D(-x) = f_D(x)$ for all $x \in \mathbb{R}$.
3. **Absolutely continuous (and $C^\infty$):** $D(dx) = f_D(x)\,dx$. Moreover, by Tonelli's theorem, $\int_{-\infty}^\infty \int_{(0, \infty)} |e^{-itx - t^2 v/2}|\,\nu(dv)\,dt = \int_{-\infty}^\infty \psi(t^2/2)\,dt < \infty$; hence Fubini's theorem and the Gaussian integral $\frac{1}{2\pi}\int_{-\infty}^\infty e^{-itx - t^2 v/2}\,dt = (2\pi v)^{-1/2} e^{-x^2/(2v)}$ give the pointwise identity
   $$f_D(x) = \int_{(0, \infty)} \left(\frac{1}{2\pi}\int_{-\infty}^\infty e^{-itx - t^2 v/2}\,dt\right)\nu(dv) = \frac{1}{2\pi}\int_{-\infty}^\infty e^{-itx}\psi(t^2/2)\,dt \qquad \text{for every } x \in \mathbb{R}.$$
   Since $\psi(t^2/2) = O(|t|^{-1/4} e^{-|t|/2})$ as $|t| \to \infty$, we have $\int_{-\infty}^\infty |t|^n \psi(t^2/2)\,dt < \infty$ for every integer $n \ge 0$; differentiating under the integral sign therefore yields $f_D \in C^\infty(\mathbb{R})$.
4. **Fully supported on $\mathbb{R}$:** Since $\nu((0, \infty)) = 1$ and $(2\pi v)^{-1/2} e^{-x^2/(2v)} > 0$ for all $v > 0$ and $x \in \mathbb{R}$, we have $f_D(x) > 0$ for every $x \in \mathbb{R}$. Thus $D(U) = \int_U f_D(x)\,dx > 0$ for every nonempty open set $U \subset \mathbb{R}$.
5. **Finite first absolute moment:** Let $V_1, V_2 \stackrel{\mathrm{i.i.d.}}{\sim} \nu$. For every $s \ge 0$,
   $$\mathbb{E}\bigl[e^{-s(V_1 + V_2)}\bigr] = \psi(s)^2 = \mathcal{L}_V(s),$$
   so by uniqueness of Laplace transforms on $[0, \infty)$, $V_1 + V_2 \stackrel{d}{=} V$. Since $V_1, V_2 > 0$ almost surely, $\sqrt{V_1} \le \sqrt{V_1 + V_2}$. By Tonelli's theorem and Lemma 1(3),
   $$\mathbb{E}_{X \sim D}[|X|] = \int_{(0,\infty)} \left(\int_{-\infty}^\infty \frac{|x|}{\sqrt{2\pi v}}\,e^{-x^2/(2v)}\,dx\right)\nu(dv) = \sqrt{\frac{2}{\pi}}\,\mathbb{E}[\sqrt{V_1}] \le \sqrt{\frac{2}{\pi}}\,\mathbb{E}[\sqrt{V_1 + V_2}] = \sqrt{\frac{2}{\pi}}\,\mathbb{E}[\sqrt{V}] = \mathbb{E}[|Z|] = 4(\sqrt{2} - 1) < \infty.$$
6. **Exact FTPL = FTRL choice probabilities:** Let $X, Y \stackrel{\mathrm{i.i.d.}}{\sim} D$. By Fubini's theorem, the characteristic function of $D$ is
   $$\varphi_D(t) = \int_{-\infty}^\infty e^{itx} f_D(x)\,dx = \int_{(0,\infty)} e^{-t^2 v/2}\,\nu(dv) = \psi(t^2/2) \qquad (t \in \mathbb{R}).$$
   Hence the characteristic function of $Y - X$ is
   $$\varphi_{Y - X}(t) = \varphi_D(t)\,\varphi_D(-t) = \psi(t^2/2)^2 = \mathcal{L}_V(t^2/2) = \varphi_Z(t) \qquad (t \in \mathbb{R}).$$
   By Lévy's uniqueness theorem for characteristic functions, $Y - X \stackrel{d}{=} Z$. Therefore $\Pr\bigl(Y - X \le (1 - p)^{-1/2} - p^{-1/2}\bigr) = \Pr(Z \le q(p)) = p$ for all $p \in (0, 1)$, and by Lemma 1(2), the FTPL rule matches the FTRL rule for every pair of scores $(s_1, s_2) \in \mathbb{R}^2$.

**Step 3: Uniqueness and infinite divisibility.** If $\widetilde{D}$ is *any* symmetric Borel probability measure on $\mathbb{R}$ such that $\widetilde{Y} - \widetilde{X} \stackrel{d}{=} Z$ for independent $\widetilde{X}, \widetilde{Y} \sim \widetilde{D}$, then its characteristic function $\varphi_{\widetilde{D}}$ is real-valued, continuous, satisfies $\varphi_{\widetilde{D}}(0) = 1$, and satisfies $\varphi_{\widetilde{D}}(t)^2 = \varphi_Z(t) > 0$ for all $t \in \mathbb{R}$. By continuity, $\varphi_{\widetilde{D}}(t) = +\sqrt{\varphi_Z(t)} = \varphi_D(t)$ for all $t \in \mathbb{R}$, so $\widetilde{D} = D$ by Lévy's uniqueness theorem. Finally, for every $\alpha > 0$, $\exp(-\alpha h(s))$ is completely monotone on $(0, \infty)$ with limit $1$ at $0^+$ and $0$ at $\infty$, so for every integer $n \ge 1$ taking $\alpha = \frac{1}{2n}$ produces a positive probability measure $\nu_{1/(2n)}$ whose Gaussian variance mixture $D_n$ is symmetric and satisfies $\varphi_D(t) = \varphi_{D_n}(t)^n$ for all $t \in \mathbb{R}$. Thus $D$ (and likewise $Z$) is infinitely divisible. $\square$

---

## References

- J. Abernethy, C. Lee, and A. Tewari (2014). *Online Linear Optimization via Smoothing.* COLT 2014.
- J. Abernethy, C. Lee, and A. Tewari (2015). *Fighting Bandits with a New Kind of Smoothness.* NeurIPS 2015.
- L. Bondesson (1992). *Generalized Gamma Convolutions and Related Classes of Distributions and Densities.* Lecture Notes in Statistics, Vol. 76, Springer.
- W. Feller (1971). *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed., Wiley.
- B. Kim and A. Tewari (2019). *On the Optimality of Perturbations in Stochastic and Adversarial Multi-armed Bandit Problems.* NeurIPS 2019 (`arXiv:1902.00610`).
- J. Lee, J. Honda, S. Ito, and M. Oh (2024). *Follow-the-Perturbed-Leader with Fréchet-type Tail Distributions: Optimality in Adversarial Bandits and Best-of-Both-Worlds.* COLT 2024.
- J. Lee, J. Honda, S. Ito, and M. Oh (2025). *Revisiting Follow-the-Perturbed-Leader with Unbounded Perturbations in Bandit Problems.* NeurIPS 2025 (`arXiv:2508.18604`).
- R. L. Schilling, R. Song, and Z. Vondraček (2012). *Bernstein Functions: Theory and Applications*, 2nd ed., De Gruyter.
- D. V. Widder (1941). *The Laplace Transform.* Princeton University Press.
- J. Zimmert and Y. Seldin (2021). *Tsallis-INF: An Optimal Algorithm for Stochastic and Adversarial Bandits.* JMLR 22(28):1–49.
