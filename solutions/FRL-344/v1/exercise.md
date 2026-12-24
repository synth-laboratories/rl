# Worked Example: From Half-Tsallis FTRL to Normal Variance Mixtures and Complete Bernstein Exponents

Consider two arms with reward scores $(s_1, s_2) \in \mathbb{R}^2$. Under half-Tsallis FTRL, arm 1 is chosen with probability $p^\star \in [0, 1]$ maximizing
$$g(p) := s_1 p + s_2(1 - p) + 2\bigl(\sqrt{p} + \sqrt{1 - p}\bigr).$$
Under two-arm FTPL with i.i.d. symmetric perturbations $X, Y \sim D$, arm 1 is chosen with probability $\Pr(s_1 + X \ge s_2 + Y) = \Pr(Y - X \le s_1 - s_2)$. Matching both rules for all $(s_1, s_2) \in \mathbb{R}^2$ forces the difference $Z := Y - X$ to have quantile function
$$q(p) := (1 - p)^{-1/2} - p^{-1/2} \qquad (0 < p < 1),$$
whose density collapses via the symmetric invariant $w = p(1 - p)$ to
$$f_Z(z) = H(z^2), \qquad H(u) := \frac{2}{\sqrt{1 + u}\,\bigl(1 + \sqrt{1 + u}\bigr)^{3/2}\,\bigl(3 + \sqrt{1 + u}\bigr)^{1/2}}.$$

## Common Mistake

A tempting shortcut is to observe that $\varphi_Z(t) > 0$ for all $t \in \mathbb{R}$ (which follows immediately from complete monotonicity of $H$), take the positive square root $\varphi_D(t) := \sqrt{\varphi_Z(t)}$, note that $\varphi_D$ is real, even, continuous, satisfies $\varphi_D(0) = 1$, and decays exponentially as $|t| \to \infty$, and conclude that its inverse Fourier transform $f_D(x) = \frac{1}{2\pi}\int_{-\infty}^\infty e^{-itx}\sqrt{\varphi_Z(t)}\,dt$ must automatically be a valid probability density.

**Why this fails in general:** Even when a symmetric law $Z$ has a strictly positive characteristic function $\varphi_Z(t) > 0$ everywhere—and even when $Z$ is a normal variance mixture $Z = \sqrt{V}\,N$—the square root $\sqrt{\varphi_Z(t)}$ need **not** be positive-definite (so its inverse Fourier transform can take negative values!). For example, if $V$ is a deterministic constant $V \equiv 1$ or a two-point discrete mixture $\Pr(V = 1) = \Pr(V = 10) = \frac{1}{2}$, wait: for $V \equiv 1$, $\sqrt{e^{-t^2/2}} = e^{-t^2/4}$ works; but for $V$ uniform on $\{1, 10\}$, $\mathcal{L}_V(s) = \frac{1}{2}(e^{-s} + e^{-10s})$ is a valid normal variance mixture Laplace transform, yet $\sqrt{\mathcal{L}_V(s)}$ is *not* completely monotone (its Taylor series in $e^{-9s}$ has alternating negative coefficients!), and for the shifted two-point mixture $\Pr(V = 1) = \frac{1}{2}, \Pr(V = 100) = \frac{1}{2}$, the inverse Fourier transform of $\sqrt{\frac{1}{2}(e^{-t^2/2} + e^{-50t^2})}$ actually becomes negative!

That is why establishing $Z \stackrel{d}{=} \sqrt{V}\,N$ (Lemmas 1–2) is only the **starting point**: one must further prove that the mixing law $V$ is divisible into $V_1 + V_2$ (here proved via the stronger Complete Bernstein property of $-\log\mathcal{L}_V(s)$ in Lemmas 3–7).

## Questions

1. **Exact quantile and density evaluation.** For $p = \frac{3}{4}$ and $p = \frac{1}{2}$, compute $q(p)$ directly from $q(p) = (1 - p)^{-1/2} - p^{-1/2}$. Compute $f_Z(q(3/4))$ in two independent ways: (a) via $1/q'(3/4)$, and (b) by substituting $z = q(3/4)$ into the closed-form formula $f_Z(z) = H(z^2)$, verifying that both give the exact same radical expression.
2. **Exact first moment and tail index.** Compute $\mathbb{E}[|Z|]$ directly from the quantile representation $Z \stackrel{d}{=} q(U)$ with $U \sim \mathrm{Uniform}(0, 1)$. Then compute the asymptotic decay of $f_Z(z)$ as $|z| \to \infty$ from $H(z^2)$, verify that $\Pr(Z > z) \sim z^{-2}$ (Fréchet tail index $\alpha = 2$), and explain why $\mathbb{E}[|Z|] < \infty$ while $\mathbb{E}[Z^2] = +\infty$.
3. **Why $H(u)$ is completely monotone.** Using only the closure rules of Lemma 2(1) (products of completely monotone functions and compositions $G \circ \psi$ with $\psi > 0$, $\psi'$ completely monotone), prove that $H(u)$ is completely monotone on $(0, \infty)$ without computing higher derivatives by hand. Explain why the normal variance mixture identity $\varphi_Z(t) = \mathcal{L}_V(t^2/2)$ immediately implies $\varphi_Z(t) > 0$ for all $t \in \mathbb{R}$ and uniqueness of any symmetric realizing law $D$.
4. **Why a normal variance mixture need not have a square-root mixing law.** Take the two-point variance distribution $V \in \{1, 1 + a\}$ with equal probabilities $\frac{1}{2}, \frac{1}{2}$ ($a > 0$), so $\mathcal{L}_V(s) = \frac{1}{2}e^{-s}(1 + e^{-as})$. Show directly that $\psi(s) := \sqrt{\mathcal{L}_V(s)}$ is **not** the Laplace transform of any nonnegative measure on $[0, \infty)$ (hence $V$ cannot be written as $V_1 + V_2$ for i.i.d. $V_1, V_2 \ge 0$).
5. **From Complete Bernstein to infinite divisibility and the first-moment bound.** Suppose $h(s) = \frac{4}{\pi}\int_0^\infty \frac{s}{y^2 + 2s}\frac{\theta(y)}{y}\,dy$ where $0 < \theta(y) \le C y$ for all $y > 0$.
   (a) Compute $(-1)^{k-1} h^{(k)}(s)$ for every $k \ge 1$ and verify that $h'$ is completely monotone on $(0, \infty)$.
   (b) Deduce that for every $\alpha > 0$, $\psi_\alpha(s) := e^{-\alpha h(s)}$ is completely monotone on $(0, \infty)$.
   (c) Setting $\alpha = \frac{1}{2}$ so $V_1 + V_2 \stackrel{d}{=} V$ with $V_1, V_2 > 0$ i.i.d., prove the upper bound $\mathbb{E}[|X|] \le \mathbb{E}[|Z|] = 4(\sqrt{2} - 1)$ for $X = \sqrt{V_1}\,N_1$.

## Worked answers

**1.** At $p = \frac{1}{2}$, $q(1/2) = (1/2)^{-1/2} - (1/2)^{-1/2} = 0$, and $H(0) = \frac{2}{1 \cdot 2^{3/2} \cdot 4^{1/2}} = \frac{2}{4\sqrt{2}} = \frac{\sqrt{2}}{4} \approx 0.3536$.

At $p = \frac{3}{4}$:
$$z := q\!\left(\frac{3}{4}\right) = \left(\frac{1}{4}\right)^{-1/2} - \left(\frac{3}{4}\right)^{-1/2} = 2 - \frac{2}{\sqrt{3}} \approx 0.8453.$$
- *(a) Via $1/q'(3/4)$:* Since $q'(p) = \frac{1}{2}\bigl((1 - p)^{-3/2} + p^{-3/2}\bigr)$,
  $$q'\!\left(\frac{3}{4}\right) = \frac{1}{2}\!\left(8 + \frac{8}{3\sqrt{3}}\right) = 4 + \frac{4}{3\sqrt{3}} = \frac{4(3\sqrt{3} + 1)}{3\sqrt{3}},$$
  so $f_Z(z) = \frac{1}{q'(3/4)} = \frac{3\sqrt{3}}{4(3\sqrt{3} + 1)} \approx 0.2097$.
- *(b) Via $H(z^2)$:* We have $1 + z^2 = 1 + \bigl(4 - \frac{8}{\sqrt{3}} + \frac{4}{3}\bigr) = \frac{19 - 8\sqrt{3}}{3} = \frac{(4 - \sqrt{3})^2}{3}$, so $r := \sqrt{1 + z^2} = \frac{4 - \sqrt{3}}{\sqrt{3}} > 1$. (Note that this agrees with $w = p(1 - p) = \frac{3}{16}$, $r = w^{-1/2} - 1 = \frac{4}{\sqrt{3}} - 1$.) Then
  $$1 + r = \frac{4}{\sqrt{3}}, \qquad 3 + r = \frac{4 + 2\sqrt{3}}{\sqrt{3}} = \frac{(1 + \sqrt{3})^2}{\sqrt{3}},$$
  so
  $$r(1 + r)^{3/2}(3 + r)^{1/2} = \frac{4 - \sqrt{3}}{\sqrt{3}} \cdot \frac{8}{3^{3/4}} \cdot \frac{1 + \sqrt{3}}{3^{1/4}} = \frac{8(4 - \sqrt{3})(1 + \sqrt{3})}{3\sqrt{3}} = \frac{8(3\sqrt{3} + 1)}{3\sqrt{3}}.$$
  Dividing $2$ by this denominator gives $H(z^2) = \frac{3\sqrt{3}}{4(3\sqrt{3} + 1)}$, matching part (a) identically.

**2.** Since $q(1 - p) = -q(p)$ and $q(p) > 0$ on $(\frac{1}{2}, 1)$,
$$\mathbb{E}[|Z|] = \int_0^1 |q(p)|\,dp = 2\int_{1/2}^1 \bigl((1 - p)^{-1/2} - p^{-1/2}\bigr)\,dp = 2\Bigl[-2\sqrt{1 - p} - 2\sqrt{p}\Bigr]_{1/2}^1 = 2\bigl(-2 - (-2\sqrt{2})\bigr) = 4(\sqrt{2} - 1).$$
As $|z| \to \infty$, $r = \sqrt{1 + z^2} \sim |z|$, so $1 + r \sim |z|$ and $3 + r \sim |z|$, giving
$$f_Z(z) = H(z^2) = \frac{2}{r (1 + r)^{3/2}(3 + r)^{1/2}} \sim \frac{2}{|z|^3} \qquad (|z| \to \infty).$$
Integrating the right tail yields $\Pr(Z > z) = \int_z^\infty f_Z(t)\,dt \sim \int_z^\infty 2t^{-3}\,dt = z^{-2}$, matching the Fréchet/Pareto tail index $\alpha = 2$ (and directly confirming $1 - p \sim z^{-2}$ from $z = (1-p)^{-1/2} - p^{-1/2} \sim (1-p)^{-1/2}$ as $p \to 1^-$). Because $|z| f_Z(z) \sim 2 |z|^{-2}$ is integrable at infinity while $z^2 f_Z(z) \sim 2 |z|^{-1}$ is not, $\mathbb{E}[|Z|] < \infty$ whereas $\mathbb{E}[Z^2] = +\infty$.

**3.** Write $H(u) = G(\psi(u))$ where
$$G(r) := 2 r^{-1} (1 + r)^{-3/2} (3 + r)^{-1/2}, \qquad \psi(u) := (1 + u)^{1/2}.$$
For any $a \ge 0$ and $\beta > 0$, $(a + r)^{-\beta}$ is completely monotone on $(0, \infty)$ because its $n$-th derivative has sign $(-1)^n$ with positive magnitude $\beta(\beta + 1)\cdots(\beta + n - 1)(a + r)^{-\beta - n}$. By the product closure rule, $G$ is completely monotone on $(0, \infty)$. Meanwhile, $\psi(u) > 0$ on $(0, \infty)$ and $\psi'(u) = \frac{1}{2}(1 + u)^{-1/2}$ is completely monotone on $(0, \infty)$. By the composition closure rule, $H = G \circ \psi$ is completely monotone on $(0, \infty)$.

By Bernstein's theorem and the substitution $v = (2\lambda)^{-1}$, $f_Z(z) = \int_{(0,\infty)} (2\pi v)^{-1/2} e^{-z^2/(2v)}\,\rho(dv)$ for a probability measure $\rho$ on $(0, \infty)$, so Fubini's theorem gives $\varphi_Z(t) = \int_{(0,\infty)} e^{-t^2 v/2}\,\rho(dv) = \mathcal{L}_V(t^2/2)$. Because the integrand $e^{-t^2 v/2}$ is strictly positive everywhere and $\rho((0, \infty)) = 1$, $\varphi_Z(t) > 0$ for every $t \in \mathbb{R}$. If $\widetilde{D}$ is any symmetric Borel probability measure with $\widetilde{Y} - \widetilde{X} \stackrel{d}{=} Z$, then $\varphi_{\widetilde{D}}$ is real-valued, continuous, satisfies $\varphi_{\widetilde{D}}(0) = 1$, and satisfies $\varphi_{\widetilde{D}}(t)^2 = \varphi_Z(t) > 0$ for all $t \in \mathbb{R}$. Hence $\varphi_{\widetilde{D}}(t)$ cannot change sign and must equal $+\sqrt{\varphi_Z(t)}$ identically; by Lévy's uniqueness theorem, $\widetilde{D}$ is unique.

**4.** Suppose for contradiction that $\psi(s) = \sqrt{\frac{1}{2}} e^{-s/2} (1 + e^{-as})^{1/2} = \int_{[0,\infty)} e^{-sv}\,\nu(dv)$ for a nonnegative Borel measure $\nu$ on $[0, \infty)$. Expanding $(1 + e^{-as})^{1/2}$ via the binomial series for all $s > 0$ (where $0 < e^{-as} < 1$) gives
$$\psi(s) = \frac{1}{\sqrt{2}}\sum_{k=0}^\infty \binom{1/2}{k} e^{-(1/2 + k a)s} = \frac{1}{\sqrt{2}}\!\left(e^{-s/2} + \frac{1}{2} e^{-(1/2 + a)s} - \frac{1}{8} e^{-(1/2 + 2a)s} + \cdots\right).$$
Comparing with the finite signed atomic measure $\sigma := \frac{1}{\sqrt{2}}\sum_{k=0}^\infty \binom{1/2}{k}\,\delta_{1/2 + ka}$ (whose total variation is $\frac{1}{\sqrt{2}}\sum_{k=0}^\infty \bigl|\binom{1/2}{k}\bigr| < \infty$ because $\binom{1/2}{k} = O(k^{-3/2})$), both $\nu$ and $\sigma$ have the exact same Laplace transform on $(0, \infty)$. By uniqueness of Laplace transforms of finite signed Borel measures on $[0, \infty)$, $\nu = \sigma$. But $\sigma(\{1/2 + 2a\}) = -\frac{1}{8\sqrt{2}} < 0$, contradicting that $\nu$ is a nonnegative measure. Thus $V$ has no i.i.d. convolution square root $V_1 + V_2 \stackrel{d}{=} V$ on $[0, \infty)$.

**5.**
- *(a)* Write $\frac{s}{y^2 + 2s} = \frac{1}{2} - \frac{y^2}{2(y^2 + 2s)}$. Differentiating $k \ge 1$ times with respect to $s$ gives
  $$\frac{\partial^k}{\partial s^k}\!\left(\frac{s}{y^2 + 2s}\right) = (-1)^{k-1} k!\, 2^{k-1}\frac{y^2}{(y^2 + 2s)^{k+1}}.$$
  On any half-line $[s_0, \infty)$ with $s_0 > 0$, $\frac{y^2}{(y^2 + 2s)^{k+1}}\cdot\frac{\theta(y)}{y} \le \frac{C y^2}{(y^2 + 2s_0)^{k+1}} \le \frac{C}{(2s_0)^{k-1}(y^2 + 2s_0)} \in L^1(0, \infty)$, justifying differentiation under the integral sign and giving
  $$(-1)^{k-1} h^{(k)}(s) = \frac{2^{k+1} k!}{\pi}\int_0^\infty \frac{y\,\theta(y)}{(y^2 + 2s)^{k+1}}\,dy > 0 \qquad (k \ge 1,\; s > 0).$$
  Hence $(-1)^n (h')^{(n)}(s) = (-1)^n h^{(n+1)}(s) > 0$ for all $n \ge 0$, i.e., $h'$ is completely monotone on $(0, \infty)$.
- *(b)* For any $\alpha > 0$, $\alpha h > 0$ on $(0, \infty)$ has completely monotone derivative $\alpha h'$, and $G(x) := e^{-x}$ is completely monotone on $(0, \infty)$. By the composition closure rule of Lemma 2(1), $\psi_\alpha = G \circ (\alpha h) = e^{-\alpha h}$ is completely monotone on $(0, \infty)$.
- *(c)* For $X = \sqrt{V_1}\,N_1$ with $N_1 \sim \mathcal{N}(0, 1)$ independent of $V_1 \sim \nu$, we have $\mathbb{E}[|N_1|] = \sqrt{2/\pi}$, so Tonelli's theorem gives $\mathbb{E}[|X|] = \sqrt{2/\pi}\,\mathbb{E}[\sqrt{V_1}]$. Since $V_1, V_2 > 0$ a.s. and $V_1 + V_2 \stackrel{d}{=} V$, we have $\sqrt{V_1} \le \sqrt{V_1 + V_2}$ pointwise, hence
  $$\mathbb{E}[|X|] = \sqrt{\frac{2}{\pi}}\,\mathbb{E}\bigl[\sqrt{V_1}\bigr] \le \sqrt{\frac{2}{\pi}}\,\mathbb{E}\bigl[\sqrt{V_1 + V_2}\bigr] = \sqrt{\frac{2}{\pi}}\,\mathbb{E}\bigl[\sqrt{V}\bigr] = \mathbb{E}[|Z|] = 4(\sqrt{2} - 1).$$
