# Can independent symmetric noise reproduce two-arm Tsallis exploration?

**Yes.** There exists a **unique** symmetric Borel probability distribution $D$ on $\mathbb{R}$ such that, for independent $X, Y \sim D$, the two-arm Follow-the-Perturbed-Leader (FTPL) rule $\mathbf{1}\{s_1 + X \ge s_2 + Y\}$ reproduces the exact arm-1 choice probability of Follow-the-Regularized-Leader (FTRL) with the half-Tsallis entropy regularizer $2(\sqrt{p} + \sqrt{1 - p})$ for every pair of reward scores $(s_1, s_2) \in \mathbb{R}^2$. Equivalently,
$$\Pr\bigl(Y - X \le (1 - p)^{-1/2} - p^{-1/2}\bigr) = p \qquad \text{for all } p \in (0, 1).$$

This unique distribution $D$ satisfies every regularity condition of FRL-344—and substantially more:

1. **Fixed in advance and symmetric:** $D$ depends only on the universal half-Tsallis regularizer (never on $(s_1, s_2)$) and satisfies $-X \stackrel{d}{=} X$.
2. **Smooth, bounded, and strictly positive density:** $D$ is absolutely continuous with respect to Lebesgue measure with an even $C^\infty$ density $f_D$ satisfying $0 < f_D(x) \le f_D(0)$ for all $x \in \mathbb{R}$. In particular, $D$ is fully supported on $\mathbb{R}$ and score ties have probability zero.
3. **Finite first absolute moment:** $\mathbb{E}_{X \sim D}[|X|] \le 4(\sqrt{2} - 1) \approx 1.6569 < \infty$.
4. **Infinitely divisible normal variance mixture:** Both $D$ and the difference law $Z = Y - X$ are infinitely divisible normal variance mixtures, $Z \stackrel{d}{=} \sqrt{V}\,N$ and $X \stackrel{d}{=} \sqrt{V_1}\,N_1$, where $V$ and $V_1$ are strictly positive infinitely divisible mixing variables satisfying $V_1 + V_2 \stackrel{d}{=} V$ for i.i.d. copies $V_1, V_2$.

This resolves Conjecture 5.2 of Lee, Honda, Ito, and Oh (NeurIPS 2025, `arXiv:2508.18604`), settling the two-arm exact-realization question originally raised in Kim and Tewari (NeurIPS 2019).

## How the proof works

Because $Y - X$ must follow the uniquely determined law $Z$ with quantile function $q(p) = (1 - p)^{-1/2} - p^{-1/2}$, an i.i.d. symmetric realization $X, Y \sim D$ exists if and only if the characteristic function $\varphi_Z(t) = \mathbb{E}[e^{itZ}]$ is nonnegative and its positive square root $\sqrt{\varphi_Z(t)}$ is itself a valid characteristic function. Proving positive-definiteness of $\sqrt{\varphi_Z}$ directly by numerical Fourier inversion is impossible; instead, we prove the stronger structural theorem that $Z$ is a normal variance mixture whose mixing Laplace exponent is a **Complete Bernstein Function**:

1. **Closed-form algebraic density and normal variance mixture (Lemmas 1–2).** Using the symmetric invariant $w = p(1 - p)$, inverting $q(p) = z$ eliminates $p$ cleanly and yields the exact Lebesgue density
   $$f_Z(z) = H(z^2), \qquad H(u) := \frac{2}{\sqrt{1 + u}\,\bigl(1 + \sqrt{1 + u}\bigr)^{3/2}\,\bigl(3 + \sqrt{1 + u}\bigr)^{1/2}} \quad (u \ge 0).$$
   Because $H$ is the composition of a product of completely monotone powers with the Bernstein function $u \mapsto \sqrt{1 + u}$, $H$ is completely monotone on $(0, \infty)$. By Bernstein's theorem, $Z \stackrel{d}{=} \sqrt{V}\,N$ for a unique positive random variable $V > 0$, so
   $$\varphi_Z(t) = \mathcal{L}_V(t^2/2) = \mathbb{E}\bigl[e^{-t^2 V / 2}\bigr] > 0 \qquad (t \in \mathbb{R}).$$
   In particular, $D$ is uniquely determined if it exists, since $\varphi_D(t)$ must equal $+\sqrt{\varphi_Z(t)} = \sqrt{\mathcal{L}_V(t^2/2)}$.

2. **Branch-cut collapse and imaginary-axis Laplace transform (Lemmas 3–4).** Deforming the Fourier integral $\varphi_Z(t) = \int_{-\infty}^\infty e^{itz} H(z^2)\,dz$ around the upper branch cut $[i, i\infty)$ gives $\varphi_Z(t) = \int_0^\infty e^{-t(1+s)} B(s)\,ds$. The algebraic uniformization $v = (1 + s) + \sqrt{(1 + s)^2 + 8}$ collapses the discontinuity $B(s)$ and its antiderivative $P(s) = \int_s^\infty B(\sigma)\,d\sigma$ to single-radical rational functions:
   $$P(s) = 1 - \frac{v^3 \sqrt{v^2 - 16}}{(v^2 - 8)^2}, \qquad B(s) = \frac{32 v^4 (24 - v^2)}{\sqrt{v^2 - 16}\,(v^2 - 8)^3 (v^2 + 8)}.$$
   Rotating the $s$-contour through the fourth quadrant gives both a uniform large-$|t|$ asymptotic $\varphi_Z(t) = \sqrt{\frac{8\pi}{3t}}\,e^{-t}(1 + O(|t|^{-1}))$ on the closed right half-plane $\overline{\mathbb{H}_R} = \{\operatorname{Re} t \ge 0\}$ and a non-oscillatory real-exponential representation on the positive imaginary axis:
   $$\Psi(y) := e^{iy}\varphi_Z(iy) = \int_0^\infty e^{-y\tau} W(\tau)\,d\tau \qquad (y \ge 0), \qquad W(\tau) := -i B(-i\tau).$$

3. **Zero-freeness and Complete Bernstein structure via exact integer Bernstein certificates (Lemmas 5–7).** Along $z = 1 - i\tau$, rationalizing via $u \in (1, 3)$ reduces the sign changes of $\operatorname{Re} W$, $\operatorname{Im} \Phi$, and $k = \operatorname{Re} W + \operatorname{Im}\Phi$ to three integer polynomials $Q_{16}, P_{10}, P_{28}$. Five single-interval positive-coefficient integer Bernstein basis expansions (verified in exact integer arithmetic with zero floating-point approximation) together with exact rational sign checks at $u = \frac{11}{4}$ and $u = \frac{59}{20}$ prove that for all $y > 0$,
   $$\operatorname{Re}\Psi(y) > 0 \qquad \text{and} \qquad y\operatorname{Re}\Psi(y) - \operatorname{Im}\Psi(y) > 0.$$
   Hence $\varphi_Z(iy) \neq 0$ and the phase $\theta(y) := -\arg\varphi_Z(iy)$ satisfies $\theta(y) > 0$ and $|\theta(y) - y| < \frac{\pi}{2}$. The Argument Principle on an indented quarter-disk rules out zeros of $\varphi_Z$ anywhere in $\overline{\mathbb{H}_R}$, and Cauchy's integral formula on a keyhole contour yields the explicit Complete Bernstein representation
   $$h(s) := -\log\mathcal{L}_V(s) = \frac{4}{\pi}\int_0^\infty \frac{s}{y^2 + 2s}\cdot\frac{\theta(y)}{y}\,dy \qquad (s > 0).$$
   Differentiating under the integral sign shows that $h'$ is completely monotone, so $\psi(s) := e^{-h(s)/2} = \sqrt{\mathcal{L}_V(s)}$ is completely monotone on $(0, \infty)$ with $\psi(0^+) = 1$ and $\psi(\infty) = 0$. Applying Bernstein's theorem once more produces a probability law $\nu$ on $(0, \infty)$ with $\mathcal{L}_\nu = \psi$; the Gaussian mixture $D$ of $\nu$ has characteristic function $\psi(t^2/2) = \sqrt{\varphi_Z(t)}$ and satisfies every required property.

## Key Structural Properties of the Difference Law $Z$ and Perturbation Law $D$

| Quantity | Difference law $Z = Y - X$ | Realizing marginal law $D$ ($X, Y \stackrel{\mathrm{i.i.d.}}{\sim} D$) |
| --- | --- | --- |
| Representation | $Z \stackrel{d}{=} \sqrt{V}\,N$, $V \sim \rho$ on $(0, \infty)$ | $X \stackrel{d}{=} \sqrt{V_1}\,N_1$, $V_1 \sim \nu$ on $(0, \infty)$, $V_1 + V_2 \stackrel{d}{=} V$ |
| Characteristic function | $\varphi_Z(t) = \mathcal{L}_V(t^2/2) = \exp(-h(t^2/2))$ | $\varphi_D(t) = \sqrt{\mathcal{L}_V(t^2/2)} = \exp(-\frac{1}{2} h(t^2/2))$ |
| Regularity & support | Even $C^\infty$ density $f_Z(z) = H(z^2) > 0$, $f_Z(0) = \frac{\sqrt{2}}{4}$ | Even bounded $C^\infty$ density $f_D(x) > 0$, full support $\mathbb{R}$ |
| Tail & first moment | $f_Z(z) \sim 2|z|^{-3}$ (Fréchet index $2$), $\mathbb{E}[|Z|] = 4(\sqrt{2} - 1)$ | Finite first absolute moment $\mathbb{E}[|X|] \le 4(\sqrt{2} - 1)$ |
| Infinite divisibility | Infinitely divisible ($h$ is Complete Bernstein) | Infinitely divisible ($\frac{1}{2}h$ is Complete Bernstein) |

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
