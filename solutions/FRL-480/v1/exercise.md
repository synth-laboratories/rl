# What remains when only the minibatch grows in fixed-step linear TD?

Consider an admissible 2-state on-policy linear TD model on $\mathcal{S} = \{0, 1\}$ with symmetric transition matrix
$$
P = \begin{pmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{pmatrix},
$$
unique stationary distribution $\pi = (1/2, 1/2)$, discount $\gamma = 1/2$, scalar feature $\phi(0) = \phi(1) = 1 \in \mathbb{R}^1$, and deterministic rewards $R(0, s') = +1$ and $R(1, s') = -1$. Run unprojected constant-step linear TD with FIFO buffer size $B \ge 1$, minibatch size $L \ge 1$ drawn uniformly with replacement, and fixed step size $\alpha = 1/5$.

---

## Falsifiable prediction

In fixed-step linear TD with FIFO experience replay:
- **Growing only the minibatch size $L$ while holding $B$ fixed** removes sampling variance inside the buffer but **cannot** drive the long-run RMS error to zero; the error plateaus at a strictly positive floor determined by the empirical bias of the finite rolling buffer ($\Theta(B^{-1/2})$ for $B \gg 1/(\alpha(1-\gamma))$).
- **Growing only the buffer size $B$ while holding $L$ fixed** removes the buffer floor but **cannot** drive the long-run RMS error to zero; the error plateaus at a strictly positive minibatch-variance floor ($\Theta(\sqrt{\alpha} L^{-1/2})$).
- **Growing both $B$ and $L$ together at fixed $\alpha \in (0, \alpha_0]$** drives the long-run RMS error to zero at the parametric rate $\Theta(B^{-1/2} + L^{-1/2})$: quadrupling $(B, L)$ in the asymptotic regime cuts the RMS error in half.

---

## Common mistakes

1. **Augmented-chain mixing-time trap:** Modeling the FIFO buffer $\mathcal{B}_k = (Z_{k+1}, \dots, Z_{k+B})$ as an augmented Markov chain and applying black-box Markovian linear stochastic approximation theorems (e.g., Srikant–Ying or Huo–Chen–Xie) gives an augmented mixing time $\tau_{\mathrm{aug}} = \Theta(B)$. Because those theorems require $\alpha \tau_{\mathrm{aug}} \ll 1$, that approach forces $\alpha = O(1/B) \to 0$ and fails to prove the fixed-$\alpha$ statement in FRL-480.
2. **Single-transition contraction fallacy:** Assuming every individual transition matrix $A(s, s') = \phi(s)(\gamma \phi(s') - \phi(s))^\top$ is negative semidefinite. With linear features, a single transition from a small-norm feature state to a large-norm feature state can have a **positive** eigenvalue (see Question 5 below). Contraction holds only after **telescoping** across consecutive transitions in the FIFO buffer.
3. **Confusing minibatch variance with total error:** Assuming that taking $L = B$ (or $L \to \infty$, i.e., exact full-buffer updates) eliminates constant-step error at fixed $B$. Full-buffer updates still track the fluctuating empirical buffer average $\bar{\xi}_k$, leaving a persistent $\Theta(B^{-1/2})$ RMS error.

---

## Questions

1. **Model check and recursion.** Verify that the 2-state model above satisfies every hypothesis of FRL-480 v1. Find the unique TD fixed point $\theta_*$, the TD noise $\xi(s, s')$, and the exact scalar recursion for $\theta_{k+1}$ in terms of $\lambda := 1 - \alpha(1-\gamma)$, the buffer mean $\bar{\xi}_k := \frac{1}{B}\sum_{t=k+1}^{k+B} X_t$ (where $X_t := \xi(S_t, S_{t+1}) \in \{-1, +1\}$), and the sampling error $\eta_k := \hat{\xi}_k - \bar{\xi}_k$.
2. **Exact variance decomposition.** Using conditioning on the Markov trajectory $\mathcal{Z} = (S_t)_{t \ge 0}$, prove that the stationary mean squared error $\lim_{k \to \infty} \mathbb{E}[(\theta_k - \theta_*)^2]$ splits into two strictly additive terms $E_{\mathrm{buf}}(\alpha, B) + E_{\mathrm{batch}}(\alpha, B, L)$ with zero cross term.
3. **Exact rational evaluation at small $(B, L)$.** Using $\mathbb{E}[X_u X_v] = (1/2)^{|u-v|}$ and $\alpha = 1/5$ ($\lambda = 9/10$), compute the exact rational values of $E_{\mathrm{buf}}$ and $E_{\mathrm{batch}}$ for $(B, L) = (1, 1)$, $(2, 2)$, $(2, \infty)$, $(4, 4)$, and $(4, \infty)$. What fraction of the MSE at $(B, L) = (4, 4)$ remains even if $L \to \infty$?
4. **Tightness of the $B^{-1/2} + L^{-1/2}$ exponents.** Show that for fixed $\alpha = 1/5$:
   - As $B \to \infty$, $B \cdot E_{\mathrm{buf}}(\alpha, B) \to 12$ (independent of $\alpha$!) while $E_{\mathrm{batch}}(\alpha, B, L) \to \frac{4}{19 L}$.
   - Compare the exact stationary RMS at $(B, L) \in \{(4, 64), (256, 4), (256, 256), (1024, 1024)\}$ and explain why this proves the $B^{-1/2} + L^{-1/2}$ rate in `checkedStrongRateFRL480` cannot be improved in either exponent.
5. **Why FIFO telescoping matters for non-constant features.** Now change the features on the same 2-state chain to $\phi(0) = 1/10$, $\phi(1) = 1$, and set $\gamma = 9/10$. Compute the single-transition scalar $A(0, 1) = \phi(0)(\gamma \phi(1) - \phi(0))$. Why can an unprojected learner nevertheless not accumulate $O(\alpha)$ expansion over a buffer of $B$ consecutive transitions?

---

## Worked answers

**1.** The matrix $P$ has strictly positive entries ($1/4, 3/4 > 0$), so the chain is irreducible and aperiodic with unique stationary law $\pi = (1/2, 1/2)$. We have $|\phi(s)| = 1 \le 1$, $\Sigma = \mathbb{E}_\pi[\phi(S)^2] = 1 > 0$ ($\lambda_0 = 1$), $\gamma = 1/2 \in (0, 1)$, and bounded deterministic $R$. Since $\phi \equiv 1$,
$$
A(s, s') = \gamma - 1 = -\frac{1}{2}, \qquad \bar{A} = -\frac{1}{2}, \qquad \bar{b} = \frac{1}{2}(+1) + \frac{1}{2}(-1) = 0,
$$
so the unique fixed point is $\theta_* = 0$ and $\xi(s, s') = R(s, s') \in \{+1, -1\}$. Every transition has the same $A(s, s') = -(1-\gamma)$, so for every $B, L \ge 1$,
$$
\theta_{k+1} = \bigl(1 - \alpha(1-\gamma)\bigr)\theta_k + \alpha \hat{\xi}_k = \lambda \theta_k + \alpha \bar{\xi}_k + \alpha \eta_k,
$$
with $\lambda = 1 - \frac{1}{5}\cdot\frac{1}{2} = \frac{9}{10}$.

**2.** Conditional on the entire trajectory $\mathcal{Z}$, the minibatch noise terms $\eta_k = \hat{\xi}_k - \bar{\xi}_k$ are mutually independent across $k$, zero-mean ($\mathbb{E}[\eta_k \mid \mathcal{Z}] = 0$), and have conditional variance
$$
\mathbb{E}[\eta_k^2 \mid \mathcal{Z}] = \frac{1}{L}\left(\frac{1}{B}\sum_{t=k+1}^{k+B} X_t^2 - \bar{\xi}_k^2\right) = \frac{1 - \bar{\xi}_k^2}{L}
$$
since $X_t^2 = 1$ identically. Hence $\mathbb{E}[\eta_u \eta_v] = 0$ for $u \ne v$, $\mathbb{E}[\bar{\xi}_u \eta_v] = 0$ for all $u, v$, and $\mathbb{E}[\eta_k^2] = (1 - c_0(B))/L$ where $c_h(B) := \mathbb{E}[\bar{\xi}_0 \bar{\xi}_h]$. Unrolling $\theta_k = \lambda^k \theta_0 + \alpha \sum_{m=0}^{k-1} \lambda^{k-1-m}(\bar{\xi}_m + \eta_m)$ and taking $k \to \infty$ (as $|\lambda| < 1$) gives
$$
\lim_{k\to\infty}\mathbb{E}[\theta_k^2] = E_{\mathrm{buf}}(\alpha, B) + E_{\mathrm{batch}}(\alpha, B, L),
$$
where
$$
E_{\mathrm{buf}}(\alpha, B) = \frac{\alpha^2}{1 - \lambda^2}\left(c_0(B) + 2\sum_{h=1}^\infty \lambda^h c_h(B)\right), \qquad
E_{\mathrm{batch}}(\alpha, B, L) = \frac{\alpha^2}{1 - \lambda^2}\cdot\frac{1 - c_0(B)}{L}.
$$

**3.** Note that $\frac{\alpha^2}{1-\lambda^2} = \frac{1/25}{19/100} = \frac{4}{19}$ and $r := 1 - 2p = \frac{1}{2}$, so $\mathbb{E}[X_u X_v] = (1/2)^{|u-v|}$.
- **$B = 1$:** $c_h(1) = r^h = 2^{-h}$ and $1 - c_0(1) = 0$. Thus $E_{\mathrm{batch}}(1, L) = 0$ and
  $$
  E_{\mathrm{buf}}(1) = \frac{4}{19}\cdot\frac{1 + \lambda r}{1 - \lambda r} = \frac{4}{19}\cdot\frac{1 + 9/20}{1 - 9/20} = \frac{4}{19}\cdot\frac{29}{11} = \frac{116}{209} \approx 0.555024.
  $$
- **$B = 2$:** $c_0(2) = \frac{1}{4}(1 + 1 + 2\cdot\frac{1}{2}) = \frac{3}{4}$, and for every $h \ge 1$, $c_h(2) = \frac{9}{16}(1/2)^{h-1}$. Hence
  $$
  E_{\mathrm{buf}}(2) = \frac{4}{19}\left(\frac{3}{4} + \frac{9}{8}\cdot\frac{9/10}{1 - 9/20}\right) = \frac{4}{19}\cdot\frac{57}{22} = \frac{6}{11} \approx 0.545455,
  $$
  while $E_{\mathrm{batch}}(2, L) = \frac{4}{19}\cdot\frac{1/4}{L} = \frac{1}{19 L}$. At $(B, L) = (2, 2)$, total MSE is $\frac{6}{11} + \frac{1}{38} = \frac{239}{418} \approx 0.571770$; at $(2, \infty)$, it stays at $\frac{6}{11} \approx 0.545455$.
- **$B = 4$:** Evaluating $c_0(4) = \frac{33}{64}$ and summing the exact finite-plus-geometric series yields
  $$
  E_{\mathrm{buf}}(4) = \frac{1149}{2200} \approx 0.522273, \qquad
  E_{\mathrm{batch}}(4, 4) = \frac{4}{19}\cdot\frac{31/64}{4} = \frac{31}{1216} \approx 0.025493,
  $$
  with total MSE $\frac{183173}{334400} \approx 0.547766$ ($\mathrm{RMS} \approx 0.74011$). Sending $L \to \infty$ reduces RMS only from $0.74011$ to $\sqrt{1149/2200} \approx 0.72268$: **$95.3\%$ of the MSE at $(4, 4)$ is buffer error that larger minibatches cannot touch**.

**4.** For any fixed lag $h \ge 0$, as $B \to \infty$,
$$
B \cdot c_h(B) = \frac{1}{B}\sum_{i=1}^B \sum_{j=1}^B r^{|h+j-i|} \longrightarrow \sum_{d=-\infty}^{\infty} r^{|d|} = \frac{1 + r}{1 - r} = 3,
$$
and $B \cdot c_h(B) \le 3$ uniformly in $h, B$. By dominated convergence,
$$
B \cdot E_{\mathrm{buf}}(\alpha, B) \longrightarrow \frac{3\alpha^2}{1 - \lambda^2}\left(1 + 2\sum_{h=1}^\infty \lambda^h\right)
= \frac{3\alpha^2}{1 - \lambda^2}\cdot\frac{1 + \lambda}{1 - \lambda}
= \frac{3\alpha^2}{(1 - \lambda)^2}
= \frac{3}{(1 - \gamma)^2} = 12,
$$
where $\alpha$ cancels identically. Meanwhile $c_0(B) \to 0$, so $E_{\mathrm{batch}}(\alpha, B, L) \to \frac{\alpha^2}{(1-\lambda^2)L} = \frac{4}{19 L}$. Exact numerical values:
- $(B, L) = (4, 64)$: $\mathrm{RMS} = 0.72379$ (near the $B=4$ floor $0.72268$).
- $(B, L) = (256, 4)$: $\mathrm{RMS} = 0.31165$ (approaching the $L=4$ floor $\sqrt{1/19} \approx 0.22942$).
- $(B, L) = (256, 256)$: $\mathrm{RMS} = 0.21429$ (asymptotic $\sqrt{12/256 + 4/(19\cdot 256)} = 0.21840$).
- $(B, L) = (1024, 1024)$: $\mathrm{RMS} = 0.10869$ (asymptotic $0.10920$; nearly exact halving for $4\times$ larger $(B, L)$).

Because the stationary RMS satisfies $\mathrm{RMS} \sim \sqrt{12/B + 4/(19 L)}$, any universal upper bound of the form $C(B^{-p} + L^{-r})$ must satisfy $p \le 1/2$ and $r \le 1/2$. Thus the $B^{-1/2} + L^{-1/2}$ rate in [`manuscript.md`](manuscript.md) and `checkedStrongRateFRL480` is tight in both exponents.

**5.** On the transition $0 \to 1$,
$$
A(0, 1) = \phi(0)\bigl(\gamma \phi(1) - \phi(0)\bigr) = \frac{1}{10}\left(\frac{9}{10} - \frac{1}{10}\right) = +\frac{8}{100} = +0.08 > 0.
$$
An update using only $(0, 1)$ expands the error by $1 + 0.08\alpha$. However, in a FIFO buffer of $B$ *consecutive* transitions $(S_1, S_2), \dots, (S_B, S_{B+1})$, every upward jump $0 \to 1$ must be followed immediately by a transition starting at state $1$ (where $\phi(1) = 1$ supplies strong negative drift $A(1, 0) = -0.91$, $A(1, 1) = -0.10$), except possibly at the final boundary $S_{B+1}$. Formally, by Lemma 2 of [`manuscript.md`](manuscript.md), for every trajectory and every $v \in \mathbb{R}$,
$$
v \bar{A}_k v \le -(1-\gamma)\hat{\Sigma}_k v^2 + \frac{\gamma}{2B}v^2 \le \frac{0.45}{B} v^2,
$$
so the net buffer expansion can never exceed $O(\alpha/B)$ regardless of how atypical the trajectory is.
