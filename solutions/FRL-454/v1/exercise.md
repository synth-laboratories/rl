# Why two bases of the same subspace flow in opposite directions

Consider the three-state Markov chain with transition matrix
$$
P = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 19/20 & 1/20 \\ 0 & 0 & 1 \end{pmatrix},
\qquad
\gamma = \frac{4}{5},
\qquad
\Xi = \frac{1}{3} I_3,
\qquad
G = I_3,
\qquad
L = I_3 - \gamma P = \begin{pmatrix} 1 & -4/5 & 0 \\ 0 & 6/25 & -1/25 \\ 0 & 0 & 1/5 \end{pmatrix}.
$$
The chain has distinct real eigenvalues $\lambda_1 = 1 > \lambda_2 = 19/20 > \lambda_3 = 0$ with right eigenvectors $v_1 = (1, 1, 1)^T$, $v_2 = (20, 19, 0)^T$, and $v_3 = (1, 0, 0)^T$. A $2$-dimensional feature matrix $\Phi(t) \in \mathbb{R}^{3 \times 2}$ evolves under the exact least-squares TD ODE
$$
\frac{d\Phi}{dt} = -2\Xi\big(L\Phi W(\Phi) - I_3\big)W(\Phi)^T,
\qquad
W(\Phi) = (\Phi^T \Xi L \Phi)^{-1} \Phi^T \Xi.
$$
The leading $2$-dimensional eigenspace is $U = \operatorname{span}(v_1, v_2)$, and the competing non-leading invariant subspace is $V = \operatorname{span}(v_2, v_3) = \operatorname{span}(e_1, e_2)$.

---

## A falsifiable prediction on initialization and discount

Take a single initial $2$-dimensional subspace $E_0 \subset \mathbb{R}^3$ obtained by tilting $V$ by $\theta = 0.01$ radians, spanned by the orthonormal frame
$$
Q_0 := \begin{pmatrix} \cos(0.01) & 0 \\ 0 & 1 \\ -\sin(0.01) & 0 \end{pmatrix},
\qquad
\|\Pi_{E_0} - \Pi_V\|_{\mathrm{op}} = \sin(0.01) \approx 0.0100.
$$
Run the exact same ODE from three experimental conditions:

1. **Orthonormal initialization at $\gamma = 4/5$:** Start at $\Phi(0) = Q_0$ (Gram matrix $M_0 = I_2$). The trajectory is trapped by the attracting spiral at $V$: $\|\Pi_{\operatorname{col}(\Phi(t))} - \Pi_V\|_{\mathrm{op}} \to 0$ exponentially, and $\|\Pi_{\operatorname{col}(\Phi(t))} - \Pi_U\|_{\mathrm{op}} \to \sqrt{761/762} \approx 0.9993$.
2. **Eigenvector-aligned initialization of the *exact same subspace $E_0$* at $\gamma = 4/5$:** Start at $\Phi(0) = Q_0 B_{\mathrm{eig}}$, where $B_{\mathrm{eig}} = \begin{pmatrix} 1 & 1 \\ 0 & 19/20 \end{pmatrix}$ maps $[e_1, e_2]$ to $[v_3, v_2 / 20]$. Although $\operatorname{col}(\Phi(0)) = E_0$ is unchanged, the altered Gram matrix flips the normal eigenvalues at $V$ from $-0.2426 \pm 0.4337\,i$ to $+1.4484, +0.1889 > 0$: the trajectory escapes $V$ and converges to the leading subspace $U$ ($\|\Pi_{\operatorname{col}(\Phi(t))} - \Pi_U\|_{\mathrm{op}} \to 0$).
3. **Lowering the discount below $\gamma_* \approx 0.5919$:** Keep the exact same orthonormal initialization $\Phi(0) = Q_0$, but lower $\gamma$ from $4/5$ to $1/2$. The normal Jacobian eigenvalues at $\Phi_* = [e_1, e_2]$ cross the imaginary axis into the right half-plane ($+0.0457 \pm 0.1344\,i$): $V$ becomes repelling and the trajectory converges to $U$.

Any standard ODE integrator (e.g., fixed-step RK4 with $\Delta t = 0.005$ integrated to $T = 120$ for cases 1–2 and $T = 300$ for case 3) reproduces all three outcomes to machine precision while conserving $\Phi(t)^T \Phi(t)$ to $< 10^{-10}$.

---

## Common mistakes

- **Treating the feature ODE as an autonomous flow on the Grassmannian $\operatorname{Gr}(d, n)$.** Because the LSTD head satisfies $W(\Phi R) = R^{-1} W(\Phi)$ for every invertible $R \in GL(d)$, the TD projection residual $L \Phi W(\Phi) - I_n$ depends only on $\operatorname{col}(\Phi)$. It is tempting to conclude that the subspace dynamics depend only on $\operatorname{col}(\Phi)$, so Theorem 1 of Le Lan et al. (2023) — linear instability at eigenvector bases $[v_{i_1}, \dots, v_{i_d}]$ — would rule out convergence to any non-leading invariant subspace. That conclusion fails because right-multiplying by $W(\Phi)^T$ transforms as $R^{-T}$ rather than $R$, breaking $GL(d)$ symmetry down to $O(d)$. The normal Jacobian at $\Phi = \begin{pmatrix} B \\ 0 \end{pmatrix}$ is $J(B) = \frac{2}{3}(B B^T)^{-1} A_V^T$, which depends explicitly on the feature outer product $B B^T$ and therefore on the initial basis.
- **Treating LSTD preconditioning as a harmless speed rescaling.** In rank $d = 1$ (or when $P = P^T$ so $L_{11}$ is normal), multiplying by $(Q^T L Q)^{-1}(Q^T L Q)^{-T}$ preserves the repelling sign of every non-leading invariant subspace, just like the standard Oja flow. For $d \ge 2$ and non-normal $P$, the inverse of the upper-triangular Schur block $L_{11}$ introduces a negative off-diagonal term $-\mu_1 \alpha^2 / (\mu_2^2 \mu_3^2)$ into $\operatorname{tr}(A_V^T)$ that can flip both normal eigenvalues into the left half-plane while keeping $\det(A_V^T) > 0$.

---

## Questions

1. Verify Assumption 1 for $(P, \gamma = 4/5)$ by completing the square in $z^T L z$. Compute the unit normal $u_U$ of $U = \operatorname{span}(v_1, v_2)$ and the exact Euclidean operator-norm distance $\|\Pi_V - \Pi_U\|_{\mathrm{op}}$.
2. Show that $\Phi(t)^T \dot{\Phi}(t) = 0$ along every full-column-rank solution of the ODE, and explain why this rules out both finite-time blow-up and rank collapse for all $t \ge 0$.
3. On the subspace $V = \operatorname{span}(e_1, e_2)$, the top-left $2 \times 2$ block of $L$ is $L_{11} = \begin{pmatrix} 1 & -4/5 \\ 0 & 6/25 \end{pmatrix}$ and $\mu_1 = 1/5$. Compute $A_V^T = L_{11}^{-1}(I_2 - \mu_1 L_{11}^{-T})$ exactly, and then evaluate the normal Jacobian $J(B) = \frac{2}{3}(B B^T)^{-1} A_V^T$ (together with its trace, determinant, and stability type) at both $B = I_2$ (orthonormal basis $[e_1, e_2]$) and $B = B_{\mathrm{eig}} = \begin{pmatrix} 1 & 1 \\ 0 & 19/20 \end{pmatrix}$ (eigenvector basis $[v_3, v_2/20]$).
4. Keep $P$ fixed and let $\gamma \in (0, 1)$ vary. Express $\operatorname{tr}(J_{\mathrm{ortho}}(\gamma))$ and $\det(J_{\mathrm{ortho}}(\gamma))$ in closed form as rational functions of $\gamma$, find the exact stability transition $\gamma_*$ inside the Assumption 1 range $(0, \gamma_{\mathrm{A1}})$, and evaluate $J_{\mathrm{ortho}}$ at $\gamma = 1/2$ versus $\gamma = 4/5$.
5. Suppose we keep the exact same chain $(P, \gamma = 4/5)$ but set $d = 1$, or suppose we keep $d = 2$ but replace $P$ by a symmetric row-stochastic matrix with eigenvalues $1 > 19/20 > 0$. Can a non-leading invariant subspace still have a positive-measure basin of attraction?

---

## Worked answers

**1.** Expanding $z^T L z$ for $z = (z_1, z_2, z_3)^T$ and completing the square gives
$$
z^T L z
= z_1^2 - \frac{4}{5} z_1 z_2 + \frac{6}{25} z_2^2 - \frac{1}{25} z_2 z_3 + \frac{1}{5} z_3^2
= \left(z_1 - \frac{2}{5} z_2\right)^2 + \frac{2}{25}\left(z_2 - \frac{1}{4} z_3\right)^2 + \frac{39}{200} z_3^2.
$$
Each term is nonnegative, and their sum vanishes only when $z_3 = z_2 = z_1 = 0$, so $z^T L z > 0$ for all $z \ne 0$. If $(\Phi^T \Xi L \Phi) w = 0$ for full-column-rank $\Phi$, then $0 = \frac{1}{3}(\Phi w)^T L (\Phi w)$ forces $\Phi w = 0$ and thus $w = 0$, proving Assumption 1 globally.

A vector orthogonal to $v_1 = (1, 1, 1)^T$ and $v_2 = (20, 19, 0)^T$ is $(-19, 20, -1)^T$, whose squared Euclidean norm is $19^2 + 20^2 + 1^2 = 762$. Thus $u_U = \frac{1}{\sqrt{762}}(-19, 20, -1)^T$, while $V = \operatorname{span}(e_1, e_2)$ has unit normal $e_3 = (0, 0, 1)^T$. Since $\|\Pi_{E_1} - \Pi_{E_2}\|_{\mathrm{op}} = \sqrt{1 - (u_1^T u_2)^2}$ (see [Section 2 of the manuscript](manuscript.md#2-the-explicit-n-d--3-2-model-and-subspace-separation)),
$$
\|\Pi_V - \Pi_U\|_{\mathrm{op}} = \sqrt{1 - (u_U^T e_3)^2} = \sqrt{1 - \frac{1}{762}} = \sqrt{\frac{761}{762}} \approx 0.999344.
$$

**2.** Write $A := \Phi^T L \Phi$ and $M := \Phi^T \Phi$. Since $\Xi = \frac{1}{3} I_3$, the factors of $1/3$ cancel inside $W(\Phi) = A^{-1} \Phi^T$, so $\dot{\Phi} = \frac{2}{3}(\Phi - L\Phi A^{-1} M) A^{-T}$. Multiplying on the left by $\Phi^T$ gives
$$
\Phi^T \dot{\Phi} = \frac{2}{3}\big(\Phi^T \Phi - (\Phi^T L \Phi) A^{-1} M\big) A^{-T} = \frac{2}{3}(M - A A^{-1} M) A^{-T} = 0.
$$
Hence $\frac{d}{dt}(\Phi^T \Phi) = \dot{\Phi}^T \Phi + \Phi^T \dot{\Phi} = 0$, so $\Phi(t)^T \Phi(t) = M_0 := \Phi(0)^T \Phi(0)$ is constant. Because $\Phi(0)$ has full column rank, $M_0$ is positive definite; therefore the Gram fiber $\mathcal{M}_{M_0} = \{\Psi : \Psi^T \Psi = M_0\}$ is bounded ($\|\Psi\|_F^2 = \operatorname{tr}(M_0)$), closed (hence compact), and contained strictly inside the open full-rank set $\Omega$ (every $\Psi \in \mathcal{M}_{M_0}$ has $\operatorname{rank}(\Psi) = \operatorname{rank}(M_0) = d$). A trajectory confined to a compact subset of the smooth domain $\Omega$ exists for all $t \in \mathbb{R}$ and never loses rank.

**3.** Direct $2 \times 2$ inversion gives $L_{11}^{-1} = \begin{pmatrix} 1 & 10/3 \\ 0 & 25/6 \end{pmatrix}$ and $I_2 - \frac{1}{5} L_{11}^{-T} = \begin{pmatrix} 4/5 & 0 \\ -2/3 & 1/6 \end{pmatrix}$, whence
$$
A_V^T = L_{11}^{-1}\left(I_2 - \frac{1}{5} L_{11}^{-T}\right) = \begin{pmatrix} -64/45 & 5/9 \\ -25/9 & 25/36 \end{pmatrix}.
$$
- At the **orthonormal basis** $B = I_2$, $(B B^T)^{-1} = I_2$, so
  $$
  J_{\mathrm{ortho}} = \frac{2}{3} A_V^T = \begin{pmatrix} -128/135 & 10/27 \\ -50/27 & 25/54 \end{pmatrix},
  \qquad
  \operatorname{tr}(J_{\mathrm{ortho}}) = -\frac{131}{270} \approx -0.4852,
  \qquad
  \det(J_{\mathrm{ortho}}) = \frac{20}{81} \approx 0.2469.
  $$
  Because $\operatorname{tr} < 0 < \det$, both eigenvalues ($-0.2426 \pm 0.4337\,i$) lie in the left half-plane: **exponentially attracting**.
- At the **eigenvector basis** $B_{\mathrm{eig}} = \begin{pmatrix} 1 & 1 \\ 0 & 19/20 \end{pmatrix}$, we have $B_{\mathrm{eig}} B_{\mathrm{eig}}^T = \begin{pmatrix} 2 & 19/20 \\ 19/20 & 361/400 \end{pmatrix}$ and $(B_{\mathrm{eig}} B_{\mathrm{eig}}^T)^{-1} = \begin{pmatrix} 1 & -20/19 \\ -20/19 & 800/361 \end{pmatrix}$, giving
  $$
  J_{\mathrm{eig}} = \frac{2}{3}(B_{\mathrm{eig}} B_{\mathrm{eig}}^T)^{-1} A_V^T
  = \begin{pmatrix} 856/855 & -20/171 \\ -30272/9747 & 6200/9747 \end{pmatrix},
  \qquad
  \operatorname{tr}(J_{\mathrm{eig}}) = \frac{79792}{48735} \approx +1.6373,
  \qquad
  \det(J_{\mathrm{eig}}) = \frac{8000}{29241} \approx 0.2736.
  $$
  Both eigenvalues ($+1.4484$ and $+0.1889$) are real and strictly positive: **repelling**, in exact agreement with Theorem 1 of Le Lan et al. (2023).

**4.** For general $\gamma \in (0, 1)$, $\mu_1 = 1 - \gamma$, $\mu_2 = 1 - \frac{19}{20}\gamma$, $\mu_3 = 1$, and $\alpha = -\gamma$. Substituting into the trace and determinant formulas of [Section 8.1](manuscript.md#81-state-dependent-lstd-preconditioning-versus-oja-flow) gives
$$
\det\big(J_{\mathrm{ortho}}(\gamma)\big) = \frac{\gamma^2}{45\left(1 - \frac{19}{20}\gamma\right)^2} > 0,
\qquad
\operatorname{tr}\big(J_{\mathrm{ortho}}(\gamma)\big) = \frac{\gamma\,(761\gamma^2 - 1160\gamma + 420)}{600\left(1 - \frac{19}{20}\gamma\right)^2}.
$$
Assumption 1 holds on $0 < \gamma < \gamma_{\mathrm{A1}} \approx 0.8563$ (where $\operatorname{Sym}(L(\gamma)) \succ 0$; see [Section 9.2](manuscript.md#92-exact-discount-factor-admissibility-and-stability-threshold)). The smaller root of $761\gamma^2 - 1160\gamma + 420 = 0$ is
$$
\gamma_* = \frac{580 - \sqrt{16780}}{761} \approx 0.591935,
$$
while the larger root $\gamma_+ \approx 0.9324$ exceeds $\gamma_{\mathrm{A1}}$. Hence $\operatorname{tr}(J_{\mathrm{ortho}}(\gamma))$ switches from positive to negative at $\gamma = \gamma_*$:
- At $\gamma = 1/2 < \gamma_*$: $\operatorname{tr}(J_{\mathrm{ortho}}) = \frac{121}{1323} \approx +0.0915 > 0$, $\det(J_{\mathrm{ortho}}) = \frac{80}{3969} \approx 0.0202$, eigenvalues $+0.0457 \pm 0.1344\,i$ (**repelling**).
- At $\gamma = 4/5 > \gamma_*$: $\operatorname{tr}(J_{\mathrm{ortho}}) = -\frac{131}{270} \approx -0.4852 < 0$, $\det(J_{\mathrm{ortho}}) = \frac{20}{81} \approx 0.2469$, eigenvalues $-0.2426 \pm 0.4337\,i$ (**attracting**).

**5.** **No** in both cases.
- When $d = 1$, $v^T L v$ is a strictly positive scalar on the conserved sphere $\|v\|_2 = r_0$, so reparametrizing time by $d\tau / dt = 2 r_0^2 / \big(n (v^T L v)^2\big)$ reduces the projective flow to the linear ODE $\frac{dy}{d\tau} = -L y$, whose trajectory $y(\tau) = e^{-\tau} e^{\gamma \tau P} v(0)$ converges in direction to $v_1$ for Lebesgue-almost-every $v(0)$ ([Section 7](manuscript.md#7-minimality-of-n-d--3-2-universal-convergence-for-d--1)).
- When $P$ is symmetric ($P = P^T$), $L$ is symmetric and its restriction to any invariant subspace has zero Schur coupling ($\alpha = 0$), so $\operatorname{tr}(A_V^T) = \frac{\mu_2 - \mu_1}{\mu_2^2} + \frac{\mu_3 - \mu_1}{\mu_3^2} > 0$; in fact Tang and Munos (2023) show that a spectral trace objective increases monotonically away from equilibrium. Both $d \ge 2$ and non-normality ($P \ne P^T$) are indispensable for a non-leading attractor.
