# Worked examples for target-network and clipped Bellman dynamics

The exercises use fixed-behavior population models for the linear stability thresholds and distinguish exact fitting from Chen, Clarke and Maguluri's sampled update. See the [manuscript](manuscript.md) for the model definitions.

### Reference Definitions

For off-policy linear TD with feature matrix $\Phi$, stationary behavior weights $D \succ 0$, target transition $P_\pi$, discount $\gamma \in (0, 1)$, and ridge penalty $\eta \ge 0$:
$$C := \Phi^\top D \Phi, \qquad B := \gamma \Phi^\top D P_\pi \Phi, \qquad A_{\mathrm{TD}} := C - B, \qquad M_\eta := (C + \eta I)^{-1} B.$$
For truncated projected Q-learning with truncation level $r = (1 - \gamma)^{-1}$ and weighted $\ell_2$ projection $\mathrm{Proj}_W = \Phi C^{-1}\Phi^\top D$:
$$T_r(Q) := \bigl\lceil \mathrm{Proj}_W H(Q) \bigr\rceil_r, \qquad \lceil x \rceil_r := \min(\max(x, -r), r).$$

## Questions

1. **Pure target-network failure (Witness 1A):** On the 2-state MDP with $D = \frac{1}{2}I_2$, $P_\pi = \begin{bmatrix}0 & 1 \\ 0 & 1\end{bmatrix}$, $\Phi = (1, 2)^\top$, $\gamma = \frac{9}{10}$: compute $C$, $B$, $M_0 = B/C$, and $\eta_{\inf} = B - C$. Show that for every $\zeta > 0$, the coupled characteristic polynomial $Q_{0,\zeta}(z) = z^2 + (C + \zeta)z + \zeta(C - B)$ has a strictly positive real root.
2. **Polyak vs. hard target separation (Witness 1B):** With $d = (\frac{1}{10}, \frac{9}{10})^\top$, $P_\pi = \begin{bmatrix}0 & 1 \\ 1 & 0\end{bmatrix}$, $\Phi = (3, -1)^\top$, $\gamma = \frac{9}{10}$: compute $C$, $B$, $M_\eta = \frac{B}{C + \eta}$, and verify $\eta_{\inf}^{\mathrm{Polyak}} = 0$ while $\eta_{\inf}^{\mathrm{Hard}} = \frac{9}{10}$.
3. **Re-entrant ridge instability and Baird's imaginary-axis stability boundary (Witnesses 1C & 1D):**
   (a) Using Baird's exact eigenvalue formula $\lambda_{\mathrm{Baird}}(\eta, \gamma) = \frac{\gamma(119\eta + 26)}{(7\eta + 2)(7\eta + 13)}$ at $\gamma = \frac{99}{100}$, evaluate $\lambda_{\mathrm{Baird}}$ at $\eta = 0$, $\eta = \frac{1}{10}$, and $\eta = \frac{1}{4}$, and verify the exact unstable gap $(\eta_-, \eta_+) = (\frac{183 - \sqrt{23089}}{1400}, \frac{183 + \sqrt{23089}}{1400})$.
   (b) Solve the Routh–Hurwitz boundary $2989\zeta^2 + 399\zeta - 13000 = 0$ for Baird's $\eta = 0$ mean-ODE stability boundary $\zeta_{\mathrm{crit}}(0.99)$ and verify $1 < 2 < \zeta_{\mathrm{crit}}(0.99) < 2.1$.
   (c) On Witness 1D ($\lambda(\eta) = \frac{9(890\eta + 9)}{10(400\eta^2 + 530\eta + 9)}$), evaluate $\lambda(0)$, $\lambda(\frac{1}{10})$, and $\lambda(1)$.
4. **Three fixed points of Equation (17) (Witness 2A):** Using the piecewise-affine 1D map
   $$f(\theta) = \begin{cases} \frac{138}{325}\theta - \frac{29}{75}, & \theta \in [-40, 0], \\ \frac{447}{260}\theta - \frac{29}{75}, & \theta \in [0, 10], \\ \frac{16453}{975} - \frac{9}{1300}\theta, & \theta \in [10, 40], \end{cases}$$
   solve $f(\theta) = \theta$ on each piece, check that each root lies strictly inside its piece, classify its local stability, and compare the greedy actions at $s_1$ for $\bar{Q}_1$ and $\bar{Q}_3$. Use the constant tails outside $[-40,40]$ to exclude other roots.
5. **Unique fixed point yet attracting 2-cycle from $\hat{Q}_0 = 0$ (Witness 2B):** Using $f(\theta) = \frac{13}{98} + \frac{171}{490}\theta$ on $[-50, 0]$ and $f(\theta) = \frac{13}{98} - \frac{171}{98}\theta$ on $[0, 10]$:
   (a) Find the unique fixed point $\bar{\theta}$ and check that $|f'(\bar{\theta})| > 1$.
   (b) Compute the first two iterates $f(0)$ and $f^2(0)$ starting from $\hat{Q}_0 = 0$, verify that $f([\frac{13}{171}, \frac{13}{98}]) = [-\frac{949}{9604}, 0]$, and solve $f(\theta_A) = \theta_B, f(\theta_B) = \theta_A$ for the exact rational 2-cycle and its contraction rate $|(f^2)'|$.
6. **Single-point bound, $D$-norm vs. $\ell_\infty$, and the Example 4.1 typo fix (Theorem 3 & Witness 2C):**
   (a) In Witness 2C ($P = \begin{bmatrix}1/2 & 1/2 \\ 1 & 0\end{bmatrix}, \mu = (\frac{2}{3}, \frac{1}{3}), R = (1, \frac{1}{2})^\top, \gamma = \frac{1}{2}, \Phi = (1, \frac{7}{9})^\top$), verify $Q^\star = (\frac{9}{5}, \frac{7}{5})^\top \in W$, $\kappa_{\mathbf{1}, \infty} = \frac{225}{422} < 1$, and $\|\lceil \mathrm{Proj}_W H(-2\Phi) \rceil_2 - H(-2\Phi)\|_\infty / (1 - \gamma) = \frac{190}{211}$.
   (b) For `2203.02628` Example 4.1 ($\Phi = (\frac{1}{4}, \frac{1}{2}, \frac{1}{2}, 1)^\top, D = \frac{1}{4}I_4$), compute the negative-cone transition slope $s_- = \gamma C_q^{-1} \Phi^\top D P_{\pi_{\min}} \Phi$ and compare against `2203.02628` p. 19's $\frac{3}{4}$.

7. **Sampled updates at fixed inner length.** In Witness 2B let $\alpha>0$ be a fixed admissible inner step size and $K$ a fixed positive inner length. Starting each block from the prescribed reset at zero, solve the scalar update when every action in the block is $a_1$, and when every action is $a_2$. Use these events to decide whether the sampled iterates can have an almost-sure limit.

## Worked answers

**1.** Direct arithmetic on Witness 1A:
- $C = \frac{1}{2}(1^2 + 2^2) = \frac{5}{2}$, $B = \frac{9}{10}(\frac{1}{2}\cdot 1\cdot 2 + \frac{1}{2}\cdot 2\cdot 2) = \frac{27}{10}$, so $M_0 = \frac{27/10}{5/2} = \frac{27}{25} > 1$ and $C - B = -\frac{1}{5}$.
- Stability requires $\frac{27/10}{5/2 + \eta} < 1 \iff \eta > \frac{27}{10} - \frac{5}{2} = \frac{1}{5}$.
- For any $\zeta > 0$, $Q_{0,\zeta}(z) = z^2 + (\frac{5}{2} + \zeta)z - \frac{1}{5}\zeta$ has discriminant $D_{\mathrm{disc}} = (\frac{5}{2} + \zeta)^2 + \frac{4}{5}\zeta > (\frac{5}{2} + \zeta)^2$, so its positive root $z_+ = \frac{-(\frac{5}{2} + \zeta) + \sqrt{D_{\mathrm{disc}}}}{2} > 0$ makes $J(0, \zeta)$ unstable for every $\zeta > 0$.

**2.** Direct arithmetic on Witness 1B:
- $C = \frac{1}{10}(9) + \frac{9}{10}(1) = \frac{9}{5}$ and $B = \frac{9}{10}(\frac{1}{10}(3)(-1) + \frac{9}{10}(-1)(3)) = -\frac{27}{10}$.
- For all $\eta \ge 0$, $M_\eta = -\frac{27/10}{9/5 + \eta} < 0 < 1$, so $\eta_{\inf}^{\mathrm{Polyak}} = 0$.
- For hard copies, $|M_\eta| = \frac{27/10}{9/5 + \eta} < 1 \iff \frac{9}{5} + \eta > \frac{27}{10} \iff \eta > \frac{9}{10}$, so $\eta_{\inf}^{\mathrm{Hard}} = \frac{9}{10}$.

**3.** Re-entrant instability and Baird's imaginary-axis stability boundary:
- **(a)** At $\gamma = \frac{99}{100}$:
  - $\lambda_{\mathrm{Baird}}(0, \frac{99}{100}) = \frac{99}{100} < 1$.
  - $\lambda_{\mathrm{Baird}}(\frac{1}{10}, \frac{99}{100}) = \frac{99(11.9 + 26)}{100(2.7)(13.7)} = \frac{4169}{4110} \approx 1.01436 > 1$.
  - $\lambda_{\mathrm{Baird}}(\frac{1}{4}, \frac{99}{100}) = \frac{7359}{7375} \approx 0.99783 < 1$.
  Solving $(7\eta + 2)(7\eta + 13) - \frac{99}{100}(119\eta + 26) = 49\eta^2 - \frac{1281}{100}\eta + \frac{13}{50} = 0$ yields $\eta_\mp = \frac{183 \mp \sqrt{23089}}{1400} \approx (0.022178, 0.239250)$, with $\lambda_{\mathrm{Baird}} > 1$ precisely on $(\eta_-, \eta_+)$.
- **(b)** Solving $2989\zeta^2 + 399\zeta - 13000 = 0$ for $\zeta > 0$ gives $\zeta_{\mathrm{crit}}(0.99) = \frac{-399 + \sqrt{399^2 + 4\cdot 2989\cdot 13000}}{2\cdot 2989} = \frac{-399 + \sqrt{155587201}}{5978}$. Since $12473^2 = 155575729 < 155587201 < 155600676 = 12474^2$, we have $2 < \frac{12074}{5978} < \zeta_{\mathrm{crit}}(0.99) < \frac{12075}{5978} < 2.1$ (specifically $\approx 2.019816$).
- **(c)** On Witness 1D: $\lambda(0) = \frac{9}{10} < 1$, $\lambda(\frac{1}{10}) = \frac{9(98)}{10(66)} = \frac{147}{110} \approx 1.33636 > 1$, and $\lambda(1) = \frac{9(899)}{10(939)} = \frac{8091}{9390} \approx 0.86166 < 1$.

**4.** Solving $f(\theta) = \theta$ on each piece of Witness 2A:
- On $[-40, 0]$: $(1 - \frac{138}{325})\theta = -\frac{29}{75} \implies \frac{187}{325}\theta = -\frac{29}{75} \implies \theta_1 = -\frac{29 \cdot 325}{75 \cdot 187} = -\frac{377}{561} \approx -0.6720 \in (-40, 0)$, slope $\frac{138}{325} \in (0, 1)$ (attractor, with $\bar{Q}_1(s_1, a_1) = -\frac{377}{561} < -\frac{377}{2244} = \bar{Q}_1(s_1, a_2)$, greedy action $a_2$).
- On $[0, 10]$: $(\frac{447}{260} - 1)\theta = \frac{29}{75} \implies \frac{187}{260}\theta = \frac{29}{75} \implies \theta_2 = \frac{29 \cdot 260}{75 \cdot 187} = \frac{1508}{2805} \approx 0.5376 \in (0, 10)$, slope $\frac{447}{260} > 1$ (repeller).
- On $[10, 40]$: $(1 + \frac{9}{1300})\theta = \frac{16453}{975} \implies \frac{1309}{1300}\theta = \frac{16453}{975} \implies \theta_3 = \frac{65812}{3927} \approx 16.7588 \in (10, 40)$, slope $-\frac{9}{1300} \in (-1, 0)$ (attractor, with $\bar{Q}_3(s_1, a_1) = \lceil \theta_3 \rceil_{10} = 10 > \frac{16453}{3927} = \bar{Q}_3(s_1, a_2)$, greedy action $a_1$).

The remaining pieces in Witness 2A are constant. Since $f(-40)>-40$ and $f(40)<40$, neither tail contains a root.

**5.** Exact dynamics of Witness 2B:
- **(a)** On $[0, 10]$, $\frac{13}{98} - \frac{171}{98}\theta = \theta \iff \frac{269}{98}\theta = \frac{13}{98} \iff \bar{\theta} = \frac{13}{269} \approx 0.04833$. Since $|f'(\bar{\theta})| = \frac{171}{98} \approx 1.7449 > 1$, $\bar{\theta}$ is locally repelling.
- **(b)** Starting from $\theta_0 = 0$: $\theta_1 = f(0) = \frac{13}{98} \approx 0.13265$, and $\theta_2 = f(\frac{13}{98}) = \frac{13}{98} - \frac{171}{98}\cdot\frac{13}{98} = -\frac{949}{9604} \approx -0.09881$. Since $f(\frac{13}{171}) = 0$, $f$ maps $[\frac{13}{171}, \frac{13}{98}]$ bijectively onto $[-\frac{949}{9604}, 0]$, and $f(-\frac{949}{9604}) = \frac{13}{98} - \frac{171 \cdot 949}{490 \cdot 9604} \approx 0.09817 > \frac{13}{171} \approx 0.07602$. The 2-step slope is $(-\frac{171}{98})(\frac{171}{490}) = -\frac{29241}{48020}$ ($|\cdot| \approx 0.60893 < 1$). Solving $\theta_B = \frac{13}{98} + \frac{171}{490}\theta_A$ and $\theta_A = \frac{13}{98} - \frac{171}{98}\theta_B$ yields
  $$\theta_A = -\frac{4745}{77261} \approx -0.06142, \qquad \theta_B = \frac{8593}{77261} \approx +0.11122.$$

**6.** Theorem 3 & Witness 2C arithmetic:
- **(a)** $R_2 + \frac{1}{2} P_2 (\frac{9}{5}, \frac{7}{5})^\top = (1 + \frac{8}{10}, \frac{1}{2} + \frac{9}{10})^\top = (\frac{9}{5}, \frac{7}{5})^\top = Q^\star = \frac{9}{5}\Phi_2 \in W$. Since $\Phi_2^\top \operatorname{diag}(\mu_2)\Phi_2 = \frac{211}{243}$, $\mathrm{Proj}_2 = \begin{bmatrix}162/211 & 63/211 \\ 126/211 & 49/211\end{bmatrix}$ and $\frac{1}{2}\mathrm{Proj}_2 P_2 = \begin{bmatrix}72/211 & 81/422 \\ 56/211 & 63/422\end{bmatrix}$, whose max row $\ell_1$-norm is $\frac{144 + 81}{422} = \frac{225}{422} < 1$. At $Q_{\mathrm{neg}} = -2\Phi_2 = (-2, -\frac{14}{9})^\top \in W \cap B_2$, $H(Q_{\mathrm{neg}}) = (\frac{1}{9}, -\frac{1}{2})^\top$ and $\mathrm{Proj}_2 H(Q_{\mathrm{neg}}) = (-\frac{27}{422}, -\frac{21}{422})^\top \in B_2$, so $\|\lceil \mathrm{Proj}_2 H(Q_{\mathrm{neg}}) \rceil_2 - H(Q_{\mathrm{neg}})\|_\infty / (1 - \frac{1}{2}) = 2 \cdot \max(\frac{665}{3798}, \frac{95}{211}) = \frac{190}{211}$.
- **(b)** For Example 4.1, $C_q = \frac{1}{4}(\frac{1}{16} + \frac{1}{4} + \frac{1}{4} + 1) = \frac{25}{64}$. Under $\pi_{\min}(s) = a_1$ (selecting the smaller feature $\phi(s_1, a_1) = \frac{1}{4}$ and $\phi(s_2, a_1) = \frac{1}{2}$), $P_{\pi_{\min}}\Phi = (\frac{1}{4}, \frac{1}{2}, \frac{1}{4}, \frac{1}{2})^\top$, so $B_{q,-} = \frac{\gamma}{4}(\frac{1}{16} + \frac{1}{4} + \frac{1}{8} + \frac{1}{2}) = \frac{15}{64}\gamma$ and $s_- = \frac{B_{q,-}}{C_q} = \frac{15}{25}\gamma = \frac{3}{5}\gamma < 1$ (correcting the $\frac{3}{4}$ typo on p. 19 of `2203.02628v2`).


**7.** During an all-$a$ block the frozen target gives $y_a=R(a)+\gamma\max_j\hat Q_t(a_j)\ge R(a)>0$ because the feature signs differ. The update is $\theta_{k+1}=(1-\alpha\phi(a)^2)\theta_k+\alpha\phi(a)y_a$. From the reset at zero its solution at step $K$ is $y_a[1-(1-\alpha\phi(a)^2)^K]/\phi(a)$. All-$a_1$ blocks give a positive first clipped value coordinate bounded away from zero, and all-$a_2$ blocks give a negative first coordinate bounded away from zero. For each action, its constant-action block events are independent across blocks and have fixed positive probability, so each occurs infinitely often almost surely. The sampled iterates fail to converge. The exact fitting argument in exercise 5 reaches a specified two-cycle by a different mechanism.
