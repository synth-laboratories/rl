# Worked Example: Concave Sandwich, Radial Gauge, Simplex Rounding, and the $\Omega(\sqrt{T})$ Lower Bound

To trace every ingredient of Theorems 1 and 2 in concrete arithmetic, we work through two explicit instances: the binary lower-bound family $I_\zeta$ from Theorem 2, and a concrete projection/gauge calculation illustrating Lemmas 3.1, 3.2, and 4.1.

### Instance A: The Two-Instance Lower-Bound Family $I_\zeta$ (Theorem 2)

Fix $K = 2, C_O = 2, N_\Omega = 2, N_A = 2, B_S = 1, B_u = 1, \gamma = \frac{1}{8}$, and horizon $T = 100$ (so $\Delta = \frac{1}{10\sqrt{100}} = \frac{1}{100}$).
- Public decision utility: $u(a, \omega) = \mathbf{1}\{a = 1 \wedge \omega = 1\}$, so $u(e_0) = 0$ and $u(e_1) = 1$, where $e_0 = (1, 0)$ and $e_1 = (0, 1)$ are the point-mass posteriors.
- Public witness scoring rules: $\tilde{S}^{(1)}(\tau, \omega) = 0$ and $\tilde{S}^{(2)}(\tau, \omega) = \mathbf{1}\{\omega = 1\}$.
- Private costs: $c_1 = 0$, $c_2 = \frac{1}{3}$.
- Private signal-outcome laws: perfectly revealing signals ($o = \omega$) with
  $$p_{1, \zeta} = \frac{1}{4} + \frac{\zeta}{100}, \qquad p_{2, \zeta} = \frac{3}{4} + \frac{\zeta}{100} \qquad (\zeta \in \{+1, -1\}).$$

### Instance B: Observed-Support Projection and Radial Gauge (Lemmas 3.1–3.2)

Consider an admissible instance with $K = 2, C_O = 2, N_\Omega = 2, B_S = 1, \gamma = \frac{1}{4}$, efforts $E = \{1, 2\}$, costs $c_1 = 0, c_2 = \frac{1}{4}$, and perfectly revealing signals with $p_1 = \frac{1}{2}$ ($q_1 = \frac{1}{2}\delta_{e_0} + \frac{1}{2}\delta_{e_1}$) and $p_2 = \frac{3}{4}$ ($q_2 = \frac{1}{4}\delta_{e_0} + \frac{3}{4}\delta_{e_1}$). Take effort $e = 1$ with witness $\tilde{S}^{(1)} \equiv 0$, so $g_I(1, \tilde{S}^{(1)}) - g_I(2, \tilde{S}^{(1)}) = \frac{1}{4}$ (or witness $\tilde{S}^{(1)}(\tau, \omega) = \mathbf{1}\{\omega = 0\}$, which gives $g_I(1, \tilde{S}^{(1)}) - g_I(2, \tilde{S}^{(1)}) = (\frac{1}{2} - \frac{1}{4}) + \frac{1}{4} = \frac{1}{2} > \frac{1}{4} = \gamma$). Suppose we have observed only the single posterior $\widehat{\Sigma}_1 = \{e_0\}$ ($m = 1$), so the unobserved mass of effort $1$ is $q_1(\{e_1\}) = \frac{1}{2}$ and $\eta_{\mathrm{true}} = B_S \cdot \frac{1}{2} = \frac{1}{2}$.

## Common Mistakes

1. **Assuming cross-effort posterior estimation is necessary for $V_e$:** A naive online algorithm tries to learn $q_{e'}$ for all $e' \ne e$ to approximate the incentive constraints $g_I(e, S) \ge g_I(e', S)$, incurring an explore-then-commit tradeoff of $O(T^{2/3})$ regret because pulling suboptimal efforts $e' \ne e^*$ costs linear regret per pull. Lemma 3.1 eliminates cross-effort estimation completely: projecting onto $\widehat{\Sigma}_e$ and taking $S_W(\tau) = \max_j \langle w_j, \tau \rangle$ produces an exact concave lower bound $F$ whose level set $K_+ = \{F \ge 0\}$ is accessed via 1-round agent best-response queries $\mathcal{O}(x) = \mathbf{1}\{k_I^*(T(x)) = e\}$ without ever estimating $q_{e'}$.
2. **Mixing exploratory query samples into the empirical distribution $\mathcal{D}_e$:** In `DOUBLING-GAUGE-UCB`, observations collected during `Opt` queries are *never* added to $\mathcal{D}_e$. Mixing them would break the clean independence of the data tape and allow the query schedule to bias $\hat{q}_e$. Separating the $K$ data tapes from the $K$ auxiliary tapes in Lemma 5.1 guarantees that $\hat{q}_e^{(2^j)}$ is always an exact i.i.d. empirical measure of size $2^j$.
3. **Perturbing only one effort's distribution in the $\Omega(\sqrt{T})$ lower bound:** If you shift $p_1$ by $\pm\Delta$ while holding $p_2$ fixed, then $p_2 - p_1$ changes with $\zeta$, which shifts the agent's indifference hyperplane $g_I(2, S) = g_I(1, S)$. A principal could then use a *noiseless* binary search over scoring rules to detect the exact shift of the indifference boundary in $O(\log T)$ rounds and defeat the $\Omega(\sqrt{T})$ lower bound! Shifting *both* $p_1$ and $p_2$ by the identical $\zeta\Delta$ keeps $p_2 - p_1 = \frac{1}{2}$ and $k_{I_\zeta}^*(S)$ completely invariant across $I_+$ and $I_-$, forcing any policy to distinguish $I_+$ from $I_-$ purely through noisy Bernoulli outcome draws.

## Questions

1. **Verifying Instance A's exact best-response map and optimal profits ($T = 100$):** For Instance A ($\zeta \in \{+1, -1\}$, $\Delta = \frac{1}{100}$):
   - (a) Check admissibility of both witnesses $\tilde{S}^{(1)}$ and $\tilde{S}^{(2)}$ against $\gamma = \frac{1}{8}$.
   - (b) Evaluate $g_{I_\zeta}(2, S) - g_{I_\zeta}(1, S)$ for an arbitrary $S \in \mathcal{S}$ with $s_0 = S(e_0)$ and $s_1 = S(e_1)$, and verify that on the tie boundary $s_1 - s_0 = \frac{2}{3}$, effort $2$ strictly beats effort $1$ in principal profit under both $\zeta = +1$ and $\zeta = -1$.
   - (c) Compute exact numerical values of $h_{I_+}^{1,*}, h_{I_+}^{2,*}, h_{I_-}^{1,*}, h_{I_-}^{2,*}$, the optimal effort under each instance, and the Theorem 2 lower bound $\frac{1}{60}\sqrt{T}$ at $T = 100$.
2. **Evaluating the concave sandwich on Instance B:** In Instance B with witness $\tilde{S}^{(1)}(\tau, \omega) = \mathbf{1}\{\omega = 0\}$ and $\widehat{\Sigma}_1 = \{e_0\}$ ($m = 1$), let $x = (\alpha, w_1) \in P$ where $w_1 = (w_1(0), w_1(1)) \in [0, 1-\alpha]^2$. Write closed-form expressions for $S_W(\tau)$, $T(x)(e_0)$, $T(x)(e_1)$, $f_2(\alpha, w_1) = F(\alpha, w_1)$, and $G_{\mathrm{true}}(\alpha, w_1)$, and verify explicitly that $G_{\mathrm{true}}(x) - F(x) \in [0, \eta_{\mathrm{true}}] = [0, \frac{1}{2}]$.
3. **Computing the radial gauge $\mu(x)$ along a ray:** Still in Instance B with $\tilde{S}^{(1)}(\tau, \omega) = \mathbf{1}\{\omega = 0\}$ and $\widehat{\Sigma}_1 = \{e_0\}$, take the point $x = (0, (0, 1)) \in P$ (so $\alpha = 0, w_1(0) = 0, w_1(1) = 1$). Compute $F(x_0)$, $F(x)$, $F((1-\lambda)x_0 + \lambda x)$ as a function of $\lambda \in [0, 1]$, the exact ray-feasibility length $\lambda_+(x)$, and the radial gauge $\mu(x)$. Confirm $1 \le \mu(x) \le \frac{2 B_S}{\gamma} = 8$.
4. **Max-volume simplex rounding in $d = 2$ (Lemma 4.1):** Apply Lemma 4.1's explicit affine map $A'(p_i) = r_2^{-1}(e_i - b)$ to the standard 2-simplex $Q' = \Delta_2 = \operatorname{conv}\{(0,0), (1,0), (0,1)\} \subset \mathbb{R}^2$ (where $p_i = e_i$ maximizes $|\det|$). Compute $b$, $r_2$, the images $A'(e_0), A'(e_1), A'(e_2)$, and the Euclidean norm $\|A'(e_i)\|_2$, and verify directly that $B_2^{(2)}(0, 1) \subseteq \widetilde{Q} \subseteq B_2^{(2)}(0, R_2)$ with $R_2 = 2(2+2) = 8$.
5. **Dyadic epoch accounting (why Theorem 1 beats $T^{2/3}$):** Suppose an effort $e$ is played in $N_e = 63$ total exploitation rounds across epochs $j = 0, 1, 2, 3, 4, 5$ with $m_{e, j} = 2^j$ rounds per epoch ($1 + 2 + 4 + 8 + 16 + 32 = 63$). Evaluate the exact sums
   $$S_{\mathrm{stat}} := \sum_{j=0}^{5} m_{e,j}\, 2^{-j/2} \qquad \text{and} \qquad S_{\mathrm{opt}} := \sum_{j=0}^{5} m_{e,j}\, 2^{-j},$$
   and compare $S_{\mathrm{stat}}$ against Theorem 1's upper bound $4\sqrt{N_e}$ and $S_{\mathrm{opt}}$ against $\lfloor \log_2 N_e \rfloor + 1$. Explain in one sentence why the $\frac{1}{n_e}$ decay of $\eta(n_e)$ turns optimization slack into polylogarithmic regret.

## Worked answers

**1.** For Instance A at $T = 100$ ($\Delta = \frac{1}{100}$):
- **(a) Admissibility:** For $\tilde{S}^{(1)} \equiv 0$, $g_{I_\zeta}(1, 0) - g_{I_\zeta}(2, 0) = 0 - (-\frac{1}{3}) = \frac{1}{3} > \frac{1}{8}$. For $\tilde{S}^{(2)}(\tau, \omega) = \mathbf{1}\{\omega = 1\}$, $\tilde{S}^{(2)}(e_0) = 0$ and $\tilde{S}^{(2)}(e_1) = 1$, so $g_{I_\zeta}(2, \tilde{S}^{(2)}) - g_{I_\zeta}(1, \tilde{S}^{(2)}) = (p_{2,\zeta} - p_{1,\zeta})(1 - 0) - \frac{1}{3} = \frac{1}{2} - \frac{1}{3} = \frac{1}{6} > \frac{1}{8}$.
- **(b) Best-response map and tie-breaking:** For any $S \in \mathcal{S}$,
  $$g_{I_\zeta}(2, S) - g_{I_\zeta}(1, S) = (p_{2,\zeta} - p_{1,\zeta})(s_1 - s_0) - \frac{1}{3} = \frac{1}{2}(s_1 - s_0) - \frac{1}{3},$$
  independent of $\zeta$. On the tie boundary $s_1 - s_0 = \frac{2}{3}$, principal profit satisfies
  $$\mathbb{E}_{q_{2,\zeta}}[u - S] - \mathbb{E}_{q_{1,\zeta}}[u - S] = (p_{2,\zeta} - p_{1,\zeta})\bigl(1 - (s_1 - s_0)\bigr) = \frac{1}{2}\left(1 - \frac{2}{3}\right) = \frac{1}{6} > 0$$
  for both $\zeta = \pm 1$. Hence $k_{I_+}^*(S) = k_{I_-}^*(S) = 2$ iff $s_1 - s_0 \ge \frac{2}{3}$.
- **(c) Exact profits and lower bound:**
  - Under $I_+$ ($p_{1,+} = 0.26$, $p_{2,+} = 0.76$): $h_{I_+}^{1,*} = 0.26$ and $h_{I_+}^{2,*} = \frac{0.76}{3} = \frac{19}{75} \approx 0.2533$, so effort $1$ is strictly optimal by $\frac{2}{3}\Delta = \frac{1}{150}$.
  - Under $I_-$ ($p_{1,-} = 0.24$, $p_{2,-} = 0.74$): $h_{I_-}^{1,*} = 0.24$ and $h_{I_-}^{2,*} = \frac{0.74}{3} = \frac{37}{150} \approx 0.2467$, so effort $2$ is strictly optimal by $\frac{2}{3}\Delta = \frac{1}{150}$.
  - At $T = 100$, Theorem 2 guarantees $\max(\operatorname{Reg}_{I_+}^\pi(100), \operatorname{Reg}_{I_-}^\pi(100)) \ge \frac{1}{60}\sqrt{100} = \frac{1}{6}$.

**2.** Since $m = 1$, $S_W(\tau, \omega) = w_1(\omega)$ for all $\tau$, so $S_W(\tau) = \langle w_1, \tau \rangle$, giving
$$T(x)(e_0) = \alpha \cdot 1 + w_1(0) = \alpha + w_1(0), \qquad T(x)(e_1) = \alpha \cdot 0 + w_1(1) = w_1(1).$$
Therefore:
- True margin:
  $$G_{\mathrm{true}}(x) = \left(\frac{1}{2} - \frac{1}{4}\right)\alpha + \frac{1}{2} w_1(0) + \frac{1}{2} w_1(1) - \left(\frac{1}{4} w_1(0) + \frac{3}{4} w_1(1)\right) - \left(0 - \frac{1}{4}\right) = \frac{1}{4} + \frac{1}{4}\alpha + \frac{1}{4} w_1(0) - \frac{1}{4} w_1(1).$$
- Concave lower bound (dropping the unobserved support point $e_1$ in effort $1$'s $S_W$ sum):
  $$F(x) = f_2(x) = \frac{1}{4} + \frac{1}{4}\alpha + \frac{1}{2} w_1(0) - \left(\frac{1}{4} w_1(0) + \frac{3}{4} w_1(1)\right) = \frac{1}{4} + \frac{1}{4}\alpha + \frac{1}{4} w_1(0) - \frac{3}{4} w_1(1).$$
- Difference:
  $$G_{\mathrm{true}}(x) - F(x) = \frac{1}{2} w_1(1).$$
  Because $0 \le w_1(1) \le 1 - \alpha \le 1$, we have $0 \le G_{\mathrm{true}}(x) - F(x) \le \frac{1}{2} = \eta_{\mathrm{true}}$ identically on $P$.

**3.** At $x_0 = (1, (0, 0))$ and $x = (0, (0, 1))$, the ray point is $x(\lambda) = (1 - \lambda, (0, \lambda))$ for $\lambda \in [0, 1]$. Substituting into the formula from Question 2:
$$F(x_0) = \frac{1}{4} + \frac{1}{4} = \frac{1}{2} > \frac{1}{4} = \gamma, \qquad F(x) = \frac{1}{4} - \frac{3}{4} = -\frac{1}{2} < 0,$$
$$F(x(\lambda)) = \frac{1}{4} + \frac{1}{4}(1 - \lambda) - \frac{3}{4}\lambda = \frac{1}{2} - \lambda.$$
Setting $\frac{1}{2} - \lambda \ge 0$ gives $\lambda_+(x) = \frac{1}{2}$, hence $\mu(x) = \frac{1}{\lambda_+(x)} = 2$, which indeed satisfies $1 \le 2 \le 8 = \frac{2 B_S}{\gamma}$ (and even matches the uniform bound $\lambda_+(x) \ge \frac{\gamma}{2 B_S} = \frac{1}{8}$).

**4.** For $d = 2$ on $\Delta_2$:
- Barycenter $b = (\frac{1}{3}, \frac{1}{3})$ and inradius $r_2 = \frac{1}{(2+1)\sqrt{2}} = \frac{1}{3\sqrt{2}}$, so $r_2^{-1} = 3\sqrt{2}$.
- Vertex images under $A'(q) = 3\sqrt{2}(q - b)$:
  - $A'(e_0) = 3\sqrt{2}\bigl(-\frac{1}{3}, -\frac{1}{3}\bigr) = (-\sqrt{2}, -\sqrt{2})$, norm $\|A'(e_0)\|_2 = \sqrt{2 + 2} = 2$;
  - $A'(e_1) = 3\sqrt{2}\bigl(\frac{2}{3}, -\frac{1}{3}\bigr) = (2\sqrt{2}, -\sqrt{2})$, norm $\|A'(e_1)\|_2 = \sqrt{8 + 2} = \sqrt{10} \approx 3.162$;
  - $A'(e_2) = 3\sqrt{2}\bigl(-\frac{1}{3}, \frac{2}{3}\bigr) = (-\sqrt{2}, 2\sqrt{2})$, norm $\|A'(e_2)\|_2 = \sqrt{10} \approx 3.162$.
- *Inscribed ball check:* The three boundary lines of $\widetilde{Q} = \operatorname{conv}\{A'(e_0), A'(e_1), A'(e_2)\}$ are $z_1 = -\sqrt{2}$ (distance $\sqrt{2} > 1$ from $0$), $z_2 = -\sqrt{2}$ (distance $\sqrt{2} > 1$), and $z_1 + z_2 = \sqrt{2}$ (distance $\frac{\sqrt{2}}{\sqrt{2}} = 1$ from $0$), so $B_2^{(2)}(0, 1) \subseteq \widetilde{Q}$ (touching the hypotenuse tightly at $(\frac{1}{\sqrt{2}}, \frac{1}{\sqrt{2}})$).
- *Circumscribed ball check:* Every vertex norm is at most $\sqrt{10} < 8 = R_2$, so by convexity $\widetilde{Q} \subseteq B_2^{(2)}(0, \sqrt{10}) \subseteq B_2^{(2)}(0, 8)$.

**5.** With $m_{e, j} = 2^j$ for $j = 0, \dots, 5$ ($N_e = 63$, $\lfloor \log_2 63 \rfloor + 1 = 6$):
- $S_{\mathrm{stat}} = \sum_{j=0}^5 2^{j/2} = \frac{2^3 - 1}{\sqrt{2} - 1} = 7(\sqrt{2} + 1) \approx 16.899 \le 4\sqrt{63} \approx 31.749$.
- $S_{\mathrm{opt}} = \sum_{j=0}^5 2^j \cdot 2^{-j} = \sum_{j=0}^5 1 = 6 = \lfloor \log_2 63 \rfloor + 1$.
Because epoch $j$ lasts at most $2^j$ rounds while its missing-mass bound $\eta(2^j)$ decays as $\widetilde{O}(2^{-j})$, the per-epoch contribution $m_{e,j}\,\eta(2^j)$ cancels $2^j$ identically to $\operatorname{polylog}(T)$, so summing across all $\le \lfloor \log_2 T \rfloor + 1$ epochs contributes only $\operatorname{polylog}(T)$ total optimization-slack regret rather than $T^{2/3}$.
