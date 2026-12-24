# Almost-Everywhere Exponential Convergence of Exact Bayesian Best-Arm Identification

**Yes.** In the three-arm unit-variance Gaussian model with an initialized improper flat prior, the exact finite-horizon Bayes optimal best-arm identification policy satisfies
$$\liminf_{T \to \infty} -\frac{1}{T} \log R_\mu(T) > 0 \quad \text{for Lebesgue-a.e. } \mu \in \mathbb{R}^3,$$
resolving Conjecture 9 (Section 7) of Komiyama & Gharat (arXiv:2202.05193v4; originally Conjecture 8 of v2) as frozen in [FRL-450](statement.md).

More strongly, define the open dense full-measure set of pairwise-distinct mean vectors
$$\mathcal{D} := \big\{\mu = (\mu_1, \mu_2, \mu_3) \in \mathbb{R}^3 : \mu_1, \mu_2, \mu_3 \text{ are pairwise distinct}\big\},$$
and for every $\mu \in \mathcal{D}$ set
$$\Delta_{\min}(\mu) := \min_{1 \le i < j \le 3} |\mu_i - \mu_j| > 0, \qquad \Delta_{\max}(\mu) := \max_{1 \le i < j \le 3} |\mu_i - \mu_j| > 0.$$
Ordering the coordinates as $\mu_{(1)} < \mu_{(2)} < \mu_{(3)}$ gives $\Delta_{\max}(\mu) = (\mu_{(3)} - \mu_{(2)}) + (\mu_{(2)} - \mu_{(1)}) \ge 2 \Delta_{\min}(\mu)$. Setting
$$\alpha(\mu) := \frac{\Delta_{\min}(\mu)^2}{12288 \, \Delta_{\max}(\mu)^2}, \qquad \eta(\mu) := \frac{\Delta_{\min}(\mu)^4}{196608 \, \Delta_{\max}(\mu)^2}, \qquad T_0(\mu) := \max\!\left(\left\lceil \frac{2}{\alpha(\mu)} \right\rceil, \; \left\lceil \frac{2 \cdot 10^9}{\Delta_{\min}(\mu)^6} \right\rceil\right),$$
we prove that **for every $\mu \in \mathcal{D}$** and every integer horizon $T \ge T_0(\mu)$,
$$R_\mu(T) \le 3 \Delta_{\max}(\mu) \, T \exp\!\left(-\frac{\Delta_{\min}(\mu)^4}{393216 \, \Delta_{\max}(\mu)^2} \, T\right),$$
and consequently
$$\liminf_{T \to \infty} -\frac{1}{T} \log R_\mu(T) \ge \frac{\Delta_{\min}(\mu)^4}{393216 \, \Delta_{\max}(\mu)^2} > 0 \qquad \forall\,\mu \in \mathcal{D}.$$
Because $\mathbb{R}^3 \setminus \mathcal{D} = \{\mu_1 = \mu_2\} \cup \{\mu_1 = \mu_3\} \cup \{\mu_2 = \mu_3\}$ is a finite union of $2$-dimensional linear subspaces and has $3$-dimensional Lebesgue measure zero, almost-everywhere exponential convergence follows immediately. Every optimality comparison in the proof yields a *strict* inequality between action values (and between final sample means on the high-probability concentration event), so the theorem holds for *every* exact Bayes optimal tie-breaking rule, and in particular for the smallest-index rule specified in [FRL-450](statement.md).

The entire proof—from independent Gaussian observation streams, posterior predictive laws, exact backward induction, and realized trajectory measurability through the Universal Count-Cap Theorem, the two-arm Bellman sandwich, the finite-horizon exponential bound, and the Lebesgue-a.e. conclusion—is completely formalized and machine-checked in [`Solution.lean`](Solution.lean); see [the correspondence audit](review/scope.md).

---

## 1. Model, Backward Induction, and Elementary Regularity

### 1.1. Observation Streams and Posterior Predictive Dynamics

Fix $\mu = (\mu_1, \mu_2, \mu_3) \in \mathbb{R}^3$. Let $(\Omega, \mathcal{F}, \mathbb{P}_\mu)$ carry three mutually independent sequences $(X_{i, k})_{k=1}^\infty$ ($i \in \{1, 2, 3\}$) of i.i.d. $\mathcal{N}(\mu_i, 1)$ random variables. For $n \in \mathbb{Z}_{\ge 1}$, write $\bar{X}_{i, n} := \frac{1}{n} \sum_{k=1}^n X_{i, k}$ for the $n$-sample empirical mean, and define the one-pull posterior-mean variance increment
$$v(n) := \frac{1}{n} - \frac{1}{n + 1} = \frac{1}{n(n + 1)} > 0.$$
Notice that $v(n)$ is strictly decreasing in $n \ge 1$ and satisfies $v(n) + \frac{1}{n + 1} = \frac{1}{n}$. Write $e_1, e_2, e_3$ for the standard basis of $\mathbb{R}^3$ and $\mathbf{1} := (1, 1, 1)$. Denote the standard normal density, upper tail, and expected overshoot by
$$\phi(x) := \frac{1}{\sqrt{2\pi}} e^{-x^2/2}, \qquad \bar{\Phi}(x) := \int_x^\infty \phi(u)\,du, \qquad \psi(x) := \phi(x) - x \bar{\Phi}(x) = \mathbb{E}_{\xi \sim \mathcal{N}(0, 1)}\big[(\xi - x)_+\big].$$
Then $\psi'(x) = -\bar{\Phi}(x) < 0$ for all $x \in \mathbb{R}$, and $0 < \psi(x) < \phi(x) \le (2\pi)^{-1/2}$ for all $x > 0$.

A posterior state after $t \ge 3$ pulls is a pair $(m, N) \in \mathbb{R}^3 \times \mathbb{Z}_{\ge 1}^3$ with $\sum_{i=1}^3 N_i = t$. Under independent improper flat priors, the posterior law of the unknown mean vector $\theta = (\theta_1, \theta_2, \theta_3)$ given $(m, N)$ is the product Gaussian measure
$$\Pi_{m, N} := \bigotimes_{i=1}^3 \mathcal{N}\!\left(m_i, \, \frac{1}{N_i}\right).$$
When arm $a \in \{1, 2, 3\}$ is pulled from $(m, N)$, the next observation $Y = \theta_a + \varepsilon$ (with $\theta_a \sim \mathcal{N}(m_a, 1/N_a)$ and independent $\varepsilon \sim \mathcal{N}(0, 1)$) produces updated sample mean
$$m'_a = \frac{N_a m_a + Y}{N_a + 1} \sim \mathcal{N}\!\left(m_a, \, \frac{1 + 1/N_a}{(N_a + 1)^2}\right) = \mathcal{N}\!\big(m_a, \, v(N_a)\big),$$
so $m' \stackrel{d}{=} m + \sqrt{v(N_a)} \, \xi e_a$ with $\xi \sim \mathcal{N}(0, 1)$, and the updated posterior is $\Pi_{m', N + e_a}$.

### 1.2. Exact Backward Induction and Terminal-Maximum Equivalence

Define $M(m, N) := \mathbb{E}_{\theta \sim \Pi_{m, N}}[\max_{i \in \{1,2,3\}} \theta_i]$ and $J(m) := \min \arg\max_{i \in \{1,2,3\}} m_i$. The exact backward-induction value function $V_r$ and action-value functions $Q_r$ (minimizing posterior expected terminal loss with $r$ pulls remaining) are defined for $(m, N) \in \mathbb{R}^3 \times \mathbb{Z}_{\ge 1}^3$ by
$$V_0(m, N) := \mathbb{E}_{\theta \sim \Pi_{m, N}}\!\left[\max_{i \in \{1,2,3\}} \theta_i - \theta_{J(m)}\right] = M(m, N) - \max_{i \in \{1,2,3\}} m_i,$$
and for $r \ge 1$ and $a \in \{1, 2, 3\}$,
$$Q_r(a; m, N) := \mathbb{E}_{\xi \sim \mathcal{N}(0,1)}\!\Big[ V_{r-1}\big(m + \sqrt{v(N_a)}\,\xi e_a, \, N + e_a\big) \Big], \qquad V_r(m, N) := \min_{a \in \{1,2,3\}} Q_r(a; m, N).$$
*(Indexing note: in `Solution.lean`, arms are indexed by `Fin 3` ($\{0, 1, 2\}$) and `bellmanQ r`, `bellmanWarm r`, `bellmanWTwoArm r`, and `optimalAction r` are indexed by the number $r_{\text{Lean}} = r - 1 \in \mathbb{N}$ of pulls remaining *after* the current action, so $r_{\text{Lean}} + 1 = r \ge 1$ pulls remain before choosing the action.)*

Parallel to $(V_r, Q_r)$, define the **posterior expected terminal maximum mean** $W_r$ and $W_r^{(a)}$ by
$$W_0(m, N) := \max_{i \in \{1,2,3\}} m_i,$$
and for $r \ge 1$ and $a \in \{1, 2, 3\}$,
$$W_r^{(a)}(m, N) := \mathbb{E}_{\xi \sim \mathcal{N}(0,1)}\!\Big[ W_{r-1}\big(m + \sqrt{v(N_a)}\,\xi e_a, \, N + e_a\big) \Big], \qquad W_r(m, N) := \max_{a \in \{1,2,3\}} W_r^{(a)}(m, N).$$

**Lemma 1.1 (Gaussian Posterior Tower Identity).** *Let $\varphi : \mathbb{R}^3 \to \mathbb{R}$ be Borel measurable with at most linear growth: $|\varphi(u)| \le C(1 + \|u\|_\infty)$ for some $C \ge 0$. Set $H_\varphi(m, N) := \mathbb{E}_{\theta \sim \Pi_{m, N}}[\varphi(\theta)]$. Then $H_\varphi(m, N)$ is finite, and for every $(m, N) \in \mathbb{R}^3 \times \mathbb{Z}_{\ge 1}^3$ and every $a \in \{1, 2, 3\}$,*
$$\mathbb{E}_{\xi \sim \mathcal{N}(0,1)}\!\Big[ H_\varphi\big(m + \sqrt{v(N_a)}\,\xi e_a, \, N + e_a\big) \Big] = H_\varphi(m, N).$$

*Proof.* Let $Z_1, Z_2, Z_3, \xi \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1)$, set $N' := N + e_a$, $m'(\xi) := m + \sqrt{v(N_a)}\,\xi e_a$, and define $U_i := m'_i(\xi) + Z_i / \sqrt{N'_i}$. Then $U_1, U_2, U_3$ are independent Gaussians: for $j \ne a$, $U_j \sim \mathcal{N}(m_j, 1/N_j)$, while for $i = a$,
$$U_a = m_a + \sqrt{v(N_a)}\,\xi + \frac{Z_a}{\sqrt{N_a + 1}} \sim \mathcal{N}\!\left(m_a, \, v(N_a) + \frac{1}{N_a + 1}\right) = \mathcal{N}\!\left(m_a, \, \frac{1}{N_a}\right).$$
Thus $U \sim \Pi_{m, N}$. Since $|\varphi(U)| \le C(1 + \|m\|_\infty + \sqrt{v(N_a)}|\xi| + \sum_{i=1}^3 |Z_i|/\sqrt{N'_i}) \in L^1$, Fubini's theorem yields $\mathbb{E}_\xi[H_\varphi(m'(\xi), N')] = \mathbb{E}[\varphi(U)] = H_\varphi(m, N)$. $\square$

**Lemma 1.2 (Well-Posedness, Equivalence to $W_r$, and Regularity).** *For every $r \ge 0$, $N \in \mathbb{Z}_{\ge 1}^3$, and $m, m' \in \mathbb{R}^3$:*
1. *$W_r(m, N)$ is finite, convex in $m$, $1$-Lipschitz in $m$ with respect to $\|\cdot\|_\infty$, and translation-equivariant: $W_r(m + c\mathbf{1}, N) = W_r(m, N) + c$ for all $c \in \mathbb{R}$. The same holds for $W_r^{(a)}(\cdot, N)$ when $r \ge 1$. Moreover, $W_r(m \circ \sigma, N \circ \sigma) = W_r(m, N)$ and $W_r^{(a)}(m \circ \sigma, N \circ \sigma) = W_r^{(\sigma(a))}(m, N)$ for every permutation $\sigma$ of $\{1, 2, 3\}$.*
2. *$\max_i m_i \le W_r(m, N) \le M(m, N) \le \max_i m_i + 3$.*
3. *$V_r(m, N) = M(m, N) - W_r(m, N)$ for all $r \ge 0$, and $Q_r(a; m, N) = M(m, N) - W_r^{(a)}(m, N)$ for all $r \ge 1$ and $a \in \{1, 2, 3\}$. Consequently, the smallest-index Bayes optimal action selector*
   $$a_r^*(m, N) := \min \arg\min_{a \in \{1,2,3\}} Q_r(a; m, N) = \min \arg\max_{a \in \{1,2,3\}} W_r^{(a)}(m, N)$$
   *is well-defined and Borel measurable in $m$.*

*Proof.* By induction on $r \ge 0$. For $r = 0$, $W_0(m, N) = \max_i m_i$ satisfies (1) immediately, $\max_i m_i \le M(m, N)$ by Jensen's inequality, and
$$M(m, N) = \mathbb{E}\!\left[\max_i\left(m_i + \frac{Z_i}{\sqrt{N_i}}\right)\right] \le \max_i m_i + \sum_{i=1}^3 \frac{\mathbb{E}[|Z_i|]}{\sqrt{N_i}} \le \max_i m_i + 3$$
since $\mathbb{E}[|Z_i|] = \sqrt{2/\pi} < 1$ and $N_i \ge 1$. Also $V_0 = M - W_0$ by definition.

For $r \ge 1$, assuming (1)–(3) for $r - 1$, $1$-Lipschitzness of $W_{r-1}(\cdot, N + e_a)$ gives $|W_{r-1}(m + \sqrt{v(N_a)}\xi e_a, N + e_a)| \le |W_{r-1}(m, N + e_a)| + \sqrt{v(N_a)}|\xi| \in L^1(\mathcal{N}(0,1))$, so $W_r^{(a)}(m, N)$ is finite. Averaging over $\xi$ and taking $\max_a$ preserve convexity, $1$-Lipschitzness in $\|\cdot\|_\infty$, translation equivariance, and $S_3$ symmetry. By the inductive hypothesis $\max_i \le W_{r-1} \le M$, Jensen's inequality gives $W_r^{(a)}(m, N) \ge \max_i m_i$, while Lemma 1.1 applied to $\varphi(\theta) = \max_i \theta_i$ gives $W_r^{(a)}(m, N) \le M(m, N)$. Similarly, Lemma 1.1 yields
$$Q_r(a; m, N) = \mathbb{E}_\xi\big[M(m + \sqrt{v(N_a)}\xi e_a, N + e_a) - W_{r-1}(m + \sqrt{v(N_a)}\xi e_a, N + e_a)\big] = M(m, N) - W_r^{(a)}(m, N),$$
and taking $\min_a$ yields $V_r = M - W_r$. Continuity of each $W_r^{(a)}(\cdot, N)$ implies Borel measurability of $a_r^*(\cdot, N)$. $\square$

### 1.3. Realized Trajectory and Frequentist Simple Regret

For any integer $T \ge 3$, the realized state sequence $(\hat{\mu}(t), N(t))_{t=3}^T$ is defined recursively on $(\Omega, \mathcal{F}, \mathbb{P}_\mu)$ by:
- $N_i(3) := 1$ and $\hat{\mu}_i(3) := X_{i, 1} = \bar{X}_{i, 1}$ for $i \in \{1, 2, 3\}$;
- for $t = 3, \dots, T - 1$: choose $A_{t+1} := a_{T-t}^*(\hat{\mu}(t), N(t))$, set $N_i(t + 1) := N_i(t) + \mathbf{1}_{i = A_{t+1}}$, and $\hat{\mu}_i(t + 1) := \bar{X}_{i, N_i(t+1)}$;
- at $t = T$: recommend $J_T := \min \arg\max_{i \in \{1, 2, 3\}} \hat{\mu}_i(T)$.

By Lemma 1.2(3) and countable decomposition over the finite-count lattice $\mathbb{Z}_{\ge 1}^3$, every $(\hat{\mu}(t), N(t))$ and $J_T$ is measurable, and $0 \le \mu^* - \mu_{J_T} \le \Delta_{\max}$, so $R_\mu(T) = \mathbb{E}_\mu[\mu^* - \mu_{J_T}] \ge 0$ is well-defined and finite.

---

## 2. Part I: The Universal Deterministic Count-Cap Theorem

Fix any permutation $(X, Y, Z)$ of $\{1, 2, 3\}$. For $\theta = (\theta_1, \theta_2) \in \mathbb{R}^2$, let $m_{X, Y, Z}(\theta) \in \mathbb{R}^3$ be the vector with coordinates $X \mapsto 0$, $Y \mapsto \theta_1$, $Z \mapsto \theta_2$, and define the reduced $2$-dimensional Bellman functions
$$\widetilde{W}_r(\theta; N) := W_r\big(m_{X, Y, Z}(\theta), N\big) \quad (r \ge 0), \qquad \widetilde{W}_r^{(a)}(\theta; N) := W_r^{(a)}\big(m_{X, Y, Z}(\theta), N\big) \quad (r \ge 1, \, a \in \{X, Y, Z\}).$$
By translation equivariance (Lemma 1.2(1)), $W_r(m, N) = m_X + \widetilde{W}_r(m_Y - m_X, m_Z - m_X; N)$ and $W_r^{(a)}(m, N) = m_X + \widetilde{W}_r^{(a)}(m_Y - m_X, m_Z - m_X; N)$. Set $u_X := (1, 1)$, $u_Y := (1, 0)$, $u_Z := (0, 1)$ in $\mathbb{R}^2$, and $F(\theta) := \max(0, \theta_1, \theta_2)$.

**Lemma 2.1 (Reduced 2D Recursion and Directional Non-Affineness).** *For every $N \in \mathbb{Z}_{\ge 1}^3$ and $\theta \in \mathbb{R}^2$:*
1. *$\widetilde{W}_0(\theta; N) = F(\theta)$, and for every $r \ge 1$ and $a \in \{X, Y, Z\}$,*
   $$\widetilde{W}_r^{(a)}(\theta; N) = \mathbb{E}_{\xi \sim \mathcal{N}(0, 1)}\!\Big[ \widetilde{W}_{r-1}\big(\theta + \sqrt{v(N_a)}\,\xi u_a; \, N + e_a\big) \Big], \qquad \widetilde{W}_r(\theta; N) = \max_{a \in \{X, Y, Z\}} \widetilde{W}_r^{(a)}(\theta; N).$$
2. *For every $r \ge 0$, $\theta \mapsto \widetilde{W}_r(\theta; N)$ is convex on $\mathbb{R}^2$, $1$-Lipschitz in $\|\cdot\|_\infty$, and satisfies $F(\theta) \le \widetilde{W}_r(\theta; N) \le F(\theta) + 3$.*
3. *For every $r \ge 0$, $N \in \mathbb{Z}_{\ge 1}^3$, and $\theta_0 \in \mathbb{R}^2$, the univariate functions $t \mapsto \widetilde{W}_r(\theta_0 + t u_Y; N)$ and $t \mapsto \widetilde{W}_r(\theta_0 + t u_Z; N)$ are non-affine on $\mathbb{R}$.*

*Proof.*
1. Immediate for $a \in \{Y, Z\}$. For $a = X$, $m_{X,Y,Z}(\theta) + \sqrt{v(N_X)}\xi e_X = \sqrt{v(N_X)}\xi \mathbf{1} + m_{X,Y,Z}(\theta - \sqrt{v(N_X)}\xi u_X)$; applying translation equivariance, $\mathbb{E}[\xi] = 0$, and $-\xi \stackrel{d}{=} \xi$ gives the stated formula.
2. Immediate from Lemma 1.2(1)–(2).
3. Set $h(t) := \widetilde{W}_r(\theta_0 + t u_Y; N)$. By (2), $\max(0, \theta_{0,2}, \theta_{0,1} + t) \le h(t) \le \max(0, \theta_{0,2}, \theta_{0,1} + t) + 3$ for all $t \in \mathbb{R}$. If $h(t) = c_1 t + c_0$, boundedness as $t \to -\infty$ forces $c_1 = 0$, contradicting $h(t) \to +\infty$ as $t \to +\infty$. The proof for $u_Z$ is identical. $\square$

**Lemma 2.2 (Strict Gaussian Spreading for Non-Affine Convex Functions).** *Let $h : \mathbb{R} \to \mathbb{R}$ be convex and $1$-Lipschitz, and let $0 \le v_1 \le v_2$. Then*
$$\mathbb{E}_{X \sim \mathcal{N}(0, v_1)}[h(X)] \le \mathbb{E}_{Z \sim \mathcal{N}(0, v_2)}[h(Z)].$$
*Moreover, if $v_1 < v_2$ and $h$ is not affine on $\mathbb{R}$, then the inequality is strict:*
$$\mathbb{E}_{X \sim \mathcal{N}(0, v_1)}[h(X)] < \mathbb{E}_{Z \sim \mathcal{N}(0, v_2)}[h(Z)].$$

*Proof.* Set $\Delta v := v_2 - v_1 \ge 0$, and let $X \sim \mathcal{N}(0, v_1)$ and $Y \sim \mathcal{N}(0, \Delta v)$ be independent, so $X + Y \sim \mathcal{N}(0, v_2)$ and $-Y \stackrel{d}{=} Y$. By $1$-Lipschitzness of $h$, $h(X + Y)$, $h(X - Y)$, and $h(X)$ are integrable, and Fubini's theorem together with symmetry of $Y$ yields the exact midpoint-excess identity
$$\mathbb{E}[h(X + Y)] - \mathbb{E}[h(X)] = \mathbb{E}_X\!\Big[\mathbb{E}_Y\big[g(X, Y)\big]\Big], \qquad g(x, y) := \frac{h(x + y) + h(x - y)}{2} - h(x).$$
By convexity of $h$, $g(x, y) \ge 0$ for all $x, y \in \mathbb{R}$, proving the non-strict inequality.

Now assume $v_1 < v_2$ (so $\Delta v > 0$) and $h$ is not affine. We claim that for every fixed $x_0 \in \mathbb{R}$, there exists $y_0 \in \mathbb{R}$ with $g(x_0, y_0) > 0$. Indeed, suppose $g(x_0, y) = 0$ for all $y \in \mathbb{R}$, and set $f(u) := h(x_0 + u) - h(x_0)$. Then $f(0) = 0$, $f$ is convex on $\mathbb{R}$, and $f(-u) = -f(u)$ for all $u \in \mathbb{R}$. Setting $c := f(1)$, for any $u \in (0, 1]$ convexity of $f$ at $u = (1 - u) \cdot 0 + u \cdot 1$ gives $f(u) \le c u$, while convexity at $-u = (1 - u)\cdot 0 + u(-1)$ gives $-f(u) = f(-u) \le u f(-1) = -c u$, hence $f(u) = c u$; for $u > 1$, applying the same pair of inequalities to $1 = (1 - 1/u)\cdot 0 + (1/u)u$ and $-1 = (1 - 1/u)\cdot 0 + (1/u)(-u)$ again gives $f(u) = c u$. By oddness, $f(u) = c u$ for all $u \in \mathbb{R}$, so $h(t) = c t + (h(x_0) - c x_0)$ is affine, contradiction.

Thus for every $x \in \mathbb{R}$, the continuous nonnegative function $y \mapsto g(x, y)$ is strictly positive at some $y_0$, hence strictly positive on a nonempty open interval $(y_0 - \delta, y_0 + \delta)$. Since $\mathcal{N}(0, \Delta v)$ ($\Delta v > 0$) has a strictly positive Lebesgue density everywhere on $\mathbb{R}$, $\mathbb{E}_Y[g(x, Y)] > 0$ for every $x \in \mathbb{R}$. Integrating over $X$ gives $\mathbb{E}[h(X + Y)] - \mathbb{E}[h(X)] > 0$. $\square$

**Lemma 2.3 (Coordinatewise Monotonicity in Pull Counts).** *For every $r \ge 0$, $\theta \in \mathbb{R}^2$, and $N, N' \in \mathbb{Z}_{\ge 1}^3$ with $N_i \le N'_i$ for all $i \in \{1, 2, 3\}$, we have $\widetilde{W}_r(\theta; N) \ge \widetilde{W}_r(\theta; N')$.*

*Proof.* Induction on $r \ge 0$. Base case $r = 0$ is $\widetilde{W}_0(\theta; N) = F(\theta) = \widetilde{W}_0(\theta; N')$. For $r \ge 1$ and each $a \in \{X, Y, Z\}$, $N + e_a \le N' + e_a$ and $v(N_a) \ge v(N'_a)$, so the inductive hypothesis and Lemma 2.2 (applied to the convex $1$-Lipschitz line $t \mapsto \widetilde{W}_{r-1}(\theta + t u_a; N' + e_a)$) give $\widetilde{W}_r^{(a)}(\theta; N) \ge \widetilde{W}_r^{(a)}(\theta; N')$. Taking $\max_a$ completes the induction. $\square$

**Lemma 2.4 (Variance-Shift Lemma).** *For every integer $k \ge 0$, $\theta \in \mathbb{R}^2$, and $N \in \mathbb{Z}_{\ge 1}^3$,*
$$\widetilde{W}_k(\theta; N) \le \mathbb{E}_{R \sim \mathcal{N}(0, \, v(N_Y) - v(N_Y + k))}\!\Big[\widetilde{W}_k\big(\theta + R u_Y; \, N + e_Y\big)\Big],$$
*and symmetrically with $Z$ in place of $Y$ (where $\mathcal{N}(0, 0)$ is the point mass at $0$).*

*Proof.* By permutation symmetry of $Y$ and $Z$, it suffices to prove the inequality for $Y$ by induction on $k \ge 0$. For $k = 0$, $v(N_Y) - v(N_Y) = 0$ and $\widetilde{W}_0(\theta; N) = F(\theta) = \widetilde{W}_0(\theta; N + e_Y)$. For $k \ge 1$, set $s_j := v(N_Y + j)$ ($s_0 > s_1 > \dots > s_k > 0$) and let $R \sim \mathcal{N}(0, s_0 - s_k)$. Since $\mathbb{E}_R[\max_a f_a] \ge \max_a \mathbb{E}_R[f_a]$, it suffices to show $\widetilde{W}_k^{(a)}(\theta; N) \le \mathbb{E}_R[\widetilde{W}_k^{(a)}(\theta + R u_Y; N + e_Y)]$ for each $a \in \{X, Y, Z\}$:
- *Case $a \in \{X, Z\}$:* Here $(N + e_Y)_a = N_a$ and $(N + e_a)_Y = N_Y$. Let $\xi \sim \mathcal{N}(0, 1)$, $R' \sim \mathcal{N}(0, s_0 - s_{k-1})$, and $R \sim \mathcal{N}(0, s_0 - s_k)$ be independent, and write $\Delta_a := \sqrt{v(N_a)}\,\xi u_a$. For each fixed $\xi$, the inductive hypothesis at $(\theta + \Delta_a; N + e_a)$ followed by Lemma 2.2 (using $s_0 - s_{k-1} < s_0 - s_k$) yields
  $$\widetilde{W}_{k-1}(\theta + \Delta_a; N + e_a) \le \mathbb{E}_{R'}\big[\widetilde{W}_{k-1}(\theta + \Delta_a + R' u_Y; N + e_a + e_Y)\big] \le \mathbb{E}_R\big[\widetilde{W}_{k-1}(\theta + \Delta_a + R u_Y; N + e_a + e_Y)\big].$$
  Taking $\mathbb{E}_\xi$ and applying Fubini's theorem gives $\widetilde{W}_k^{(a)}(\theta; N) \le \mathbb{E}_R[\widetilde{W}_k^{(a)}(\theta + R u_Y; N + e_Y)]$.
- *Case $a = Y$:* Let $G_0 \sim \mathcal{N}(0, s_0)$, $G_1 \sim \mathcal{N}(0, s_1)$, $R \sim \mathcal{N}(0, s_0 - s_k)$, and $R'' \sim \mathcal{N}(0, s_1 - s_k)$ be independent. Applying the inductive hypothesis at $(\theta + G_0 u_Y; N + e_Y)$ (where $(N + e_Y)_Y = N_Y + 1$ gives variance shift $s_1 - s_k$), taking $\mathbb{E}_{G_0}$ via Fubini, and using the exact variance identity $G_0 + R'' \sim \mathcal{N}(0, s_0 + s_1 - s_k) \stackrel{d}{=} R + G_1$ gives
  $$\widetilde{W}_k^{(Y)}(\theta; N) \le \mathbb{E}_{G_0, R''}\big[\widetilde{W}_{k-1}(\theta + (G_0 + R'') u_Y; N + 2 e_Y)\big] = \mathbb{E}_{R, G_1}\big[\widetilde{W}_{k-1}(\theta + (R + G_1) u_Y; N + 2 e_Y)\big] = \mathbb{E}_R\big[\widetilde{W}_k^{(Y)}(\theta + R u_Y; N + e_Y)\big].$$
Taking $\max_{a \in \{X, Y, Z\}}$ completes the induction. $\square$

**Corollary 2.5 (Endpoint Variance Lower Bound).** *For every $r \ge 1$, $\theta_0 \in \mathbb{R}^2$, and $N \in \mathbb{Z}_{\ge 1}^3$,*
$$\mathbb{E}_{\xi \sim \mathcal{N}(0, 1)}\!\Big[\widetilde{W}_{r-1}\big(\theta_0 + \sqrt{v(N_Y + r - 1)}\,\xi u_Y; \, N\big)\Big] \le \widetilde{W}_r^{(Y)}(\theta_0; N),$$
*and symmetrically for $Z$.*

*Proof.* Let $H \sim \mathcal{N}(0, v(N_Y + r - 1))$ and $R \sim \mathcal{N}(0, v(N_Y) - v(N_Y + r - 1))$ be independent. Applying Lemma 2.4 with $k = r - 1$ at $\theta = \theta_0 + H u_Y$, taking $\mathbb{E}_H$, and noting $H + R \sim \mathcal{N}(0, v(N_Y))$ gives the bound. $\square$

**Theorem 2.6 (Universal Count-Cap Theorem).** *Let $(X, Y, Z)$ be any permutation of $\{1, 2, 3\}$, $(m, N) \in \mathbb{R}^3 \times \mathbb{Z}_{\ge 1}^3$, and $r \ge 1$. If*
$$\sqrt{N_X(N_X + 1)} > \sqrt{(N_Y + r - 1)(N_Y + r)} + \sqrt{(N_Z + r - 1)(N_Z + r)},$$
*then $W_r^{(X)}(m, N) < \max\big(W_r^{(Y)}(m, N), W_r^{(Z)}(m, N)\big)$—equivalently, $Q_r(X; m, N) > \min\big(Q_r(Y; m, N), Q_r(Z; m, N)\big)$—so arm $X$ is strictly suboptimal with $r$ pulls remaining.*

*Proof.* Set $\theta_0 := (m_Y - m_X, m_Z - m_X)$ and $G(\theta) := \widetilde{W}_{r-1}(\theta; N)$. Write
$$A := \frac{1}{\sqrt{v(N_X)}} = \sqrt{N_X(N_X + 1)}, \qquad B := \frac{1}{\sqrt{v(N_Y + r - 1)}}, \qquad C := \frac{1}{\sqrt{v(N_Z + r - 1)}},$$
so $A > B + C > 0$. Set $p := \frac{B}{B + C} \in (0, 1)$, $1 - p = \frac{C}{B + C}$, and
$$\sigma_1 := \frac{1}{p A} = \frac{B + C}{A B} < \frac{1}{B} = \sqrt{v(N_Y + r - 1)}, \qquad \sigma_2 := \frac{1}{(1 - p) A} = \frac{B + C}{A C} < \frac{1}{C} = \sqrt{v(N_Z + r - 1)}.$$
Because $\sqrt{v(N_X)}\,\xi u_X = \frac{\xi}{A}(1, 1) = p (\sigma_1 \xi u_Y) + (1 - p)(\sigma_2 \xi u_Z)$ pointwise for every $\xi \in \mathbb{R}$:
1. By Lemma 2.3 ($N + e_X \ge N$), $\widetilde{W}_r^{(X)}(\theta_0; N) \le \mathbb{E}_\xi[G(\theta_0 + \sqrt{v(N_X)}\,\xi u_X)]$.
2. By convexity of $G$ (Lemma 2.1(2)), $\mathbb{E}_\xi[G(\theta_0 + \sqrt{v(N_X)}\,\xi u_X)] \le p\,\mathbb{E}_\xi[G(\theta_0 + \sigma_1 \xi u_Y)] + (1 - p)\,\mathbb{E}_\xi[G(\theta_0 + \sigma_2 \xi u_Z)]$.
3. By Lemma 2.1(3) and the strict part of Lemma 2.2 (using $\sigma_1^2 < v(N_Y + r - 1)$ and $\sigma_2^2 < v(N_Z + r - 1)$),
   $$\mathbb{E}_\xi[G(\theta_0 + \sigma_1 \xi u_Y)] < \mathbb{E}_\xi\big[G(\theta_0 + \sqrt{v(N_Y + r - 1)}\,\xi u_Y)\big], \qquad \mathbb{E}_\xi[G(\theta_0 + \sigma_2 \xi u_Z)] < \mathbb{E}_\xi\big[G(\theta_0 + \sqrt{v(N_Z + r - 1)}\,\xi u_Z)\big].$$
4. By Corollary 2.5, these two expectations are bounded above by $\widetilde{W}_r^{(Y)}(\theta_0; N)$ and $\widetilde{W}_r^{(Z)}(\theta_0; N)$.

Combining steps 1–4 gives $\widetilde{W}_r^{(X)}(\theta_0; N) < p\,\widetilde{W}_r^{(Y)}(\theta_0; N) + (1 - p)\,\widetilde{W}_r^{(Z)}(\theta_0; N) \le \max(\widetilde{W}_r^{(Y)}(\theta_0; N), \widetilde{W}_r^{(Z)}(\theta_0; N))$. $\square$

**Corollary 2.7 (Deterministic Count Bounds).** *For every integer $T \ge 3$, every realization of the observations, every tie-breaking rule among exact Bayes optimal actions, and every arm $X \in \{1, 2, 3\}$,*
$$3 N_X(T) < 2 T \quad \left(\text{i.e., } N_X(T) < \frac{2}{3} T\right),$$
*and consequently the second-largest final pull count satisfies $N_{(2)}(T) > \frac{1}{6} T$.*

*Proof.* If $N_X(T) = 1$, then $3 N_X(T) = 3 < 6 \le 2 T$. Otherwise $N_X(T) \ge 2$; let $t \in \{3, \dots, T - 1\}$ be the last state before arm $X$ is selected (so $A_{t+1} = X$, $N_X(t) = N_X(T) - 1 \ge 1$, and $r := T - t \ge 1$ pulls remain). All $r - 1$ pulls after step $t + 1$ go to $\{Y, Z\} = \{1, 2, 3\} \setminus \{X\}$, so $N_Y(t) + N_Z(t) + (r - 1) = T - N_X(T)$ and (since $N_Y(t), N_Z(t) \ge 1$) $r \le T - N_X(T) - 1$. Optimality of $X$ at time $t$ and Theorem 2.6 force
$$\sqrt{N_X(t)(N_X(t) + 1)} \le \sqrt{(N_Y(t) + r - 1)(N_Y(t) + r)} + \sqrt{(N_Z(t) + r - 1)(N_Z(t) + r)}.$$
Since $a < \sqrt{a(a + 1)}$ and $\sqrt{(b - 1)b} < b - \frac{1}{2}$ for all $a, b \ge 1$,
$$N_X(T) - 1 = N_X(t) < \left(N_Y(t) + r - \frac{1}{2}\right) + \left(N_Z(t) + r - \frac{1}{2}\right) = \big(N_Y(t) + N_Z(t) + r - 1\big) + r \le 2\big(T - N_X(T)\big) - 1,$$
yielding $3 N_X(T) < 2 T$. Finally, $2 N_{(2)}(T) \ge N_{(2)}(T) + N_{(3)}(T) = T - N_{(1)}(T) > \frac{1}{3} T$ gives $N_{(2)}(T) > \frac{1}{6} T$. $\square$

---

## 3. Part II: Exact Two-Arm Reduction and Quantitative Margin

Fix any permutation $(X, Y, Z)$ of $\{1, 2, 3\}$. Define the auxiliary two-arm Bellman recursion $(W_r^{\{X, Z\}}, W_r^{\{X, Z\}, (a)})$ on $\mathbb{R}^3 \times \mathbb{Z}_{\ge 1}^3$ (where pulling arm $Y$ does not change the terminal payoff $\max(m_X, m_Z)$):
$$W_0^{\{X, Z\}}(m, N) := \max(m_X, m_Z),$$
and for $r \ge 1$ and $a \in \{X, Y, Z\}$,
$$W_r^{\{X, Z\}, (a)}(m, N) := \mathbb{E}_{\xi \sim \mathcal{N}(0, 1)}\!\Big[W_{r-1}^{\{X, Z\}}\big(m + \sqrt{v(N_a)}\,\xi e_a, \, N + e_a\big)\Big], \qquad W_r^{\{X, Z\}}(m, N) := \max_{a \in \{X, Y, Z\}} W_r^{\{X, Z\}, (a)}(m, N).$$
Define the posterior dominance error of arm $Y$ relative to arm $X$ at $(m, N)$ by
$$\varepsilon_{Y, X}(m, N) := \mathbb{E}_{\theta \sim \Pi_{m, N}}\!\big[(\theta_Y - \theta_X)_+\big].$$

**Lemma 3.1 (One-Sided Two-Arm Bellman Sandwich).** *For every $(m, N) \in \mathbb{R}^3 \times \mathbb{Z}_{\ge 1}^3$:*
1. *For all $r \ge 0$, $W_r^{\{X, Z\}}(\cdot, N)$ (and $W_r^{\{X, Z\}, (a)}(\cdot, N)$ for $r \ge 1$) is finite and $1$-Lipschitz in $\|\cdot\|_\infty$, hence continuous and $\mathcal{N}(0, 1)$-integrable along every coordinate line.*
2. *For all $r \ge 0$, $0 \le W_r(m, N) - W_r^{\{X, Z\}}(m, N) \le \varepsilon_{Y, X}(m, N)$, and for all $r \ge 1$ and $a \in \{X, Y, Z\}$,*
   $$0 \le W_r^{(a)}(m, N) - W_r^{\{X, Z\}, (a)}(m, N) \le \varepsilon_{Y, X}(m, N).$$
3. *If $m_X - m_Y \ge d > 0$, then with $\sigma^2 := \frac{1}{N_X} + \frac{1}{N_Y}$,*
   $$\varepsilon_{Y, X}(m, N) = \sigma \, \psi\!\left(\frac{m_X - m_Y}{\sigma}\right) \le \frac{1}{\sqrt{\pi}} \exp\!\left(-\frac{d^2}{2 \sigma^2}\right).$$

*Proof.*
1. Immediate induction on $r \ge 0$, identical to Lemma 1.2(1).
2. Induction on $r \ge 0$. At $r = 0$, Jensen's inequality gives
   $$0 \le \max(m_X, m_Y, m_Z) - \max(m_X, m_Z) = \big(m_Y - \max(m_X, m_Z)\big)_+ \le (m_Y - m_X)_+ \le \mathbb{E}_{\Pi_{m, N}}[(\theta_Y - \theta_X)_+] = \varepsilon_{Y, X}(m, N).$$
   For $r \ge 1$ and any $a \in \{X, Y, Z\}$, integrating the inductive hypothesis against $\xi \sim \mathcal{N}(0, 1)$ and applying Lemma 1.1 to $\varphi(\theta) = (\theta_Y - \theta_X)_+$ gives
   $$0 \le W_r^{(a)}(m, N) - W_r^{\{X, Z\}, (a)}(m, N) \le \mathbb{E}_\xi\big[\varepsilon_{Y, X}(m + \sqrt{v(N_a)}\,\xi e_a, N + e_a)\big] = \varepsilon_{Y, X}(m, N).$$
   Taking $\max_{a \in \{X, Y, Z\}}$ preserves both inequalities.
3. Under $\Pi_{m, N}$, $\theta_Y - \theta_X \sim \mathcal{N}(m_Y - m_X, \sigma^2)$, so $\varepsilon_{Y, X}(m, N) = \sigma\,\psi((m_X - m_Y)/\sigma)$. Since $\psi$ is decreasing, $\psi(u) < \phi(u)$ for $u > 0$, and $\sigma = \sqrt{1/N_X + 1/N_Y} \le \sqrt{2}$, we obtain $\varepsilon_{Y, X}(m, N) \le \frac{\sigma}{\sqrt{2\pi}} e^{-d^2/(2\sigma^2)} \le \pi^{-1/2} e^{-d^2/(2\sigma^2)}$. $\square$

For $n_X, n_Z \in \mathbb{Z}_{\ge 1}$ and $r \ge 0$, define
$$\sigma^2(n_X, n_Z) := \frac{1}{n_X} + \frac{1}{n_Z}, \qquad \sigma_*^2(n_X, n_Z; r) := \min_{0 \le k_X \le r} \left(\frac{1}{n_X + k_X} + \frac{1}{n_Z + r - k_X}\right),$$
$$v_*(n_X, n_Z; r) := \sigma^2(n_X, n_Z) - \sigma_*^2(n_X, n_Z; r) \ge 0, \qquad h(\delta, v) := \frac{1}{2} \mathbb{E}_{\xi \sim \mathcal{N}(0, 1)}\big[|\delta + \sqrt{v}\,\xi|\big].$$

**Lemma 3.2 (Exact Closed Form of $W_r^{\{X, Z\}}$).**
1. *For every $\delta \in \mathbb{R}$, $h(\delta, 0) = \frac{1}{2}|\delta|$, and for $v > 0$, $h(\delta, v) = \frac{1}{2}|\delta| + \sqrt{v}\,\psi(|\delta|/\sqrt{v})$. Furthermore, $v \mapsto h(\delta, v)$ is non-decreasing on $[0, \infty)$, and for all $0 < v_1 \le v_2$,*
   $$h(\delta, v_2) - h(\delta, v_1) = \int_{v_1}^{v_2} \frac{1}{2\sqrt{u}} \phi\!\left(\frac{|\delta|}{\sqrt{u}}\right) du.$$
2. *For every $r \ge 0$ and $(m, N) \in \mathbb{R}^3 \times \mathbb{Z}_{\ge 1}^3$,*
   $$W_r^{\{X, Z\}}(m, N) = \frac{m_X + m_Z}{2} + h\big(m_X - m_Z, \, v_*(N_X, N_Z; r)\big),$$
   *and for every $r \ge 1$ and $a \in \{X, Y, Z\}$,*
   $$W_r^{\{X, Z\}, (a)}(m, N) = \frac{m_X + m_Z}{2} + h\big(m_X - m_Z, \, v_a(N_X, N_Z; r)\big),$$
   *where $v_X := \sigma^2(N_X, N_Z) - \sigma_*^2(N_X + 1, N_Z; r - 1)$, $v_Z := \sigma^2(N_X, N_Z) - \sigma_*^2(N_X, N_Z + 1; r - 1)$, and $v_Y := v_*(N_X, N_Z; r - 1)$.*

*Proof.*
1. By symmetry of $\xi$, assume $\delta \ge 0$. For $v > 0$, $|\delta + \sqrt{v}\xi| = (\delta + \sqrt{v}\xi) + 2\sqrt{v}(-\xi - \delta/\sqrt{v})_+$ gives $h(\delta, v) = \frac{1}{2}\delta + \sqrt{v}\psi(\delta/\sqrt{v})$. Differentiating with $\psi'(x) = -\bar{\Phi}(x)$ yields
   $$\frac{\partial h}{\partial v}(\delta, v) = \frac{1}{2\sqrt{v}}\psi\!\left(\frac{\delta}{\sqrt{v}}\right) + \sqrt{v}\left(-\bar{\Phi}\!\left(\frac{\delta}{\sqrt{v}}\right)\right)\left(-\frac{\delta}{2 v^{3/2}}\right) = \frac{1}{2\sqrt{v}}\phi\!\left(\frac{\delta}{\sqrt{v}}\right) > 0.$$
   The Fundamental Theorem of Calculus yields the integral formula, and $h(\delta, v) \ge \frac{1}{2}|\delta| = h(\delta, 0)$ yields monotonicity on $[0, \infty)$.
2. Note first that $\sigma_*^2(n_X, n_Z; r) = \min\big(\sigma_*^2(n_X + 1, n_Z; r - 1), \sigma_*^2(n_X, n_Z; r - 1), \sigma_*^2(n_X, n_Z + 1; r - 1)\big)$ for all $r \ge 1$ (since $n \mapsto 1/n$ is decreasing, allowing $k_X + k_Z \le r$ attains the same minimum as $k_X + k_Z = r$), so $v_*(N_X, N_Z; r) = \max(v_X, v_Y, v_Z)$. By induction on $r \ge 0$: the base case $r = 0$ is $\frac{m_X + m_Z}{2} + \frac{|m_X - m_Z|}{2} = \max(m_X, m_Z)$. For $r \ge 1$:
   - Pulling $Y$ leaves $m_X, m_Z, N_X, N_Z$ unchanged, giving $v_Y = v_*(N_X, N_Z; r - 1)$.
   - Pulling $X$ adds $\sqrt{v(N_X)}\,\xi$ to $m_X$; with independent $\eta \sim \mathcal{N}(0, 1)$, Fubini's theorem and $\mathbb{E}[\xi] = 0$ show that $\sqrt{v(N_X)}\,\xi + \sqrt{v_*(N_X + 1, N_Z; r - 1)}\,\eta$ is centered Gaussian with variance $v(N_X) + v_*(N_X + 1, N_Z; r - 1) = v_X$.
   - Pulling $Z$ symmetrically gives variance $v_Z$.
   Taking $\max_{a \in \{X, Y, Z\}}$ and using monotonicity of $v \mapsto h(\delta, v)$ completes the induction. $\square$

**Lemma 3.3 (Quantitative Two-Arm Margin Lower Bound).** *Let $(m, N) \in \mathbb{R}^3 \times \mathbb{Z}_{\ge 1}^3$ and $r \ge 1$, and assume $N_Z + r \le \frac{1}{2} N_X$. Set $\delta := |m_X - m_Z|$. Then for both $a \in \{X, Y\}$,*
$$W_r^{\{X, Z\}, (Z)}(m, N) - W_r^{\{X, Z\}, (a)}(m, N) \ge \frac{1}{4\sqrt{2\pi}\,(N_Z + r)^2} \exp\!\left(-\frac{\delta^2 N_Z(N_Z + r)}{r}\right).$$

*Proof.* For any integers $n_X, n_Z \ge 1$ and $k \ge 0$ with $n_Z + k \le n_X$, any $0 \le k_X \le k$ satisfies
$$\left(\frac{1}{n_X + k_X} + \frac{1}{n_Z + k - k_X}\right) - \left(\frac{1}{n_X} + \frac{1}{n_Z + k}\right) = \frac{k_X}{(n_Z + k - k_X)(n_Z + k)} - \frac{k_X}{n_X(n_X + k_X)} \ge 0$$
because $n_Z + k - k_X \le n_Z + k \le n_X \le n_X + k_X$. Thus $\sigma_*^2(n_X, n_Z; k) = \frac{1}{n_X} + \frac{1}{n_Z + k}$.

Under $N_Z + r \le \frac{1}{2} N_X < N_X$, all three subproblems at horizon $r - 1$ satisfy this condition, giving
$$v_Z = \frac{1}{N_Z} - \frac{1}{N_Z + r} = \frac{r}{N_Z(N_Z + r)}, \qquad v_X = \left(\frac{1}{N_Z} - \frac{1}{N_Z + r - 1}\right) + \left(\frac{1}{N_X} - \frac{1}{N_X + 1}\right), \qquad v_Y = \frac{1}{N_Z} - \frac{1}{N_Z + r - 1}.$$
Hence $0 \le v_Y < v_X$, and since $(N_Z + r - 1)(N_Z + r) < (N_Z + r)^2 \le \frac{1}{4} N_X^2 < \frac{1}{4} N_X(N_X + 1)$,
$$v_Z - v_X = \frac{1}{(N_Z + r - 1)(N_Z + r)} - \frac{1}{N_X(N_X + 1)} > \frac{3}{4(N_Z + r)^2} > 0.$$
Set $u_0 := \max(v_X, \frac{1}{2} v_Z) \in [v_X, v_Z)$. Then $v_Z - u_0 \ge \min\!\big(v_Z - v_X, \frac{1}{2} v_Z\big) \ge \frac{1}{2(N_Z + r)^2}$ (using $r \ge 1$ and $N_Z < N_Z + r$). On $[u_0, v_Z]$, we have $u \le v_Z < \frac{1}{N_Z} \le 1$ (so $\frac{1}{2\sqrt{u}} \ge \frac{1}{2}$) and $u \ge \frac{1}{2} v_Z = \frac{r}{2 N_Z(N_Z + r)}$ (so $\frac{\delta^2}{2 u} \le \frac{\delta^2 N_Z(N_Z + r)}{r}$). By Lemma 3.2(1)–(2), for both $a \in \{X, Y\}$,
$$W_r^{\{X, Z\}, (Z)}(m, N) - W_r^{\{X, Z\}, (a)}(m, N) \ge h(\delta, v_Z) - h(\delta, v_X) \ge \int_{u_0}^{v_Z} \frac{1}{2\sqrt{2\pi}} \exp\!\left(-\frac{\delta^2 N_Z(N_Z + r)}{r}\right) du \ge \frac{1}{4\sqrt{2\pi}\,(N_Z + r)^2} \exp\!\left(-\frac{\delta^2 N_Z(N_Z + r)}{r}\right). \quad \square$$

---

## 4. Proof of the Main Theorem

Fix $\mu \in \mathcal{D}$ with unique optimal arm $i^* := \arg\max_{i \in \{1, 2, 3\}} \mu_i$, $\Delta_{\min} = \min_{i \ne j} |\mu_i - \mu_j| > 0$, and $\Delta_{\max} = \max_{i \ne j} |\mu_i - \mu_j| \ge 2\Delta_{\min}$. Set
$$\beta := \frac{1}{12}, \qquad \alpha := \frac{\Delta_{\min}^2}{12288\,\Delta_{\max}^2}, \qquad \eta := \frac{\alpha\,\Delta_{\min}^2}{16} = \frac{\Delta_{\min}^4}{196608\,\Delta_{\max}^2}, \qquad T_0(\mu) := \max\!\left(\left\lceil \frac{2}{\alpha} \right\rceil, \; \left\lceil \frac{2 \cdot 10^9}{\Delta_{\min}^6} \right\rceil\right).$$

**Step 1 (Constant inequalities).** Since $\Delta_{\min} / \Delta_{\max} \le \frac{1}{2}$:
1. $\alpha \le \frac{1}{49152} < \frac{1}{72} = \frac{\beta}{6}$.
2. $\sqrt{\eta / \beta} < \sqrt{\eta / \alpha} = \frac{\Delta_{\min}}{4}$.
3. $16 \alpha \Delta_{\max}^2 = \frac{\Delta_{\min}^2}{768}$ and $4\eta \le \frac{\Delta_{\min}^2}{196608} < \frac{\Delta_{\min}^2}{768}$, so $16\alpha\Delta_{\max}^2 + 4\eta < \frac{\Delta_{\min}^2}{384}$.
4. For every $T \ge T_0(\mu)$, we have $\alpha T \ge 2$ (hence $T \ge 2/\alpha \ge 98304 \ge 4$), and writing $x := \frac{\Delta_{\min}^2}{384} T > 0$, using $e^x > \frac{x^3}{6}$ and $24\sqrt{2}\cdot 384^3 < 1.922 \cdot 10^9 < 2 \cdot 10^9$,
   $$\frac{1}{4\sqrt{2}\,T^2} \exp\!\left(\frac{\Delta_{\min}^2}{384} T\right) > \frac{x^3}{24\sqrt{2}\,T^2} = \frac{\Delta_{\min}^6 T}{24\sqrt{2}\cdot 384^3} > \frac{\Delta_{\min}^6 T}{2 \cdot 10^9} \ge 1.$$

**Step 2 (Uniform sample-mean concentration event $\mathcal{E}_T(\eta)$).** Fix an integer $T \ge T_0(\mu)$ and define
$$\mathcal{E}_T(\eta) := \left\{\omega \in \Omega : \forall i \in \{1, 2, 3\},\; \forall n \in \{1, \dots, T\},\; n (\bar{X}_{i, n}(\omega) - \mu_i)^2 \le \eta T\right\}.$$
For $G \sim \mathcal{N}(0, 1)$ and $u \ge 0$, $\mathbb{P}(G > u) = \int_0^\infty \phi(u + y)\,dy \le e^{-u^2/2} \int_0^\infty \phi(y)\,dy = \frac{1}{2} e^{-u^2/2}$, so $\mathbb{P}(|G| > u) \le e^{-u^2/2}$. Since $\sqrt{n}(\bar{X}_{i, n} - \mu_i) \sim \mathcal{N}(0, 1)$ for each of the $3T$ pairs $(i, n)$, a union bound gives
$$\mathbb{P}_\mu\big(\mathcal{E}_T(\eta)^c\big) \le 3 T \exp\!\left(-\frac{\eta}{2} T\right).$$
Moreover, on $\mathcal{E}_T(\eta)$, $|\hat{\mu}_i(t) - \mu_i| \le \sqrt{\eta T / N_i(t)}$ for every $t \in \{3, \dots, T\}$ and $i \in \{1, 2, 3\}$.

**Step 3 (Late-window starvation exclusion on $\mathcal{E}_T(\eta)$).** Suppose for contradiction that on some $\omega \in \mathcal{E}_T(\eta)$ an arm has final count $< \alpha T$. Let $Z$ attain $N_Z(T) = \min_i N_i(T) < \alpha T$, and order the remaining two arms $X, Y$ so that $\mu_X > \mu_Y$ (hence $\mu_X - \mu_Y \ge \Delta_{\min}$). By Corollary 2.7, $N_X(T) > \frac{1}{6} T = 2\beta T$ and $N_Y(T) > 2\beta T$.

Consider the late time window
$$\mathcal{W}_T := \big\{t \in \mathbb{Z} : T - \lfloor 2\alpha T \rfloor \le t \le T - \lfloor \alpha T \rfloor\big\}.$$
Because $\alpha T \ge 2$ and $2\alpha < \frac{1}{36}$, we have $\mathcal{W}_T \subseteq \{3, \dots, T - 1\}$ and $|\mathcal{W}_T| = \lfloor 2\alpha T \rfloor - \lfloor \alpha T \rfloor + 1 \ge \lfloor \alpha T \rfloor + 1 > \alpha T$. Fix any $t \in \mathcal{W}_T$, let $r := T - t \in [\lfloor \alpha T \rfloor, \lfloor 2\alpha T \rfloor]$, and let $s_t := (\hat{\mu}(t), N(t))$. Then:
- $N_X(t) \ge N_X(T) - r > 2\beta T - 2\alpha T > \beta T$, and likewise $N_Y(t) > \beta T$.
- $N_Z(t) \le N_Z(T) \le \lfloor \alpha T \rfloor \le r$, hence $\frac{N_Z(t) + r}{r} \le 2$ and $N_Z(t) + r < 3\alpha T < \min\!\big(\frac{1}{2} N_X(t), \, T\big)$.
- On $\mathcal{E}_T(\eta)$, $|\hat{\mu}_X(t) - \mu_X| < \frac{\Delta_{\min}}{4}$ and $|\hat{\mu}_Y(t) - \mu_Y| < \frac{\Delta_{\min}}{4}$, so $\hat{\mu}_X(t) - \hat{\mu}_Y(t) \ge \frac{\Delta_{\min}}{2} > 0$, and $\frac{1}{N_X(t)} + \frac{1}{N_Y(t)} < \frac{24}{T}$. By Lemma 3.1(3) with $d = \frac{\Delta_{\min}}{2}$,
  $$\varepsilon_{Y, X}(s_t) \le \frac{1}{\sqrt{\pi}} \exp\!\left(-\frac{\Delta_{\min}^2}{192} T\right).$$
- Setting $\delta := |\hat{\mu}_X(t) - \hat{\mu}_Z(t)|$, on $\mathcal{E}_T(\eta)$ we have $\delta \le \frac{\Delta_{\min}}{4} + \Delta_{\max} + \sqrt{\eta T / N_Z(t)} \le 2\Delta_{\max} + \sqrt{\eta T / N_Z(t)}$, so by $(u + w)^2 \le 2u^2 + 2w^2$, $N_Z(t) < \alpha T$, and Step 1(3),
  $$\frac{\delta^2 N_Z(t)(N_Z(t) + r)}{r} \le 2 N_Z(t)\delta^2 \le 2 N_Z(t)\!\left(8\Delta_{\max}^2 + \frac{2\eta T}{N_Z(t)}\right) < (16\alpha\Delta_{\max}^2 + 4\eta) T < \frac{\Delta_{\min}^2}{384} T.$$
  Applying Lemma 3.3 (with $N_Z(t) + r < T$), for both $a \in \{X, Y\}$,
  $$W_r^{\{X, Z\}, (Z)}(s_t) - W_r^{\{X, Z\}, (a)}(s_t) \ge \frac{1}{4\sqrt{2\pi}\,T^2} \exp\!\left(-\frac{\Delta_{\min}^2}{384} T\right).$$

Combining Lemma 3.1(2) with Step 1(4) gives, for both $a \in \{X, Y\}$,
$$W_r^{(Z)}(s_t) - W_r^{(a)}(s_t) \ge \frac{1}{\sqrt{\pi}} \exp\!\left(-\frac{\Delta_{\min}^2}{192} T\right) \left[\frac{1}{4\sqrt{2}\,T^2} \exp\!\left(\frac{\Delta_{\min}^2}{384} T\right) - 1\right] > 0.$$
Thus arm $Z$ is the *unique* Bayes optimal action at every $t \in \mathcal{W}_T$, forcing $N_Z(T) \ge 1 + |\mathcal{W}_T| > \alpha T$, contradicting $N_Z(T) < \alpha T$. Hence $N_i(T) \ge \alpha T$ for every $i \in \{1, 2, 3\}$ on $\mathcal{E}_T(\eta)$.

**Step 4 (Exponential regret bound and Lebesgue-a.e. rate).** On $\mathcal{E}_T(\eta)$, since $N_i(T) \ge \alpha T$ for all $i$,
$$|\hat{\mu}_i(T) - \mu_i| \le \sqrt{\frac{\eta}{\alpha}} = \frac{\Delta_{\min}}{4} \qquad \forall i \in \{1, 2, 3\},$$
so $\hat{\mu}_{i^*}(T) - \hat{\mu}_j(T) \ge \frac{\Delta_{\min}}{2} > 0$ for all $j \ne i^*$. Therefore $J_T = i^*$ and $\mu^* - \mu_{J_T} = 0$ on $\mathcal{E}_T(\eta)$. Since $0 \le \mu^* - \mu_{J_T} \le \Delta_{\max}$ everywhere, Step 2 yields for all $T \ge T_0(\mu)$:
$$R_\mu(T) = \mathbb{E}_\mu[\mu^* - \mu_{J_T}] \le \Delta_{\max} \, \mathbb{P}_\mu\big(\mathcal{E}_T(\eta)^c\big) \le 3 \Delta_{\max} \, T \exp\!\left(-\frac{\eta}{2} T\right) = 3 \Delta_{\max} \, T \exp\!\left(-\frac{\Delta_{\min}^4}{393216\,\Delta_{\max}^2} T\right).$$
With the convention $-\log 0 = +\infty$, for every $T \ge T_0(\mu)$ we have $-\frac{1}{T}\log R_\mu(T) \ge \frac{\eta}{2} - \frac{\log(3\Delta_{\max} T)}{T}$. Taking $\liminf_{T \to \infty}$ yields
$$\liminf_{T \to \infty} -\frac{1}{T} \log R_\mu(T) \ge \frac{\Delta_{\min}^4}{393216\,\Delta_{\max}^2} > 0 \qquad \forall\,\mu \in \mathcal{D}.$$
Finally, $\mathbb{R}^3 \setminus \mathcal{D} = \bigcup_{1 \le i < j \le 3} \{\mu \in \mathbb{R}^3 : \mu_i = \mu_j\}$ is the union of three proper $2$-dimensional linear subspaces of $\mathbb{R}^3$, each of $3$-dimensional Lebesgue measure zero. Therefore $\liminf_{T \to \infty} -\frac{1}{T}\log R_\mu(T) > 0$ holds for Lebesgue-almost every $\mu \in \mathbb{R}^3$. $\blacksquare$

---

## 5. Geometry of the Exceptional Set and Open Directions

Our theorem and Komiyama & Gharat's Theorem 2 together paint a sharp geometric picture of the exact $3$-arm Gaussian Bayes optimal policy across $\mathbb{R}^3$:
- **Pairwise-distinct means ($\mu \in \mathcal{D}$, full Lebesgue measure):** Every instance converges exponentially fast, with explicit lower rate $\ge \Delta_{\min}^4 / (393216\,\Delta_{\max}^2) > 0$, independent of tie-breaking.
- **Tied suboptimal arms ($\{\mu_i = \mu_j < \mu_k\}$, measure zero):** Komiyama & Gharat (Theorem 2) prove that every Bayes optimal policy has simple regret bounded below by a negative power of $T$ along sufficiently large odd horizons, so $\liminf_{T \to \infty} -\frac{1}{T}\log R_\mu(T) = 0$.
- **All arms tied ($\{\mu_1 = \mu_2 = \mu_3\}$, measure zero):** Every policy trivially has $R_\mu(T) = 0$ and $-\log 0 = +\infty$.
- **Tied optimal arms ($\{\mu_k < \mu_i = \mu_j\}$, measure zero):** Neither Theorem 2 nor our theorem requires analyzing this remaining measure-zero half-plane (where only recommending the single strictly inferior arm $k$ incurs positive loss).

Two natural research questions remain open beyond the scope of FRL-450: (i) determining whether the exact exponential rate of the $3$-arm Bayes optimal policy on $\mathcal{D}$ approaches the optimal frequentist large-deviations exponent or exhibits a strict constant-factor gap, and (ii) extending the Universal Count-Cap Theorem and two-arm reduction to general $K \ge 4$ arms and proper conjugate Gaussian or non-Gaussian exponential-family priors.
