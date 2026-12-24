# Adaptive level sampling cannot certify a predetermined last iterate

**No.** Under the [frozen FRL-220 v2 specification](../../../../../FrontierRL-public/questions/FRL-220/v2/question.json) of simultaneous two-timescale stochastic gradient descent–ascent (Algorithm 1 of Monette et al., 2025), no deterministic choice of constant step sizes $(\eta_x, \eta_y)$, batch sizes $(b_x, b_y)$, and terminal horizon $K$ made from public problem bounds and target accuracy $\varepsilon$ alone can guarantee $\mathbb{E}\,\|\nabla \Phi(x_K)\|_2 \le \varepsilon$ uniformly over compatible instances and initializations.

We prove two theorems:
1. **Theorem 1 (Lean-certified minimal $C^\infty$ refutation):** For the concrete valid public bounds $N=H=d=|S|=|O|=1$, $|A|=2$, $\gamma=1/2$, $\alpha=\xi=R_{\max}=L_1=L_2=\Delta_0=1$, $\zeta=1/4$, and $\varepsilon = 1/5$, a single fixed $C^\infty$ rational POMDP instance forces $|\Phi'(x_K)| > 1/5$ **deterministically on every sample path** (hence $\mathbb{E}\,|\Phi'(x_K)| > 1/5$) for every $(\eta_x, \eta_y, b_x, b_y, K)$ from the compatible initialization $x_0 = \frac{1}{2}(1+\eta_x)^{-K}$.
2. **Theorem 2 (General parametric refutation):** The identical dimensionless mechanism refutes **every** non-degenerate public-bound tuple ($N \ge 1, H \ge 1, d \ge 1, |A| = m \ge 2, \zeta \in (0, 1/m)$, with $|S| \ge 2$ when $H \ge 2$) for all $\varepsilon$ below an explicit positive threshold $\varepsilon_{\mathrm{crit}}(\mathcal{B})$, including nontrivial multi-level curricula with noisy teacher updates on $\Delta_\xi$.

[Lean 4](Solution.lean) verifies Theorem 1 from first principles (see [scope review](review/scope.md)). Theorem 2, sharpness analysis, and robustness checks are presented in Sections 3–5. The [literature audit](review/literature.md) documents the relation to Monette et al. (RLJ 2025), Drori & Shamir (ICML 2020), and subsequent 2025–2026 minimax and policy-gradient work.

---

## 1. Setup, quantifier order, and core mechanism

### 1.1 Frozen model and quantifier order

A public specification consists of
$$\mathcal{B} = (N, H, d, \gamma, \alpha, \xi, \zeta, |S|, |O|, |A|, R_{\max}, L_1, L_2, \Delta_0), \qquad \varepsilon \in (0, 1),$$
with $N, H, d, |S|, |O|, |A| \in \mathbb{Z}_{\ge 1}$, $\gamma \in (0, 1)$, $\alpha > 0$, $\xi \in (0, 1/N]$, $\zeta \in (0, 1/|A|]$, and $R_{\max}, L_1, L_2, \Delta_0 > 0$. A compatible instance and initialization $(\mathcal{M}, \pi, x_0) \in \mathcal{I}(\mathcal{B})$ comprises $N$ finite-horizon POMDPs $\mathcal{M}_1, \dots, \mathcal{M}_N$ of horizon $H$ ($t = 0, \dots, H-1$) with rewards bounded in absolute value by $R_{\max}$, a differentiable policy $\pi_x(a \mid o)$ ($x \in \mathbb{R}^d$) satisfying $\pi_x(a \mid o) \ge \zeta$ with uniform Euclidean Lipschitz constants $L_1$ for $\pi_x(a \mid o)$ and $L_2$ for $\nabla_x \pi_x(a \mid o)$, and an initialization $x_0 \in \mathbb{R}^d$ obeying $\Phi(x_0) - \inf_{x \in \mathbb{R}^d} \Phi(x) \le \Delta_0$, where
$$J_i(x) := \mathbb{E}_{\tau \sim \mathcal{M}_i(\pi_x)}\!\left[\sum_{t=0}^{H-1} \gamma^t r_{i,t}\right], \qquad \Phi(x) := \max_{y \in \Delta_\xi}\!\left(-\sum_{i=1}^N y_i J_i(x) + \alpha H(y)\right),$$
$\Delta_\xi := \{y \in \mathbb{R}^N : \sum_{i=1}^N y_i = 1,\ y_i \ge \xi\}$, and $H(y) := -\sum_{i=1}^N y_i \log y_i$.

Starting from $(x_0, y_0)$ with $y_0 = (1/N, \dots, 1/N) \in \Delta_\xi$, simultaneous Algorithm 1 updates for $k = 0, \dots, K - 1$ using fresh independent randomness at each step:
- **Student update:** Draw $N b_x$ independent pairs $(I_{k,m}, \tau_{k,m})$ with $I_{k,m} \sim y_k$ and $\tau_{k,m} \mid I_{k,m} \sim \mathcal{M}_{I_{k,m}}(\pi_{x_k})$. Using the reward-to-go score estimate $\hat{g}(\tau; x) := \sum_{t=0}^{H-1} \nabla_x \log \pi_x(a_t \mid o_t) \sum_{s=t}^{H-1} \gamma^s r_s$, set
  $$x_{k+1} = x_k + \frac{\eta_x}{N b_x} \sum_{m=1}^{N b_x} \hat{g}(\tau_{k,m}; x_k).$$
- **Teacher update:** Independently draw $b_y$ fresh rollouts per level $i \in \{1, \dots, N\}$, let $\hat{J}_{k,i}$ be their sample mean discounted return, and set
  $$y_{k+1} = \Pi_{\Delta_\xi}\!\left(y_k + \eta_y \bigl(-\hat{J}_k + \alpha \nabla H(y_k)\bigr)\right),$$
  where $\Pi_{\Delta_\xi}$ is Euclidean projection onto $\Delta_\xi$.

FRL-220 v2 asks whether
$$\forall (\mathcal{B}, \varepsilon \in (0, 1)),\ \exists (\eta_x > 0,\ \eta_y > 0,\ b_x, b_y, K \in \mathbb{Z}_{\ge 1}),\ \forall (\mathcal{M}, \pi, x_0) \in \mathcal{I}(\mathcal{B}),\ \mathbb{E}\,\|\nabla \Phi(x_K)\|_2 \le \varepsilon.$$
Because $(\eta_x, \eta_y, b_x, b_y, K)$ must be chosen from $(\mathcal{B}, \varepsilon)$ before the instance and initialization are revealed, refuting the claim requires exhibiting a single valid $(\mathcal{B}, \varepsilon)$ such that every tuple $(\eta_x, \eta_y, b_x, b_y, K)$ is defeated by a compatible $(\mathcal{M}, \pi, x_0)$.

### 1.2 Overcoming mandatory on-policy stochasticity

In noiseless one-dimensional smooth nonconvex optimization, Drori & Shamir (ICML 2020, Theorem 1) observed that deterministic continuous first-order methods cannot uniformly certify stationarity at a fixed finite budget: an unstable local maximum (where $f'(0) = 0$, $f''(0) < 0$) lets an adversary tune the initial displacement $x_0 \propto (1 + \eta |f''(0)|)^{-K}$ so that gradient descent lingers near $0$ and lands on the steep slope at step $K$.

In FRL-220 v2, that noiseless construction cannot be imported directly because the probability floor $\pi_x(a \mid o) \ge \zeta > 0$ forces every action to be sampled with strictly positive probability. Whenever rewards vary across actions, the REINFORCE estimator $\nabla_x \log \pi_x(a) \cdot r(a)$ is inherently stochastic even at $H = 1, N = 1, b_x = 1$. If different action draws had opposite signs or mismatched slopes near $x = 0$, random trajectories could either cross $0$ or disperse across scales so that no fixed $x_0$ keeps the terminal iterate on the steep flank.

The key mechanism overcoming this barrier is **symmetric zero-variance cancellation at the uniform policy**. For two actions with $\pi_x(1) = \frac{1}{2} + q(x)$, $\pi_x(0) = \frac{1}{2} - q(x)$ and opposite rewards $r(1) = +1$, $r(0) = -1$, the two realizations of the REINFORCE score estimate are
$$g(x; 1) = \frac{q'(x)}{\frac{1}{2} + q(x)}, \qquad g(x; 0) = \frac{-q'(x)}{\frac{1}{2} - q(x)} \cdot (-1) = \frac{q'(x)}{\frac{1}{2} - q(x)}.$$
Both carry the **exact same sign** as $q'(x)$ and agree to first order whenever $q(0) = 0$. Choosing the $C^\infty$ rational profile $q(x) = \frac{x^2}{4(1+x^2)}$ makes both realizations satisfy $0 < g(x; 1) \le g(x; 0) \le x$ on $(0, \infty)$, with relative deficit $O(x^2)$. Along a geometric reference path $r_k = \frac{1}{2}(1+\eta_x)^{-(K-k)}$, the cumulative multiplicative shortfall sums as a finite geometric series whose denominator $\eta_x(2+\eta_x)$ cancels the step size $\eta_x$ identically—yielding an exact, noise-immune, **pathwise** terminal bracket independent of $\eta_x, b_x, K$.

---

## 2. Proof of Theorem 1 (Minimal rational $C^\infty$ refutation)

We first record an elementary product inequality.

**Lemma 1 (Weierstrass product inequality).** *For every integer $K \ge 0$ and any $a_0, \dots, a_{K-1} \in [0, 1]$,*
$$\prod_{k=0}^{K-1} (1 - a_k) \ge 1 - \sum_{k=0}^{K-1} a_k.$$

*Proof.* By induction on $K$. For $K = 0$, the empty product equals $1 = 1 - 0$. Assuming the claim for $K$, since $1 - a_K \ge 0$ and $a_K \sum_{k=0}^{K-1} a_k \ge 0$,
$$\prod_{k=0}^{K} (1 - a_k) = (1 - a_K) \prod_{k=0}^{K-1} (1 - a_k) \ge (1 - a_K)\!\left(1 - \sum_{k=0}^{K-1} a_k\right) = 1 - \sum_{k=0}^{K} a_k + a_K \sum_{k=0}^{K-1} a_k \ge 1 - \sum_{k=0}^{K} a_k. \qquad \square$$

**Theorem 1.** *Fix the valid public bounds*
$$N = 1,\ H = 1,\ d = 1,\ \gamma = \frac{1}{2},\ \alpha = 1,\ \xi = 1,\ \zeta = \frac{1}{4},\ |S| = 1,\ |O| = 1,\ |A| = 2,\ R_{\max} = L_1 = L_2 = \Delta_0 = 1,$$
*and $\varepsilon = \frac{1}{5} \in (0, 1)$. Consider the single-level, one-step POMDP with $S = \{s_0\}$, $O = \{o_0\}$, $A = \{0, 1\}$, rewards $r(s_0, 1) = 1$, $r(s_0, 0) = -1$, and policy*
$$\pi_x(1) := \frac{1}{2} + q(x), \qquad \pi_x(0) := \frac{1}{2} - q(x), \qquad q(x) := \frac{x^2}{4(1 + x^2)}.$$
*Then $(\mathcal{M}, \pi)$ is compatible with $\mathcal{B}$, and for every $\eta_x > 0$, $\eta_y > 0$, $b_x \in \mathbb{Z}_{\ge 1}$, $b_y \in \mathbb{Z}_{\ge 1}$, and $K \in \mathbb{Z}_{\ge 1}$, the compatible initialization $x_0 := \frac{1}{2(1 + \eta_x)^K}$ yields*
$$\frac{5}{16} < x_K(\omega) \le \frac{1}{2} \qquad \text{and} \qquad |\Phi'(x_K(\omega))| > \frac{1}{5}$$
*on every sample path $\omega$ of Algorithm 1. Consequently, $\mathbb{E}\,|\Phi'(x_K)| > \frac{1}{5} = \varepsilon$.*

### Proof

**Step 1 (Compatibility and objective).** Clearly $|r(s_0, a)| = 1 \le R_{\max}$ and $\pi_x(1) + \pi_x(0) = 1$. For all $x \in \mathbb{R}$, $0 \le x^2 < 1 + x^2$ gives $0 \le q(x) < \frac{1}{4}$, so $\frac{1}{4} < \pi_x(a) < \frac{3}{4}$ for $a \in \{0, 1\}$; in particular $\pi_x(a) \ge \frac{1}{4} = \zeta$.

Writing $q(x) = \frac{1}{4}(1 - (1 + x^2)^{-1})$ and differentiating twice gives
$$q'(x) = \frac{x}{2(1 + x^2)^2}, \qquad q''(x) = \frac{1 - 3x^2}{2(1 + x^2)^3}.$$
Since $(|x| - 1)^2 \ge 0$ implies $2|x| \le 1 + x^2 \le (1 + x^2)^2$, we have $|q'(x)| \le \frac{1}{4} \le 1 = L_1$. Putting $u := x^2 \ge 0$, both $(1+u)^3 - (1-3u) = 6u + 3u^2 + u^3 \ge 0$ and $(1+u)^3 - (3u-1) = 2 + 3u^2 + u^3 \ge 0$, so $|1 - 3x^2| \le (1+x^2)^3$ and therefore $|q''(x)| \le \frac{1}{2} \le 1 = L_2$. By the Mean Value Theorem, since $\pi_x'(a) = \pm q'(x)$ and $\pi_x''(a) = \pm q''(x)$, both $x \mapsto \pi_x(a)$ and $x \mapsto \pi_x'(a)$ are globally $1$-Lipschitz on $\mathbb{R}$.

At $H = 1$ ($t = 0$, $\gamma^0 = 1$), the expected return is
$$J_1(x) = \pi_x(1)\cdot 1 + \pi_x(0)\cdot (-1) = 2 q(x) = \frac{x^2}{2(1 + x^2)}.$$
Because $N = 1$ and $\xi = 1$, the truncated teacher simplex $\Delta_1 = \{(1)\}$ is a singleton, so $y_k \equiv (1)$ for all $k$ under any $(\eta_y, b_y)$ and $H((1)) = -1\log 1 = 0$ (in any log base). Thus
$$\Phi(x) = -J_1(x) = -\frac{x^2}{2(1 + x^2)}, \qquad \Phi'(x) = -\frac{x}{(1 + x^2)^2}.$$
Since $-\frac{1}{2} < \Phi(x) \le 0$ for all $x \in \mathbb{R}$ and $\lim_{x \to \infty} \Phi(x) = -\frac{1}{2}$, we have $\inf_{x \in \mathbb{R}} \Phi(x) = -\frac{1}{2}$, and every $x_0 \in \mathbb{R}$ obeys
$$\Phi(x_0) - \inf_{x \in \mathbb{R}} \Phi(x) = \frac{1}{2(1 + x_0^2)} \le \frac{1}{2} \le 1 = \Delta_0.$$

**Step 2 (Exact score estimator and sandwich bound).** For $a \in \{0, 1\}$, the reward-to-go score estimate at $t = 0$ is $g(x; a) := \frac{d}{dx}\log \pi_x(a) \cdot r(s_0, a) = \frac{\pi_x'(a)}{\pi_x(a)} r(s_0, a)$. Direct simplification yields
$$g(x; 1) = \frac{\frac{x}{2(1+x^2)^2}}{\frac{2+3x^2}{4(1+x^2)}} \cdot 1 = \frac{x}{(1+x^2)\!\left(1+\frac{3}{2}x^2\right)}, \qquad g(x; 0) = \frac{-\frac{x}{2(1+x^2)^2}}{\frac{2+x^2}{4(1+x^2)}} \cdot (-1) = \frac{x}{(1+x^2)\!\left(1+\frac{1}{2}x^2\right)}.$$
(One immediately checks unbiasedness: $\pi_x(1) g(x; 1) + \pi_x(0) g(x; 0) = \frac{x}{(1+x^2)^2} = J_1'(x) = -\Phi'(x)$.) For all $x \ge 0$ and both $a \in \{0, 1\}$,
$$\frac{x}{(1+x^2)\!\left(1+\frac{3}{2}x^2\right)} \le g(x; a) \le x.$$
Averaging over any batch $(A_{k,1}, \dots, A_{k,b_x}) \in \{0, 1\}^{b_x}$ (with $N b_x = b_x \ge 1$) preserves these bounds whenever $x_k \ge 0$:
$$\frac{x_k}{(1+x_k^2)\!\left(1+\frac{3}{2}x_k^2\right)} \le \bar{g}_k := \frac{1}{b_x} \sum_{j=1}^{b_x} g(x_k; A_{k,j}) \le x_k. \tag{1}$$

**Step 3 (Deterministic pathwise envelope).** Fix arbitrary $\eta_x, \eta_y > 0$ and $b_x, b_y, K \in \mathbb{Z}_{\ge 1}$. Set
$$x_0 := \frac{1}{2(1+\eta_x)^K}, \qquad r_k := (1+\eta_x)^k x_0 = \frac{1}{2(1+\eta_x)^{K-k}} \quad (k = 0, 1, \dots, K).$$
Then $r_0 = x_0$, $r_K = \frac{1}{2}$, $r_{k+1} = (1+\eta_x) r_k$, and $0 < r_k \le \frac{1}{2}$. Fix any sample path $\omega \in \{0, 1\}^{K b_x}$.

*Upper envelope ($0 < x_k \le r_k$):* By induction on $k$, $0 < x_0 = r_0$, and if $0 < x_k \le r_k$ then (1) implies $0 < \bar{g}_k \le x_k$, hence
$$0 < x_k < x_{k+1} = x_k + \eta_x \bar{g}_k \le (1 + \eta_x) x_k \le (1 + \eta_x) r_k = r_{k+1}.$$

*Lower envelope ($x_K > \frac{5}{16}$):* Since $0 < x_k \le r_k \le \frac{1}{2}$ implies $x_k^4 \le \frac{1}{4} r_k^2$, we have
$$(1+x_k^2)\!\left(1+\frac{3}{2}x_k^2\right) = 1 + \frac{5}{2}x_k^2 + \frac{3}{2}x_k^4 \le 1 + \frac{23}{8} r_k^2 \le 1 + 3 r_k^2.$$
Substituting this into (1) and dividing $x_{k+1} \ge x_k\!\left(1 + \frac{\eta_x}{1+3r_k^2}\right)$ by $(1+\eta_x) x_k > 0$ gives
$$\frac{x_{k+1} / r_{k+1}}{x_k / r_k} = \frac{x_{k+1}}{(1+\eta_x) x_k} \ge \frac{1 + \frac{\eta_x}{1+3r_k^2}}{1+\eta_x} = 1 - \frac{\eta_x}{1+\eta_x} \cdot \frac{3r_k^2}{1+3r_k^2} \ge 1 - a_k,$$
where $a_k := \frac{3\eta_x}{1+\eta_x} r_k^2$. Because $\eta_x > 0$ and $r_k \le \frac{1}{2}$, each $a_k \in (0, \frac{3}{4}) \subset [0, 1]$. Telescoping across $k = 0, \dots, K-1$ (with $x_0 / r_0 = 1$) and invoking Lemma 1 gives
$$\frac{x_K}{r_K} = \prod_{k=0}^{K-1} \frac{x_{k+1} / r_{k+1}}{x_k / r_k} \ge \prod_{k=0}^{K-1} (1 - a_k) \ge 1 - \sum_{k=0}^{K-1} a_k.$$
Evaluating the finite geometric sum $\sum_{k=0}^{K-1} r_k^2$ directly,
$$\sum_{k=0}^{K-1} r_k^2 = x_0^2 \sum_{k=0}^{K-1} (1+\eta_x)^{2k} = x_0^2 \frac{(1+\eta_x)^{2K} - 1}{(1+\eta_x)^2 - 1} < \frac{x_0^2 (1+\eta_x)^{2K}}{\eta_x(2+\eta_x)} = \frac{r_K^2}{\eta_x(2+\eta_x)} = \frac{1}{4\eta_x(2+\eta_x)}.$$
Multiplying by $\frac{3\eta_x}{1+\eta_x}$ cancels $\eta_x$ identically:
$$\sum_{k=0}^{K-1} a_k < \frac{3\eta_x}{1+\eta_x} \cdot \frac{1}{4\eta_x(2+\eta_x)} = \frac{3}{4(1+\eta_x)(2+\eta_x)} < \frac{3}{8}.$$
Therefore $x_K / r_K > 1 - \frac{3}{8} = \frac{5}{8}$, and multiplying by $r_K = \frac{1}{2}$ yields $\frac{5}{16} < x_K(\omega) \le \frac{1}{2}$.

**Step 4 (Terminal gradient bound and expectation).** On every sample path $\omega$, since $\frac{5}{16} < x_K(\omega) \le \frac{1}{2}$, we have $1 + x_K(\omega)^2 \le \frac{5}{4}$, so
$$|\Phi'(x_K(\omega))| = \frac{x_K(\omega)}{(1 + x_K(\omega)^2)^2} > \frac{5/16}{(5/4)^2} = \frac{1}{5}.$$
Because the on-policy trajectory distribution on the finite sample space $\Omega = \{0, 1\}^{K b_x}$ has strictly positive weights $\mathbb{P}(\omega) = \prod_{k=0}^{K-1} \prod_{j=1}^{b_x} \pi_{x_k(\omega)}(\omega_{k,j})$ summing to $1$ (and independent teacher rollouts marginalize to $1$), taking expectations yields $\mathbb{E}\,|\Phi'(x_K)| = \sum_{\omega \in \Omega} \mathbb{P}(\omega)\, |\Phi'(x_K(\omega))| > \frac{1}{5} = \varepsilon$. $\square$

---

## 3. Proof of Theorem 2 (General parametric refutation)

Theorem 1 alone refutes the universal claim of FRL-220 v2. To confirm that the failure is not an artifact of $N=1$, $H=1$, $\xi=1$, or $d=1$, we extend the identical dimensionless recursion to arbitrary non-degenerate public bounds.

**Theorem 2.** *Let $\mathcal{B}$ be any public-bound tuple satisfying $N \ge 1$, $H \ge 1$, $d \ge 1$, $|O| \ge 1$, $|A| = m \ge 2$, $|S| \ge 1$ when $H = 1$ (or $|S| \ge 2$ when $H \ge 2$), $\gamma \in (0, 1)$, $\alpha > 0$, $\xi \in (0, 1/N]$, $\zeta \in (0, 1/m)$, and $R_{\max}, L_1, L_2, \Delta_0 > 0$. Set $R := R_{\max}$,*
$$c := \min\!\left(\frac{1}{2m},\ (m-1)\!\left(\frac{1}{m} - \zeta\right),\ \frac{m-1}{m}\frac{\Delta_0}{R}\right) > 0, \qquad \omega := \min\!\left(\frac{L_1}{c},\ \sqrt{\frac{L_2}{2c}}\right) > 0,$$
*and $\varepsilon_{\mathrm{crit}}(\mathcal{B}) := \min\!\left(1,\ \frac{2m}{5(m-1)} R c \omega\right) > 0$. Then for every $\varepsilon \in (0, \varepsilon_{\mathrm{crit}}(\mathcal{B}))$, there exists a fixed $C^\infty$ compatible instance $(\mathcal{M}, \pi)$ such that for every $(\eta_x, \eta_y, b_x, b_y, K) \in (0, \infty)^2 \times \mathbb{Z}_{\ge 1}^3$, some compatible initialization $x_0 \in \mathbb{R}^d$ yields*
$$\|\nabla \Phi(x_K)\|_2 > \frac{2m}{5(m-1)} R c \omega \ge \varepsilon \qquad \text{on every sample path},$$
*and hence $\mathbb{E}\,\|\nabla \Phi(x_K)\|_2 > \varepsilon$.*

### Proof

**Step 1 (Construction and compatibility).** Define $q : \mathbb{R} \to \mathbb{R}$ by
$$q(z) := \frac{c\,\omega^2 z^2}{1 + \omega^2 z^2} = c\!\left(1 - \frac{1}{1 + \omega^2 z^2}\right).$$
Then $0 \le q(z) < c$ for all $z \in \mathbb{R}$, and by the elementary inequalities $2|t| \le (1+t^2)^2$ and $|1-3u| \le (1+u)^3$ ($u \ge 0$),
$$|q'(z)| = \frac{2 c \omega^2 |z|}{(1 + \omega^2 z^2)^2} \le c \omega \le L_1, \qquad |q''(z)| = \frac{2 c \omega^2 |1 - 3\omega^2 z^2|}{(1 + \omega^2 z^2)^3} \le 2 c \omega^2 \le L_2.$$
Label $A = \{0, 1, \dots, m-1\}$, $S = \{0, \dots, |S|-1\}$, $O = \{0, \dots, |O|-1\}$. For $x = (x^{(1)}, \dots, x^{(d)}) \in \mathbb{R}^d$ and any $o \in O$, set
$$\pi_x(0 \mid o) := \frac{1}{m} + q(x^{(1)}), \qquad \pi_x(a \mid o) := \frac{1}{m} - \frac{q(x^{(1)})}{m - 1} \quad (a \in \{1, \dots, m-1\}).$$
The probabilities sum to $1$, satisfy $\pi_x(0 \mid o) \ge \frac{1}{m} > \zeta$ and $\pi_x(a \mid o) > \frac{1}{m} - \frac{c}{m-1} \ge \zeta$ ($a \ge 1$), and because $\frac{1}{m-1} \le 1$ and $|x^{(1)} - x'^{(1)}| \le \|x - x'\|_2$, both $\pi_x(a \mid o)$ and $\nabla_x \pi_x(a \mid o)$ satisfy the uniform Euclidean Lipschitz bounds $L_1$ and $L_2$.

Make all $N$ levels $\mathcal{M}_1, \dots, \mathcal{M}_N$ identical: initial state $s_0 = 0$ deterministically; fixed observation law (e.g., $o_t = 0$); if $H \ge 2$ (so $|S| \ge 2$), every action from state $0$ transitions deterministically to state $1$, which is absorbing ($P(1 \mid s, a) = 1$ for $s \ge 1$). Set rewards $r(0, 0) := +\frac{R}{m-1}$, $r(0, a) := -R$ for $a \ge 1$, and (when $H \ge 2$) $r(s, a) := 0$ for $s \ge 1$. Since $m \ge 2$, $|r(s, a)| \le R = R_{\max}$.

**Step 2 (Objective reduction and decoupling from teacher iterates).** On every level $i \in \{1, \dots, N\}$, only $t = 0$ carries nonzero reward (weight $\gamma^0 = 1$), so
$$J_i(x) = J(x) = C_0 + \frac{m}{m-1} R q(x^{(1)}), \qquad C_0 := \frac{R}{m(m-1)} - \frac{(m-1)R}{m}.$$
For every $y \in \Delta_\xi$, $-\sum_{i=1}^N y_i J_i(x) + \alpha H(y) = -J(x) + \alpha H(y)$. By Gibbs' inequality, $H(y) \le \log N$ with equality at the uniform distribution $(1/N, \dots, 1/N) \in \Delta_\xi$ (valid since $\xi \le 1/N$). Hence
$$\Phi(x) = -J(x) + \alpha \log N, \qquad \nabla \Phi(x) = -\frac{2m}{m-1} R c \omega^2 \frac{x^{(1)}}{(1 + \omega^2 (x^{(1)})^2)^2} e_1.$$
Since $\sup_z q(z) = c$ and $q \ge 0$, every $x_0 \in \mathbb{R}^d$ satisfies $\Phi(x_0) - \inf_x \Phi(x) \le \frac{m}{m-1} R c \le \Delta_0$.

Crucially, because all $N$ levels are identical and $r_s = 0$ for $s \ge 1$, the reward-to-go vanishes for $t \ge 1$ and equals $r(0, a_0)$ at $t = 0$. Therefore, **regardless of the teacher iterate $y_k \in \Delta_\xi$ or the sampled level $I_{k,m} \sim y_k$**, every trajectory score estimate equals $g(x^{(1)}; a_0) e_1$. Writing $z := x^{(1)}$, $u := \omega^2 z^2$, and $\lambda_J := \frac{2m}{m-1} R c \omega^2 > 0$:
$$g(z; 0) = \frac{q'(z)}{\frac{1}{m} + q(z)} \frac{R}{m-1} = \frac{\lambda_J z}{(1+u)\bigl(1 + (1 + m c) u\bigr)},$$
$$g(z; a_0) = \frac{-\frac{q'(z)}{m-1}}{\frac{1}{m} - \frac{q(z)}{m-1}} (-R) = \frac{\lambda_J z}{(1+u)\!\left(1 + \left(1 - \frac{m c}{m-1}\right) u\right)} \qquad (a_0 \in \{1, \dots, m-1\}).$$
Since $c \le \frac{1}{2m}$ and $m \ge 2$, we have $0 < mc \le \frac{1}{2}$ and $0 < \frac{mc}{m-1} \le \frac{1}{2} < 1$, so for all $z \ge 0$ and all $a \in A$,
$$\frac{\lambda_J z}{(1 + \omega^2 z^2)\!\left(1 + \frac{3}{2} \omega^2 z^2\right)} \le g(z; a) \le \lambda_J z. \tag{2}$$

**Step 3 (Dimensionless reduction to Theorem 1).** Fix arbitrary $(\eta_x, \eta_y, b_x, b_y, K)$, set $\rho := \eta_x \lambda_J > 0$, and initialize at $x_0 := \bigl(\frac{1}{2\omega(1+\rho)^K}, 0, \dots, 0\bigr) \in \mathbb{R}^d$. Every iterate stays on $\operatorname{span}(e_1)$, $x_k = (z_k, 0, \dots, 0)$. In dimensionless coordinates $w_k := \omega z_k$ and $\tilde{r}_k := \frac{1}{2}(1+\rho)^{-(K-k)}$, (2) gives
$$w_k\!\left(1 + \frac{\rho}{(1+w_k^2)\!\left(1+\frac{3}{2}w_k^2\right)}\right) \le w_{k+1} \le (1 + \rho) w_k$$
whenever $w_k \ge 0$. This is identical to Step 3 of Theorem 1 with $(x_k, r_k, \eta_x)$ replaced by $(w_k, \tilde{r}_k, \rho)$. Hence $\frac{5}{16} < w_K \le \frac{1}{2}$ on every sample path, and
$$\|\nabla \Phi(x_K)\|_2 = \frac{2m}{m-1} R c \omega \cdot \frac{w_K}{(1 + w_K^2)^2} > \frac{2m}{5(m-1)} R c \omega \ge \varepsilon$$
pointwise on every sample path, whence $\mathbb{E}\,\|\nabla \Phi(x_K)\|_2 > \varepsilon$. $\square$

---

## 4. Sharpness, consistency with average bounds, and robustness

### 4.1 Consistency with average-iterate bounds
In Theorem 1, $L_\Phi = \sup_x |\Phi''(x)| = 1$. Along every sample path, $0 < x_k \le r_k$ and $|\Phi'(x_k)| \le x_k \le r_k$, so the time-averaged squared gradient norm obeys
$$\frac{1}{K} \sum_{k=0}^{K-1} |\Phi'(x_k)|^2 \le \frac{1}{K} \sum_{k=0}^{K-1} r_k^2 < \frac{1}{4 \eta_x (2 + \eta_x) K} < \frac{1}{8 \eta_x K}.$$
Thus the witness completely satisfies the $O(1/(\eta_x K))$ time-average / best-iterate rates of Monette et al. (2025, Theorem 5.1) and Lin, Jin & Jordan (2025, Theorem 17): almost all of the $K$ iterates lie exponentially close to the stationary maximum $x = 0$, while the single terminal iterate $x_K$ always lands on the steep slope.

### 4.2 Continuous-time sharpness and numerical audit
Because $g(x; 1) \le g(x; a) \le g(x; 0)$ on $[0, \infty)$, the worst-case lower and upper sample paths in Theorem 1 are realized deterministically by $a_k \equiv 1$ and $a_k \equiv 0$, respectively (independent of $b_x$). Taking $\eta_x \to 0^+$, $K \to \infty$ with $x_0 = \frac{1}{2}(1+\eta_x)^{-K}$ yields the continuous-time lower-envelope ODE $\frac{dx}{dr} = \frac{x}{r(1+x^2)(1+\frac{3}{2}x^2)}$, whose exact solution satisfies
$$x_{\min}^* \exp\!\left(\frac{5}{4}(x_{\min}^*)^2 + \frac{3}{8}(x_{\min}^*)^4\right) = \frac{1}{2}, \qquad x_{\min}^* \approx 0.403772, \qquad |\Phi'(x_{\min}^*)| \approx 0.298506.$$
Thus the rigorous analytical bound $|\Phi'(x_K)| > 1/5 = 0.2$ is within a factor of $1.5$ of the exact infimum across all $(\eta_x, b_x, K)$. Independent 100-digit `Decimal` evaluations and full Monte Carlo simulations of simultaneous Algorithm 1 (with noisy teacher updates and Euclidean projection onto $\Delta_\xi$ for $N \ge 2$, $H \in \{1,\dots,5\}$, $d \in \{1,\dots,5\}$, $|A| \in \{2,\dots,7\}$) confirm the envelope across all tested regimes:

| $\eta_x$ | $K$ | Worst-case $x_K$ interval $[x_{\min}, x_{\max}]$ | Worst-case $|\Phi'(x_K)|$ interval |
| ---: | ---: | --- | --- |
| $10^{-12}$ | $1$ | $[0.50000000,\ 0.50000000]$ | $[0.320000,\ 0.320000]$ |
| $1$ | $1$ | $[0.46512605,\ 0.47816399]$ | $[0.314383,\ 0.316758]$ |
| $10^{-2}$ | $1000$ | $[0.40458159,\ 0.43329138]$ | $[0.298768,\ 0.307140]$ |
| $2\times 10^{-4}$ | $50000$ | $[0.40378847,\ 0.43263342]$ | $[0.298511,\ 0.306968]$ |
| $10^{20}$ | $1$ | $[0.50000000,\ 0.50000000]$ | $[0.320000,\ 0.320000]$ |

### 4.3 Robustness to alternative specification readings and boundary delimitation
- **Fixed initialization $x_0 = 0$:** Shifting $\tilde{\pi}_x := \pi_{x + x_0}$ keeps $x_0 = 0$ fixed in advance while preserving all regularity, probability, and suboptimality bounds identically.
- **Attained global minimum:** In Theorem 1, $\inf_x \Phi(x) = -1/2$ is approached as $|x| \to \infty$ (the frozen statement requires only an upper bound on $\Phi(x_0) - \inf \Phi$). If finite attainment is desired, the periodic $C^\infty$ replacement $q_{\sin}(x) = \frac{1}{4}\sin^2 x$ attains $\min \Phi = -1/2$ at $x = \pi/2$ and satisfies the same mechanism (continuous-time lower envelope $|\Phi_{\sin}'(x_{\min}^*)| \approx 0.3877 > 0.38$).
- **Softmax parameterization and stronger Lipschitz norms:** Theorem 1 is an exact $\zeta$-mixed softmax policy $\pi_x(a) = \frac{1}{4} + \frac{1}{2}\operatorname{softmax}_a(\log(1+2x^2), 0)$. Moreover, it satisfies the $L_1=L_2=1$ bounds even under stacked vector Euclidean norms across actions ($\sup_x \|\pi_x'\|_2 = \frac{3\sqrt{6}}{32} \approx 0.23 < 1$, $\sup_x \|\pi_x''\|_2 = \frac{\sqrt{2}}{2} \approx 0.71 < 1$) and even for the *log-policy* ($\sup_x |(\log\pi_x(a))'| \approx 0.378 \le 1$, $\sup_x |(\log\pi_x(a))''| = 1 \le 1$).
- **Boundary delimitation:** The only public-bound regimes where the target holds trivially are $|A| = 1$ or $\zeta = 1/|A|$, which force $\pi_x(a \mid o) \equiv 1/|A|$ and $\nabla \Phi \equiv 0$. In Theorem 2, the single remaining corner $(H \ge 2, |S| = 1)$ with time-homogeneous rewards is excluded because cross-time reward-to-go terms break the zero-variance pathwise bracket; this does not affect the disproof of the universally quantified target.

---

## 5. Practical implication and scope

For curriculum training with constant-step policy-gradient updates, **evaluating a predetermined final checkpoint $x_K$ is strictly weaker than randomized stopping, iterate selection, or structural stabilization**. Even when increasing the batch size $b_x$ arbitrarily (driving gradient variance toward zero) and tuning $(\eta_x, \eta_y, K)$ from all smoothness constants, a nonconvex policy landscape with an unstable flat plateau can delay escape until right before step $K$. Achieving genuine last-iterate stationarity requires changing either the output rule (e.g., random stopping time or validation checkpointing), the algorithm (e.g., decaying/perturbed schedules or extragradient stabilization in structured games), or the landscape assumption (e.g., Polyak–Łojasiewicz / gradient domination).

These results address the exact finite-space, constant-step Algorithm 1 formulation of FRL-220 v2 and make no empirical claim about deep PPO curricula, moving replay buffers, or adaptive learning-rate optimizers such as Adam.
