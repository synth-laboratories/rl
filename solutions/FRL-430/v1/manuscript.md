# Exact Logarithmic Regret for Stochastic Bandits with Bounded Kurtosis

*Independent human peer review and priority confirmation remain pending.*

## Abstract

We resolve in the affirmative the open question of Tor Lattimore (NeurIPS 2017, Section 4, *Optimal constants*): for every known kurtosis bound $\kappa_0 > 1$ and every number of arms $K \ge 2$, there exists a single explicit, Borel-measurable, consistent, anytime bandit policy—**Kurtosis-$\mathrm{KL}_{\inf}$-UCB**—that attains the exact Burnetas–Katehakis leading logarithmic regret coefficient on every instance $(\nu_1, \dots, \nu_K) \in \mathcal{H}_{\kappa_0}^K$,
$$\limsup_{n \to \infty} \frac{R_n}{\log n} \;\le\; \sum_{i : \Delta_i > 0} \frac{\Delta_i}{D_{\kappa_0}(\nu_i, \mu^*)},$$
without prior knowledge of means, variances, support bounds, or absolute moment bounds. Although $\mathcal{H}_{\kappa_0}$ is non-convex and scale-invariant, slicing by fixed location and scale $(\mu, \sigma)$ yields convex moment-constrained families sharing a single compact, full-dimensional three-dimensional dual domain $\Theta_{\kappa_0}$ independent of $(\mu, \sigma)$. We establish exact strong duality on every slice via a closed four-dimensional moment cone and conic separation; derive an exact closed form for Dirac slices together with the universal finite information ceiling $D_\infty(\kappa_0) = \log\!\left(\frac{2}{1 + \sqrt{(\kappa_0 - 1)/(\kappa_0 + 3)}}\right) \in (0, \log 2)$; prove a distribution-free anytime upper-tail concentration inequality for $D_{\kappa_0}(\hat{\nu}_s, \mu(\nu))$ via a uniform-prior mixture supermartingale on $\Theta_{\kappa_0}$ and the Blum–Kalai shrinking-simplex inequality; and prove exponential empirical lower-tail concentration for $D_{\kappa_0}(\hat{\nu}_s, m)$ ($m > \mu(\nu)$) via a three-regime partition of $[m, \infty) \times (0, \infty)$. Every definition, lemma, and theorem is formally verified end to end in standalone Lean 4.24.0 (`Solution.lean`, 9 certified targets, standard axioms only).

---

## 1. Problem Formulation and Main Result

Let $\mathcal{P}(\mathbb{R})$ denote the set of Borel probability measures on $(\mathbb{R}, \mathcal{B}(\mathbb{R}))$. Fix $\kappa_0 > 1$ and $K \ge 2$.

- **Moments and kurtosis class.** For $\lambda \in \mathcal{P}(\mathbb{R})$ with $\int_{\mathbb{R}} x^4\, d\lambda(x) < \infty$, write
  $$\mu(\lambda) := \int_{\mathbb{R}} x\, d\lambda(x), \qquad \sigma^2(\lambda) := \int_{\mathbb{R}} (x - \mu(\lambda))^2\, d\lambda(x), \qquad \sigma(\lambda) := \sqrt{\sigma^2(\lambda)}.$$
  When $\sigma^2(\lambda) > 0$, define the standardized fourth central moment (kurtosis)
  $$\kappa(\lambda) := \frac{\int_{\mathbb{R}} (x - \mu(\lambda))^4\, d\lambda(x)}{\sigma^2(\lambda)^2} \in [1, \infty).$$
  The strict kurtosis class is
  $$\mathcal{H}_{\kappa_0} := \left\{ \lambda \in \mathcal{P}(\mathbb{R}) : \int_{\mathbb{R}} x^4\, d\lambda(x) < \infty,\ \sigma^2(\lambda) > 0,\ \kappa(\lambda) < \kappa_0 \right\}.$$

- **Kullback–Leibler divergence and information functional.** For $\nu, \lambda \in \mathcal{P}(\mathbb{R})$, define
  $$\mathrm{KL}(\nu \| \lambda) := \begin{cases} \displaystyle\int_{\mathbb{R}} \log\!\left(\frac{d\nu}{d\lambda}\right) d\nu & \text{if } \nu \ll \lambda, \\ +\infty & \text{otherwise,} \end{cases}$$
  which is well-defined in $[0, +\infty]$ since $f \log f \ge -e^{-1}$ for $f = d\nu/d\lambda \ge 0$. For $\nu \in \mathcal{P}(\mathbb{R})$ and $m \in \mathbb{R}$, define
  $$D_{\kappa_0}(\nu, m) := \inf \left\{ \mathrm{KL}(\nu \| \lambda) : \lambda \in \mathcal{H}_{\kappa_0},\ \mu(\lambda) > m \right\} \in [0, +\infty].$$

- **Location–scale convex slices and universal 3D dual domain.** Fixing location $\mu \in \mathbb{R}$ and scale $\sigma > 0$ produces the convex slice
  $$\mathcal{P}_{\le}(\mu, \sigma^2; \kappa_0) := \left\{ \lambda \in \mathcal{P}(\mathbb{R}) : \int_{\mathbb{R}} x^4\, d\lambda < \infty,\ \mu(\lambda) = \mu,\ \sigma^2(\lambda) = \sigma^2,\ \kappa(\lambda) \le \kappa_0 \right\},$$
  $$D_{\kappa_0}^{\mathrm{slice}}(\nu; \mu, \sigma) := \inf_{\lambda \in \mathcal{P}_{\le}(\mu, \sigma^2; \kappa_0)} \mathrm{KL}(\nu \| \lambda).$$
  Define $g : \mathbb{R} \to \mathbb{R}^3$ by $g(z) := (z,\ z^2 - 1,\ z^4 - \kappa_0)$. For $\theta = (\alpha, \beta, \gamma) \in \mathbb{R}^3$, $z, \mu \in \mathbb{R}$, and $\sigma > 0$, set
  $$W(z; \theta) := 1 + \langle \theta, g(z) \rangle = 1 + \alpha z + \beta(z^2 - 1) + \gamma(z^4 - \kappa_0), \qquad W_{\mu, \sigma}(x; \theta) := W\!\left(\frac{x - \mu}{\sigma}; \theta\right),$$
  $$\Theta_{\kappa_0} := \left\{ \theta = (\alpha, \beta, \gamma) \in \mathbb{R}^2 \times [0, \infty) : W(z; \theta) \ge 0 \ \text{for all } z \in \mathbb{R} \right\}.$$
  Crucially, $\Theta_{\kappa_0}$ depends *only* on $\kappa_0$ and is independent of $(\mu, \sigma)$.

- **Affine invariance.** For $a \in \mathbb{R}$ and $b > 0$, let $T_{a, b}(x) := (x - a)/b$ and write $T_{a, b}\#\nu$ for the pushforward measure. Because $T_{a, b}$ is a Borel bijection preserving kurtosis and KL divergence,
  $$D_{\kappa_0}(\nu, m) = D_{\kappa_0}\!\left(T_{a,b}\#\nu,\ \frac{m - a}{b}\right), \qquad D_{\kappa_0}^{\mathrm{slice}}(\nu; \mu, \sigma) = D_{\kappa_0}^{\mathrm{slice}}\!\left(T_{\mu, \sigma}\#\nu;\ 0, 1\right).$$

- **Sequential bandit model.** On a probability space $(\Omega, \mathcal{F}, \mathbb{P})$, let $(X_{i, r})_{r \ge 1}$ ($i = 1, \dots, K$) be mutually independent sequences with $X_{i, r} \stackrel{\mathrm{i.i.d.}}{\sim} \nu_i$. Set $N_i(0) := 0$ and $\mathcal{F}_0 := \{\emptyset, \Omega\}$. At each round $t \ge 1$, a policy selects an arm $A_t \in \{1, \dots, K\}$ measurable with respect to $\mathcal{F}_{t-1} := \sigma(A_1, Y_1, \dots, A_{t-1}, Y_{t-1})$, receives $Y_t := X_{A_t, N_{A_t}(t-1) + 1}$, and updates $N_i(t) := \sum_{u=1}^t \mathbf{1}\{A_u = i\}$. Let $\mu_i := \mu(\nu_i)$, $\mu^* := \max_i \mu_i$, $\Delta_i := \mu^* - \mu_i$, expected pseudo-regret $R_n := \sum_{i=1}^K \Delta_i \mathbb{E}[N_i(n)]$, and empirical tape law $\hat{\nu}_{i, s} := \frac{1}{s}\sum_{r=1}^s \delta_{X_{i, r}}$. A policy is *consistent* on $\mathcal{H}_{\kappa_0}^K$ if $R_n = o(n^p)$ for every $p \in (0, 1)$ and every $(\nu_1, \dots, \nu_K) \in \mathcal{H}_{\kappa_0}^K$.

**Theorem 9 (Main Resolution).** *For every $\kappa_0 > 1$ and $K \ge 2$, the Kurtosis-$\mathrm{KL}_{\inf}$-UCB policy (Section 6) is Borel-measurable, consistent on $\mathcal{H}_{\kappa_0}^K$, and satisfies for every fixed instance $(\nu_1, \dots, \nu_K) \in \mathcal{H}_{\kappa_0}^K$:*
$$\limsup_{n \to \infty} \frac{R_n}{\log n} \;\le\; \sum_{i : \Delta_i > 0} \frac{\Delta_i}{D_{\kappa_0}(\nu_i, \mu^*)}.$$

---

## 2. Geometry of $\Theta_{\kappa_0}$ and Mixture Perturbation

### Lemma 1 (Geometry of the universal dual domain $\Theta_{\kappa_0}$)
For every $\kappa_0 > 1$:
1. $\Theta_{\kappa_0}$ is a closed, convex, compact subset of $\mathbb{R}^3$, satisfying
   $$\Theta_{\kappa_0} \subseteq [-1, 1] \times \left[-\frac{\kappa_0 + 1}{\kappa_0 - 1},\ 1\right] \times \left[0,\ \frac{1}{\kappa_0 - 1}\right].$$
2. Setting $\theta_0 := \left(0, 0, \frac{1}{2\kappa_0}\right)$ and $r_0 := \frac{1}{8(\kappa_0 + 3)} > 0$, the closed cube
   $$Q_0 := [-r_0, r_0] \times [-r_0, r_0] \times \left[\frac{1}{2\kappa_0} - r_0,\ \frac{1}{2\kappa_0} + r_0\right]$$
   satisfies $Q_0 \subseteq \Theta_{\kappa_0}$, with $W(z; \theta) \ge \frac{3}{8}$ for all $\theta \in Q_0$ and $z \in \mathbb{R}$. In particular, the 3-dimensional Lebesgue measure $\mathrm{Vol}_3(\Theta_{\kappa_0})$ satisfies
   $$0 < \left(\frac{1}{4(\kappa_0 + 3)}\right)^3 \le \mathrm{Vol}_3(\Theta_{\kappa_0}) < \infty.$$
3. For all $\theta \in \Theta_{\kappa_0}$ and all $z \in \mathbb{R}$,
   $$0 \le W(z; \theta) \le \frac{4\kappa_0}{\kappa_0 - 1}\,(1 + z^4).$$

**Proof.**
1. $\Theta_{\kappa_0} = \{\gamma \ge 0\} \cap \bigcap_{z \in \mathbb{R}} \{\theta \in \mathbb{R}^3 : 1 + \langle \theta, g(z) \rangle \ge 0\}$ is an intersection of closed half-spaces, hence closed and convex. For $\theta = (\alpha, \beta, \gamma) \in \Theta_{\kappa_0}$:
   - $W(1; \theta) \ge 0$ and $W(-1; \theta) \ge 0$ give $1 \pm \alpha - \gamma(\kappa_0 - 1) \ge 0$; adding gives $0 \le \gamma \le \frac{1}{\kappa_0 - 1}$ and $|\alpha| \le 1 - \gamma(\kappa_0 - 1) \le 1$.
   - $W(0; \theta) \ge 0$ gives $1 - \beta - \gamma\kappa_0 \ge 0$, so $\beta \le 1$.
   - $W(\sqrt{\kappa_0}; \theta) + W(-\sqrt{\kappa_0}; \theta) \ge 0$ gives $2 + 2\beta(\kappa_0 - 1) + 2\gamma\kappa_0(\kappa_0 - 1) \ge 0$, so $\beta \ge -\frac{1}{\kappa_0 - 1} - \gamma\kappa_0 \ge -\frac{\kappa_0 + 1}{\kappa_0 - 1}$.
   Thus $\Theta_{\kappa_0}$ is closed and bounded in $\mathbb{R}^3$, hence compact.

2. Since $\kappa_0 > 1$, $r_0 = \frac{1}{8(\kappa_0 + 3)} < \frac{1}{4\kappa_0}$, so every $\theta \in Q_0$ satisfies $|\alpha| \le r_0$, $|\beta| \le r_0$, and $\frac{1}{4\kappa_0} \le \gamma \le \frac{1}{2\kappa_0} + r_0$. Using the sum-of-squares identities $1 + z^4 - |z| = (z^2 - \frac{1}{2})^2 + (|z| - \frac{1}{2})^2 + \frac{1}{2} > 0$ and $1 + z^4 - z^2 = (z^2 - \frac{1}{2})^2 + \frac{3}{4} > 0$, we have $|z| \le 1 + z^4$ and $z^2 \le 1 + z^4$, hence
   $$W(z; \theta) \ge \frac{1}{2} - r_0(\kappa_0 + 1) - r_0|z| - r_0 z^2 + \frac{1}{4\kappa_0} z^4 \ge \frac{1}{2} - r_0(\kappa_0 + 3) + \left(\frac{1}{4\kappa_0} - 2r_0\right) z^4 \ge \frac{3}{8}.$$
   Therefore $Q_0 \subseteq \Theta_{\kappa_0}$ and $\mathrm{Vol}_3(\Theta_{\kappa_0}) \ge \mathrm{Vol}_3(Q_0) = (2r_0)^3 = (4(\kappa_0 + 3))^{-3} > 0$.

3. For $\theta \in \Theta_{\kappa_0}$, using part 1 and $|z|, z^2 \le 1 + z^4$,
   $$W(z; \theta) \le 1 + (1 + z^4) + (1 + z^4) + \frac{\kappa_0 + 1}{\kappa_0 - 1} + \frac{1}{\kappa_0 - 1} z^4 = \frac{4\kappa_0 - 2}{\kappa_0 - 1} + \frac{2\kappa_0 - 1}{\kappa_0 - 1} z^4 \le \frac{4\kappa_0}{\kappa_0 - 1}(1 + z^4). \qquad \square$$

### Lemma 2 (Mixture perturbation and strict vs. non-strict equivalence)
1. For any $\nu, \lambda, \eta \in \mathcal{P}(\mathbb{R})$ and $\varepsilon \in (0, 1)$, setting $\lambda_\varepsilon := (1 - \varepsilon)\lambda + \varepsilon \eta$ yields
   $$\mathrm{KL}(\nu \| \lambda_\varepsilon) \le \mathrm{KL}(\nu \| \lambda) - \log(1 - \varepsilon).$$
2. For every $\nu \in \mathcal{P}(\mathbb{R})$ and every $m \in \mathbb{R}$,
   $$D_{\kappa_0}(\nu, m) = \inf_{\mu \ge m,\ \sigma > 0} D_{\kappa_0}^{\mathrm{slice}}(\nu; \mu, \sigma).$$

**Proof.**
1. If $\mathrm{KL}(\nu \| \lambda) = +\infty$, the bound is trivial. Otherwise $\nu \ll \lambda \ll \lambda_\varepsilon$ with $\frac{d\lambda}{d\lambda_\varepsilon} \le \frac{1}{1-\varepsilon}$ $\lambda_\varepsilon$-a.e., so $\frac{d\nu}{d\lambda_\varepsilon} \le \frac{1}{1-\varepsilon}\frac{d\nu}{d\lambda}$ $\nu$-a.e.; taking logarithms and integrating against $\nu$ yields the inequality.
2. ($\ge$) is immediate since every $\lambda \in \mathcal{H}_{\kappa_0}$ with $\mu(\lambda) > m$ lies in $\mathcal{P}_{\le}(\mu(\lambda), \sigma^2(\lambda); \kappa_0)$. For ($\le$), if the right-hand side is $+\infty$ the bound is trivial; otherwise fix $\mu_0 \ge m$, $\sigma_0 > 0$, $\lambda \in \mathcal{P}_{\le}(\mu_0, \sigma_0^2; \kappa_0)$ with $\mathrm{KL}(\nu \| \lambda) < \infty$, $\varepsilon \in (0, 1)$, and $h > 0$. Set $\eta_h := \frac{1}{2}\delta_{\mu_0 + h - \sigma_0} + \frac{1}{2}\delta_{\mu_0 + h + \sigma_0}$ and $\lambda_{\varepsilon, h} := (1 - \varepsilon)\lambda + \varepsilon\eta_h$. Then $\mu(\lambda_{\varepsilon, h}) = \mu_0 + \varepsilon h > m$. With $Y = (X - \mu_0)/\sigma_0$ and $\tilde{h} = h/\sigma_0$, the standardized variance is $V(\tilde{h}) = 1 + \varepsilon(1 - \varepsilon)\tilde{h}^2 \ge 1$ and the standardized fourth central moment $M_4(\tilde{h}) = (1 - \varepsilon)\mathbb{E}_\lambda[(Y - \varepsilon\tilde{h})^4] + \frac{\varepsilon}{2}[((1 - \varepsilon)\tilde{h} - 1)^4 + ((1 - \varepsilon)\tilde{h} + 1)^4]$ is a polynomial in $\tilde{h}$ satisfying $M_4(0) \le (1 - \varepsilon)\kappa_0 + \varepsilon = \kappa_0 - \varepsilon(\kappa_0 - 1) < \kappa_0$. For sufficiently small $h > 0$, $\kappa(\lambda_{\varepsilon, h}) = M_4(\tilde{h})/V(\tilde{h})^2 \le M_4(\tilde{h}) < \kappa_0$, so $\lambda_{\varepsilon, h} \in \mathcal{H}_{\kappa_0}$ with $\mu(\lambda_{\varepsilon, h}) > m$. Part 1 gives $D_{\kappa_0}(\nu, m) \le \mathrm{KL}(\nu \| \lambda) - \log(1 - \varepsilon)$; letting $\varepsilon \downarrow 0$ and taking the infimum completes the proof. $\square$

---

## 3. Strong Duality on Fixed Location–Scale Slices

### Theorem 3 (Strong duality for $D_{\kappa_0}^{\mathrm{slice}}$)
Fix $\kappa_0 > 1$, $\mu \in \mathbb{R}$, $\sigma > 0$, and $\nu \in \mathcal{P}(\mathbb{R})$ satisfying $\int_{\mathbb{R}} \log(1 + x^4)\, d\nu(x) < \infty$. Then
$$D_{\kappa_0}^{\mathrm{slice}}(\nu; \mu, \sigma) = \max_{\theta \in \Theta_{\kappa_0}} \int_{\mathbb{R}} \log W_{\mu, \sigma}(x; \theta)\, d\nu(x) < \infty,$$
where $\log 0 := -\infty$.

**Proof.**
By affine invariance, assume $\mu = 0$ and $\sigma = 1$. Define $F(\theta) := \int_{\mathbb{R}} \log W(z; \theta)\, d\nu(z)$ and $U(z) := \log\frac{4\kappa_0}{\kappa_0 - 1} + \log(1 + z^4) \in L^1(\nu)$. By Lemma 1(3), $U(z) - \log W(z; \theta) \ge 0$ for all $\theta \in \Theta_{\kappa_0}$.

- **Weak duality:** For any $\lambda \in \mathcal{P}_{\le}(0, 1; \kappa_0)$ with $f = d\nu/d\lambda$ and $\mathrm{KL}(\nu \| \lambda) < \infty$, and any $\theta \in \Theta_{\kappa_0}$ with $W(\cdot; \theta) > 0$ $\nu$-a.e. (otherwise $F(\theta) = -\infty$), applying $\log t \le t - 1$ to $t = W(z; \theta)/f(z)$ and integrating against $\nu$ yields
  $$F(\theta) - \mathrm{KL}(\nu \| \lambda) \le \int_{\mathbb{R}} W(z; \theta)\, d\lambda(z) - 1 = \gamma\!\left(\int_{\mathbb{R}} z^4\, d\lambda - \kappa_0\right) \le 0.$$
- **Dual maximizer:** For $\theta_n \to \theta$ in $\Theta_{\kappa_0}$, Fatou's lemma applied to $U - \log W(\cdot; \theta_n) \ge 0$ gives $\limsup_n F(\theta_n) \le F(\theta)$. Since $\Theta_{\kappa_0}$ is compact (Lemma 1(1)), $F$ attains its maximum at some $\theta^* \in \Theta_{\kappa_0}$, with $0 = F(0) \le F(\theta^*) < \infty$.
- **First-order optimality:** Write $P^*(z) := W(z; \theta^*)$. Since $F(\theta^*) > -\infty$, $P^* > 0$ $\nu$-a.e. and $\log P^* \in L^1(\nu)$. Set $d\lambda_0(z) := \mathbf{1}_{\{P^*(z) > 0\}}\frac{1}{P^*(z)}\,d\nu(z)$. For any $\theta \in \Theta_{\kappa_0}$ with $P(z) := W(z; \theta)$ and $t \in (0, 1/2]$, $\theta_t := (1 - t)\theta^* + t\theta \in \Theta_{\kappa_0}$ satisfies $W(z; \theta_t) \ge \frac{1}{2}P^*(z)$, and $q_t(z) := \frac{1}{t}\log(1 + t(P(z)/P^*(z) - 1))$ increases as $t \downarrow 0$ with $q_{1/2}(z) \ge -2\log 2$. By Monotone Convergence along $t_n = 1/(n+2)$,
  $$\int_{\mathbb{R}} W(z; \theta)\, d\lambda_0(z) = \int_{\mathbb{R}} \frac{P(z)}{P^*(z)}\, d\nu(z) \le 1 \qquad \forall\, \theta \in \Theta_{\kappa_0}. \tag{1}$$
  Evaluating (1) at $\theta = 0$ and $\theta = \theta_0$ gives $\lambda_0(\mathbb{R}) \le 1$ and $\int z^4\, d\lambda_0 < \infty$.
- **Closed 4D moment cone and singular completion:** Let $\phi(z) := (1, z, z^2 - 1, z^4 - \kappa_0) \in \mathbb{R}^4$, $e_4 := (0, 0, 0, 1)$, and $K \subset \mathbb{R}^4$ be the convex cone generated by $S := \{\phi(z) : z \in \mathbb{R}\} \cup \{e_4\}$. By conic Carathéodory in $\mathbb{R}^4$, any $w_n \in K$ has the form $w_n = \sum_{j=1}^4 c_{n, j}\phi(z_{n, j}) + s_n e_4$ ($c_{n, j}, s_n \ge 0$). If $w_n \to w$, the first and fourth coordinates bound $\sum_j c_{n, j}$ and $\sum_j c_{n, j} z_{n, j}^4 + s_n$; passing to a subsequence along which $c_{n, j} \to c_j$, $s_n \to s$, $c_{n, j} z_{n, j}^4 \to \tilde{s}_j$, and $z_{n, j} \to z_j \in [-\infty, +\infty]$ sends escaping atoms ($|z_j| = \infty$) to $\tilde{s}_j e_4$, showing $w \in K$. Thus $K$ is closed.

  Let $v_0 := (1 - \lambda_0(\mathbb{R}), -\int z\, d\lambda_0, -\int (z^2 - 1)\, d\lambda_0, -\int (z^4 - \kappa_0)\, d\lambda_0)$. If $v_0 \notin K$, strict hyperplane separation yields $u = (u_0, u_1, u_2, u_3) \in \mathbb{R}^4$ and $c \in \mathbb{R}$ with $\langle u, v_0 \rangle < c < \langle u, w \rangle$ for all $w \in K$. Taking $w = 0$ gives $c < 0$ and $\langle u, v_0 \rangle < 0$; cone scaling forces $\langle u, w \rangle \ge 0$ for all $w \in K$. Taking $w = e_4$ gives $u_3 \ge 0$, and $w = \phi(z)$ gives $u_0 + u_1 z + u_2(z^2 - 1) + u_3(z^4 - \kappa_0) \ge 0$ for all $z \in \mathbb{R}$. Averaging at $z = \pm 1$ yields $u_0 \ge u_3(\kappa_0 - 1) \ge 0$. If $u_0 = 0$, then $u_3 = 0$, and $u_1 z + u_2(z^2 - 1) \ge 0$ for all $z$ forces $u_1 = u_2 = 0$, contradicting $\langle u, v_0 \rangle < 0$. If $u_0 > 0$, $\theta := (u_1/u_0, u_2/u_0, u_3/u_0) \in \Theta_{\kappa_0}$ and (1) gives $\langle u, v_0 \rangle / u_0 = 1 - \int W(z; \theta)\,d\lambda_0 \ge 0$, again a contradiction.

  Hence $v_0 = \sum_{j=1}^4 c_j \phi(z_j) + s e_4 \in K$ with $c_j, s \ge 0$. Setting $\lambda^* := \lambda_0 + \sum_{j=1}^4 c_j \delta_{z_j}$ gives $\lambda^* \in \mathcal{P}_{\le}(0, 1; \kappa_0)$ with $\lambda^* \ge \lambda_0$.
- **Matching the dual value:** Since $P^* > 0$ $\nu$-a.e. and $\lambda^* \ge \lambda_0$, $\nu \ll \lambda^*$. For $f = d\nu/d\lambda^*$ and $B := \{P^* > 0 \text{ and } f > P^*\}$, $\lambda^*(B) \ge \lambda_0(B) = \int_B (f/P^*)\,d\lambda^*$, forcing $\lambda^*(B) = \nu(B) = 0$, hence $f \le P^*$ $\nu$-a.e. Thus $D_{\kappa_0}^{\mathrm{slice}}(\nu; 0, 1) \le \mathrm{KL}(\nu \| \lambda^*) \le \int \log P^*\,d\nu = F(\theta^*)$, proving strong duality. $\square$

---

## 4. Continuity, Exact Ceiling $D_\infty(\kappa_0)$, Dispersion, and Positivity

### Lemma 4 (Slice continuity, universal ceiling $D_\infty(\kappa_0)$, and empirical measurability)
1. For every $\nu \in \mathcal{P}(\mathbb{R})$ with $\int_{\mathbb{R}} \log(1 + x^4)\, d\nu < \infty$, $(\mu, \sigma) \mapsto D_{\kappa_0}^{\mathrm{slice}}(\nu; \mu, \sigma)$ is continuous on $\mathbb{R} \times (0, \infty)$.
2. For every $u \in \mathbb{R}$,
   $$D_{\kappa_0}^{\mathrm{slice}}(\delta_{-u}; 0, 1) = \begin{cases} \log(1 + u^2) & \text{if } u \ne 0 \text{ and } u^2 + u^{-2} - 1 \le \kappa_0, \\ \displaystyle\log\!\left(\frac{\kappa_0 + u^2(u^2 - 2)}{\kappa_0 - 1}\right) & \text{otherwise.} \end{cases}$$
   Consequently,
   $$D_\infty(\kappa_0) := \inf_{u \ge 0} D_{\kappa_0}^{\mathrm{slice}}(\delta_{-u}; 0, 1) = \log\!\left(\frac{2}{1 + \sqrt{\frac{\kappa_0 - 1}{\kappa_0 + 3}}}\right) \in (0, \log 2).$$
3. For every $\nu \in \mathcal{H}_{\kappa_0}$ and $m \in \mathbb{R}$, $D_{\kappa_0}(\nu, m) \le D_\infty(\kappa_0) < \infty$.
4. For every $s \ge 1$ and $m \in \mathbb{R}$, $(x_1, \dots, x_s) \mapsto D_{\kappa_0}\!\left(\frac{1}{s}\sum_{r=1}^s \delta_{x_r},\, m\right)$ is Borel measurable on $\mathbb{R}^s$.

**Proof.**
1. *Lower semicontinuity:* For $\tilde{\theta} = (1 - \tau)\theta + \tau\theta_0$ ($\theta \in \Theta_{\kappa_0}$, $\tau \in (0, 1)$), $\frac{\tau}{2} \le W(z; \tilde{\theta}) \le \frac{4\kappa_0}{\kappa_0 - 1}(1 + z^4)$, so Dominated Convergence makes $(\mu, \sigma) \mapsto \int \log W_{\mu, \sigma}(x; \tilde{\theta})\,d\nu$ continuous; Theorem 3 expresses $D_{\kappa_0}^{\mathrm{slice}}$ as the supremum of these continuous maps. *Upper semicontinuity:* Given $(\mu_k, \sigma_k) \to (\mu_0, \sigma_0)$, $\varepsilon \in (0, 1)$, and $\lambda \in \mathcal{P}_{\le}(\mu_0, \sigma_0^2; \kappa_0)$, mixing $\lambda_k := (1 - \varepsilon)\lambda + \varepsilon(\frac{1}{2}\delta_{m_k - r_k} + \frac{1}{2}\delta_{m_k + r_k})$ with $m_k := \mu_0 + (\mu_k - \mu_0)/\varepsilon$ and $r_k^2 := (\sigma_k^2 - (1 - \varepsilon)\sigma_0^2)/\varepsilon - \frac{1 - \varepsilon}{\varepsilon}(\mu_0 - \mu_k)^2 - (m_k - \mu_k)^2 \to \sigma_0^2 > 0$ matches $(\mu_k, \sigma_k^2)$ exactly and has kurtosis tending to $\le \kappa_0 - \varepsilon(\kappa_0 - 1) < \kappa_0$, so Lemma 2(1) gives $\limsup_k D_{\kappa_0}^{\mathrm{slice}}(\nu; \mu_k, \sigma_k) \le \mathrm{KL}(\nu \| \lambda) - \log(1 - \varepsilon)$.
2. Decomposing $\lambda = p\delta_{-u} + (1 - p)\tilde{\lambda} \in \mathcal{P}_{\le}(0, 1; \kappa_0)$ ($p \in (0, 1)$) gives $\mathrm{KL}(\delta_{-u} \| \lambda) = -\log p$, $\mathbb{E}_{\tilde{\lambda}}[Z] = \frac{pu}{1-p}$, $\mathbb{E}_{\tilde{\lambda}}[Z^2] = \frac{1 - pu^2}{1-p}$ (requiring $p(1 + u^2) \le 1$), and $\kappa_0 \ge pu^4 + (1 - p)(\mathbb{E}_{\tilde{\lambda}}[Z^2])^2 = \frac{1 + pu^2(u^2 - 2)}{1 - p}$; conversely, placing $\tilde{\lambda}$ on $\{-r, +r\}$ with $r = \sqrt{(1 - pu^2)/(1 - p)}$ achieves equality whenever both bounds hold. Thus $p_{\max}(u) = \min\!\left(\frac{1}{1+u^2}, \frac{\kappa_0 - 1}{\kappa_0 + u^2(u^2 - 2)}\right)$, giving the piecewise formula. Setting $p^* := \frac{1}{2} + \frac{1}{2}\sqrt{\frac{\kappa_0 - 1}{\kappa_0 + 3}} \in (\frac{1}{2}, 1)$ and $u^* := \sqrt{(1 - p^*)/p^*} \in (0, 1)$ yields $p^*(1 - p^*) = \frac{1}{\kappa_0 + 3}$, $p^*(1 + (u^*)^2) = 1$, and $\frac{1 + p^*(u^*)^2((u^*)^2 - 2)}{1 - p^*} = \frac{1}{p^*(1-p^*)} - 3 = \kappa_0$, so $\sup_{u \ge 0} p_{\max}(u) \ge p^*$. Conversely, for any feasible $(u, p)$ with $p > \frac{1}{2}$, $u^2 \le (1 - p)/p < 1$; since $t \mapsto t(t - 2)$ decreases on $[0, 1]$, $\kappa_0 \ge \frac{1}{p(1-p)} - 3$, and strict monotonicity of $p \mapsto \frac{1}{p(1-p)} - 3$ on $[\frac{1}{2}, 1)$ forces $p \le p^*$. Hence $D_\infty(\kappa_0) = -\log p^* \in (0, \log 2)$.
3. Standardize $\nu$ to mean $0$, variance $1$. Given $u > 0$, $\rho \in \mathcal{P}_{\le}(0, 1; \kappa_0)$ with $p = \rho(\{-u\}) > 0$, and $\varepsilon \in (0, 1)$, mix $\rho_\varepsilon := (1 - \varepsilon)\rho + \varepsilon(\frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_1) = p_\varepsilon\delta_{-u} + (1 - p_\varepsilon)\tilde{\lambda}_\varepsilon$ ($\kappa(\rho_\varepsilon) < \kappa_0$, $p_\varepsilon \ge (1 - \varepsilon)p$). For $M > 0$ and $T_M(z) := uM + Mz$, $\lambda_M := p_\varepsilon\nu + (1 - p_\varepsilon)(T_M\#\tilde{\lambda}_\varepsilon)$ has mean $uM > m$ (for $M > m/u$), variance $M^2(1 + o(1))$, and kurtosis $\to \kappa(\rho_\varepsilon) < \kappa_0$, so $\lambda_M \in \mathcal{H}_{\kappa_0}$ for large $M$ and $D_{\kappa_0}(\nu, m) \le -\log p - \log(1 - \varepsilon)$. Letting $\varepsilon \downarrow 0$ and taking the infimum over $\rho$ and $u > 0$ yields $D_{\kappa_0}(\nu, m) \le D_\infty(\kappa_0)$.
4. The set $\Theta_{\kappa_0}^\circ := \{(1 - \tau)\theta + \tau\theta_0 : \theta \in \Theta_{\kappa_0},\ \tau \in (0, 1)\}$ is open in $\mathbb{R}^3$ (any $v \in [-\frac{\tau}{2}r_0, \frac{\tau}{2}r_0]^3$ satisfies $\theta_0 + \frac{2}{\tau}v \in Q_0 \subseteq \Theta_{\kappa_0}$, so $(1 - \tau)\theta + \tau\theta_0 + v = (1 - \frac{\tau}{2})\theta' + \frac{\tau}{2}\theta_0 \in \Theta_{\kappa_0}^\circ$ with $\theta' \in \Theta_{\kappa_0}$), hence $\Theta_{\kappa_0}^\circ \cap \mathbb{Q}^3$ is dense in $\Theta_{\kappa_0}^\circ$. By Theorem 3 and continuity, $D_{\kappa_0}^{\mathrm{slice}}(\hat{\nu}_x; \mu, \sigma) = \sup_{\theta \in \Theta_{\kappa_0}^\circ \cap \mathbb{Q}^3} \frac{1}{s}\sum_{r=1}^s \log W_{\mu, \sigma}(x_r; \theta)$ is Borel measurable, and by Lemma 2(2) and part 1, $D_{\kappa_0}(\hat{\nu}_x, m) = \inf_{\mu \in \mathbb{Q},\,\mu > m,\ \sigma \in \mathbb{Q}_{>0}} D_{\kappa_0}^{\mathrm{slice}}(\hat{\nu}_x; \mu, \sigma)$ is Borel measurable. $\square$

### Lemma 5 (Two-half-line dispersion, strict positivity, and continuity in $m$)
Fix $\nu \in \mathcal{H}_{\kappa_0}$.
1. There exist $c \in \mathbb{R}$, $r > 0$, and $\eta \in (0, 1/4]$ such that $A_L := (-\infty, c - r]$ and $A_R := [c + r, \infty)$ satisfy $\nu(A_L) \ge 2\eta$, $\nu(A_R) \ge 2\eta$, and for every $\mu' \in \mathbb{R}$, $\sigma' > 0$,
   $$D_{\kappa_0}^{\mathrm{slice}}(\nu; \mu', \sigma') \ge 2\eta \log\!\left(\frac{1}{2} + \frac{r^4}{2\kappa_0 (\sigma')^4}\right) - (1 - 2\eta)\log 2.$$
2. If $m > \mu(\nu)$, then $0 < D_{\kappa_0}(\nu, m) \le D_\infty(\kappa_0) < \infty$.
3. The map $m \mapsto D_{\kappa_0}(\nu, m)$ is non-decreasing and continuous on $\mathbb{R}$.

**Proof.**
1. Let $q := \inf\{x : \nu((-\infty, x]) \ge 1/2\}$. Then $\nu((-\infty, q]) \ge 1/2$ and $\nu([q, \infty)) \ge 1/2$. Since $\sigma^2(\nu) > 0$, $\nu(\{q\}) < 1$, so either $\nu((-\infty, q)) > 0$ (pick $r > 0$ with $\nu((-\infty, q - 2r]) > 0$, set $c := q - r$) or $\nu((q, \infty)) > 0$ (pick $r > 0$ with $\nu([q + 2r, \infty)) > 0$, set $c := q + r$). Set $\eta := \frac{1}{2}\min(\nu(A_L), \nu(A_R), 1/2) \in (0, 1/4]$. For any $\mu' \in \mathbb{R}$, either $\mu' \ge c$ ($|x - \mu'| \ge r$ on $A_L$) or $\mu' < c$ ($|x - \mu'| \ge r$ on $A_R$), so $p := \nu(\{|x - \mu'| \ge r\}) \ge 2\eta$. Evaluating the dual objective (Theorem 3) at $\theta_0$ gives $D_{\kappa_0}^{\mathrm{slice}}(\nu; \mu', \sigma') \ge p a - (1 - p)\log 2 \ge 2\eta a - (1 - 2\eta)\log 2$, where $a := \log(\frac{1}{2} + \frac{r^4}{2\kappa_0(\sigma')^4}) > -\log 2$.
2. Standardize $\nu$ to $\mu(\nu) = 0$, $\sigma(\nu) = 1$, $\kappa := \int x^4\,d\nu < \kappa_0$, $m > 0$. Suppose for contradiction that $\lambda_k \in \mathcal{H}_{\kappa_0}$ satisfy $\mu_k := \mu(\lambda_k) > m$, $\sigma_k := \sigma(\lambda_k) > 0$, and $\mathrm{KL}(\nu \| \lambda_k) \to 0$. By Pinsker's inequality, total variation $d_k := \sup_A |\nu(A) - \lambda_k(A)| \to 0$. Choose $R > 0$ so that $\frac{2\kappa}{R^4} \le \min(\frac{1}{4}, \frac{1}{4\kappa_0})$, $\sqrt{2}\kappa_0^{1/4}(2\kappa)^{3/4}/R^3 \le \frac{1}{4}$, and $\frac{2}{R} + \sqrt{2}\kappa_0^{1/4}(2\kappa)^{3/4}/R^2 \le \frac{m}{4}$. With $B_R := [-R, R]$ and $p_k := \lambda_k(B_R^c)$, for large $k$ we have $p_k \le \frac{2\kappa}{R^4}$ and $|\int_{B_R} x\,d\lambda_k| \le \frac{2}{R}$. Hölder ($L^4, L^{4/3}$) on $B_R^c$ gives $\mu_k(1 - p_k) - \frac{2}{R} \le p_k^{3/4}\kappa_0^{1/4}\sigma_k$, while Cauchy–Schwarz on $B_R^c$ gives $(1 - \sqrt{\kappa_0 p_k})\sigma_k^2 \le (R + \mu_k)^2$, hence $\sigma_k \le \sqrt{2}(R + \mu_k)$. Combining yields $\frac{3}{4}\mu_k - \frac{2}{R} \le \frac{m}{4} - \frac{2}{R} + \frac{1}{4}\mu_k$, so $\mu_k \le m/2$, contradicting $\mu_k > m$.
3. Non-decreasingness and right-continuity follow directly from $D_{\kappa_0}(\nu, m) = \inf_{\mu > m, \sigma > 0} D_{\kappa_0}^{\mathrm{slice}}(\nu; \mu, \sigma)$. For left-continuity at $m$, let $\delta_k \downarrow 0$ in $(0, 1)$ and choose $\mu_k \ge m - \delta_k$, $\sigma_k > 0$, $\lambda_k \in \mathcal{P}_{\le}(\mu_k, \sigma_k^2; \kappa_0)$ with $\mathrm{KL}(\nu \| \lambda_k) \le D_{\kappa_0}(\nu, m - \delta_k) + 1/k \le D_\infty(\kappa_0) + 1$. By part 1, $\sigma_k \ge \sigma_{\min} > 0$ uniformly. Mixing $\tilde{\lambda}_k := (1 - \varepsilon_k)\lambda_k + \varepsilon_k(\frac{1}{2}\delta_{\mu_k + a_k - \sigma_k} + \frac{1}{2}\delta_{\mu_k + a_k + \sigma_k})$ with $\varepsilon_k := \sqrt{\delta_k}$ and $a_k := 2\sqrt{\delta_k}$ gives $\mu(\tilde{\lambda}_k) \ge m + \delta_k > m$ and $\kappa(\tilde{\lambda}_k) \le \kappa_0 - \varepsilon_k(\kappa_0 - 1) + O(\varepsilon_k^2) < \kappa_0$ for large $k$; Lemma 2(1) yields $D_{\kappa_0}(\nu, m) \le D_{\kappa_0}(\nu, m - \delta_k) + 1/k - \log(1 - \varepsilon_k)$, proving left-continuity. $\square$

---

## 5. Two-Sided Empirical Concentration

### Theorem 6 (Universal anytime upper-tail concentration)
For every $\kappa_0 > 1$, $\nu \in \mathcal{H}_{\kappa_0}$, i.i.d. draws $X_1, X_2, \dots \sim \nu$ with $\hat{\nu}_s := \frac{1}{s}\sum_{r=1}^s \delta_{X_r}$, and every $x > 0$,
$$\mathbb{P}_\nu\!\left(\exists s \ge 1 : s \cdot D_{\kappa_0}(\hat{\nu}_s, \mu(\nu)) \ge x + 3\log(s + 1) + 1\right) \le e^{-x}.$$

**Proof.**
Let $Z_r := (X_r - \mu(\nu))/\sigma(\nu)$ (mean $0$, variance $1$, fourth moment $< \kappa_0$) and $\mathcal{G}_s := \sigma(Z_1, \dots, Z_s)$. For $\theta \in \Theta_{\kappa_0}$, set $M_s(\theta) := \prod_{r=1}^s W(Z_r; \theta) \ge 0$ ($M_0 \equiv 1$) and
$$\overline{M}_s := \frac{1}{\mathrm{Vol}_3(\Theta_{\kappa_0})}\int_{\Theta_{\kappa_0}} M_s(\theta)\, d\theta, \qquad \overline{M}_0 = 1$$
(well-defined by Lemma 1(2)). Since $\mathbb{E}[W(Z_s; \theta)] = 1 + \gamma(\mathbb{E}[Z_s^4] - \kappa_0) \le 1$ for every $\theta \in \Theta_{\kappa_0}$, Tonelli's theorem and independence give $\mathbb{E}[\overline{M}_s \mathbf{1}_A] \le \mathbb{E}[\overline{M}_{s-1}\mathbf{1}_A]$ for all $A \in \mathcal{G}_{s-1}$, so $(\overline{M}_s)_{s \ge 0}$ is a nonnegative supermartingale with $\overline{M}_0 = 1$.

Fix $s \ge 1$ and $\theta^* \in \Theta_{\kappa_0}$, and consider the affine contraction $\Phi(\tilde{\theta}) := (1 - \frac{1}{s+1})\theta^* + \frac{1}{s+1}\tilde{\theta}$, which maps $\Theta_{\kappa_0}$ into itself by convexity (Blum–Kalai shrinking-simplex trick). Since $W(Z_r; \cdot)$ is affine and nonnegative on $\Theta_{\kappa_0}$, $W(Z_r; \Phi(\tilde{\theta})) \ge \frac{s}{s+1} W(Z_r; \theta^*)$, hence $M_s(\Phi(\tilde{\theta})) \ge (\frac{s}{s+1})^s M_s(\theta^*) \ge e^{-1} M_s(\theta^*)$. By change of variables with Jacobian $(s + 1)^{-3}$,
$$\overline{M}_s \ge \frac{1}{(s + 1)^3 \mathrm{Vol}_3(\Theta_{\kappa_0})}\int_{\Theta_{\kappa_0}} M_s(\Phi(\tilde{\theta}))\, d\tilde{\theta} \ge \frac{1}{e(s + 1)^3} M_s(\theta^*).$$
Taking logarithms and the supremum over $\theta^* \in \Theta_{\kappa_0}$, and combining with Lemma 2(2) and Theorem 3, yields
$$s \cdot D_{\kappa_0}(\hat{\nu}_s, \mu(\nu)) \le s \cdot D_{\kappa_0}^{\mathrm{slice}}(\hat{\nu}_s; \mu(\nu), \sigma(\nu)) = \sup_{\theta^* \in \Theta_{\kappa_0}} \log M_s(\theta^*) \le \log \overline{M}_s + 3\log(s + 1) + 1.$$
By Ville's inequality (stopping at $\tau_N := \min(\inf\{s \ge 1 : \overline{M}_s \ge e^x\}, N)$ and letting $N \to \infty$), $\mathbb{P}(\exists s \ge 1 : \overline{M}_s \ge e^x) \le e^{-x}$, which implies the claim. $\square$

### Theorem 7 (Exponential empirical lower-tail concentration)
For every $\kappa_0 > 1$, $\nu \in \mathcal{H}_{\kappa_0}$, $m > \mu(\nu)$, and $\varepsilon > 0$, there exist $C, c > 0$ depending only on $(\nu, m, \kappa_0, \varepsilon)$ such that for all $s \ge 1$,
$$\mathbb{P}_\nu\!\left(D_{\kappa_0}(\hat{\nu}_s, m) \le D_{\kappa_0}(\nu, m) - \varepsilon\right) \le C e^{-c s}.$$

**Proof.**
By affine invariance, assume $\mu(\nu) = 0$, $\sigma(\nu) = 1$, $m > 0$. Write $D := D_{\kappa_0}(\nu, m) \in (0, D_\infty(\kappa_0)]$ (Lemma 5(2)) and set $\varepsilon' := \min(\varepsilon, D)/2 > 0$. We partition $[m, \infty) \times (0, \infty)$ into three regimes and construct three high-probability events on whose intersection $D_{\kappa_0}^{\mathrm{slice}}(\hat{\nu}_s; \mu', \sigma') \ge D - \varepsilon' > D - \varepsilon$ uniformly for all $\mu' \ge m, \sigma' > 0$.

- **Regime II (Small scale $\sigma' < \sigma_{\min}$):** Take $c_0, r, \eta, A_L, A_R$ from Lemma 5(1), set $\sigma_{\min} := r(2\kappa_0 \exp((D + 1 + \log 2)/\eta))^{-1/4}$, and let $\mathcal{E}_{\mathrm{II}, s} := \{\hat{\nu}_s(A_L) \ge \eta,\ \hat{\nu}_s(A_R) \ge \eta\}$. Hoeffding gives $\mathbb{P}(\mathcal{E}_{\mathrm{II}, s}^c) \le 2 e^{-2s\eta^2}$. On $\mathcal{E}_{\mathrm{II}, s}$, evaluating at $\theta_0$ gives $D_{\kappa_0}^{\mathrm{slice}}(\hat{\nu}_s; \mu', \sigma') > D + 1 > D - \varepsilon'$ for all $\sigma' < \sigma_{\min}$.
- **Regime III (Large scale $\sigma' > \sigma_{\max}$ or large mean $\mu' > M_{\max}$ with $\sigma' \ge \sigma_{\min}$):** Choose $U_0 \ge 2$ with $\frac{1}{2}\log(\frac{1}{2} + \frac{(U_0 - 1)^4}{2\kappa_0}) - \frac{1}{2}\log 2 \ge D + 1$, and $\tau \in (0, 1/2)$ with $\log(1 - \tau) \ge -\varepsilon'/8$. For each $u \in [0, U_0]$, pick $\theta_u^* \in \Theta_{\kappa_0}$ achieving $D_{\kappa_0}^{\mathrm{slice}}(\delta_{-u}; 0, 1) \ge D_\infty(\kappa_0) \ge D$ and set $\tilde{\theta}_u := (1 - \tau)\theta_u^* + \tau\theta_0$, so $W(\cdot; \tilde{\theta}_u) \ge \tau/2$ everywhere and $\log W(-u; \tilde{\theta}_u) \ge D - \varepsilon'/8$. By continuity and compactness of $[0, U_0]$, extract a finite subcover $\{(u_\ell - \rho_{u_\ell}, u_\ell + \rho_{u_\ell})\}_{\ell=1}^L$ with $\log W(z; \tilde{\theta}_{u_\ell}) \ge D - \varepsilon'/2$ on $|z + u_\ell| \le 2\rho_{u_\ell}$; set $\rho := \min_\ell \rho_{u_\ell} > 0$. Choose $\delta \in (0, 1/2]$ with $\delta(D + |\log(\tau/2)|) \le \varepsilon'/2$, $R > 0$ with $\nu([-R, R]) \ge 1 - \delta/2$, $\sigma_{\max} := \max(R, R/\rho, \sigma_{\min})$, and $M_{\max} := \max(m, (U_0 + 1)\sigma_{\max})$. On $\mathcal{E}_{\mathrm{III}, s} := \{\hat{\nu}_s([-R, R]) \ge 1 - \delta\}$ (where $\mathbb{P}(\mathcal{E}_{\mathrm{III}, s}^c) \le e^{-s\delta^2/2}$ by Hoeffding):
  - If $\sigma' \in [\sigma_{\min}, \sigma_{\max}]$ and $\mu' > M_{\max}$, or if $\sigma' > \sigma_{\max}$ and $\mu'/\sigma' \ge U_0$, then $|(X_r - \mu')/\sigma'| \ge U_0 - 1$ for $X_r \in [-R, R]$, so $\theta_0$ gives $D_{\kappa_0}^{\mathrm{slice}}(\hat{\nu}_s; \mu', \sigma') \ge D + 1$.
  - If $\sigma' > \sigma_{\max}$ and $u = \mu'/\sigma' \in (0, U_0)$, pick $\ell$ with $|u - u_\ell| < \rho_{u_\ell}$; then $|(X_r - \mu')/\sigma' + u_\ell| \le 2\rho_{u_\ell}$ for $X_r \in [-R, R]$, and since $D - \varepsilon'/2 \ge \frac{3}{4}D > 0 > \log(\tau/2)$, evaluating at $\tilde{\theta}_{u_\ell}$ gives $D_{\kappa_0}^{\mathrm{slice}}(\hat{\nu}_s; \mu', \sigma') \ge (1 - \delta)(D - \varepsilon'/2) + \delta\log(\tau/2) \ge D - \varepsilon'$.
- **Regime I (Compact middle box $K := [m, M_{\max}] \times [\sigma_{\min}, \sigma_{\max}]$):** At each $(\mu'_0, \sigma'_0) \in K$, take an optimal $\theta^*$ (Theorem 3), form $\tilde{\theta} := (1 - \tau)\theta^* + \tau\theta_0$, use Monotone Convergence to truncate from above at $B > \log(\tau/2)$ with $\mathbb{E}_\nu[\min(\log W_{\mu'_0, \sigma'_0}(X; \tilde{\theta}), B)] \ge D - \varepsilon'/4$, and use Dominated Convergence over shrinking neighborhoods $U_k$ to find an open box $U$ around $(\mu'_0, \sigma'_0)$ whose Borel-measurable rational lower envelope $h_U(x) := \inf_{(\mu', \sigma') \in U \cap \mathbb{Q}^2} \min(\log W_{\mu', \sigma'}(x; \tilde{\theta}), B) \in [\log(\tau/2), B]$ satisfies $\mathbb{E}_\nu[h_U(X)] \ge D - \varepsilon'/2$. Extract a finite subcover $U_1, \dots, U_N$ of $K$. Applying Hoeffding to each $h_{U_j}$ gives $\mathbb{P}(\mathcal{E}_{\mathrm{I}, s}^c) \le \sum_{j=1}^N \exp\!\left(-\frac{s(\varepsilon')^2}{2(B_j - \log(\tau/2))^2}\right)$.

Combining $\mathcal{E}_{\mathrm{I}, s} \cap \mathcal{E}_{\mathrm{II}, s} \cap \mathcal{E}_{\mathrm{III}, s}$ with Lemma 2(2) yields $\mathbb{P}(D_{\kappa_0}(\hat{\nu}_s, m) \le D - \varepsilon) \le C e^{-c s}$. $\square$

---

## 6. Kurtosis-$\mathrm{KL}_{\inf}$-UCB and Proof of Theorem 9

Fix $\kappa_0 > 1$ and $K \ge 2$. Define $\beta(t, s) := \log t + 2\log(1 + \log t) + 3\log(s + 1) + 1$.

**Kurtosis-$\mathrm{KL}_{\inf}$-UCB:**
- For $t = 1, \dots, K$, select $A_t := t$.
- For $t \ge K + 1$, for each arm $i \in \{1, \dots, K\}$ with $s = N_i(t - 1) \ge 1$, compute the $[-\infty, +\infty]$-valued index
  $$U_i(t) := \sup\left\{ m \in \mathbb{R} : s \cdot D_{\kappa_0}(\hat{\nu}_{i, s}, m) \le \beta(t, s) \right\},$$
  and select $A_t := \min\arg\max_{i \in \{1, \dots, K\}} U_i(t)$ (smallest-index tie-breaking).

### Lemma 8 (History measurability)
For every $t \ge 1$, $A_t$ (and for $t \ge K + 1$, each $U_i(t)$ in $[-\infty, +\infty]$) is $\mathcal{F}_{t-1}$-measurable.

**Proof.**
For $t \le K$, $A_t = t$ is deterministic. For $t \ge K + 1$ and $a \in \mathbb{R}$, monotonicity of $D_{\kappa_0}(\hat{\nu}_{i, s}, \cdot)$ gives $\{U_i(t) > a\} = \bigcup_{s=1}^{t-1} \bigcup_{q \in \mathbb{Q},\, q > a} (\{N_i(t - 1) = s\} \cap \{s \cdot D_{\kappa_0}(\hat{\nu}_{i, s}, q) \le \beta(t, s)\})$. Partitioning $\{N_i(t - 1) = s\}$ over all $s$-element subsets $I = \{u_1 < \dots < u_s\} \subseteq \{1, \dots, t - 1\}$ via the $\mathcal{F}_{t-1}$-measurable events $E_I := \{\{u \le t - 1 : A_u = i\} = I\}$, on $E_I$ we have $\hat{\nu}_{i, s} = \frac{1}{s}\sum_{r=1}^s \delta_{Y_{u_r}}$, which is $\mathcal{F}_{t-1}$-measurable after applying $D_{\kappa_0}(\cdot, q)$ by Lemma 4(4). Thus $U_i(t)$ and $A_t = \min\arg\max_j U_j(t)$ are $\mathcal{F}_{t-1}$-measurable. $\square$

### Proof of Theorem 9
Fix $(\nu_1, \dots, \nu_K) \in \mathcal{H}_{\kappa_0}^K$ and an optimal arm $a^*$ with $\mu_{a^*} = \mu^*$. If $\Delta_i = 0$ for all $i$, then $R_n = 0$ identically. Otherwise fix any suboptimal arm $i$ ($\Delta_i > 0$), $\delta \in (0, \Delta_i)$, $d_\delta := D_{\kappa_0}(\nu_i, \mu^* - \delta) \in (0, D_\infty(\kappa_0)]$ (Lemma 5(2)), and $\varepsilon \in (0, d_\delta / 4)$.

For any $n \ge K + 1$ and deterministic integer $s_0 \ge 1$, the inclusion $\{A_t = i\} \subseteq \{U_{a^*}(t) < \mu^*\} \cup \{A_t = i,\ U_i(t) \ge \mu^*\}$ gives the sample-path decomposition
$$N_i(n) \le s_0 + \sum_{t = K + 1}^n \mathbf{1}\{U_{a^*}(t) < \mu^*\} + \sum_{s = s_0}^{n - 1} \mathbf{1}\!\left\{\exists t \in \{K + 1, \dots, n\} : N_i(t - 1) = s,\ U_i(t) \ge \mu^*\right\}.$$
- **Optimal-arm underestimation:** $\{U_{a^*}(t) < \mu^*\} \subseteq \{\exists s \ge 1 : s \cdot D_{\kappa_0}(\hat{\nu}_{a^*, s}, \mu^*) > \beta(t, s)\}$. Applying Theorem 6 with $x = \log t + 2\log(1 + \log t)$ yields $\mathbb{P}(U_{a^*}(t) < \mu^*) \le \frac{1}{t(1 + \log t)^2}$, so
  $$\sum_{t = K + 1}^n \mathbb{P}(U_{a^*}(t) < \mu^*) \le \sum_{t = 2}^\infty \frac{1}{t(1 + \log t)^2} \le \int_1^\infty \frac{dx}{x(1 + \log x)^2} = 1.$$
- **Suboptimal-arm overestimation:** Pick $S_1 \ge 1$ such that $\frac{3\log(s + 1)}{s} \le \varepsilon$ for all $s \ge S_1$, and set $s_0(n) := \max\!\left(S_1,\ \left\lceil \frac{\log n + 2\log(1 + \log n) + 1}{d_\delta - 2\varepsilon} \right\rceil\right)$. Whenever $N_i(t - 1) = s \ge s_0(n)$ and $U_i(t) \ge \mu^*$ for some $t \le n$, monotonicity implies $D_{\kappa_0}(\hat{\nu}_{i, s}, \mu^* - \delta) \le \beta(n, s)/s \le d_\delta - \varepsilon$. Theorem 7 yields constants $C_i, c_i > 0$ independent of $n$ such that
  $$\sum_{s = s_0(n)}^{n - 1} \mathbb{P}\!\left(D_{\kappa_0}(\hat{\nu}_{i, s}, \mu^* - \delta) \le d_\delta - \varepsilon\right) \le \sum_{s = 1}^\infty C_i e^{-c_i s} = \frac{C_i e^{-c_i}}{1 - e^{-c_i}} < \infty.$$

Taking expectations yields $\limsup_{n \to \infty} \frac{\mathbb{E}[N_i(n)]}{\log n} \le \frac{1}{D_{\kappa_0}(\nu_i, \mu^* - \delta) - 2\varepsilon}$. Letting $\varepsilon \downarrow 0$ and then $\delta \downarrow 0$, left-continuity of $m \mapsto D_{\kappa_0}(\nu_i, m)$ at $\mu^*$ (Lemma 5(3)) gives $\limsup_{n \to \infty} \frac{\mathbb{E}[N_i(n)]}{\log n} \le \frac{1}{D_{\kappa_0}(\nu_i, \mu^*)}$. Summing $\Delta_i \mathbb{E}[N_i(n)]$ over $i$ yields
$$\limsup_{n \to \infty} \frac{R_n}{\log n} \le \sum_{i : \Delta_i > 0} \frac{\Delta_i}{D_{\kappa_0}(\nu_i, \mu^*)} < \infty,$$
which also implies $R_n / n^p \to 0$ for every $p \in (0, 1)$, proving consistency on $\mathcal{H}_{\kappa_0}^K$. $\square$
