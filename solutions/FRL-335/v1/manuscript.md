# Exact Asymptotic Optimality of the Finite-Horizon Gittins Index Strategy for Gaussian Multi-Armed Bandits

*Human technical review is pending; no priority claim is made.*

## Abstract

We prove that the exact undiscounted finite-horizon Gittins index strategy attains the sharp information-theoretic logarithmic regret constant for unit-variance Gaussian multi-armed bandits under arbitrary fixed real means and arbitrary fixed independent proper Gaussian priors. Specifically, for every integer $d \ge 2$, every mean vector $\mu = (\mu_1, \dots, \mu_d) \in \mathbb{R}^d$, and every set of independent priors $\mathcal{N}(\mu_{i,0}, v_{i,0})$ with $\mu_{i,0} \in \mathbb{R}$ and $v_{i,0} \in (0, \infty)$, the frequentist expected regret $R_\mu(n)$ satisfies
$$\lim_{n \to \infty} \frac{R_\mu(n)}{\log n} \;=\; \sum_{i : \Delta_i > 0} \frac{2}{\Delta_i}, \qquad \Delta_i := \max_{1 \le j \le d} \mu_j - \mu_i.$$
This resolves the open question posed by Tor Lattimore (November 2015 preprint, p. 11; COLT 2016, Section 4, p. 12) and highlighted by Emilie Kaufmann (*Annals of Statistics*, 2018, Section 4.2). The proof is completely self-contained and elementary—requiring no Brownian motion, free-boundary PDEs, or external diffusion asymptotics. It combines a three-line prophet upper bound $\alpha(v, h) \le \sqrt{2 v \log h}$, an explicit two-stage stopping-time lower bound $\alpha(v, h)/\sqrt{v} \ge \sqrt{2\log(v h) - 5\log\log(v h) - 11}$ for $v \in (0, 1]$ and $v h \ge e^{18}$, a fixed-margin $\varepsilon > 0$ regret decomposition showing that optimal-arm index under-estimation contributes only $O_{\mu, \text{prior}, \varepsilon}(1)$ expected rounds across all three pull-count regimes, and a direct trajectory-density change-of-measure lower bound for horizon-dependent policies. Every lemma and theorem is formally verified in standalone Lean 4.24.0 + Mathlib (`Solution.lean`, 17 certified targets, standard axioms only).

---

## 1. Problem Formulation and Notation

Fix an integer $d \ge 2$, an arbitrary unknown real mean vector $\mu = (\mu_1, \dots, \mu_d) \in \mathbb{R}^d$, and arbitrary fixed independent proper Gaussian prior parameters $(\mu_{i,0}, v_{i,0}) \in \mathbb{R} \times (0, \infty)$ for $i \in \{1, \dots, d\}$. Define the positive finite prior precisions
$$\lambda_{i,0} := \frac{1}{v_{i,0}} \in (0, \infty), \qquad i \in \{1, \dots, d\}.$$
Let $\phi(u) := \frac{1}{\sqrt{2\pi}} e^{-u^2/2}$ and $\bar\Phi(u) := \int_u^\infty \phi(y)\,dy$ denote the standard normal density and upper tail function.

### 1.1. The Finite-Horizon Gittins Index $\gamma(m, v, h)$

For any $m \in \mathbb{R}$, $v \in (0, \infty)$, and integer $h \ge 1$, let $(\tilde\Omega, \tilde{\mathcal{F}}, \tilde{\mathbb{P}})$ be the canonical probability space $\mathbb{R} \times \mathbb{R}^h$ equipped with the product measure $\mathcal{N}(m, v) \otimes \mathcal{N}(0, 1)^{\otimes h}$, carrying independent coordinates $Z \sim \mathcal{N}(m, v)$ and $\eta_1, \dots, \eta_h \stackrel{\text{iid}}{\sim} \mathcal{N}(0, 1)$. Set $Y_j := Z + \eta_j$ for $1 \le j \le h$, so $Z \sim \mathcal{N}(m, v)$ and conditionally on $Z$ the observations $Y_1, \dots, Y_h$ are i.i.d. $\mathcal{N}(Z, 1)$. Let $\mathcal{F}_k := \sigma(Y_1, \dots, Y_k)$ for $1 \le k \le h$, and let $\mathcal{T}_h$ denote the class of bounded stopping times $\tau : \tilde\Omega \to \{1, \dots, h\}$ adapted to $(\mathcal{F}_k)_{k=1}^h$, meaning $\{\tau = k\} \in \mathcal{F}_k$ for every $1 \le k \le h$. Because $1 \le \tau \le h$, we have $|Z\tau| \le h|Z| \in L^1(\tilde{\mathbb{P}})$ and $1 \le \tilde{\mathbb{E}}[\tau] \le h$, so
$$\gamma(m, v, h) := \sup_{\tau \in \mathcal{T}_h} \frac{\tilde{\mathbb{E}}[Z \tau]}{\tilde{\mathbb{E}}[\tau]}$$
is well-defined and finite.

*(Remark on stopping-time conventions: Lemma 3 holds for every real-valued random variable $1 \le \tau \le h$ without requiring adaptedness or determinism, while Lemma 4 exhibits a concrete deterministic two-stage stopping time in $\mathcal{T}_h$. Consequently, the exact asymptotic result is unchanged if randomized stopping times are permitted.)*

### 1.2. Reward-Tape Model, Conjugate Posterior, and Frequentist Regret

For any horizon $n \ge 1$ and mean vector $\mu \in \mathbb{R}^d$, let $(\Omega_n, \mathcal{B}(\Omega_n), \mathbb{P}_\mu)$ be the finite product space $\Omega_n := \mathbb{R}^{\{1, \dots, d\} \times \{1, \dots, n\}}$ equipped with the product Gaussian law under which the coordinates $(X_{i,r})_{1 \le i \le d,\, 1 \le r \le n}$ are mutually independent with $X_{i,r} \sim \mathcal{N}(\mu_i, 1)$. For each arm $i \in \{1, \dots, d\}$ and integer $s \in \{0, \dots, n\}$, define the conjugate Gaussian posterior variance and mean after $s$ pulls of arm $i$:
$$v_{i, s} := \frac{1}{\lambda_{i,0} + s}, \qquad m_{i, s} := \frac{\lambda_{i,0} \mu_{i,0} + \sum_{r=1}^s X_{i, r}}{\lambda_{i,0} + s},$$
with the empty sum $\sum_{r=1}^0 X_{i,r} := 0$. (Under independent priors $\theta_i \sim \mathcal{N}(\mu_{i,0}, \lambda_{i,0}^{-1})$ and conditionally independent $\mathcal{N}(\theta_i, 1)$ rewards, completing the square in the posterior log-density yields independent posteriors $\mathcal{N}(m_{i,s}, v_{i,s})$.)

For fixed horizon $n \ge 1$, the finite-horizon Gittins index policy $\pi_n$ initializes $N_i(0) := 0$ ($1 \le i \le d$) and executes for $t = 1, \dots, n$:
$$\gamma_i(t) := \gamma\!\left(m_{i, N_i(t-1)},\, v_{i, N_i(t-1)},\, n - t + 1\right), \qquad A_t := \min \arg\max_{1 \le i \le d} \gamma_i(t),$$
$$R_t := X_{A_t, N_{A_t}(t-1) + 1}, \qquad N_i(t) := N_i(t-1) + \mathbf{1}\{A_t = i\}.$$
By Lemma 1 below, $m \mapsto \gamma(m, v, h) = m + \alpha(v, h)$ is affine, so $\gamma_i(t)$, $A_t$, $R_t$, and $N_i(t)$ are Borel measurable functions of the history $(R_1, \dots, R_{t-1})$. Letting $\mu^* := \max_{1 \le j \le d} \mu_j$ and $\Delta_i := \mu^* - \mu_i \ge 0$, the frequentist expected regret conditional on $\mu$ is
$$R_\mu(n) := \mathbb{E}_\mu\!\left[\sum_{t=1}^n \Delta_{A_t}\right] = \sum_{i : \Delta_i > 0} \Delta_i\,\mathbb{E}_\mu[N_i(n)].$$

---

## 2. Structural Properties and Explicit Bounds on $\gamma(m, v, h)$

### Lemma 1 (Shift Invariance, Nonnegativity, and Base Case)
For every $m \in \mathbb{R}$, $v \in (0, \infty)$, and integer $h \ge 1$,
$$\gamma(m, v, h) = m + \alpha(v, h), \qquad \text{where } \alpha(v, h) := \gamma(0, v, h).$$
Moreover, $\alpha(v, h) \ge 0$ for all $h \ge 1$, and $\alpha(v, 1) = 0$.

**Proof.** Set $Z_0 := Z - m \sim \mathcal{N}(0, v)$ and $Y_{0,j} := Y_j - m = Z_0 + \eta_j$ ($1 \le j \le h$). Because translation by $m$ is a measurable bijection of $\mathbb{R}^k$, $\sigma(Y_1, \dots, Y_k) = \sigma(Y_{0,1}, \dots, Y_{0,k})$ for every $1 \le k \le h$, so the stopping-time class $\mathcal{T}_h$ is identical under $(Z, Y)$ and $(Z_0, Y_0)$. For every $\tau \in \mathcal{T}_h$,
$$\frac{\tilde{\mathbb{E}}[Z\tau]}{\tilde{\mathbb{E}}[\tau]} = \frac{\tilde{\mathbb{E}}[(m + Z_0)\tau]}{\tilde{\mathbb{E}}[\tau]} = m + \frac{\tilde{\mathbb{E}}[Z_0 \tau]}{\tilde{\mathbb{E}}[\tau]}.$$
Taking the supremum over $\tau \in \mathcal{T}_h$ yields $\gamma(m, v, h) = m + \alpha(v, h)$. The constant stopping time $\tau \equiv 1 \in \mathcal{T}_h$ gives payoff $0$, hence $\alpha(v, h) \ge 0$. When $h = 1$, $\mathcal{T}_1 = \{1\}$, giving $\alpha(v, 1) = 0$. $\square$

---

### Lemma 2 (Gaussian Tail and Truncated-Expectation Bounds)
Let $W \sim \mathcal{N}(0, 1)$.
1. **Chernoff tail bound:** For all $u \ge 0$, $\mathbb{P}(W \ge u) \le e^{-u^2/2}$.
2. **Truncated expectation identity:** For all $r > 0$, $\mathbb{E}[(W - r)_+] = \phi(r) - r\bar\Phi(r) = \int_r^\infty \bar\Phi(t)\,dt$.
3. **Upper bound:** For all $r > 0$, $\mathbb{E}[(W - r)_+] \le \phi(r)/r^2$.
4. **Lower bound:** For all $r > 0$, $\mathbb{E}[(W - r)_+] \ge \phi(r)(r^{-2} - 3r^{-4})$; in particular, for all $r \ge \sqrt{6}$,
   $$\mathbb{E}[(W - r)_+] \;\ge\; \frac{\phi(r)}{2 r^2} \;=\; \frac{1}{2\sqrt{2\pi}\, r^2} e^{-r^2/2}.$$

**Proof.**
1. For $u \ge 0$, $\{W \ge u\} \subseteq \{e^{uW} \ge e^{u^2}\}$, so Markov's inequality yields $\mathbb{P}(W \ge u) \le \mathbb{P}(e^{uW} \ge e^{u^2}) \le e^{-u^2}\mathbb{E}[e^{uW}] = e^{-u^2/2}$.
2. Since $\phi'(y) = -y\phi(y)$ and $\lim_{y\to\infty}\phi(y) = 0$, integrating $(y - r)\phi(y) = -\phi'(y) - r\phi(y)$ over $(r, \infty)$ gives $\mathbb{E}[(W - r)_+] = \phi(r) - r\bar\Phi(r)$. Tonelli's theorem on $\{(t, y) : r < t < y\}$ gives $\int_r^\infty (y - r)\phi(y)\,dy = \int_r^\infty \bar\Phi(t)\,dt$.
3. For $t > 0$, $\bar\Phi(t) = \int_t^\infty \phi(y)\,dy \le \int_t^\infty \frac{y}{t}\phi(y)\,dy = \frac{\phi(t)}{t}$. Hence
   $$\mathbb{E}[(W - r)_+] = \int_r^\infty \bar\Phi(t)\,dt \le \int_r^\infty \frac{\phi(t)}{t}\,dt \le \frac{1}{r^2}\int_r^\infty t\phi(t)\,dt = \frac{\phi(r)}{r^2}.$$
4. Define $g(r) := \phi(r)(r^{-1} - r^{-3} + 3r^{-5}) - \bar\Phi(r)$ for $r > 0$. Differentiating using $\phi'(r) = -r\phi(r)$ and $\bar\Phi'(r) = -\phi(r)$ gives exact telescoping $g'(r) = -15 r^{-6}\phi(r) < 0$. Because $\lim_{r\to\infty} g(r) = 0$, we have $g(r) > 0$ for all $r > 0$, i.e., $\bar\Phi(r) < \phi(r)(r^{-1} - r^{-3} + 3r^{-5})$. Multiplying by $-r$ and adding $\phi(r)$ yields $\mathbb{E}[(W - r)_+] = \phi(r) - r\bar\Phi(r) > \phi(r)(r^{-2} - 3r^{-4})$. For $r \ge \sqrt{6}$, $3/r^4 \le 1/(2r^2)$, giving $\mathbb{E}[(W - r)_+] \ge \phi(r)/(2r^2)$. $\square$

---

### Lemma 3 (Prophet Upper Bound on $\alpha(v, h)$)
For every $v \in (0, \infty)$ and every integer $h \ge 1$,
$$0 \;\le\; \alpha(v, h) \;\le\; \sqrt{2 v \log h}.$$

**Proof.** Nonnegativity and the case $h = 1$ follow from Lemma 1. Fix $h \ge 2$ and set $z := \sqrt{2\log h}$. Write $Z_0 = \sqrt{v}\,\tilde{Z}$ with $\tilde{Z} \sim \mathcal{N}(0, 1)$. For any $\tau$ satisfying $1 \le \tau \le h$, we have the pointwise inequality
$$(\tilde{Z} - z)\tau \;\le\; (\tilde{Z} - z) + (h - 1)(\tilde{Z} - z)_+$$
(checked separately for $\tilde{Z} \le z$ using $\tau \ge 1$ and for $\tilde{Z} > z$ using $\tau \le h$). Taking expectations and applying Lemma 2(3) with $e^{-z^2/2} = h^{-1}$ gives
$$\tilde{\mathbb{E}}[(\tilde{Z} - z)\tau] \le -z + (h - 1)\tilde{\mathbb{E}}[(\tilde{Z} - z)_+] \le -z + (h - 1)\frac{e^{-z^2/2}}{\sqrt{2\pi}\, z^2} < -z + \frac{1}{\sqrt{2\pi}\, z^2}.$$
Because $h \ge 2$, $\log h \ge \log 2 > \frac{1}{2}$, so $z^2 = 2\log h > 1$, hence $z^3 > 1 > \frac{1}{\sqrt{2\pi}}$ and $\tilde{\mathbb{E}}[(\tilde{Z} - z)\tau] < 0$. Dividing by $\tilde{\mathbb{E}}[\tau] \ge 1$ yields $\tilde{\mathbb{E}}[Z_0 \tau]/\tilde{\mathbb{E}}[\tau] < z\sqrt{v} = \sqrt{2 v \log h}$. Taking the supremum over $\tau \in \mathcal{T}_h$ completes the proof. $\square$

---

### Lemma 4 (Two-Stage Stopping-Time Lower Bounds on $\alpha(v, h)$)
Set $U_0 := 18$ and $X_0 := e^{18}$.
1. **Two-stage criterion:** For every $v \in (0, \infty)$ (with $t_0 := v^{-1}$), every integer $h \ge 2$, every integer $k \in \{1, \dots, h - 1\}$, and every $z > 0$, if
   $$-k z + (h - k)\,\mathbb{E}\!\left[(\tilde{M}_k - z)_+\right] \;\ge\; 0, \qquad \tilde{M}_k \sim \mathcal{N}(0, \sigma_k^2), \quad \sigma_k^2 := \frac{k}{t_0 + k},$$
   then $\alpha(v, h) \ge z\sqrt{v}$.
2. **Divergence for arbitrary fixed $v > 0$:** For every $v \in (0, \infty)$ and $z_0 \ge \sqrt{6}$, letting $\sigma_1 := (v^{-1} + 1)^{-1/2} \in (0, 1)$, if
   $$h \;\ge\; 1 + \frac{2\sqrt{2\pi}\, z_0^3}{\sigma_1^3} \exp\!\left(\frac{z_0^2}{2\sigma_1^2}\right),$$
   then $\alpha(v, h) \ge z_0\sqrt{v}$. In particular, $\lim_{h \to \infty} \alpha(v, h) = +\infty$.
3. **Uniform logarithmic lower bound for $v \in (0, 1]$:** For every $v \in (0, 1]$ and every integer $h \ge 1$ with $x := v h \ge X_0 = e^{18}$,
   $$\frac{\alpha(v, h)}{\sqrt{v}} \;\ge\; \sqrt{2\log x - 5\log\log x - 11} \;\ge\; \sqrt{\frac{1}{2}\log x}.$$

**Proof.**
1. On $(\tilde\Omega, \tilde{\mathcal{F}}, \tilde{\mathbb{P}})$ with $Z_0 \sim \mathcal{N}(0, v)$ and $Y_j = Z_0 + \eta_j$, set $S_k := \sum_{j=1}^k Y_j$, $M_k := \frac{v}{1 + k v} S_k$, and $R_k := Z_0 - M_k$. Then $(R_k, M_k)$ is centered jointly Gaussian with $\tilde{\mathbb{E}}[M_k^2] = v \frac{k}{t_0 + k} = v\sigma_k^2$ and $\tilde{\mathbb{E}}[R_k M_k] = \frac{v}{1+kv}(kv) - \frac{kv^2}{1+kv} = 0$, so $R_k$ and $M_k$ are independent. For $\lambda := z\sqrt{v}$, the stopping time $\tau := k + (h - k)\mathbf{1}\{M_k > \lambda\}$ takes values in $\{k, h\}$ with $\{\tau = k\} = \{M_k \le \lambda\} \in \mathcal{F}_k$ and $\{\tau = h\} = \{M_k > \lambda\} \in \mathcal{F}_k \subseteq \mathcal{F}_h$, hence $\tau \in \mathcal{T}_h$. Using $R_k \perp M_k$ and $\tilde{\mathbb{E}}[R_k] = \tilde{\mathbb{E}}[Z_0] = 0$:
   $$\tilde{\mathbb{E}}[(Z_0 - \lambda)\tau] = -k\lambda + (h - k)\tilde{\mathbb{E}}[(M_k - \lambda)_+] = \sqrt{v}\!\left(-k z + (h - k)\tilde{\mathbb{E}}[(\tilde{M}_k - z)_+]\right),$$
   where $\tilde{M}_k := M_k/\sqrt{v} \sim \mathcal{N}(0, \sigma_k^2)$. If this is $\ge 0$, then $\alpha(v, h) \ge \tilde{\mathbb{E}}[Z_0 \tau]/\tilde{\mathbb{E}}[\tau] \ge z\sqrt{v}$.

2. Apply part (1) with $k = 1$ and $z = z_0 \ge \sqrt{6}$. Then $r_0 := z_0/\sigma_1 > z_0 \ge \sqrt{6}$, so Lemma 2(4) gives $\mathbb{E}[(\tilde{M}_1 - z_0)_+] = \sigma_1\mathbb{E}[(W - r_0)_+] \ge \frac{\sigma_1^3}{2\sqrt{2\pi}\,z_0^2}\exp(-z_0^2/(2\sigma_1^2))$. The hypothesis on $h$ ensures $h \ge 2$ and $-z_0 + (h - 1)\mathbb{E}[(\tilde{M}_1 - z_0)_+] \ge 0$, giving $\alpha(v, h) \ge z_0\sqrt{v}$.

3. Fix $t_0 := v^{-1} \ge 1$ and $h \ge 1$ with $x = h/t_0 \ge e^{18}$, and write $u := \log x \ge 18$. Set $\psi(u) := \frac{3}{2}u - 5\log u - 11$. On $[18, \infty)$, $\psi'(u) = \frac{3}{2} - \frac{5}{u} > 0$, and $e^3 > 2.7^3 = 19.683 > 18 \implies \log 18 < 3 \implies \psi(18) > 1 > 0$. Setting $z := \sqrt{2u - 5\log u - 11}$ gives $z^2 = \frac{1}{2}u + \psi(u) > \frac{1}{2}u \ge 9 > 6$ and $z^2 < 2u$.

   Choose $k := \lceil z^2 t_0 / 2 \rceil$. Since $z^2 t_0/2 \ge 3$, we have $3 \le k < \frac{z^2 t_0}{2} + 1 \le \frac{2}{3} z^2 t_0$. Moreover, $e^u > u^3/6 \ge 54 u > \frac{8}{3} u$ for $u \ge 18$, so $k < \frac{4}{3} u t_0 < \frac{1}{2} e^u t_0 = \frac{h}{2}$, confirming $1 \le k \le h - 1$ and $h - k > h/2$.

   Because $k \ge 3 t_0$, $\sigma_k^2 = \frac{k}{t_0 + k} \ge \frac{3}{4}$ and $\sigma_k^3 \ge \frac{3\sqrt{3}}{8}$; also $r := z/\sigma_k > z > \sqrt{6}$ and $r^2/2 = \frac{z^2}{2}(1 + t_0/k) \le \frac{z^2}{2} + 1$. Applying Lemma 2(4) together with $z^5 < (2u)^{5/2} = 4\sqrt{2}\,u^{5/2}$ and $e^{-z^2/2} = x^{-1} u^{5/2} e^{11/2}$:
   $$\frac{(h - k)\,\mathbb{E}[(\tilde{M}_k - z)_+]}{k z} > \frac{h/2}{\frac{2}{3}z^2 t_0 \cdot z}\cdot \frac{3\sqrt{3}/8}{2\sqrt{2\pi}\,z^2}\cdot e^{-1} e^{-z^2/2} > \frac{9\sqrt{3}\,e^{9/2}}{512\sqrt{\pi}} > 1,$$
   using $\sqrt{3} > 1.73$, $e > 2.71$, $\sqrt{e} > 1.64$, and $\sqrt{\pi} < 1.78$ ($9\cdot 1.73\cdot 88.4 > 1376 > 912 > 512\cdot 1.78$). Thus $-kz + (h - k)\mathbb{E}[(\tilde{M}_k - z)_+] > 0$, and part (1) gives $\alpha(v, h) \ge z\sqrt{v}$. $\square$

---

## 3. Sharp Asymptotic Regret Upper Bound

Fix $\mu \in \mathbb{R}^d$, choose an optimal arm $i^* \in \arg\max_{1 \le j \le d} \mu_j$ (so $\mu_{i^*} = \mu^*$), fix any suboptimal arm $i$ with $\Delta_i = \mu^* - \mu_i > 0$, and fix $\varepsilon \in (0, \Delta_i / 2)$. At every round $t \in \{1, \dots, n\}$, $A_t = i$ implies $\gamma_i(t) \ge \gamma_{i^*}(t)$, so
$$\mathbb{E}_\mu[N_i(n)] \;\le\; B_i(n, \varepsilon) + A(n, \varepsilon),$$
where
$$B_i(n, \varepsilon) := \mathbb{E}_\mu\!\left[\sum_{t=1}^n \mathbf{1}\{A_t = i,\; \gamma_i(t) \ge \mu^* - \varepsilon\}\right], \qquad A(n, \varepsilon) := \mathbb{E}_\mu\!\left[\sum_{t=1}^n \mathbf{1}\{\gamma_{i^*}(t) < \mu^* - \varepsilon\}\right].$$

### Lemma 5 (Event B: Suboptimal-Arm Index Exceedance Bound)
For every suboptimal arm $i$ ($\Delta_i > 0$), every $\varepsilon \in (0, \Delta_i/2)$, and every $n \ge 2$,
$$B_i(n, \varepsilon) \;\le\; \frac{2\log n}{(\Delta_i - 2\varepsilon)^2} + \left\lceil \frac{2\lambda_{i,0}|\mu_{i,0} - \mu_i|}{\varepsilon} \right\rceil + 2 + \frac{e^{-\varepsilon^2/8}}{1 - e^{-\varepsilon^2/8}}.$$

**Proof.** On $\{A_t = i\}$, the counter $N_i(t - 1)$ strictly increases after round $t$, so $t \mapsto N_i(t - 1)$ is injective on $\{t \in \{1, \dots, n\} : A_t = i\}$ with range in $\{0, \dots, n - 1\}$. By Lemmas 1 and 3, $\gamma_i(t) \le m_{i, N_i(t-1)} + \sqrt{2 v_{i, N_i(t-1)} \log n}$, so pointwise
$$\sum_{t=1}^n \mathbf{1}\{A_t = i,\; \gamma_i(t) \ge \mu^* - \varepsilon\} \;\le\; \sum_{s=0}^{n-1} \mathbf{1}\!\left\{m_{i,s} + \sqrt{2 v_{i,s}\log n} \ge \mu^* - \varepsilon\right\}.$$
Let $L_i(n, \varepsilon) := \max\!\left(\lceil \frac{2\log n}{(\Delta_i - 2\varepsilon)^2}\rceil,\; \lceil \frac{2\lambda_{i,0}|\mu_{i,0} - \mu_i|}{\varepsilon}\rceil + 1\right) \ge 1$. For $0 \le s < L_i(n, \varepsilon)$ bound the indicator by $1$. For $s \ge L_i(n, \varepsilon)$ (so $s \ge 1$), $v_{i,s} = (\lambda_{i,0} + s)^{-1} < s^{-1} \le (\Delta_i - 2\varepsilon)^2/(2\log n)$ gives $\sqrt{2 v_{i,s}\log n} \le \Delta_i - 2\varepsilon$, and $\frac{\lambda_{i,0}(\mu_{i,0} - \mu_i)}{\lambda_{i,0} + s} \le \frac{\varepsilon}{2}$. Thus $m_{i,s} + \sqrt{2 v_{i,s}\log n} \ge \mu_i + \Delta_i - \varepsilon$ forces $\tilde{Z}_{i,s} := \frac{1}{\sqrt{s}}\sum_{r=1}^s (X_{i,r} - \mu_i) \ge \frac{\lambda_{i,0} + s}{\sqrt{s}}\frac{\varepsilon}{2} \ge \frac{\varepsilon}{2}\sqrt{s}$. By Lemma 2(1), each tail probability is at most $e^{-\varepsilon^2 s/8}$. Summing over $s \ge 0$ yields the claimed bound. $\square$

---

### Lemma 6 (Event A: Uniform $O(1)$ Optimal-Arm Under-Estimation Bound)
For every $\varepsilon > 0$, there exists a finite constant $K = K(\mu_{i^*}, \mu_{i^*,0}, \lambda_{i^*,0}, \varepsilon) < \infty$, independent of $n$, such that for all $n \ge 1$,
$$A(n, \varepsilon) \;\le\; K.$$

**Proof.** Drop the subscript $i^*$ and write $\mu_1 := \mu_{i^*}$, $\mu_0 := \mu_{i^*,0}$, $\lambda_0 := \lambda_{i^*,0} > 0$, $v_s := (\lambda_0 + s)^{-1}$, and $m_s := m_{i^*,s}$. Because $N_{i^*}(t - 1) \in \{0, \dots, t - 1\}$, swapping the finite double sum $\sum_{t=1}^n \sum_{s=0}^{t-1} = \sum_{s=0}^{n-1} \sum_{t=s+1}^n$ and substituting $h = n - t + 1 \in \{1, \dots, n - s\}$ yields
$$A(n, \varepsilon) \;\le\; \sum_{s=0}^{n-1} \sum_{h=1}^{n-s} \mathbb{P}_\mu\!\left(m_s + \alpha(v_s, h) < \mu_1 - \varepsilon\right).$$
Set $S_0 := \lceil 2\lambda_0|\mu_0 - \mu_1|/\varepsilon \rceil + 1 \ge 1$ and partition $s \ge 0$ into three regimes.

- **Regime 0 ($s = 0$):** Here $m_0 = \mu_0$ is deterministic and $v_0 = \lambda_0^{-1} > 0$. Setting $z_0 := \max(\sqrt{6}, \max(0, \mu_1 - \mu_0)/\sqrt{v_0})$, $\sigma_1 := (\lambda_0 + 1)^{-1/2}$, and $H_0 := \lceil 1 + 2\sqrt{2\pi}\,z_0^3 \sigma_1^{-3}\exp(z_0^2/(2\sigma_1^2))\rceil$, Lemma 4(2) implies $m_0 + \alpha(v_0, h) \ge \mu_1 > \mu_1 - \varepsilon$ for all $h \ge H_0$. Hence the $s = 0$ sum is at most $H_0$.

- **Exact rewrite for $s \ge 1$:** With $Z_s := -\frac{1}{\sqrt{s}}\sum_{r=1}^s (X_{i^*,r} - \mu_1) \sim \mathcal{N}(0, 1)$, the event $\{m_s + \alpha(v_s, h) < \mu_1 - \varepsilon\}$ is equivalent to
  $$Z_s \;>\; \sqrt{1 + \frac{\lambda_0}{s}}\,\frac{\alpha(v_s, h)}{\sqrt{v_s}} + \frac{\lambda_0 + s}{\sqrt{s}}\varepsilon + \frac{\lambda_0(\mu_0 - \mu_1)}{\sqrt{s}}. \tag{$\ast$}$$
  Notice that for every $s \ge 1$, $v_s = (\lambda_0 + s)^{-1} \in (0, 1)$, so Lemma 4(3) applies whenever $x_h := h/(\lambda_0 + s) \ge X_0 = e^{18}$.

- **Regime 1 ($1 \le s < S_0$):** Fix $s \in \{1, \dots, S_0 - 1\}$ and set $\delta_s := \lambda_0/s > 0$, $\beta_s := \sqrt{1 + \delta_s} > 1$, and $B_s := \lambda_0|\mu_0 - \mu_1|/\sqrt{s}$. From $(\ast)$, $Z_s > \beta_s \alpha(v_s, h)/\sqrt{v_s} - B_s$. Define
  $$U_s := \max\!\left(18,\; \left(\frac{32(1 + \delta_s)}{\delta_s}\right)^2,\; \frac{32 B_s^2(1 + \delta_s)}{\delta_s^2}\right), \qquad X_s := e^{U_s}, \qquad h_s := \lceil X_s(\lambda_0 + s)\rceil.$$
  The terms $1 \le h < h_s$ contribute at most $X_s(\lambda_0 + s)$. For $h \ge h_s$, $u := \log x_h \ge U_s \ge 18$. Since $\log u \le \sqrt{u}$ for all $u > 0$, we have $5\log u + 11 \le 16\sqrt{u} \le \frac{\delta_s}{2(1 + \delta_s)} u$, so Lemma 4(3) gives
  $$\beta_s \frac{\alpha(v_s, h)}{\sqrt{v_s}} \ge \sqrt{1 + \delta_s}\sqrt{2\!\left(1 - \frac{\delta_s}{4(1+\delta_s)}\right)u} = \sqrt{2\!\left(1 + \frac{3\delta_s}{4}\right)u}.$$
  Since $\sqrt{2(1 + \frac{3\delta_s}{4})u} - \sqrt{2(1 + \frac{\delta_s}{2})u} \ge \frac{\delta_s\sqrt{u}}{4\sqrt{2(1+\delta_s)}} \ge B_s$, Lemma 2(1) yields $\mathbb{P}_\mu(m_s + \alpha(v_s, h) < \mu_1 - \varepsilon) \le x_h^{-(1 + \delta_s/2)}$. Separating $h = h_s$ ($\le 1$) and comparing the decreasing sum for $h \ge h_s + 1$ with $(\lambda_0 + s)\int_{X_s}^\infty x^{-(1+\delta_s/2)}\,dx$ yields
  $$\sum_{h=1}^{n-s} \mathbb{P}_\mu(m_s + \alpha(v_s, h) < \mu_1 - \varepsilon) \le X_s(\lambda_0 + s) + 1 + \frac{2(\lambda_0 + s)}{\delta_s} X_s^{-\delta_s/2}.$$
  Summing over the finitely many $1 \le s < S_0$ gives a finite constant $K_1$ independent of $n$.

- **Regime 2 ($s \ge S_0$):** Here $s \ge S_0 > 2\lambda_0|\mu_0 - \mu_1|/\varepsilon$, so $(\ast)$ simplifies to $Z_s > \alpha(v_s, h)/\sqrt{v_s} + \frac{\varepsilon}{2}\sqrt{s}$. Set $h_0(s) := \lceil X_0(\lambda_0 + s)\rceil$.
  - For $1 \le h < h_0(s)$ (at most $X_0(\lambda_0 + s)$ terms), dropping $\alpha(v_s, h) \ge 0$ and applying Lemma 2(1) gives at most $X_0(\lambda_0 + s)e^{-\varepsilon^2 s/8}$.
  - For $h \ge h_0(s)$, $x_h = h/(\lambda_0 + s) \ge X_0 = e^{18}$. Setting $a := \varepsilon/(2\sqrt{2}) > 0$ and $y := \sqrt{2\log x_h - 5\log\log x_h - 11} + \frac{\varepsilon}{2}\sqrt{s}$, Lemma 4(3) and $s \ge 1$ yield
    $$\frac{y^2}{2} \ge \log x_h - \frac{5}{2}\log\log x_h - \frac{11}{2} + a\sqrt{\log x_h} + \frac{\varepsilon^2 s}{8},$$
    so Lemma 2(1) gives $\mathbb{P}_\mu(m_s + \alpha(v_s, h) < \mu_1 - \varepsilon) \le e^{11/2} e^{-\varepsilon^2 s/8} f(x_h)$, where $f(x) := x^{-1}(\log x)^{5/2} e^{-a\sqrt{\log x}}$ is strictly decreasing on $[e^{18}, \infty)$ with $f(e^{18}) < 1$. Substituting $w = \sqrt{\log x}$ ($\frac{dx}{x} = 2w\,dw$) gives
    $$\int_{e^{18}}^\infty f(x)\,dx = 2\int_{\sqrt{18}}^\infty w^6 e^{-a w}\,dw \le 2\int_0^\infty w^6 e^{-a w}\,dw = \frac{1440}{a^7},$$
    so $\sum_{h = h_0(s)}^{n-s} f(x_h) \le 1 + \frac{1440}{a^7}(\lambda_0 + s)$.
  Summing both ranges over $s \ge 1$ with $r := e^{-\varepsilon^2/8} \in (0, 1)$ gives a finite constant $K_2$ independent of $n$.

Combining Regimes 0, 1, and 2 yields $A(n, \varepsilon) \le H_0 + K_1 + K_2 =: K < \infty$ for every $n \ge 1$. $\square$

---

### Theorem 1 (Sharp Asymptotic Regret Upper Bound)
For every fixed $\mu \in \mathbb{R}^d$ and fixed proper independent Gaussian priors $(\mu_{i,0}, v_{i,0}) \in \mathbb{R} \times (0, \infty)$,
$$\limsup_{n \to \infty} \frac{R_\mu(n)}{\log n} \;\le\; \sum_{i : \Delta_i > 0} \frac{2}{\Delta_i}.$$

**Proof.** If $\Delta_i = 0$ for all $i$, then $R_\mu(n) = 0$ and the empty sum is $0$. Otherwise, let $\Delta_{\min} := \min\{\Delta_i : \Delta_i > 0\} > 0$ and fix $\varepsilon \in (0, \Delta_{\min}/2)$. By Lemmas 5 and 6, for every suboptimal arm $i$ and every $n \ge 2$, $\mathbb{E}_\mu[N_i(n)] \le \frac{2\log n}{(\Delta_i - 2\varepsilon)^2} + C_i(\mu, \text{prior}, \varepsilon)$. Multiplying by $\Delta_i$, summing over $\{i : \Delta_i > 0\}$, dividing by $\log n$, taking $\limsup_{n\to\infty}$, and letting $\varepsilon \downarrow 0$ yields the claimed inequality. $\square$

---

## 4. Matching Asymptotic Regret Lower Bound and Main Theorem

### Lemma 7 (Trajectory Density and Change-of-Measure Inequality)
Fix $n \ge 1$ and two mean vectors $\mu, \mu' \in \mathbb{R}^d$ agreeing on all coordinates except one arm $i$ ($\mu'_j = \mu_j$ for all $j \neq i$). Let $R = (R_1, \dots, R_n) \in \mathbb{R}^n$ be the observed reward trajectory under the deterministic policy $\pi_n$.
1. For each $t \in \{1, \dots, n\}$, there exists a Borel function $a_t : \mathbb{R}^{t-1} \to \{1, \dots, d\}$ (depending only on the fixed priors and $n$) such that $A_t = a_t(R_1, \dots, R_{t-1})$, and the law of $R$ under $\mathbb{P}_\mu$ has everywhere-positive Lebesgue density
   $$p_\mu(r_1, \dots, r_n) \;=\; \prod_{t=1}^n \phi\!\left(r_t - \mu_{a_t(r_1, \dots, r_{t-1})}\right).$$
2. For every bounded Borel function $f : \mathbb{R}^n \to \mathbb{R}$,
   $$\mathbb{E}_\mu[N_i(n)]\cdot\frac{(\mu_i - \mu'_i)^2}{2} \;\ge\; \mathbb{E}_\mu[f(R)] - \log \mathbb{E}_{\mu'}\!\left[e^{f(R)}\right].$$

**Proof.**
1. By induction on $t$, the counts and reward sums are deterministic Borel functions of $(R_1, \dots, R_{t-1})$, so $A_t = a_t(R_1, \dots, R_{t-1})$ is Borel measurable. We prove by induction on $t \le n$ that $(R_1, \dots, R_t)$ has Lebesgue density $p_\mu^{(t)}(r_{1:t}) := \prod_{u=1}^t \phi(r_u - \mu_{a_u(r_{1:u-1})})$. For $t = 0$, the empty product is $1$. For the step $t - 1 \to t$, partition $\Omega_n$ into the finitely many disjoint path events
   $$E_{\mathbf{i}, j} := \{A_1 = i_1, \dots, A_{t-1} = i_{t-1},\; A_t = j\}$$
   over all action prefixes $\mathbf{i} = (i_1, \dots, i_{t-1}) \in \{1, \dots, d\}^{t-1}$ and $j \in \{1, \dots, d\}$. Letting $k_l(\mathbf{i}) := |\{u \le t - 1 : i_u = l\}|$ and $c_u(\mathbf{i}) := |\{v \le u : i_v = i_u\}| \le k_{i_u}(\mathbf{i})$, on $E_{\mathbf{i}, j}$ we have $R_u = X_{i_u, c_u(\mathbf{i})}$ for $u \le t - 1$ and $R_t = X_{j, k_j(\mathbf{i}) + 1}$, while $E_{\mathbf{i}, j}$ itself equals $\bigcap_{u=1}^{t-1}\{a_u(X_{i_1, c_1}, \dots, X_{i_{u-1}, c_{u-1}}) = i_u\} \cap \{a_t(X_{i_1, c_1}, \dots, X_{i_{t-1}, c_{t-1}}) = j\}$. Thus $\mathbf{1}_{E_{\mathbf{i}, j}}$ and $(R_1, \dots, R_{t-1})$ are measurable with respect to the tape coordinates $\{X_{l, r} : r \le k_l(\mathbf{i})\}$, which are independent of $X_{j, k_j(\mathbf{i}) + 1} \sim \mathcal{N}(\mu_j, 1)$. Integrating out the single fresh coordinate $X_{j, k_j(\mathbf{i}) + 1}$ via Tonelli/Fubini on each $E_{\mathbf{i}, j}$, summing over $(\mathbf{i}, j)$, and applying the induction hypothesis completes the induction.

2. Set $L_n(r) := \log(p_\mu(r)/p_{\mu'}(r)) = \sum_{t=1}^n \mathbf{1}\{a_t(r_{1:t-1}) = i\}\big((\mu_i - \mu'_i)(r_t - \mu_i) + \frac{1}{2}(\mu_i - \mu'_i)^2\big)$, so $p_{\mu'}(r) = e^{-L_n(r)} p_\mu(r)$. By part (1) and Tonelli's theorem, $\mathbb{E}_\mu[\mathbf{1}\{A_t = i\}|R_t - \mu_i|] \le \sqrt{2/\pi} < \infty$, so $L_n(R) \in L^1(\mathbb{P}_\mu)$ and Fubini's theorem gives $\mathbb{E}_\mu[\mathbf{1}\{A_t = i\}(R_t - \mu_i)] = 0$, whence $\mathbb{E}_\mu[L_n(R)] = \mathbb{E}_\mu[N_i(n)]\frac{(\mu_i - \mu'_i)^2}{2}$. For any bounded Borel $f$, $e^{f(R) - L_n(R)}$ is nonnegative and integrates under $\mathbb{P}_\mu$ to $\mathbb{E}_{\mu'}[e^{f(R)}] \le e^{\|f\|_\infty} < \infty$. Applying Jensen's inequality to $\exp$ yields $\exp(\mathbb{E}_\mu[f(R)] - \mathbb{E}_\mu[L_n(R)]) \le \mathbb{E}_{\mu'}[e^{f(R)}]$, and taking logarithms gives the result. $\square$

---

### Theorem 2 (Matching Asymptotic Regret Lower Bound)
For every fixed $\mu \in \mathbb{R}^d$ and fixed proper independent Gaussian priors $(\mu_{i,0}, v_{i,0}) \in \mathbb{R} \times (0, \infty)$,
$$\liminf_{n \to \infty} \frac{R_\mu(n)}{\log n} \;\ge\; \sum_{i : \Delta_i > 0} \frac{2}{\Delta_i}.$$

**Proof.** If all gaps vanish, both sides are $0$. Otherwise fix a suboptimal arm $i$ ($\Delta_i > 0$) and $\delta > 0$, and define $\mu' \in \mathbb{R}^d$ by $\mu'_i := \mu^* + \delta = \mu_i + \Delta_i + \delta$ and $\mu'_j := \mu_j$ for $j \neq i$. Under $\mu'$, arm $i$ is uniquely optimal with $\Delta'_j \ge \delta$ for all $j \neq i$, so $1 - \mathbb{E}_{\mu'}[N_i(n)]/n \le R_{\mu'}(n)/(\delta n)$. By Theorem 1 applied to both $\mu$ and $\mu'$, there exist $M, M' < \infty$ such that $R_\mu(n) \le M\log n$ and $R_{\mu'}(n) \le M'\log n$ for all large $n$; in particular $\mathbb{E}_\mu[N_i(n)]/n \to 0$. Set $\theta_n := \log(\frac{\delta n}{R_{\mu'}(n) + 1}) > 0$ (for large $n$) and $W := 1 - N_i(n)/n \in [0, 1]$. By convexity of $u \mapsto e^{\theta_n u}$ on $[0, 1]$,
$$\mathbb{E}_{\mu'}[e^{\theta_n W}] \le 1 + (e^{\theta_n} - 1)\mathbb{E}_{\mu'}[W] \le 1 + e^{\theta_n}\frac{R_{\mu'}(n)}{\delta n} = 1 + \frac{R_{\mu'}(n)}{R_{\mu'}(n) + 1} < 2.$$
Applying Lemma 7(2) to $f(R) = \theta_n W$ gives $\mathbb{E}_\mu[N_i(n)]\frac{(\Delta_i + \delta)^2}{2} \ge \theta_n(1 - \mathbb{E}_\mu[N_i(n)]/n) - \log 2$. Since $\theta_n/\log n \to 1$ and $\mathbb{E}_\mu[N_i(n)]/n \to 0$, dividing by $\log n$ and taking $\liminf_{n\to\infty}$ gives $\liminf_{n\to\infty} \mathbb{E}_\mu[N_i(n)]/\log n \ge 2/(\Delta_i + \delta)^2$. Letting $\delta \downarrow 0$, multiplying by $\Delta_i$, and summing over $\{i : \Delta_i > 0\}$ proves Theorem 2. $\square$

---

### Theorem 3 (Exact Asymptotic Optimality of the Finite-Horizon Gittins Rule)
For every integer $d \ge 2$, every fixed mean vector $\mu \in \mathbb{R}^d$, and every fixed choice of independent proper Gaussian priors $\mathcal{N}(\mu_{i,0}, v_{i,0})$ with $\mu_{i,0} \in \mathbb{R}$ and $v_{i,0} \in (0, \infty)$,
$$\lim_{n \to \infty} \frac{R_\mu(n)}{\log n} \;=\; \sum_{i : \Delta_i > 0} \frac{2}{\Delta_i}.$$

**Proof.** Immediate from Theorems 1 and 2. $\square$

---

## 5. Formal Verification Scope

The complete proof above is formalized in standalone Lean 4.24.0 + Mathlib (`Solution.lean`, 17 certified targets in namespace `FrontierRL.Gittins335`), using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. See `review/scope.md` for the clause-by-clause audit against `question.json` and the mapping of all 17 certified targets.
