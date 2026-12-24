# Nonexistence of a Universally Optimal Fixed-Budget Thresholding Learner

**Problem:** FRL-348 (Revision 1, Edition 2026.15)  
**Answer:** **No** (Disproof for every $K \ge 2$)  
**Machine verification:** Standalone Lean 4.24.0 + Mathlib certificate (`Solution.lean`, SHA-256 `63115342537c131556ce652f4d277b5feb02e396ee13e4cc5092d1b1d19f4547`, 7 targets under `FrontierRL.Thresholding348.Certificate.*`, standard axioms only).

---

## Abstract

In the fixed-budget Gaussian thresholding bandit problem (FRL-348, specializing the open problem in Section 6 of Degenne, COLT 2023), a learner adaptively allocates $T \ge K$ pulls across $K \ge 2$ independent unit-variance Gaussian arms with unknown means $\mu \in (\mathbb{R}\setminus\{0\})^K$ and outputs the $K$ signs relative to threshold $0$. We resolve FRL-348 in the negative for every $K \ge 2$ by establishing two exact results:

1. **Exact pointwise supremum over consistent families (Theorem 1).** For every $K \ge 2$ and every $\mu \in (\mathbb{R}\setminus\{0\})^K$,
   $$\sup_{A \text{ consistent}} \Gamma_A(\mu) = \frac{1}{2}\min_{1 \le i \le K} \mu_i^2.$$
   Moreover, for each fixed sign vector $s \in \{-1, +1\}^K$, an explicit deterministic consistent family $A^{(s)}$ attains $\Gamma_{A^{(s)}}(\mu) = \frac{1}{2}\min_{1 \le i \le K} \mu_i^2$ simultaneously on the entire orthant $\{\mu : \operatorname{sgn}(\mu) = s\}$. In particular, at every admissible instance $\mu$, adaptive consistent learners strictly beat the static oracle exponent $\Gamma_{\mathrm{sp}}(\mu) = (2\sum_{i=1}^K \mu_i^{-2})^{-1}$.
2. **Uniform finite-budget Bayes lower bound and asymptotic minimax ceiling (Theorem 2).** For every $K \ge 2$, every budget $T \ge K$, and every adaptive (possibly randomized) policy $A_T$—even without consistency—the uniform average error over the hypercube $\{-1, +1\}^K$ obeys
   $$\frac{1}{2^K}\sum_{s \in \{-1,+1\}^K} p_{A_T}(s) \ge 2^{-K}\exp\!\left(-\frac{2K}{(K+1)^2} T - 3\sqrt{T} - 2\right).$$
   Consequently, every policy family $A = (A_T)_{T \ge K}$ admits a vertex $s^\star \in \{-1, +1\}^K$ with $\Gamma_A(s^\star) \le \frac{2K}{(K+1)^2}$.

Because $\frac{1}{2} - \frac{2K}{(K+1)^2} = \frac{(K-1)^2}{2(K+1)^2} > 0$ for every $K \ge 2$, no consistent family can attain $\sup_{B \text{ consistent}} \Gamma_B(\mu)$ simultaneously at all $\mu \in (\mathbb{R}\setminus\{0\})^K$ (Corollary 6.1). All core definitions and theorems—Lemmas 2.2, 3.1–3.3, Propositions 4.1–4.2, Theorems 1–2, Corollary 6.1, and the static-oracle separation inequalities—are formally certified in Lean 4.

---

## 1. Problem Setup and Mathematical Model

Fix an integer $K \ge 2$, and write $[K] := \{1, \dots, K\}$ and $\Theta := (\mathbb{R}\setminus\{0\})^K$. For $x \in \mathbb{R}\setminus\{0\}$, define $\operatorname{sgn}(x) := +1$ if $x > 0$ and $\operatorname{sgn}(x) := -1$ if $x < 0$. For $\mu = (\mu_1, \dots, \mu_K) \in \Theta$, write $\sigma(\mu) := (\operatorname{sgn}(\mu_1), \dots, \operatorname{sgn}(\mu_K)) \in \{-1, +1\}^K$.

### 1.1. Adaptive Randomized Policies and Sequential Gaussian Laws

Fix an integer budget $T \ge K$. An adaptive randomized **policy** $A_T$ consists of:
- a probability space $(\Omega_0, \mathcal{G}_0, \nu_0)$ representing arbitrary learner randomness independent of the rewards;
- for each round $t \in \{1, \dots, T\}$, a $(\mathcal{G}_0 \otimes \mathcal{B}(\mathbb{R}^{t-1}))$-measurable arm-selection map $\pi_t : \Omega_0 \times \mathbb{R}^{t-1} \to [K]$ (where $\mathbb{R}^0$ is a one-point space);
- a $(\mathcal{G}_0 \otimes \mathcal{B}(\mathbb{R}^T))$-measurable sign-recommendation map $\psi : \Omega_0 \times \mathbb{R}^T \to \{-1, +1\}^K$.

Let $\Omega_T := \Omega_0 \times \mathbb{R}^T$, $\mathcal{F}_T := \mathcal{G}_0 \otimes \mathcal{B}(\mathbb{R}^T)$, and for $0 \le t \le T$ let $\mathcal{F}_t := \sigma(U, X_1, \dots, X_t)$, where $(U, X_1, \dots, X_T)$ are the coordinate projections on $\Omega_T$. For each $t \in \{1, \dots, T\}$, define the $\mathcal{F}_{t-1}$-measurable arm choice $I_t := \pi_t(U, X_1, \dots, X_{t-1}) \in [K]$, and let $\hat{S} := \psi(U, X_1, \dots, X_T) \in \{-1, +1\}^K$. For each arm $i \in [K]$, set
$$N_i(T) := \sum_{t=1}^T \mathbf{1}\{I_t = i\}, \qquad Y_i(T) := \sum_{t=1}^T X_t \mathbf{1}\{I_t = i\}.$$

Note that any causal behavioral policy specified by measurable round-by-round transition kernels into the finite sets $\Delta([K])$ and $\Delta(\{-1, +1\}^K)$ is realized measurably within this framework on $(\Omega_0, \nu_0) = ([0, 1]^{T+1}, \mathrm{Leb}^{\otimes (T+1)})$ via inverse-CDF sampling on finite discrete spaces.

Let $\gamma_\theta(x) := (2\pi)^{-1/2}\exp\!\left(-\frac{1}{2}(x - \theta)^2\right)$ denote the density of $\mathcal{N}(\theta, 1)$ with respect to Lebesgue measure $\mathrm{Leb}$ on $\mathbb{R}$.

**Definition 2.1 (Sequential Gaussian law with predictable drifts).** Given a sequence of maps $d = (d_1, \dots, d_T)$ such that each $d_t : \Omega_0 \times \mathbb{R}^{t-1} \to \mathbb{R}$ is $(\mathcal{G}_0 \otimes \mathcal{B}(\mathbb{R}^{t-1}))$-measurable (a *predictable drift sequence*), define the measure $\mathbb{Q}_d$ on $(\Omega_T, \mathcal{F}_T)$ by
$$d\mathbb{Q}_d(u, x_1, \dots, x_T) := \left(\prod_{t=1}^T \gamma_{d_t(u, x_{1:t-1})}(x_t)\right) d(\nu_0 \otimes \mathrm{Leb}^{\otimes T})(u, x_1, \dots, x_T).$$
For any mean vector $\mu \in \mathbb{R}^K$, define $\mathbb{P}_\mu := \mathbb{Q}_{d^{(\mu)}}$ where $d^{(\mu)}_t(u, x_{1:t-1}) := \mu_{\pi_t(u, x_{1:t-1})}$, and write $\mathbb{P}_0 := \mathbb{P}_{(0,\dots,0)}$.

**Lemma 2.2 (Equivalence with $K$ independent Gaussian reward streams).** *Let $(U, (X_{i,m})_{i \in [K], 1 \le m \le T})$ be defined on the product space $(\Omega_0 \times (\mathbb{R}^T)^K, \nu_0 \otimes \bigotimes_{i=1}^K \mathcal{N}(\mu_i, 1)^{\otimes T})$, and inductively set $\tilde{I}_t := \pi_t(U, \tilde{X}_1, \dots, \tilde{X}_{t-1})$, $\tilde{N}_i(t) := \sum_{s=1}^t \mathbf{1}\{\tilde{I}_s = i\}$, and $\tilde{X}_t := X_{\tilde{I}_t, \tilde{N}_{\tilde{I}_t}(t)}$. Then the law of $(U, \tilde{X}_1, \dots, \tilde{X}_T)$ on $(\Omega_T, \mathcal{F}_T)$ is $\mathbb{P}_\mu$.*

*Proof.* For each deterministic arm sequence $\mathbf{i} = (i_1, \dots, i_T) \in [K]^T$, let $m_t(\mathbf{i}) := \sum_{s=1}^t \mathbf{1}\{i_s = i_t\}$ and define the measurable cell
$$A_{\mathbf{i}} := \{(u, x) \in \Omega_T : \forall t \in \{1, \dots, T\},\ \pi_t(u, x_{1:t-1}) = i_t\}.$$
The cells $\{A_{\mathbf{i}} : \mathbf{i} \in [K]^T\}$ form a finite measurable partition of $\Omega_T$. We verify that for every $\mathbf{i} \in [K]^T$,
$$(U, \tilde{X}_1, \dots, \tilde{X}_T) \in A_{\mathbf{i}} \iff \bigl(U, X_{i_1, m_1(\mathbf{i})}, \dots, X_{i_T, m_T(\mathbf{i})}\bigr) \in A_{\mathbf{i}},$$
and that on this event $\tilde{X}_t = X_{i_t, m_t(\mathbf{i})}$ for every $t \in \{1, \dots, T\}$:
- $(\Rightarrow)$ If $(U, \tilde{X}_{1:T}) \in A_{\mathbf{i}}$, then $\tilde{I}_t = \pi_t(U, \tilde{X}_{1:t-1}) = i_t$ for all $t$, whence $\tilde{N}_{\tilde{I}_t}(t) = \sum_{s=1}^t \mathbf{1}\{i_s = i_t\} = m_t(\mathbf{i})$ and $\tilde{X}_t = X_{i_t, m_t(\mathbf{i})}$ for every $t$. Hence $(U, X_{i_1, m_1(\mathbf{i})}, \dots, X_{i_T, m_T(\mathbf{i})}) = (U, \tilde{X}_{1:T}) \in A_{\mathbf{i}}$.
- $(\Leftarrow)$ Conversely, suppose $(U, X_{i_1, m_1(\mathbf{i})}, \dots, X_{i_T, m_T(\mathbf{i})}) \in A_{\mathbf{i}}$. By induction on $t \in \{1, \dots, T\}$, assuming $\tilde{I}_s = i_s$ and $\tilde{X}_s = X_{i_s, m_s(\mathbf{i})}$ for all $1 \le s < t$ (vacuous at $t = 1$), we obtain $\tilde{I}_t = \pi_t(U, \tilde{X}_{1:t-1}) = \pi_t(U, X_{i_1, m_1(\mathbf{i})}, \dots, X_{i_{t-1}, m_{t-1}(\mathbf{i})}) = i_t$, so $\tilde{N}_{\tilde{I}_t}(t) = m_t(\mathbf{i})$ and $\tilde{X}_t = X_{i_t, m_t(\mathbf{i})}$. Thus $(U, \tilde{X}_{1:T}) = (U, X_{i_1, m_1(\mathbf{i})}, \dots, X_{i_T, m_T(\mathbf{i})}) \in A_{\mathbf{i}}$.

Therefore, for any nonnegative measurable $f : \Omega_T \to [0, \infty]$,
$$\mathbb{E}\!\left[f(U, \tilde{X}_{1:T})\right] = \sum_{\mathbf{i} \in [K]^T} \mathbb{E}\!\left[(f \cdot \mathbf{1}_{A_{\mathbf{i}}})\bigl(U, X_{i_1, m_1(\mathbf{i})}, \dots, X_{i_T, m_T(\mathbf{i})}\bigr)\right].$$
For a fixed $\mathbf{i}$, the index pairs $(i_1, m_1(\mathbf{i})), \dots, (i_T, m_T(\mathbf{i}))$ are pairwise distinct elements of $[K] \times \{1, \dots, T\}$. Hence $U, X_{i_1, m_1(\mathbf{i})}, \dots, X_{i_T, m_T(\mathbf{i})}$ are mutually independent with laws $\nu_0, \mathcal{N}(\mu_{i_1}, 1), \dots, \mathcal{N}(\mu_{i_T}, 1)$, so the $\mathbf{i}$-th summand equals
$$\int_{\Omega_T} f(u, x)\,\mathbf{1}_{A_{\mathbf{i}}}(u, x) \left(\prod_{t=1}^T \gamma_{\mu_{i_t}}(x_t)\right) d(\nu_0 \otimes \mathrm{Leb}^{\otimes T})(u, x).$$
On $A_{\mathbf{i}}$, $\mu_{i_t} = \mu_{\pi_t(u, x_{1:t-1})}$ for all $t$. Summing over $\mathbf{i} \in [K]^T$ yields $\int_{\Omega_T} f\, d\mathbb{P}_\mu$. $\square$

*(Lean certification: `runStreams_map_eq_policyLaw` and `streamErrorProb_eq_errorProb`, Target 1.)*

### 1.2. Error Probability, Consistency, and Error Exponent

For a single policy $A_T$ at budget $T \ge K$ and any $\mu \in \Theta$, define the all-sign error probability
$$p_{A_T}(\mu) := \mathbb{P}_\mu\bigl(\hat{S} \neq \sigma(\mu)\bigr) \in [0, 1].$$
For a policy family $A = (A_T)_{T \ge K}$ (whose rules cannot depend on $\mu$), write $p_{A,T}(\mu) := p_{A_T}(\mu)$. The family $A$ is **consistent** if $\lim_{T \to \infty} p_{A,T}(\mu) = 0$ for every $\mu \in \Theta$.

Define $\ell : [0, 1] \to [0, +\infty]$ by $\ell(p) := \log(1/p)$ for $p \in (0, 1]$ and $\ell(0) := +\infty$ (natural logarithm). The asymptotic error exponent of $A$ at $\mu \in \Theta$ is
$$\Gamma_A(\mu) := \liminf_{T \to \infty} \frac{\ell(p_{A,T}(\mu))}{T} \in [0, +\infty].$$
Observe that $\ell$ is antitone on $[0, 1]$, and for every $p \in [0, 1]$ and $q \in (0, \infty)$ with $p \le q$, we have $\ell(p) \ge -\log q$ (trivially if $p = 0$, and by monotonicity of $\log$ if $p > 0$). The static oracle exponent is $\Gamma_{\mathrm{sp}}(\mu) := \frac{1}{2\sum_{i=1}^K \mu_i^{-2}}$.

---

## 2. Preliminary Analytical and Probabilistic Lemmas

The entire proof rests on three self-contained lemmas requiring only finite-product Tonelli/Fubini integration and elementary convexity.

**Lemma 3.1 (Sequential Gaussian kernel properties).** *Let $d = (d_1, \dots, d_T)$ be any predictable drift sequence, and define $\xi_t(u, x) := x_t - d_t(u, x_{1:t-1})$ for $t \in \{1, \dots, T\}$. Then:*
1. *$\mathbb{Q}_d$ is a probability measure on $(\Omega_T, \mathcal{F}_T)$, mutually absolutely continuous with $\mathbb{P}_0$, and for any two predictable drift sequences $d^{(1)}, d^{(2)}$,*
   $$\frac{d\mathbb{Q}_{d^{(1)}}}{d\mathbb{Q}_{d^{(2)}}}(u, x) = \exp\!\left(\sum_{t=1}^T \left((d^{(1)}_t - d^{(2)}_t) x_t - \frac{1}{2}\bigl((d^{(1)}_t)^2 - (d^{(2)}_t)^2\bigr)\right)\right).$$
2. *For every $t \in \{1, \dots, T\}$, $\mathbb{E}_{\mathbb{Q}_d}[|\xi_t|] = \sqrt{2/\pi} < 1$ and $\mathbb{E}_{\mathbb{Q}_d}[\xi_t^2] = 1$.*
3. *For every $t \in \{1, \dots, T\}$ and every $\mathcal{F}_{t-1}$-measurable $h \in L^1(\mathbb{Q}_d)$, we have $h\xi_t \in L^1(\mathbb{Q}_d)$ and $\mathbb{E}_{\mathbb{Q}_d}[h\xi_t] = 0$, as well as $h\xi_t^2 \in L^1(\mathbb{Q}_d)$ and $\mathbb{E}_{\mathbb{Q}_d}[h\xi_t^2] = \mathbb{E}_{\mathbb{Q}_d}[h]$.*
4. *For any predictable sequence $(c_1, \dots, c_T)$ bounded by a deterministic constant $|c_t| \le C < \infty$, setting $M_T := \sum_{t=1}^T c_t \xi_t$, we have $M_T \in L^2(\mathbb{Q}_d)$,*
   $$\mathbb{E}_{\mathbb{Q}_d}[M_T] = 0, \qquad \mathbb{E}_{\mathbb{Q}_d}[M_T^2] = \mathbb{E}_{\mathbb{Q}_d}\!\left[\sum_{t=1}^T c_t^2\right], \qquad \mathbb{E}_{\mathbb{Q}_d}[|M_T|] \le \sqrt{\mathbb{E}_{\mathbb{Q}_d}\!\left[\sum_{t=1}^T c_t^2\right]}.$$

*Proof.*
(1) Since $\int_{\mathbb{R}} \gamma_\theta(x)\,dx = 1$ for every $\theta \in \mathbb{R}$, integrating $\prod_{t=1}^T \gamma_{d_t(u, x_{1:t-1})}(x_t)$ successively in $x_T, x_{T-1}, \dots, x_1, u$ by Tonelli's theorem gives $\mathbb{Q}_d(\Omega_T) = \nu_0(\Omega_0) = 1$. The density ratio follows directly from $\gamma_{\theta_1}(x)/\gamma_{\theta_2}(x) = \exp((\theta_1 - \theta_2)x - \frac{1}{2}(\theta_1^2 - \theta_2^2)) > 0$.

(2)–(3) Fix $t \in \{1, \dots, T\}$. Integrating out $x_T, \dots, x_{t+1}$ in reverse order via Tonelli's theorem reduces expectations of $\mathcal{F}_t$-measurable functions to $\Omega_0 \times \mathbb{R}^t$ with law $\mathbb{Q}_{d_{1:t}}$. Peeling the $t$-th coordinate $x_t \sim \mathcal{N}(d_t, 1)$ gives $\mathbb{E}_{\mathbb{Q}_d}[|\xi_t|] = \int_{\mathbb{R}} |x - \theta|\gamma_\theta(x)\,dx = \sqrt{2/\pi} < 1$ (since $0 < \mathbb{E}_{\mathcal{N}(0,1)}[(|Z|-1)^2] = 2 - 2\sqrt{2/\pi}$) and $\mathbb{E}_{\mathbb{Q}_d}[\xi_t^2] = 1$. For $\mathcal{F}_{t-1}$-measurable $h \in L^1(\mathbb{Q}_d)$, Tonelli gives $\mathbb{E}_{\mathbb{Q}_d}[|h\xi_t|] = \sqrt{2/\pi}\,\mathbb{E}_{\mathbb{Q}_d}[|h|] < \infty$ and $\mathbb{E}_{\mathbb{Q}_d}[|h|\xi_t^2] = \mathbb{E}_{\mathbb{Q}_d}[|h|] < \infty$; Fubini's theorem then gives $\mathbb{E}_{\mathbb{Q}_d}[h\xi_t] = 0$ and $\mathbb{E}_{\mathbb{Q}_d}[h\xi_t^2] = \mathbb{E}_{\mathbb{Q}_d}[h]$.

(4) Set $M_k := \sum_{t=1}^k c_t \xi_t$ ($M_0 := 0$). By induction on $k$, $M_k \in L^2(\mathbb{Q}_d) \subseteq L^1(\mathbb{Q}_d)$, $\mathbb{E}_{\mathbb{Q}_d}[M_k] = 0$, and expanding $M_k^2 = M_{k-1}^2 + 2(c_k M_{k-1})\xi_k + c_k^2 \xi_k^2$ (with $c_k M_{k-1}, c_k^2 \in L^1(\mathbb{Q}_d)$ both $\mathcal{F}_{k-1}$-measurable) yields $\mathbb{E}_{\mathbb{Q}_d}[M_k^2] = \mathbb{E}_{\mathbb{Q}_d}[M_{k-1}^2] + \mathbb{E}_{\mathbb{Q}_d}[c_k^2]$. Summing over $k = 1, \dots, T$ gives the isometry, and Cauchy–Schwarz ($\mathbb{E}[(|M_T| - \mathbb{E}|M_T|)^2] \ge 0$) gives $\mathbb{E}_{\mathbb{Q}_d}[|M_T|] \le (\mathbb{E}_{\mathbb{Q}_d}[M_T^2])^{1/2}$. $\square$

*(Lean certification: `seqGaussianLaw_eq_withDensity`, `noise_moments`, and `martingale_diff_isometry`, Target 1.)*

**Lemma 3.2 (Indicator exponential Jensen inequality).** *Let $(\Omega, \mathcal{F}, \mathbb{P})$ be a probability space, let $E \in \mathcal{F}$ satisfy $q := \mathbb{P}(E) > 0$, and let $R : \Omega \to \mathbb{R}$ be measurable with $R \in L^1(\mathbb{P})$ and $\mathbf{1}_E e^R \in L^1(\mathbb{P})$. Then*
$$\mathbb{E}\!\left[\mathbf{1}_E e^R\right] \ge q \exp\!\left(\frac{1}{q}\mathbb{E}\!\left[\mathbf{1}_E R\right]\right).$$

*Proof.* Set $r_0 := \frac{1}{q}\mathbb{E}[\mathbf{1}_E R] \in \mathbb{R}$. Because $e^y \ge 1 + y$ for all $y \in \mathbb{R}$, we have $\mathbf{1}_E e^R = e^{r_0}\mathbf{1}_E e^{R - r_0} \ge e^{r_0}\mathbf{1}_E(1 + R - r_0)$ pointwise. Both sides lie in $L^1(\mathbb{P})$ (the left by hypothesis and the right since $R \in L^1(\mathbb{P})$); integrating yields $\mathbb{E}[\mathbf{1}_E e^R] \ge e^{r_0}(q + q r_0 - q r_0) = q e^{r_0}$. $\square$

*(Lean certification: `exp_jensen_indicator`, Target 1.)*

**Lemma 3.3 (Gaussian Chernoff and linear-shift tail bounds).**
1. *If $Z \sim \mathcal{N}(0, \sigma^2)$ with $\sigma > 0$, then for every $u \ge 0$,*
   $$\mathbb{P}(Z \ge u) \le \exp\!\left(-\frac{u^2}{2\sigma^2}\right) \qquad \text{and} \qquad \mathbb{P}(Z \le -u) \le \exp\!\left(-\frac{u^2}{2\sigma^2}\right).$$
2. *For every integer $m \ge 0$, every $a > 0$, and every $D > 0$, if $W \sim \mathcal{N}(ma, m)$ (meaning $W \equiv 0$ when $m = 0$), then*
   $$\mathbb{P}(W < D) \le \exp\!\left(-\frac{1}{2} m a^2 + D a\right).$$

*Proof.*
(1) For any $\lambda \ge 0$, $Z \ge u$ implies $e^{\lambda Z} \ge e^{\lambda u}$, so Markov's inequality yields $\mathbb{P}(Z \ge u) \le e^{-\lambda u}\mathbb{E}[e^{\lambda Z}] = \exp(-\lambda u + \frac{1}{2}\lambda^2\sigma^2)$. Evaluating at $\lambda := u/\sigma^2 \ge 0$ gives the upper-tail bound, and replacing $Z$ with $-Z \sim \mathcal{N}(0, \sigma^2)$ gives the lower-tail bound.

(2) If $m a \le D$ (including $m = 0$), then $-\frac{1}{2} m a^2 + D a \ge \frac{1}{2} D a > 0$, so $\mathbb{P}(W < D) \le 1 < \exp(-\frac{1}{2} m a^2 + D a)$. If $m a > D$, then $m \ge 1$; writing $W = ma + Z$ with $Z \sim \mathcal{N}(0, m)$ and $u := ma - D > 0$, part (1) gives
$$\mathbb{P}(W < D) \le \mathbb{P}(Z \le -u) \le \exp\!\left(-\frac{(ma - D)^2}{2m}\right) = \exp\!\left(-\frac{1}{2} m a^2 + D a - \frac{D^2}{2m}\right) \le \exp\!\left(-\frac{1}{2} m a^2 + D a\right). \quad \square$$

*(Lean certification: `gaussian_chernoff_ge`, `gaussian_chernoff_le`, and `gaussian_linear_shift_lt`, Target 1.)*

---

## 3. Exact Pointwise Supremum Over Consistent Families (Theorem 1)

**Theorem 1 (Exact pointwise supremum).** *For every integer $K \ge 2$ and every $\mu \in (\mathbb{R}\setminus\{0\})^K$,*
$$\sup_{A \text{ consistent}} \Gamma_A(\mu) = \frac{1}{2}\min_{1 \le i \le K} \mu_i^2.$$
*Moreover, for each fixed sign vector $s \in \{-1, +1\}^K$, there exists an explicit deterministic consistent family $A^{(s)} = (A_T^{(s)})_{T \ge K}$ such that $\Gamma_{A^{(s)}}(\mu) = \frac{1}{2}\min_{1 \le i \le K}\mu_i^2$ simultaneously for every $\mu \in \Theta$ with $\sigma(\mu) = s$.*

We prove the universal upper bound (Proposition 4.1) and the matching deterministic construction (Proposition 4.2).

### 3.1. Universal Upper Bound for Consistent Families

**Proposition 4.1.** *For every $K \ge 2$, every consistent family $A = (A_T)_{T \ge K}$, and every $\mu \in \Theta$,*
$$\Gamma_A(\mu) \le \frac{1}{2}\min_{1 \le j \le K} \mu_j^2.$$

*Proof.* Fix $\mu \in \Theta$, $j \in [K]$, and $\varepsilon > 0$. Define the single-coordinate sign-flip alternative $\lambda \in \Theta$ by $\lambda_i := \mu_i$ for $i \neq j$ and $\lambda_j := -\varepsilon \operatorname{sgn}(\mu_j)$. Then $\lambda \in \Theta$, $\sigma(\lambda) \neq \sigma(\mu)$, and $|\lambda_j - \mu_j| = |\mu_j| + \varepsilon$.

For each $T \ge K$, set $E_T := \{\hat{S} = \sigma(\lambda)\} \in \mathcal{F}_T$ and $q_T := \mathbb{P}_\lambda(E_T) = 1 - p_{A,T}(\lambda)$. By consistency of $A$ at $\lambda$, $\lim_{T \to \infty} q_T = 1$, so $q_T > 0$ for all $T \ge T_0$.

Fix $T \ge T_0$. Since $\sigma(\lambda) \neq \sigma(\mu)$, we have $E_T \subseteq \{\hat{S} \neq \sigma(\mu)\}$ and hence $p_{A,T}(\mu) \ge \mathbb{P}_\mu(E_T)$. By Lemma 3.1(1), the log-likelihood ratio $L_T := \log\frac{d\mathbb{P}_\lambda}{d\mathbb{P}_\mu}$ depends only on pulls of arm $j$:
$$L_T = \sum_{t=1}^T \mathbf{1}\{I_t = j\}\!\left((\lambda_j - \mu_j) X_t - \frac{1}{2}(\lambda_j^2 - \mu_j^2)\right) = (\lambda_j - \mu_j) M_T + \frac{1}{2}(\lambda_j - \mu_j)^2 N_j(T),$$
where $M_T := \sum_{t=1}^T \mathbf{1}\{I_t = j\}(X_t - \lambda_j)$. Under $\mathbb{P}_\lambda$, $M_T = \sum_{t=1}^T \mathbf{1}\{I_t = j\}\xi_t$, so Lemma 3.1(4) with $c_t := \mathbf{1}\{I_t = j\}$ yields $M_T \in L^2(\mathbb{P}_\lambda)$ and $\mathbb{E}_\lambda[|M_T|] \le \sqrt{\mathbb{E}_\lambda[N_j(T)]} \le \sqrt{T}$. Thus $L_T \in L^1(\mathbb{P}_\lambda)$ and, using $N_j(T) \le T$,
$$\mathbb{E}_\lambda[\mathbf{1}_{E_T} L_T] \le (|\mu_j| + \varepsilon)\sqrt{T} + \frac{1}{2}(|\mu_j| + \varepsilon)^2 T.$$
Furthermore, $\mathbf{1}_{E_T} e^{-L_T} \ge 0$ satisfies $\mathbb{E}_\lambda[\mathbf{1}_{E_T} e^{-L_T}] = \mathbb{P}_\mu(E_T) \le 1 < \infty$, so $\mathbf{1}_{E_T} e^{-L_T} \in L^1(\mathbb{P}_\lambda)$. Applying Lemma 3.2 to $R := -L_T$ under $\mathbb{P}_\lambda$ on $E_T$ gives
$$p_{A,T}(\mu) \ge \mathbb{P}_\mu(E_T) \ge q_T \exp\!\left(-\frac{1}{q_T}\mathbb{E}_\lambda[\mathbf{1}_{E_T} L_T]\right) \ge q_T \exp\!\left(-\frac{\frac{1}{2}(|\mu_j| + \varepsilon)^2 T + (|\mu_j| + \varepsilon)\sqrt{T}}{q_T}\right) > 0.$$
Therefore, for every $T \ge T_0$,
$$\frac{\ell(p_{A,T}(\mu))}{T} \le \frac{\frac{1}{2}(|\mu_j| + \varepsilon)^2 + (|\mu_j| + \varepsilon)/\sqrt{T}}{q_T} + \frac{\log(1/q_T)}{T} \xrightarrow{T \to \infty} \frac{1}{2}(|\mu_j| + \varepsilon)^2.$$
Hence $\Gamma_A(\mu) \le \frac{1}{2}(|\mu_j| + \varepsilon)^2$. Letting $\varepsilon \downarrow 0$ and minimizing over $j \in [K]$ completes the proof. $\square$

*(Lean certification: `checkedConsistentUpperBound`, Target 2.)*

### 3.2. Sequential Certification Family $A^{(s)}$

Fix a target sign vector $s = (s_1, \dots, s_K) \in \{-1, +1\}^K$. For each integer $T \ge K$, define the deterministic policy $A_T^{(s)}$ (independent of $\mu$) with $r_T := \lfloor \sqrt{T} \rfloor$ as follows:

- **Small-budget regime ($K \le T < (K+1)^2$).** Pull arms $1, 2, \dots, K$ once each in order, spend the remaining $T - K$ pulls on arm $1$, and return $\hat{S}_i := +1$ if $Y_i(T) \ge 0$ and $-1$ if $Y_i(T) < 0$.
- **Main regime ($T \ge (K+1)^2$).** Set $B_T := T - K r_T$ and $\Delta_T := T^{3/4}$. Note that $\sqrt{T} \ge K + 1$ implies $B_T \ge T - K\sqrt{T} = \sqrt{T}(\sqrt{T} - K) \ge K + 1 > K$. Initialize pull counts $N_i = 0$ and sums $Y_i = 0$ ($i \in [K]$), and execute two phases:
  1. **Phase 1 (Sequential certification, exactly $B_T$ pulls).** Initialize $b \leftarrow B_T$ and certified set $C \leftarrow \emptyset$. For $i = 1, \dots, K - 1$ in increasing order:
     - While $b > 0$ and ($N_i = 0$ or $s_i Y_i < \Delta_T$): pull arm $i$, update $N_i, Y_i$, and decrement $b \leftarrow b - 1$.
     - If $N_i \ge 1$ and $s_i Y_i \ge \Delta_T$, add $i$ to $C$; otherwise break out of the loop.
     If $b > 0$ after the loop (so $C = \{1, \dots, K-1\}$), spend all remaining $b$ pulls on arm $K$.
  2. **Phase 2 (Reserve safeguard pulls, exactly $K r_T$ pulls).** For every uncertified arm $i \in [K]\setminus C$ in increasing order, pull arm $i$ for $r_T$ rounds; then pull arm $K$ for the remaining $|C| r_T$ rounds.
  3. **Recommendation.** Output $\hat{S}_i := s_i$ for $i \in C$, and $\hat{S}_i := +1$ if $Y_i(T) \ge 0$ else $-1$ for $i \in [K]\setminus C$.

On every sample path, $A_T^{(s)}$ executes exactly $B_T + K r_T = T$ pulls, every uncertified arm receives at least $r_T$ pulls, arm $K$ is never in $C$, and all decision rules are Borel-measurable piecewise-constant functions of finite half-space threshold conditions.

**Proposition 4.2.** *For every $K \ge 2$ and every $s \in \{-1, +1\}^K$, the deterministic family $A^{(s)} = (A_T^{(s)})_{T \ge K}$ is consistent on $\Theta$ and satisfies $\Gamma_{A^{(s)}}(\mu) \ge \frac{1}{2}\min_{1 \le i \le K} \mu_i^2$ for every $\mu \in \Theta$ with $\sigma(\mu) = s$.*

*Proof.* Fix $\mu \in \Theta$ and let $\mu_{\min} := \min_{i \in [K]} |\mu_i| > 0$. For $T \ge (K+1)^2$, by Lemma 2.2 we evaluate $p_{A^{(s)}, T}(\mu)$ on $(\mathbb{R}^T)^K$ under $\bigotimes_{i=1}^K \mathcal{N}(\mu_i, 1)^{\otimes T}$ carrying the independent arrays $(X_{i,m})_{i \in [K], 1 \le m \le T}$, writing $S_{i, m} := \sum_{\ell=1}^m X_{i, \ell}$ ($S_{i, 0} := 0$), so that $\tilde{Y}_i(t) = S_{i, \tilde{N}_i(t)}$ at every round $t$.

*Part 1 (Consistency).* An error $\hat{S}_i \neq \operatorname{sgn}(\mu_i)$ on arm $i \in [K]$ happens only in two ways:
- *False certification:* $i \in C$ and $s_i \neq \operatorname{sgn}(\mu_i)$. Then $s_i \mu_i = -|\mu_i| < 0$ and $s_i S_{i, n} \ge T^{3/4}$ for some $n \in \{1, \dots, T\}$. Since $s_i S_{i, n} + n|\mu_i| \sim \mathcal{N}(0, n)$, Lemma 3.3(1) gives
  $$\mathbb{P}_\mu(s_i S_{i, n} \ge T^{3/4}) \le \exp\!\left(-\frac{(T^{3/4} + n|\mu_i|)^2}{2n}\right) \le \exp\!\left(-\frac{T^{3/2}}{2T}\right) = \exp\!\left(-\frac{\sqrt{T}}{2}\right).$$
- *Uncertified sign error:* $i \notin C$ and $\hat{S}_i \neq \operatorname{sgn}(\mu_i)$. Then arm $i$ receives $N_i \in \{r_T, \dots, T\}$ pulls and $\operatorname{sgn}(\mu_i) S_{i, N_i} \le 0$ (accounting for the tie-breaking rule at $0$ for both signs). Since $\operatorname{sgn}(\mu_i) S_{i, n} - n|\mu_i| \sim \mathcal{N}(0, n)$, Lemma 3.3(1) yields $\mathbb{P}_\mu(\operatorname{sgn}(\mu_i) S_{i, n} \le 0) \le \exp(-n \mu_i^2 / 2) \le \exp(-r_T \mu_{\min}^2 / 2)$.

Union bounding over $i \in [K]$ and $n$ gives
$$p_{A^{(s)}, T}(\mu) \le K T \exp\!\left(-\frac{\sqrt{T}}{2}\right) + K(T + 1) \exp\!\left(-\frac{\lfloor\sqrt{T}\rfloor \mu_{\min}^2}{2}\right) \xrightarrow{T \to \infty} 0.$$

*Part 2 (Exponent on the target orthant $\sigma(\mu) = s$).* Assume $\sigma(\mu) = s$, so $s_i \mu_i = |\mu_i| > 0$ for all $i \in [K]$, and set $M := \sum_{i=1}^K |\mu_i|$. On any path, $C = \{1, \dots, r\}$ for some $r \in \{0, \dots, K-1\}$. If $\hat{S} \neq s$, two exhaustive cases arise:
- *Case 1 ($r \le K - 2$):* Phase 1 exhausted $B_T$ across arms $1, \dots, r + 1$: $\sum_{k=1}^r \tau_k + n_{r+1} = B_T$ with $\tau_k \ge 1$ ($k \le r$) and $n_{r+1} \ge 0$. Set $q := r + 1$, $m_k := \tau_k - 1 \ge 0$ ($k \le r$), and $m_q := n_{r+1} \ge 0$. By the certification loop condition, $s_k S_{k, m_k} < \Delta_T$ for every $k \in \{1, \dots, q\}$, and $\sum_{k=1}^q m_k = B_T - r \ge T - K\sqrt{T} - K$.
- *Case 2 ($r = K - 1$):* All arms $1, \dots, K - 1$ are certified and correct, so $\hat{S}_K \neq s_K$, forcing $s_K S_{K, N_K} \le 0 < \Delta_T$. Here Phase 2 pulls only arm $K$, so $\sum_{k=1}^{K-1} \tau_k + N_K = T$ with $\tau_k \ge 1$ and $s_k S_{k, \tau_k - 1} < \Delta_T$. Setting $q := K$, $m_k := \tau_k - 1$ ($k \le K - 1$), and $m_K := N_K$, we again have $s_k S_{k, m_k} < \Delta_T$ for all $k \in [K]$ and $\sum_{k=1}^K m_k = T - (K - 1) \ge T - K\sqrt{T} - K$.

Setting $\mathcal{M}_q(T) := \{(m_1, \dots, m_q) \in \{0, \dots, T\}^q : \sum_{k=1}^q m_k \ge T - K\sqrt{T} - K\}$, we obtain
$$\{\hat{S} \neq s\} \subseteq \bigcup_{q=1}^K \bigcup_{(m_1, \dots, m_q) \in \mathcal{M}_q(T)} \bigcap_{k=1}^q \{s_k S_{k, m_k} < \Delta_T\}.$$
By independence of the $K$ streams and Lemma 3.3(2) applied to $s_k S_{k, m_k} \sim \mathcal{N}(m_k|\mu_k|, m_k)$ with $a = |\mu_k|$ and $D = \Delta_T = T^{3/4}$,
$$\mathbb{P}_\mu\!\left(\bigcap_{k=1}^q \{s_k S_{k, m_k} < \Delta_T\}\right) \le \prod_{k=1}^q \exp\!\left(-\frac{1}{2} m_k \mu_k^2 + |\mu_k| T^{3/4}\right) \le \exp\!\left(-\frac{1}{2}\mu_{\min}^2(T - K\sqrt{T} - K) + M T^{3/4}\right).$$
Since $|\mathcal{M}_q(T)| \le (T + 1)^K$, a union bound gives
$$p_{A^{(s)}, T}(\mu) \le K(T + 1)^K \exp\!\left(-\frac{1}{2}\mu_{\min}^2(T - K\sqrt{T} - K) + M T^{3/4}\right).$$
By antitonicity of $\ell$, dividing by $T$ and taking $\liminf_{T \to \infty}$ yields $\Gamma_{A^{(s)}}(\mu) \ge \frac{1}{2}\mu_{\min}^2$. $\square$

*Proof of Theorem 1.* Combine Proposition 4.1 and Proposition 4.2 with $s := \sigma(\mu)$. $\square$

*(Lean certification: `checkedSequentialCertificationFamily` and `checkedExactPointwiseSupremum`, Targets 3–4.)*

---

## 4. Uniform Hypercube Lower Bound and Minimax Ceiling (Theorem 2)

**Theorem 2 (Finite-budget Bayes lower bound and asymptotic minimax ceiling).** *Fix $K \ge 2$.*
1. *For every integer budget $T \ge K$ and every adaptive (possibly randomized) policy $A_T$,*
   $$\bar{p}_T(A_T) := \frac{1}{2^K}\sum_{s \in \{-1, +1\}^K} p_{A_T}(s) \ge 2^{-K}\exp\!\left(-\frac{2K}{(K+1)^2} T - 3\sqrt{T} - 2\right).$$
2. *For every policy family $A = (A_T)_{T \ge K}$ (consistent or not), there exists $s^\star \in \{-1, +1\}^K$ such that*
   $$\Gamma_A(s^\star) \le \frac{2K}{(K+1)^2}.$$

*Proof.*

**Part 1.** Fix $K \ge 2$, $T \ge K$, and a policy $A_T$. Set
$$t_1 := \left\lfloor \frac{K}{K+1} T \right\rfloor, \qquad t_2 := T - t_1, \qquad \alpha := \frac{K - 1}{K + 1} \in (0, 1).$$

*Step 1: Reduction under $\mathbb{P}_0$.* For every $s \in \{-1, +1\}^K$, $s_{I_t}^2 = 1$ identically, so Lemma 3.1(1) yields $\frac{d\mathbb{P}_s}{d\mathbb{P}_0} = e^{-T/2}\exp(\sum_{i=1}^K s_i Y_i(T))$, and therefore
$$\bar{p}_T(A_T) = 2^{-K} e^{-T/2}\,\mathbb{E}_0\!\left[\sum_{s \in \{-1,+1\}^K \setminus \{\hat{S}\}} \exp\!\left(\sum_{i=1}^K s_i Y_i(T)\right)\right].$$

*Step 2: Pointwise combinatorial inequality.* For every $y \in \mathbb{R}^K$, $\hat{s} \in \{-1, +1\}^K$, and $j \in [K]$, the two sign vectors $s^{(+)}, s^{(-)} \in \{-1, +1\}^K$ agreeing with $+1$ on $[K]\setminus\{j\}$ and taking values $+1, -1$ at coordinate $j$ are distinct, so at least one $s^\star \in \{s^{(+)}, s^{(-)}\}$ differs from $\hat{s}$. Keeping only that positive summand gives
$$\sum_{s \neq \hat{s}} \exp\!\left(\sum_{i=1}^K s_i y_i\right) \ge \exp\!\left(\sum_{i \neq j} y_i + s^\star_j y_j\right) \ge \exp\!\left(\sum_{i \neq j} y_i - |y_j|\right).$$

*Step 3: Two-phase adaptive tilted measure $\mathbb{Q}$.* Let $n_i^{(1)} := \sum_{t=1}^{t_1} \mathbf{1}\{I_t = i\}$ and $n_i^{(2)} := \sum_{t=t_1+1}^T \mathbf{1}\{I_t = i\}$. Because $I_t$ is $\mathcal{F}_{t-1}$-measurable, the vector $(n_1^{(1)}, \dots, n_K^{(1)})$ is $\mathcal{F}_{t_1 - 1}$-measurable. Let $J \in [K]$ be the smallest index attaining $\min_{i \in [K]} n_i^{(1)}$ (or any fixed deterministic minimizer). Then $J$ is $\mathcal{F}_{t_1}$-measurable (hence $\mathcal{F}_{t-1}$-measurable for all $t \ge t_1 + 1$), and $K n_J^{(1)} \le \sum_{i=1}^K n_i^{(1)} = t_1$.

Define the predictable drift sequence $d = (d_1, \dots, d_T)$ by $d_t := +\alpha$ for $t \le t_1$, $d_t := +\alpha$ for $t > t_1$ with $I_t \neq J$, and $d_t := -\alpha$ for $t > t_1$ with $I_t = J$. Notice $d_t^2 = \alpha^2$ identically. Let $\mathbb{Q} := \mathbb{Q}_d$ and $\xi_t := X_t - d_t$. By Lemma 3.1(1), $\frac{d\mathbb{P}_0}{d\mathbb{Q}} = \exp(-\sum_{t=1}^T d_t X_t + \frac{\alpha^2}{2} T)$. Applying Step 2 pointwise with $j = J$ inside Step 1 and changing measure from $\mathbb{P}_0$ to $\mathbb{Q}$ gives
$$\bar{p}_T(A_T) \ge 2^{-K} e^{-T/2}\,\mathbb{E}_{\mathbb{Q}}\!\left[e^R\right], \qquad R := \sum_{i \neq J} Y_i(T) - |Y_J(T)| - \sum_{t=1}^T d_t X_t + \frac{\alpha^2}{2} T.$$

*Step 4: Exact decomposition of $R$ and deterministic count balance.* Write $m^{(1)} := n_J^{(1)}$, $S^{(1)} := t_1 - m^{(1)}$, $m^{(2)} := n_J^{(2)}$, $S^{(2)} := t_2 - m^{(2)}$, and define the noise sums
$$\Xi^{(1)} := \sum_{t=1}^{t_1} \xi_t, \quad Z_i^{(1)} := \sum_{t=1}^{t_1} \xi_t \mathbf{1}\{I_t = i\}, \quad W^{(2)} := \sum_{t=t_1+1}^T \xi_t \mathbf{1}\{I_t \neq J\}, \quad V^{(2)} := \sum_{t=t_1+1}^T \xi_t \mathbf{1}\{I_t = J\}.$$
Substituting $X_t = d_t + \xi_t$ yields:
- $\sum_{i \neq J} Y_i(T) = \alpha(S^{(1)} + S^{(2)}) + \Xi^{(1)} - Z_J^{(1)} + W^{(2)}$,
- $Y_J(T) = \alpha(m^{(1)} - m^{(2)}) + Z_J^{(1)} + V^{(2)}$, whence $|Y_J(T)| \le \alpha|m^{(1)} - m^{(2)}| + |Z_J^{(1)}| + |V^{(2)}|$,
- $\sum_{t=1}^T d_t X_t = \alpha^2 T + \sum_{t=1}^T d_t \xi_t$.

Hence
$$R \ge \alpha\!\left(S^{(1)} + S^{(2)} - |m^{(1)} - m^{(2)}|\right) - \frac{\alpha^2}{2} T + \Xi^{(1)} + W^{(2)} - \sum_{t=1}^T d_t \xi_t - 2|Z_J^{(1)}| - |V^{(2)}|.$$
Using $S^{(1)} + S^{(2)} = T - m^{(1)} - m^{(2)}$, $m^{(1)} \le t_1 / K \le T/(K+1)$, $m^{(2)} \le t_2 = T - t_1$, and $t_1 > \frac{K}{K+1} T - 1$:
- if $m^{(1)} \ge m^{(2)}$, then $S^{(1)} + S^{(2)} - (m^{(1)} - m^{(2)}) = T - 2m^{(1)} \ge T - \frac{2}{K+1} T = \alpha T$;
- if $m^{(1)} < m^{(2)}$, then $S^{(1)} + S^{(2)} - (m^{(2)} - m^{(1)}) = T - 2m^{(2)} \ge 2t_1 - T > \frac{2K}{K+1} T - 2 - T = \alpha T - 2$.

Thus $S^{(1)} + S^{(2)} - |m^{(1)} - m^{(2)}| \ge \alpha T - 2$ deterministically.

*Step 5: Martingale-difference bounds and Jensen's inequality.* First, $|X_t| \le \alpha + |\xi_t|$ implies $|R| \le (1 + \alpha)\sum_{t=1}^T (\alpha + |\xi_t|) + \frac{\alpha^2}{2} T \in L^1(\mathbb{Q})$ by Lemma 3.1(2), and $\mathbb{E}_{\mathbb{Q}}[e^R] \le 2^K e^{T/2}\bar{p}_T(A_T) \le 2^K e^{T/2} < \infty$ so $e^R \in L^1(\mathbb{Q})$. Applying Lemma 3.1(4):
- $\mathbb{E}_{\mathbb{Q}}[\Xi^{(1)}] = \mathbb{E}_{\mathbb{Q}}[W^{(2)}] = \mathbb{E}_{\mathbb{Q}}[\sum_{t=1}^T d_t \xi_t] = 0$;
- for each deterministic $i \in [K]$, $\mathbb{E}_{\mathbb{Q}}[(Z_i^{(1)})^2] = \mathbb{E}_{\mathbb{Q}}[n_i^{(1)}]$, so by Cauchy–Schwarz and $(Z_J^{(1)})^2 \le \sum_{i=1}^K (Z_i^{(1)})^2$,
  $$\mathbb{E}_{\mathbb{Q}}[|Z_J^{(1)}|] \le \sqrt{\mathbb{E}_{\mathbb{Q}}\!\left[\sum_{i=1}^K (Z_i^{(1)})^2\right]} = \sqrt{\mathbb{E}_{\mathbb{Q}}\!\left[\sum_{i=1}^K n_i^{(1)}\right]} = \sqrt{t_1} \le \sqrt{T};$$
- $\mathbb{E}_{\mathbb{Q}}[|V^{(2)}|] \le \sqrt{\mathbb{E}_{\mathbb{Q}}[m^{(2)}]} \le \sqrt{t_2} \le \sqrt{T}$.

Since $\alpha \in (0, 1)$, combining these bounds gives $\mathbb{E}_{\mathbb{Q}}[R] \ge \frac{1}{2}\alpha^2 T - 3\sqrt{T} - 2$. By Lemma 3.2 (with $E = \Omega_T$, $q = 1$),
$$\bar{p}_T(A_T) \ge 2^{-K}\exp\!\left(-\frac{1}{2} T + \frac{1}{2}\left(\frac{K-1}{K+1}\right)^2 T - 3\sqrt{T} - 2\right) = 2^{-K}\exp\!\left(-\frac{2K}{(K+1)^2} T - 3\sqrt{T} - 2\right),$$
using $-\frac{1}{2} + \frac{1}{2}\bigl(\frac{K-1}{K+1}\bigr)^2 = -\frac{2K}{(K+1)^2}$.

**Part 2.** For each $T \ge K$, pick $s(T) \in \{-1, +1\}^K$ maximizing $s \mapsto p_{A, T}(s)$, so $p_{A, T}(s(T)) \ge \bar{p}_T(A_T) > 0$. Because $\{-1, +1\}^K$ is finite, by the pigeonhole principle there exist $s^\star \in \{-1, +1\}^K$ and a strictly increasing sequence $T_n \ge K$ with $s(T_n) = s^\star$ for all $n$. Along $(T_n)$,
$$\frac{\ell(p_{A, T_n}(s^\star))}{T_n} \le \frac{2K}{(K+1)^2} + \frac{3}{\sqrt{T_n}} + \frac{K\log 2 + 2}{T_n} \xrightarrow{n \to \infty} \frac{2K}{(K+1)^2},$$
whence $\Gamma_A(s^\star) \le \frac{2K}{(K+1)^2}$. $\square$

*(Lean certification: `checkedHypercubeBayesLowerBound` and `checkedHypercubeMinimaxCeiling`, Targets 5–6.)*

---

## 5. Main Disproof of FRL-348 and Static Oracle Comparison

**Corollary 6.1 (Disproof of FRL-348).** *For every integer $K \ge 2$, there is no consistent policy family $A^\star = (A_T^\star)_{T \ge K}$ such that*
$$\forall \mu \in (\mathbb{R}\setminus\{0\})^K : \qquad \Gamma_{A^\star}(\mu) = \sup_{A \text{ consistent}} \Gamma_A(\mu).$$

*Proof.* Given any consistent family $A^\star$, Theorem 2(2) provides $s^\star \in \{-1, +1\}^K \subset \Theta$ with $\Gamma_{A^\star}(s^\star) \le \frac{2K}{(K+1)^2}$, whereas Theorem 1 gives $\sup_{A \text{ consistent}} \Gamma_A(s^\star) = \frac{1}{2}$. For every $K \ge 2$,
$$\frac{1}{2} - \frac{2K}{(K+1)^2} = \frac{(K-1)^2}{2(K+1)^2} > 0,$$
so $\Gamma_{A^\star}(s^\star) < \sup_{A \text{ consistent}} \Gamma_A(s^\star)$. $\square$

**Proposition 6.2 (Strict separation from the static oracle).** *For every $K \ge 2$:*
1. *At every $\mu \in \Theta$, $\Gamma_{\mathrm{sp}}(\mu) < \frac{1}{2}\min_{1 \le i \le K} \mu_i^2 = \sup_{A \text{ consistent}} \Gamma_A(\mu)$.*
2. *At every vertex $s \in \{-1, +1\}^K$,*
   $$\Gamma_{\mathrm{sp}}(s) = \frac{1}{2K} \;<\; \frac{2K}{(K+1)^2} \;<\; \frac{1}{2} = \sup_{A \text{ consistent}} \Gamma_A(s).$$

*Proof.* (1) Choose $j$ minimizing $\mu_j^2$ and any $i_0 \neq j$ (possible since $K \ge 2$). Then $\sum_{i=1}^K \mu_i^{-2} \ge \mu_j^{-2} + \mu_{i_0}^{-2} > \mu_j^{-2}$, so $\frac{1}{2\sum_i \mu_i^{-2}} < \frac{1}{2}\mu_j^2$. (2) On $\{-1, +1\}^K$, $\Gamma_{\mathrm{sp}}(s) = \frac{1}{2K}$, $\frac{2K}{(K+1)^2} - \frac{1}{2K} = \frac{(3K+1)(K-1)}{2K(K+1)^2} > 0$, and $\frac{1}{2} - \frac{2K}{(K+1)^2} = \frac{(K-1)^2}{2(K+1)^2} > 0$. $\square$

*(Lean certification: `checkedMainDisproof`, Target 7.)*

---

## 6. Discussion and Supplementary Remarks

1. **Why local hyperplane bounds (Degenne 2023, Theorem 7) do not suffice.** Theorem 7 of Degenne (COLT 2023) implies that for Gaussian thresholding bandits, no consistent algorithm $A$ can beat the static oracle by a uniform multiplicative factor across all $\mu$: $\inf_{\mu \in \Theta} \Gamma_A(\mu)/\Gamma_{\mathrm{sp}}(\mu) \le 1$. However, as $\mu_1 \to 0$ with $\mu_2 = \dots = \mu_K = 1$, the ratio $\frac{\frac{1}{2}\min_i \mu_i^2}{\Gamma_{\mathrm{sp}}(\mu)} = 1 + (K-1)\mu_1^2 \to 1$. Hence the pointwise supremum function $\mu \mapsto \frac{1}{2}\min_i \mu_i^2$ already has infimum ratio $1$ relative to $\Gamma_{\mathrm{sp}}(\mu)$, so Degenne's local theorem cannot rule out its universal attainability. A global multi-orthant obstruction—such as Theorem 2's two-phase hypercube bound $\frac{2K}{(K+1)^2} < \frac{1}{2}$—is genuinely required.
2. **Comparison with fixed-budget best-arm identification.** In fixed-budget best-arm identification for $K \ge 3$, Goldberger (2026) proves that no algorithm can match even the static oracle rate uniformly across all instances. In Gaussian thresholding bandits, by contrast, Proposition 6.2(2) shows that the hypercube minimax ceiling $\frac{2K}{(K+1)^2}$ lies strictly *above* the static oracle rate $\frac{1}{2K}$ on $\{-1, +1\}^K$, yet strictly *below* the consistent pointwise supremum $\frac{1}{2}$ for every $K \ge 2$ (including $K = 2$).
3. **Scaling invariance (supplementary remark outside Lean).** Replacing $\{-1, +1\}^K$ by $\{c s : s \in \{-1, +1\}^K\}$ for any scale $c > 0$ (with $\alpha = c\frac{K-1}{K+1}$) yields $\min_{s \in \{-1,+1\}^K} \Gamma_A(cs) \le \frac{2K}{(K+1)^2} c^2 < \frac{1}{2} c^2 = \sup_{B \text{ consistent}} \Gamma_B(cs)$, so universal attainment fails at every signal scale $c > 0$.
4. **Sharpness of $\frac{2K}{(K+1)^2}$ (supplementary remark outside Lean).** Large-deviation saddle-point analysis (illustrated for $K = 2$ in `exercise.md`) indicates that the minimax exponent $\frac{2K}{(K+1)^2}$ on $\{-1, +1\}^K$ is sharp and attained by the greedy policy pulling $\arg\min_{i \in [K]} |Y_i(t-1)|$ and outputting empirical signs. This sharpness is not needed for Corollary 6.1 and lies outside the Lean 4 certificate.
