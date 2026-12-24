# Exact Regret Exponent of Two-Draw Softmax Policy Gradient

**Yes.** For every $K$-armed bandit ($K \ge 3$) with fixed Borel reward laws $\nu_1, \dots, \nu_K$ on $[-1, 1]$, strictly decreasing means $\mu_1 > \dots > \mu_K$, finite starvation constant $\Lambda < \infty$, update scaling $d \in \{1, 1/2\}$ (leave-one-out REINFORCE or group-mean centering), and fixed finite step size $\eta > \Lambda / K$, the expected cumulative regret $R_T$ of two-draw softmax policy gradient satisfies
$$\lim_{T \to \infty} \frac{\log R_T}{\log T} = 1 - \frac{\Lambda}{K\eta},$$
settling [FRL-578](statement.md) (the second assertion of Conjecture 5 in Agrawal, 2026).

The entire proof—from the verbatim problem specification and exact measure-theoretic construction of the original and jump processes to the upper and lower exponent theorems—is completely formalized and machine-checked in Lean 4.24.0 (`Solution.lean`); see [the correspondence audit](review/scope.md).

---

## 1. Model, Cramér Exponents, and Stuttering Coupling

### 1.1 Setup and Basic Invariants

Fix $K \ge 3$, Borel probability measures $\nu_1, \dots, \nu_K$ supported on $[-1, 1]$ with means $\mu_a := \int_{[-1,1]} x \, d\nu_a(x)$ satisfying $\mu_1 > \mu_2 > \dots > \mu_K$, centering constant $d \in \{1, 1/2\}$, and step size $\eta > 0$. Set
$$s := \frac{\eta d}{2} > 0, \qquad B := \eta d = 2s > 0, \qquad \Delta_{\min} := \min_{1 \le a < b \le K} (\mu_a - \mu_b) > 0.$$
Initialize $\theta_0 = (0, \dots, 0) \in \mathbb{R}^K$. At each round $t \ge 0$, let $\pi_t(a) := e^{\theta_t(a)} / \sum_{b=1}^K e^{\theta_t(b)}$, draw $(I_t, J_t) \sim \pi_t \otimes \pi_t$ independently, sample independent rewards $(X_t, Y_t) \sim \nu_{I_t} \otimes \nu_{J_t}$ (independent even when $I_t = J_t$), and update
$$\theta_{t+1} := \theta_t + s(X_t - Y_t)(e_{I_t} - e_{J_t}).$$
Let $\mathcal{F}_t := \sigma((I_r, J_r, X_r, Y_r) : 0 \le r < t)$ ($\mathcal{F}_0 := \{\emptyset, \Omega\}$). Since $|X_t - Y_t| \le 2$ a.s.:
1. **Bounded increments:** $|\theta_{t+1}(a) - \theta_t(a)| \le B$ a.s., and $\theta_{t+1} = \theta_t$ whenever $I_t = J_t$.
2. **Zero-sum invariant:** $\sum_{a=1}^K \theta_t(a) = 0$ for all $t \ge 0$. Write $H := \{x \in \mathbb{R}^K : \sum_{a=1}^K x(a) = 0\}$, and for $x \in H$ let $x_{(1)} \ge x_{(2)} \ge \dots \ge x_{(K)}$ be its sorted coordinates (noting $x_{(1)} \ge 0 \ge x_{(K)}$).
3. **Regret representation:** Conditional on $\mathcal{F}_t$, $\mathbb{E}[\mu_1 - (\mu_{I_t} + \mu_{J_t})/2 \mid \mathcal{F}_t] = \sum_{a=2}^K (\mu_1 - \mu_a)\pi_t(a) \in [0, \, 2(1 - \pi_t(1))]$, so
   $$R_T = \mathbb{E}\!\left[\sum_{t=0}^{T-1}\sum_{a=2}^K (\mu_1 - \mu_a)\pi_t(a)\right] \le 2\sum_{t=0}^{T-1}\mathbb{E}\big[1 - \pi_t(1)\big],$$
   and since $\pi_0(a) = 1/K$, $R_T \ge \Delta_{\min}/K > 0$ for every $T \ge 1$.

### 1.2 Pairwise Cramér Exponents and the Cauchy–Schwarz Ultrametric Inequality

For each pair $1 \le i < j \le K$ and $u \in \mathbb{R}$, define the pair moment generating function
$$\phi_{i, j}(u) := \mathbb{E}\!\left[e^{-u(X_i - X_j)}\right] = \left(\int_{[-1,1]} e^{-ux}\, d\nu_i(x)\right)\!\left(\int_{[-1,1]} e^{uy}\, d\nu_j(y)\right), \qquad (X_i, X_j) \sim \nu_i \otimes \nu_j.$$
Define $\lambda(i, j) \in (0, \infty]$ as the unique positive root $\lambda > 0$ of $\phi_{i, j}(d\lambda / 2) = 1$, or $+\infty$ if no positive root exists, and define
$$\Lambda := \min_{2 \le j \le K} \sum_{i=1}^{j-1} \lambda(i, j) \in (0, \infty].$$

**Lemma 1.1 (Characterization of $\lambda(i, j)$).** *For every $1 \le i < j \le K$:*
1. *$\phi_{i, j}$ is continuous and strictly convex on $\mathbb{R}$ with $\phi_{i, j}(0) = 1$ and $\phi_{i, j}(u) < 1$ for sufficiently small $u > 0$.*
2. *$\lambda(i, j) = \infty$ if and only if $\mathbb{P}(X_i < X_j) = 0$.*
3. *If $\mathbb{P}(X_i < X_j) > 0$, then $\phi_{i, j}(u) = 1$ has a unique positive root $u_{i, j} \in (0, \infty)$, $\lambda(i, j) = 2 u_{i, j} / d \in (0, \infty)$, and the tilted mean gap satisfies*
   $$\tilde{\delta}_{i, j} := \mathbb{E}\!\left[(X_j - X_i)\, e^{-u_{i, j}(X_i - X_j)}\right] > 0.$$
4. *In all cases, for every finite $v \ge 0$, $\phi_{i, j}(d v / 2) \le 1 \iff v \le \lambda(i, j)$.*

*Proof.*
Since $|X_i - X_j| \le 2$ a.s., $\phi_{i, j}$ is Lipschitz on bounded intervals and hence continuous. Because $\mathbb{E}[X_i - X_j] = \mu_i - \mu_j > 0$, we have $\mathbb{P}(X_i \neq X_j) > 0$, so strict convexity of $\exp$ implies strict convexity of $\phi_{i, j}$. Moreover, $e^{-u(X_i - X_j)} \le 1 - u(X_i - X_j) + 2u^2 e^{2u}$ for $u \in (0, 1)$, so $\phi_{i, j}(u) < 1$ for small $u > 0$.

If $\mathbb{P}(X_i < X_j) = 0$, then $X_i \ge X_j$ a.s. with $\mathbb{P}(X_i > X_j) > 0$, so $\phi_{i, j}(u) < 1$ for all $u > 0$ and $\lambda(i, j) = \infty$. Conversely, if $\mathbb{P}(X_i < X_j) > 0$, there exists $\delta > 0$ with $p := \mathbb{P}(X_i - X_j \le -\delta) > 0$, giving $\phi_{i, j}(u) \ge p e^{\delta u} \to \infty$; continuity and strict convexity produce a unique positive root $u_{i, j} \in (0, \infty)$. For positivity of $\tilde{\delta}_{i, j}$, the strict inequality $1 + z < e^z$ ($z \neq 0$) applied to $z = u_{i, j}(X_i - X_j)$ (which is nonzero with positive probability) gives
$$1 - u_{i, j}\tilde{\delta}_{i, j} = \mathbb{E}\!\left[e^{-u_{i, j}(X_i - X_j)}\big(1 + u_{i, j}(X_i - X_j)\big)\right] < \mathbb{E}[1] = 1,$$
whence $\tilde{\delta}_{i, j} > 0$. Part (4) follows immediately from strict convexity and $\phi_{i, j}(0) = 1$. $\square$

**Lemma 1.2 (Cauchy–Schwarz Ultrametric Inequality).** *For every triple $1 \le i < k < j \le K$,*
$$\lambda(i, j) \ge \min\!\big(\lambda(i, k), \, \lambda(k, j)\big).$$

*Proof.*
Let $v \in [0, \infty)$ satisfy $v \le \min(\lambda(i, k), \lambda(k, j))$, and set $u := d v / 2 \ge 0$. By Lemma 1.1(4), $\phi_{i, k}(u) \le 1$ and $\phi_{k, j}(u) \le 1$. By independence of $X_i, X_k, X_j$,
$$\phi_{i, k}(u)\,\phi_{k, j}(u) = \phi_{i, j}(u) \cdot \mathbb{E}[e^{u X_k}]\,\mathbb{E}[e^{-u X_k}].$$
By Cauchy–Schwarz, $\mathbb{E}[e^{u X_k}]\,\mathbb{E}[e^{-u X_k}] \ge \big(\mathbb{E}[e^{\frac{u}{2} X_k} e^{-\frac{u}{2} X_k}]\big)^2 = 1$. Hence $\phi_{i, j}(u) \le \phi_{i, k}(u)\phi_{k, j}(u) \le 1$, so $v \le \lambda(i, j)$ by Lemma 1.1(4). Taking the supremum over $v$ proves the inequality. $\square$

**Corollary 1.3 (Optimal-Arm Bottleneck Bound).** *Assume $\Lambda < \infty$, and define*
$$\lambda_{\min} := \min_{2 \le j \le K} \lambda(1, j), \qquad \lambda_{\min}^{\text{all}} := \min_{1 \le a < b \le K} \lambda(a, b), \qquad \Lambda_{\text{fin}} := \max\big\{\lambda(a, b) : 1 \le a < b \le K,\; \lambda(a, b) < \infty\big\}.$$
*Then $0 < \lambda_{\min}^{\text{all}} \le \lambda_{\min} \le \Lambda_{\text{fin}} < \infty$, $0 < \Lambda < \infty$, and*
$$\Lambda \le (K - 1)\lambda_{\min}.$$

*Proof.*
Finiteness of $\Lambda$ ensures some $j^* \ge 2$ has $\lambda(1, j^*) < \infty$, so $0 < \lambda_{\min}^{\text{all}} \le \lambda_{\min} \le \Lambda_{\text{fin}} < \infty$ and $\Lambda > 0$. Let $m^* := \min\{m \in \{2, \dots, K\} : \lambda(1, m) = \lambda_{\min}\}$. For every $i \in \{2, \dots, m^* - 1\}$, minimality of $m^*$ gives $\lambda(1, i) > \lambda_{\min}$, so Lemma 1.2 ($\lambda_{\min} = \lambda(1, m^*) \ge \min(\lambda(1, i), \lambda(i, m^*))$) forces $\lambda(i, m^*) \le \lambda_{\min}$. Summing over $i = 1, \dots, m^* - 1$ gives $\Lambda \le \sum_{i=1}^{m^* - 1} \lambda(i, m^*) \le (m^* - 1)\lambda_{\min} \le (K - 1)\lambda_{\min}$. $\square$

### 1.3 Embedded Jump Chain and Exact Stuttering Coupling

For $\theta \in H$, define the non-diagonal probability and conditional unordered-pair probabilities
$$p_{\text{nd}}(\theta) := 1 - \sum_{a=1}^K \pi_\theta(a)^2 \in (0, 1), \qquad q_\theta(\{a, b\}) := \frac{2\pi_\theta(a)\pi_\theta(b)}{p_{\text{nd}}(\theta)} = \frac{e^{\theta(a) + \theta(b)}}{\sum_{1 \le u < v \le K} e^{\theta(u) + \theta(v)}}.$$
Let $\{\hat{\theta}_n\}_{n \ge 0}$ be the time-homogeneous embedded jump Markov chain starting at $\hat{\theta}_0 = 0$ with jump filtration $\{\hat{\mathcal{G}}_n\}_{n \ge 0}$, which at each step draws an ordered pair $(\hat{I}_n, \hat{J}_n)$ with probability $\frac{1}{2}q_{\hat{\theta}_n}(\{\hat{I}_n, \hat{J}_n\})$ ($\hat{I}_n \neq \hat{J}_n$) and independent rewards $(\hat{X}_n, \hat{Y}_n) \sim \nu_{\hat{I}_n} \otimes \nu_{\hat{J}_n}$, updating $\hat{\theta}_{n+1} = \hat{\theta}_n + s(\hat{X}_n - \hat{Y}_n)(e_{\hat{I}_n} - e_{\hat{J}_n})$. Note that conditional on $\{\{\hat{I}_n, \hat{J}_n\} = \{a, b\}\}$ ($a < b$), $\Delta\hat{\theta}_n(a) := \hat{\theta}_{n+1}(a) - \hat{\theta}_n(a)$ has the distribution of $s(X_a - X_b)$ and $\Delta\hat{\theta}_n(b) = -\Delta\hat{\theta}_n(a)$.

**Lemma 1.4 (Exact Stuttering Coupling).** *Given a sequence of nonnegative integer diagonal counts $g : \mathbb{N} \to \mathbb{N}$, define the holding-block lengths $H_n(g) := g(n) + 1$, block start times $T_m(g) := \sum_{r < m} (g(r) + 1)$, and stuttering index $\iota_g(t) := m$ for $T_m(g) \le t < T_{m+1}(g)$. For every horizon $T \ge 0$, every $\theta_0 \in \mathbb{R}^K$, and every measurable functional $F : (\mathbb{R}^K)^{T+1} \to [0, \infty]$,*
$$\mathbb{E}_{\theta_0}\!\left[F(\theta_0, \theta_1, \dots, \theta_T)\right] = \mathbb{E}_{\theta_0}^{\text{jump}}\!\left[\mathbb{E}_{g \sim \bigotimes_{r=0}^{T-1}\text{Geom}_0(p_{\text{nd}}(\hat{\theta}_r))}\!\left[F\big(\hat{\theta}_{\iota_g(0)}, \hat{\theta}_{\iota_g(1)}, \dots, \hat{\theta}_{\iota_g(T)}\big)\right]\right],$$
*where $\text{Geom}_0(p)$ assigns mass $(1 - p)^k p$ to $k \in \mathbb{N}$. In particular, setting $D(\theta) := \max_{2 \le j \le K}\theta(j) - \theta(1)$:*
1. *For every $m \in \mathbb{R}$, $\mathbb{P}_0(\exists\, t \ge 0 : D(\theta_t) \ge m) \le \mathbb{P}_0^{\text{jump}}(\exists\, n \ge 0 : D(\hat{\theta}_n) \ge m)$ (in fact, equality holds).*
2. *For every $T \ge 0$, $R_T = \mathbb{E}_0^{\text{jump}}\!\big[\mathbb{E}_{g \sim \bigotimes_{r < T}\text{Geom}_0(p_{\text{nd}}(\hat{\theta}_r))}[\sum_{t=0}^{T-1} \sum_{a=2}^K (\mu_1 - \mu_a)\pi_{\hat{\theta}_{\iota_g(t)}}(a)]\big]$.*

*Proof.*
Induction on $T \ge 0$. The base case $T = 0$ is trivial. For the step $T \to T + 1$, decompose the first transition of the original chain from $\theta_0$ into a non-diagonal step (weight $p_{\text{nd}}(\theta_0)$, advancing $\theta_0$ by one jump step) plus a diagonal self-loop (weight $1 - p_{\text{nd}}(\theta_0)$, staying at $\theta_0$). Matching this against the recursive split of $\text{Geom}_0(p_{\text{nd}}(\theta_0))$ at $k = 0$ (weight $p_{\text{nd}}(\theta_0)$) versus $k \ge 1$ (weight $1 - p_{\text{nd}}(\theta_0)$) closes the induction directly. Taking $F$ to be the indicator of $\{\exists\, t \le T : D(\theta_t) \ge m\}$ and letting $T \to \infty$ gives (1); taking $F$ to be the cumulative state regret gives (2). $\square$

### 1.4 Adapted Binomial Tail Inequality

**Lemma 1.5 (Adapted Binomial Tail Bound).** *Let $\{\mathcal{H}_k\}_{k \ge 0}$ be a filtration, $N \ge 1$, and $p \in (0, 1)$. For each $0 \le k < N$, let $A_k \in \mathcal{H}_k$ and $E_k \in \mathcal{H}_{k+1}$ satisfy $\mathbb{P}(E_k \mid \mathcal{H}_k) \le p$ a.s. on $A_k$. Then for every real $q > N p$,*
$$\mathbb{P}\!\left(\sum_{k=0}^{N-1}\mathbf{1}_{A_k \cap E_k} \ge q\right) \le \left(\frac{e N p}{q}\right)^q.$$

*Proof.*
With $\alpha := q / (N p) > 1$, the process $Z_0 := 1$, $Z_{k+1} := Z_k \cdot \alpha^{\mathbf{1}_{A_k \cap E_k}} / (1 + (\alpha - 1) p \mathbf{1}_{A_k})$ is a positive supermartingale with $\mathbb{E}[Z_N] \le 1$. Since $\prod_{k=0}^{N-1}(1 + (\alpha - 1) p \mathbf{1}_{A_k}) \le \exp(N\alpha p) = e^q$, on $\{\sum_{k=0}^{N-1}\mathbf{1}_{A_k \cap E_k} \ge q\}$ we have $Z_N \ge (\alpha / e)^q = (q / (e N p))^q$; Markov's inequality finishes the proof. $\square$

---

## 2. Upper Bound: Regret-to-Ruin Reduction

Work on the original-clock process $\{\theta_t\}_{t \ge 0}$ and set $C_0 := 2(e^B - 1)/K > 0$ and $D_t := D(\theta_t)$.

**Lemma 2.1 (AM–GM Exponential Moment Bound).** *For every arm $a \in \{1, \dots, K\}$, every $T \ge 1$, and every $\{\mathcal{F}_t\}$-stopping time $\tau \le T$, $\mathbb{E}[e^{-\theta_\tau(a)}] \le 1 + C_0 T$.*

*Proof.*
Since $-\theta_{t+1}(a) \le -\theta_t(a) + B$ when $a \in \{I_t, J_t\}$ and $I_t \neq J_t$ (and $\theta_{t+1}(a) = \theta_t(a)$ otherwise),
$$\mathbb{E}\big[e^{-\theta_{t+1}(a)} - e^{-\theta_t(a)} \;\big|\; \mathcal{F}_t\big] \le (e^B - 1)e^{-\theta_t(a)} \cdot 2\pi_t(a)(1 - \pi_t(a)) \le \frac{2(e^B - 1)}{\sum_{c=1}^K e^{\theta_t(c)}}.$$
By AM–GM and $\sum_{c=1}^K \theta_t(c) = 0$, $\sum_{c=1}^K e^{\theta_t(c)} \ge K \exp(\frac{1}{K}\sum_c \theta_t(c)) = K$. Hence $e^{-\theta_t(a)} - C_0 t$ is a supermartingale, and optional stopping at $\tau \le T$ yields $\mathbb{E}[e^{-\theta_\tau(a)}] \le 1 + C_0 \mathbb{E}[\tau] \le 1 + C_0 T$. $\square$

**Lemma 2.2 (Variational Entropy Bound).** *For any integrable random variable $X$ with $\mathbb{E}[e^X] < \infty$ and any event $A$ with $q := \mathbb{P}(A) > 0$, $\mathbb{E}[X \mathbf{1}_A] \le q \log(\mathbb{E}[e^X] / q)$.*

*Proof.*
Jensen's inequality on $\mathbb{P}(\cdot \mid A)$ gives $\exp(\mathbb{E}[X \mid A]) \le \mathbb{E}[e^X \mid A] \le \mathbb{E}[e^X] / q$. $\square$

**Lemma 2.3 (Arm-1 Activity Bound).** *For any $T \ge 1$ and stopping time $\tau \le T$, let $N_1(\tau, T) := \sum_{t=0}^{T-1}\mathbf{1}_{\{t \ge \tau,\, 1 \in \{I_t, J_t\},\, I_t \neq J_t\}}$. If $q := \mathbb{P}(\tau < T) > 0$, then*
$$\mathbb{E}\big[N_1(\tau, T)\big] \le \frac{K}{s\Delta_{\min}}\, q \log\!\left(\frac{1 + C_0 T}{q}\right).$$

*Proof.*
At every round $t$, $\mathbb{E}[\theta_{t+1}(1) - \theta_t(1) \mid \mathcal{F}_t] = \sum_{j=2}^K 2\pi_t(1)\pi_t(j)\, s(\mu_1 - \mu_j) \ge s\Delta_{\min}\, \mathbb{P}(1 \in \{I_t, J_t\}, I_t \neq J_t \mid \mathcal{F}_t)$. Multiplying by $\mathbf{1}_{\{t \ge \tau\}} \in \mathcal{F}_t$, summing over $t < T$, and using the zero-sum invariant $\theta_T(1) = -\sum_{a=2}^K \theta_T(a)$ yields
$$s\Delta_{\min}\,\mathbb{E}[N_1(\tau, T)] \le \mathbb{E}\big[(\theta_T(1) - \theta_\tau(1))\mathbf{1}_{\{\tau < T\}}\big] = \sum_{a=2}^K \mathbb{E}\big[(-\theta_T(a))\mathbf{1}_{\{\tau < T\}}\big] + \mathbb{E}\big[(-\theta_\tau(1))\mathbf{1}_{\{\tau < T\}}\big].$$
Applying Lemmas 2.2 and 2.1 to each of the $K$ terms gives the bound. $\square$

**Proposition 2.4 (Regret-to-Ruin Reduction).** *Suppose $\rho \in (0, 1)$, $\varepsilon \in (0, \min(\rho, 1 - \rho))$, and $C_R \ge 1$ satisfy*
$$\mathbb{P}\!\left(\exists\, t \ge 0 : D_t \ge m\right) \le C_R\, e^{-m(\rho - \varepsilon)} \qquad \text{for all integers } m \ge 0.$$
*Then $\limsup_{T \to \infty} \frac{\log R_T}{\log T} \le 1 - \rho + \varepsilon$.*

*Proof.*
For large $T$ with $E_T := 1 + C_0 T \ge e$, set $L := \lfloor \log T \rfloor$ and split $R_T \le 2\sum_{t=0}^{T-1}\mathbb{E}[(1 - \pi_t(1))\mathbf{1}_{\{D_t \le 0\}}] + 2\sum_{m=0}^{L-1}\sum_{t=0}^{T-1}\mathbb{P}(D_t \in [m, m+1)) + 2\sum_{t=0}^{T-1}\mathbb{P}(D_t \ge L)$:
1. When $D_t \le 0$, $\pi_t(1) \ge 1/K$, so $1 - \pi_t(1) \le \frac{K}{2}\cdot 2\pi_t(1)(1 - \pi_t(1))$, and Lemma 2.3 ($\tau = 0$) bounds the first sum by $\frac{K^2}{s\Delta_{\min}}\log E_T$.
2. For $0 \le m < L$, let $\tau_m := \inf\{t : D_t \ge m\} \wedge T$. When $D_t \in [m, m + 1)$, we have $t \ge \tau_m$, $1 - \pi_t(1) \ge 1/2$, and $\pi_t(1) \ge \frac{1}{K}e^{-(m+1)}$, so $2\pi_t(1)(1 - \pi_t(1)) \ge \frac{1}{K}e^{-(m+1)}$. By monotonicity of $q \mapsto q\log(E_T / q)$ on $(0, 1]$, Lemma 2.3 and $q_m := \mathbb{P}(\tau_m < T) \le \min(1, C_R e^{-m(\rho - \varepsilon)})$ yield
   $$\sum_{t=0}^{T-1}\mathbb{P}\big(D_t \in [m, m+1)\big) \le K e^{m+1}\mathbb{E}[N_1(\tau_m, T)] \le \frac{K^2 e}{s\Delta_{\min}} C_R (\log E_T + \log T)\, e^{m(1 - \rho + \varepsilon)}.$$
   Summing the geometric series over $0 \le m < L$ gives $O((\log T)\, T^{1 - \rho + \varepsilon})$.
3. Finally, $\sum_{t=0}^{T-1}\mathbb{P}(D_t \ge L) \le T \cdot C_R e^{-(\log T - 1)(\rho - \varepsilon)} = C_R e^{\rho - \varepsilon} T^{1 - \rho + \varepsilon}$.

Thus $R_T \le C'(1 + \log T) T^{1 - \rho + \varepsilon}$, giving $\limsup_{T \to \infty} \frac{\log R_T}{\log T} \le 1 - \rho + \varepsilon$. $\square$

---

## 3. Upper Bound: The Infinite-Horizon Ruin Theorem

Work now on the embedded jump chain $\{\hat{\theta}_n\}_{n \ge 0}$ with filtration $\{\hat{\mathcal{G}}_n\}_{n \ge 0}$.

**Theorem 3.1 (Infinite-Horizon Ruin Bound).** *Assume $\Lambda < \infty$ and fix any $\eta > 0$ and $\varepsilon \in (0, 1/10)$. There exists $C_R \ge 1$ (depending only on the instance and $\varepsilon$) such that*
$$\mathbb{P}^{\text{jump}}\!\left(\exists\, n \ge 0 : D(\hat{\theta}_n) \ge m\right) \le C_R\,\exp\!\left(-m\left(\frac{\Lambda}{K\eta} - \varepsilon\right)\right) \qquad \text{for all } m \ge 0.$$

### 3.1 Uniformly Drifting Energy and Inactive-Pair Suppression

Define $\Psi(\theta) := \sum_{a=1}^K \mu_a \theta(a)$, $c_0 := \Delta_{\min}^4 / 128 > 0$, $C_1 := \frac{2K}{s\Delta_{\min}^2} + \frac{10\Lambda}{c_0 \eta}$, and $N_{\max}(M) := \lceil C_1 M \rceil$.

**Lemma 3.2 (Uniform Drift of $\Psi$ and Ball-Exit Bound).** *For every $M > 0$,*
$$\mathbb{P}^{\text{jump}}\!\left(\exists\, n \ge N_{\max}(M) : \|\hat{\theta}_n\|_\infty \le M\right) \le \frac{1}{1 - e^{-c_0}}\exp\!\left(-\frac{10\Lambda}{\eta} M\right).$$

*Proof.*
At jump step $k$, conditional on $\{\hat{I}_k, \hat{J}_k\} = \{a, b\}$ ($a < b$), $\Delta\Psi_k = s(\mu_a - \mu_b)(X_a - X_b) \in [-4s, 4s]$ a.s. has conditional expectation $s(\mu_a - \mu_b)^2 \ge s\Delta_{\min}^2$. By Azuma–Hoeffding, $\mathbb{P}^{\text{jump}}(\Psi(\hat{\theta}_n) \le \frac{1}{2}s\Delta_{\min}^2 n) \le e^{-c_0 n}$. Since $\|\theta\|_\infty \le M \implies \Psi(\theta) \le K M$, and for $n \ge N_{\max}(M)$ we have $\frac{1}{2}s\Delta_{\min}^2 n \ge K M$ and $c_0 n \ge \frac{10\Lambda}{\eta}M$, a union bound over $n \ge N_{\max}(M)$ yields the claim. $\square$

Say that an unordered pair $\{a, b\}$ ($a \neq b$) is **$\delta_0 M$-inactive at step $k$** if $\hat{\theta}_k(a) + \hat{\theta}_k(b) \le \hat{\theta}_{(1)}(k) + \hat{\theta}_{(2)}(k) - \delta_0 M$. Define $\mathcal{B}(M, \delta_0) := \mathcal{B}_1(M) \cup \mathcal{B}_2(M, \delta_0)$, where $\mathcal{B}_1(M) := \{\exists\, n \ge N_{\max}(M) : \|\hat{\theta}_n\|_\infty \le M\}$ and
$$\mathcal{B}_2(M, \delta_0) := \left\{\exists\, 1 \le a < b \le K : \sum_{k=0}^{N_{\max}(M)-1}\mathbf{1}\!\big\{\{a, b\}\text{ is }\delta_0 M\text{-inactive at step } k\text{ and }\{\hat{I}_k, \hat{J}_k\} = \{a, b\}\big\} \ge \frac{\delta_0 M}{B}\right\}.$$

**Lemma 3.3 (Inactive-Pair Suppression).** *For any $\delta_0 \in (0, 1)$, there exists $M_* > 0$ such that for all $M \ge M_*$,*
$$\mathbb{P}^{\text{jump}}\big(\mathcal{B}(M, \delta_0)\big) \le \frac{1}{1 - e^{-c_0}}\exp\!\left(-\frac{10\Lambda}{\eta} M\right) + \binom{K}{2}\exp\!\left(-\frac{\delta_0^2}{2B} M^2\right).$$
*Moreover, on $\mathcal{B}_2(M, \delta_0)^c$, for any pair $\{a, b\}$ and any set of steps $S \subseteq \{0, \dots, N_{\max}(M) - 1\}$ on which $\{a, b\}$ is $\delta_0 M$-inactive, $\sum_{k \in S} |\Delta\hat{\theta}_k(a)|\mathbf{1}_{\{\{\hat{I}_k, \hat{J}_k\} = \{a, b\}\}} \le \delta_0 M$.*

*Proof.*
When $\{a, b\}$ is $\delta_0 M$-inactive, $q_{\hat{\theta}_k}(\{a, b\}) \le e^{-\delta_0 M}$. Applying Lemma 1.5 with $N = N_{\max}(M)$, $p = e^{-\delta_0 M}$, and $q = \delta_0 M / B$ gives probability at most $\exp(-\frac{\delta_0^2}{2B} M^2)$ per pair for all sufficiently large $M$; union-bounding over $\binom{K}{2}$ pairs and adding Lemma 3.2 completes the bound. Since $|\Delta\hat{\theta}_k(a)| \le B$, fewer than $\delta_0 M / B$ draws yield displacement at most $\delta_0 M$. $\square$

### 3.2 Stochastic Running-Record Invariant

Define the running record $R_n := \max_{0 \le k \le n}(-\hat{\theta}_{(2)}(k)) \ge 0$ and the hitting time $\sigma_m := \inf\{n \ge 0 : D(\hat{\theta}_n) \ge m\}$.

**Lemma 3.4 (Running-Record Invariant).** *Fix $M > 0$, $\delta_0 \in (0, 1)$, and set $E_0 := K\delta_0 M + 2B$. On $\mathcal{B}(M, \delta_0)^c \cap \{\sigma_m < \infty,\, \max_{0 \le n \le \sigma_m}\|\hat{\theta}_n\|_\infty \le M\}$:*
1. *$\sigma_m < N_{\max}(M)$.*
2. *For all $0 \le n \le \sigma_m$ and all $a \in \{1, \dots, K\}$, $\hat{\theta}_n(a) \ge -R_n - E_0$.*
3. *For all $0 \le n \le \sigma_m$, $\|\hat{\theta}_n\|_\infty \le (K - 1)(R_n + E_0)$.*
4. *$R_{\sigma_m} \ge \frac{m}{K} - E_0$; furthermore, if $\max_{0 \le n \le \sigma_m}\|\hat{\theta}_n\|_\infty \ge M'$, then $R_{\sigma_m} \ge \frac{M'}{K - 1} - E_0$.*

*Proof.*
(1) Immediate from $\mathcal{B}_1(M)^c$. (2) Let $n_0 := \max\{k \le n : \hat{\theta}_k(a) \ge -R_k - \delta_0 M\}$ (well-defined since $\hat{\theta}_0(a) = 0 = -R_0$). On $\{n_0 + 1, \dots, n - 1\}$, $\hat{\theta}_k(a) < \hat{\theta}_{(2)}(k) - \delta_0 M$, so every pair $\{a, b\}$ ($b \neq a$) is $\delta_0 M$-inactive and contributes at most $(K - 1)\delta_0 M$ by Lemma 3.3; step $n_0$ moves coordinate $a$ by at most $B$, giving $\hat{\theta}_n(a) \ge -R_{n_0} - K\delta_0 M - B \ge -R_n - E_0$. (3) Follows from (2) and $\theta(a) = -\sum_{b \neq a}\theta(b)$. (4) At $\sigma_m$, $m \le \hat{\theta}_{\sigma_m}(j) - \hat{\theta}_{\sigma_m}(1) \le K(R_{\sigma_m} + E_0)$; the second bound follows directly from (3) and monotonicity of $R_n$. $\square$

### 3.3 Four Building-Block Supermartingales

**Lemma 3.5 (Building-Block Supermartingales).** *Let $0 \le \tau_a \le \tau_b \le N$ be bounded $\{\hat{\mathcal{G}}_n\}$-stopping times.*
1. *(Filtered leader-stay martingale)* *For $j \ge 2$ with $\lambda(i, j) < \infty$ for all $i < j$,*
   $$Q_{\text{stay}}^{(j)}(\tau_a, \tau_b) := \exp\!\left(-\sum_{i=1}^{j-1}\frac{\lambda(i, j)}{\eta}\sum_{k=\tau_a}^{\tau_b - 1}\Delta\hat{\theta}_k(i)\,\mathbf{1}_{\{\{\hat{I}_k, \hat{J}_k\} = \{i, j\}\}}\right)$$
   *satisfies $\mathbb{E}[Q_{\text{stay}}^{(j)}(\tau_a, \tau_b) \mid \hat{\mathcal{G}}_{\tau_a}] = 1$.*
2. *(Filtered worse-arm escape martingale)* *For $1 \le j < c \le K$ with $\lambda(j, c) < \infty$,*
   $$Q_{\text{esc}}^{(j, c)}(\tau_a, \tau_b) := \exp\!\left(+\frac{\lambda(j, c)}{\eta}\sum_{k=\tau_a}^{\tau_b - 1}\Delta\hat{\theta}_k(c)\,\mathbf{1}_{\{\{\hat{I}_k, \hat{J}_k\} = \{j, c\}\}}\right)$$
   *satisfies $\mathbb{E}[Q_{\text{esc}}^{(j, c)}(\tau_a, \tau_b) \mid \hat{\mathcal{G}}_{\tau_a}] = 1$.*
3. *(Global order supermartingale)* *$M_n^{\text{order}} := \exp\!\big(\frac{\lambda_{\min}^{\text{all}}}{K\eta}\sum_{a=1}^K a\,\hat{\theta}_n(a)\big)$ is a positive supermartingale, so $Q_{\text{order}}(\tau_a, \tau_b) := M_{\tau_b}^{\text{order}} / M_{\tau_a}^{\text{order}}$ satisfies $\mathbb{E}[Q_{\text{order}}(\tau_a, \tau_b) \mid \hat{\mathcal{G}}_{\tau_a}] \le 1$.*
4. *(Global optimal-arm drop supermartingale)* *$U_n := \exp\!\big(-\frac{\lambda_{\min}}{\eta}\hat{\theta}_n(1)\big)$ is a positive supermartingale, so $Q_{\text{drop1}}(\tau_a, \tau_b) := U_{\tau_b} / U_{\tau_a}$ satisfies $\mathbb{E}[Q_{\text{drop1}}(\tau_a, \tau_b) \mid \hat{\mathcal{G}}_{\tau_a}] \le 1$.*

*Proof.*
Each ratio factor at step $k$ evaluates conditional on $\{\hat{I}_k, \hat{J}_k\} = \{a, b\}$ ($a < b$) to either $1$ or $\phi_{a, b}(d v / 2)$ with $v = \lambda(a, b)$ in (1)–(2), $v = \frac{b - a}{K}\lambda_{\min}^{\text{all}} \le \lambda(a, b)$ in (3), and $v = \lambda_{\min} \le \lambda(1, b)$ in (4); Lemma 1.1(4) and optional stopping for bounded stopping times give the result. $\square$

### 3.4 Profile Decomposition and Proof of Theorem 3.1

Fix $\varepsilon \in (0, 1/10)$ and define the instance-and-$\varepsilon$-dependent constants
$$\varepsilon_1 := \min\!\left(\frac{\varepsilon}{20\max(1, \frac{\Lambda}{K\eta})},\; \frac{1}{20 K^2}\right), \qquad \gamma_0 := \frac{\lambda_{\min}^{\text{all}}}{4 K^3 \eta}\varepsilon_1, \qquad S_0 := \left\lceil \frac{2\Lambda}{\eta\gamma_0}\right\rceil,$$
$$G := \max\!\left(\left\lceil\frac{(K + 1)S_0 + K + 2}{\varepsilon_1}\right\rceil,\; \left\lceil\frac{100 K^2}{\varepsilon_1}\right\rceil,\; \left\lceil\frac{2}{\varepsilon_1}\right\rceil + 2\right), \qquad g_0 := \lceil \varepsilon_1 G \rceil,$$
$$\delta_0 := \min\!\left(\frac{\varepsilon_1}{1000 K^5 G},\; \frac{\varepsilon_1 \Lambda}{1000 K^4 G \Lambda_{\text{fin}}}\right), \qquad m_0 := \max\!\left(\frac{4B}{\delta_0},\; M_*,\; 1\right).$$
For every $M \ge m_0$, $r_0 \in [\frac{M}{2K}, M]$, and $\Delta\ell := r_0 / G$, we have $E_0 \le (K + 1)\delta_0 M \le 4 K^2 \delta_0 r_0$, ensuring: (1) $\Delta\ell > 10 E_0 > 2\delta_0 M$; (2) $2 K^2 E_0 \le \frac{1}{4}\varepsilon_1 r_0$; (3) $K\delta_0 M \le \frac{1}{4K^3}\varepsilon_1 r_0$; (4) with $\zeta := \Delta\ell + 2E_0$, $K^2\Delta\ell + 2 K^2\zeta + K^3 E_0 \le \frac{1}{4}\varepsilon_1 r_0$; and (5) $2 G K \frac{\Lambda_{\text{fin}}}{\eta} E_0 \le \varepsilon_1\frac{\Lambda}{\eta} r_0$.

**Lemma 3.6 (Core Shell-and-Subinterval Bound).** *For $m \ge m_0$, $M \ge m$, and $r_0 \in [\frac{M}{2K}, M]$, define $\mathcal{A}(m, M, r_0) := \mathcal{B}(M, \delta_0)^c \cap \{\sigma_m < \infty,\, \max_{0 \le n \le \sigma_m}\|\hat{\theta}_n\|_\infty \le M,\, R_{\sigma_m} \in [r_0, (1 + \varepsilon_1) r_0]\}$. Then*
$$\mathbb{P}^{\text{jump}}\big(\mathcal{A}(m, M, r_0)\big) \le \big(K(K + 4)\big)^G \left[\exp\!\left(-(1 - 3\varepsilon_1)\frac{\Lambda}{\eta} r_0\right) + \exp\!\left(-\frac{\Lambda}{(K - 1)\eta}\!\left(\!\left(\frac{K}{2} - \frac{K - 2}{2}\varepsilon_1\right)r_0 + \frac{m}{2}\right) + \varepsilon_1\frac{\Lambda}{\eta} r_0\right)\right].$$

*Proof.*
Set $N := N_{\max}(M)$, $\ell_g := \frac{g}{G} r_0$ ($0 \le g \le G$), $\tilde{\tau}_g := \inf\{n : -\hat{\theta}_{(2)}(n) \ge \ell_g\} \wedge N$, $\tilde{\sigma}_m := \sigma_m \wedge N$, and $\tilde{\nu}_g^{(j)} := \inf\{n \ge \tilde{\tau}_{g-1} : \hat{\theta}_n(j) \le \hat{\theta}_{(2)}(n) + 2\delta_0 M\} \wedge \tilde{\tau}_g$. On $\mathcal{A}$, $0 = \tilde{\tau}_0 \le \tilde{\tau}_1 \le \dots \le \tilde{\tau}_G \le \tilde{\sigma}_m = \sigma_m < N$, and at each $\tilde{\tau}_g$ ($g \ge 1$) there is a unique leader $J_g$ with
$$-\ell_g - E_0 \le \hat{\theta}_{\tilde{\tau}_g}(a) \le -\ell_g \quad (\forall a \neq J_g), \qquad (K - 1)\ell_g \le \hat{\theta}_{\tilde{\tau}_g}(J_g) \le (K - 1)\ell_g + (K - 1)E_0. \tag{$\star$}$$

Partition $\mathcal{A}$ into at most $(K(K + 4))^G$ events $\mathcal{E}(\mathcal{P})$ indexed by profiles $\mathcal{P} = ((j_1, \dots, j_G), (\mu_1, \dots, \mu_G))$ with $j_g \in \{1, \dots, K\}$ and $\mu_g \in \{\text{skip}, \text{up}, \text{stay}, \text{rebound}, \text{drop1}, \text{esc}_2, \dots, \text{esc}_K\}$. For each $\omega \in \mathcal{A}$, set $j_g := J_g(\omega)$ and $g_* := \max(\{0\} \cup \{g : j_g = 1\})$. If $g_* = G$, set all $\mu_g := \text{skip}$. If $g_* < G$, set $g_{\text{start}} := \max(g_0, g_* + 1)$, set $\mu_{g_* + 1} := \text{drop1}$ if $g_* \ge g_0$ (and `skip` for all other $g \le g_{\text{start}}$), and for $g > g_{\text{start}}$ assign:
- `up` if $j_g > j_{g-1}$; `skip` if $j_g < j_{g-1}$;
- if $j_g = j_{g-1} =: j$: `stay` if $\hat{\theta}_n(j) > \hat{\theta}_{(2)}(n) + 2\delta_0 M$ throughout $[\tilde{\tau}_{g-1}, \tilde{\tau}_g]$; otherwise `esc_c` for the least $c > j$ with $\hat{\theta}_{\tilde{\nu}_g^{(j)}}(c) \ge -\ell_{g-1} + \frac{1}{2K^3}\varepsilon_1 r_0$; otherwise `rebound`.

First, any profile using `stay` at a leader $j$ with some $\lambda(i, j) = \infty$ ($i < j$), or using `esc_c` with $\lambda(j, c) = \infty$, has $\mathbb{P}^{\text{jump}}(\mathcal{E}(\mathcal{P})) = 0$, because on $[\tilde{\tau}_{g-1}, \tilde{\nu}_g^{(j)})$ all pairs not containing $j$ are $\delta_0 M$-inactive (contributing at most $E_0$ by Lemma 3.3), whereas Lemma 1.1(2) forces the single active pair to drift deterministically in the opposite direction, contradicting the endpoint inequalities by (1) and (3).

For every remaining nonempty $\mathcal{E}(\mathcal{P})$, attach a positive $\hat{\mathcal{G}}_{\tilde{\tau}_g}$-measurable factor $Q_g$ with $\mathbb{E}[Q_g \mid \hat{\mathcal{G}}_{\tilde{\tau}_{g-1}}] \le 1$ (Lemma 3.5) and lower-bound $\log Q_g$ on $\mathcal{E}(\mathcal{P})$:
- `skip`: $Q_g := 1$, $\log Q_g = 0$.
- `up`: $Q_g := Q_{\text{order}}(\tilde{\tau}_{g-1}, \tilde{\tau}_g)$; by $(\star)$ and (2), $\log Q_g \ge \frac{\lambda_{\min}^{\text{all}}}{2\eta}\varepsilon_1 r_0 \ge \gamma_0 r_0$.
- `stay`: $Q_g := Q_{\text{stay}}^{(j)}(\tilde{\tau}_{g-1}, \tilde{\nu}_g^{(j)})$; on $\mathcal{E}(\mathcal{P})$, $\tilde{\nu}_g^{(j)} = \tilde{\tau}_g$ and pairs $\{i, b\}$ ($b \neq j$) are inactive, so $(\star)$ and Lemma 3.3 give $\log Q_g \ge \frac{\Lambda}{\eta}\Delta\ell - \frac{K\Lambda_{\text{fin}}}{\eta}\cdot 2 E_0$.
- `esc_c`: $Q_g := Q_{\text{esc}}^{(j, c)}(\tilde{\tau}_{g-1}, \tilde{\nu}_g^{(j)})$; inactive-pair suppression and (3) give $\log Q_g \ge \gamma_0 r_0$.
- `rebound`: $Q_g := Q_{\text{order}}(\tilde{\nu}_g^{(j)}, \tilde{\tau}_g)$; at $\nu := \tilde{\nu}_g^{(j)}$, some $b < j$ satisfies $\hat{\theta}_\nu(b) \ge -2\delta_0 M$ while every $c > j$ stays below $-\ell_{g-1} + \frac{1}{2K^3}\varepsilon_1 r_0$, forcing $\sum_a a(\hat{\theta}_{\tilde{\tau}_g}(a) - \hat{\theta}_\nu(a)) \ge \frac{1}{4}\varepsilon_1 r_0$ by (4) and hence $\log Q_g \ge \gamma_0 r_0$.
- `drop1` ($g = g_* + 1$, $g_* \ge g_0$): $Q_g := Q_{\text{drop1}}(\tilde{\tau}_{g_*}, \tilde{\tau}_{g_* + 1})$; $(\star)$ and Corollary 1.3 ($K\lambda_{\min} > \Lambda$) give $\log Q_g \ge \frac{\lambda_{\min}}{\eta} K\ell_{g_*} \ge \frac{\Lambda}{\eta}\ell_{g_*}$.

Now bound $\mathbb{P}^{\text{jump}}(\mathcal{E}(\mathcal{P}))$ by Markov's inequality in three exhaustive cases:
1. **Case A ($g_* < G$, at least $S_0$ levels $g > g_{\text{start}}$ in $\{\text{up}, \text{rebound}, \text{esc}_c\}$):** Multiplying $Q_g$ over those bad levels gives $\mathbb{E}[Q] \le 1$ and $\log Q \ge S_0 \gamma_0 r_0 \ge \frac{2\Lambda}{\eta} r_0$.
2. **Case B ($g_* < G$, fewer than $S_0$ bad levels):** Upward switches $U < S_0$ bound downward switches by $D \le (K - 1)(U + 1)$, leaving at least $N_{\text{stay}} \ge (G - g_{\text{start}}) - \varepsilon_1 G + 2$ `stay` levels. Multiplying $Q_g$ over `stay` and `drop1` levels gives $\mathbb{E}[Q] \le 1$ and, by (5), $\log Q \ge (1 - 3\varepsilon_1)\frac{\Lambda}{\eta} r_0$.
3. **Case C ($g_* = G$, so $j_G = 1$):** Set $Q := Q_{\text{drop1}}(\tilde{\tau}_G, \tilde{\tau}_G \vee \tilde{\sigma}_m)$, which satisfies $\mathbb{E}[Q] \le 1$ unconditionally since $0 \le \tilde{\tau}_G \le \tilde{\tau}_G \vee \tilde{\sigma}_m \le N$. On $\mathcal{E}(\mathcal{P})$, $\tilde{\tau}_G \vee \tilde{\sigma}_m = \sigma_m$, $\hat{\theta}_{\tilde{\tau}_G}(1) \ge (K - 1) r_0$, and at $\sigma_m$ zero-sum plus Lemma 3.4(2) and $D(\hat{\theta}_{\sigma_m}) \ge m$ yield $\hat{\theta}_{\sigma_m}(1) \le \frac{K-2}{2}((1+\varepsilon_1)r_0 + E_0) - \frac{m}{2}$. Applying Corollary 1.3 ($\lambda_{\min} \ge \Lambda / (K - 1)$) and (5) gives the second exponential bound.

Summing over all at most $(K(K + 4))^G$ profiles completes the proof. $\square$

*Proof of Theorem 3.1.*
Cover $m < m_0$ by taking $C_R \ge \exp(m_0 \frac{\Lambda}{K\eta})$. For $m \ge m_0$, partition $\{\sigma_m < \infty\}$ into shells $\mathcal{F}_0 := \{\max_{n \le \sigma_m}\|\hat{\theta}_n\|_\infty < M_0\}$ and $\mathcal{F}_k := \{\max_{n \le \sigma_m}\|\hat{\theta}_n\|_\infty \in [M_{k-1}, M_k)\}$ with $M_k := (1 + \varepsilon_1)^k m$. On $\mathcal{F}_0 \setminus \mathcal{B}(M_0, \delta_0)$, Lemma 3.4(4) gives $R_{\sigma_m} \in [(1-\varepsilon_1)m/K, M_0]$; cover this interval by $Q_0 = \lceil \log(K/(1-\varepsilon_1)) / \log(1+\varepsilon_1) \rceil$ geometric subintervals $[r_0, (1+\varepsilon_1)r_0]$ and apply Lemma 3.6. On $\mathcal{F}_k \setminus \mathcal{B}(M_k, \delta_0)$ ($k \ge 1$), Lemma 3.4(4) gives $R_{\sigma_m} \in [(1-\varepsilon_1)M_{k-1}/(K-1), M_k]$, covered by $Q_1 = \lceil \log((K-1)(1+\varepsilon_1)/(1-\varepsilon_1))/\log(1+\varepsilon_1) \rceil$ geometric subintervals; both exponents in Lemma 3.6 exceed $\frac{\Lambda}{K\eta} m + \frac{\Lambda}{4K\eta}((1+\varepsilon_1)^{k-1} - 1)m$. Summing over $k \ge 0$ together with Lemma 3.3 yields two convergent series bounded by $C_R \exp(-m(\frac{\Lambda}{K\eta} - \varepsilon))$. $\square$

**Corollary 3.7 (Upper Regret Exponent).** *For every $\Lambda < \infty$ and $\eta > \Lambda / K$, $\limsup_{T \to \infty} \frac{\log R_T}{\log T} \le 1 - \frac{\Lambda}{K\eta}$.*

*Proof.*
Combine Lemma 1.4(1), Theorem 3.1, and Proposition 2.4 with $\rho = \Lambda / (K\eta) \in (0, 1)$, and let $\varepsilon \to 0^+$. $\square$

---

## 4. Lower Bound: Exponential Tilting Along a Minimizing Ray

Fix an arm $j \in \{2, \dots, K\}$ attaining $\Lambda = \sum_{i=1}^{j-1}\lambda(i, j) < \infty$, write $\lambda_i := \lambda(i, j) \in (0, \infty)$ for $i < j$, and fix $\varepsilon \in (0, 1/10)$. For $C_{\text{cone}} > 0$, define $\mathcal{C}(C_{\text{cone}}) := \{\theta \in H : \theta(a) \in [-C_{\text{cone}} - B, -C_{\text{cone}}] \text{ for all } a \neq j\}$.

**Lemma 4.1 (Warm-Start to $\mathcal{C}(C_{\text{cone}})$).** *For every $C_{\text{cone}} > 0$, there exist $N_{\text{warm}} \in \mathbb{N}$ and $p_0 > 0$ such that, with $M_{\text{warm}} := (K - 1)(C_{\text{cone}} + B)$ and $\tau_{\text{warm}} := \inf\{n : \max_{a \neq j}\hat{\theta}_n(a) \le -C_{\text{cone}}\}$, the event $\mathcal{W} := \{\tau_{\text{warm}} \le N_{\text{warm}},\, \hat{\theta}_{\tau_{\text{warm}}} \in \mathcal{C}(C_{\text{cone}}),\, \max_{n \le \tau_{\text{warm}}}\|\hat{\theta}_n\|_\infty \le M_{\text{warm}}\}$ satisfies $\mathbb{P}_0^{\text{jump}}(\mathcal{W}) \ge p_0 > 0$.*

*Proof.*
Since $\lambda(a, j) < \infty$ for $a < j$ and $\mu_j > \mu_a$ for $a > j$, Lemma 1.1(2) yields uniform $\delta_*, q_* > 0$ with $\mathbb{P}(X_j - X_a \ge \delta_*) \ge q_*$ for all $a \neq j$. At each step $k < N_{\text{warm}} := \lceil M_{\text{warm}} / (s\delta_*) \rceil$, greedily forcing the pair $\{a_k, j\}$ where $a_k := \min\arg\max_{a \neq j}\hat{\theta}_k(a)$ with $\Delta\hat{\theta}_k(a_k) \le -s\delta_*$ keeps $\|\hat{\theta}_k\|_\infty \le M_{\text{warm}}$, pushes $\hat{\theta}_k(j)$ up by at least $s\delta_*$ per step until hitting $\mathcal{C}(C_{\text{cone}})$ within $N_{\text{warm}}$ steps, and occurs with conditional probability at least $\binom{K}{2}^{-1}e^{-4M_{\text{warm}}} q_* > 0$ per step. $\square$

For each $i < j$, set $u_i := d\lambda_i / 2 > 0$ and define the Esscher-tilted probability measure $d\tilde{\nu}_{i, j}(x, y) := e^{-u_i(x - y)}\, d(\nu_i \otimes \nu_j)(x, y)$, whose mean gap $\tilde{\delta}_i = \mathbb{E}_{\tilde{\nu}_{i, j}}[Y - X] > 0$ is strictly positive by Lemma 1.1(3). For $k > j$, leave $\tilde{\nu}_{k, j} := \nu_k \otimes \nu_j$ untilted with $\tilde{\delta}_k := \mu_j - \mu_k > 0$. Set $\tilde{\delta}_{\min} := \min_{a \neq j}\tilde{\delta}_a > 0$ and $c_{\min} := s\tilde{\delta}_{\min} / B^2 > 0$. Let $\tilde{\mathbb{P}}_{\theta_0'}$ be the jump-chain measure from $\theta_0' \in \mathcal{C}(C_{\text{cone}})$ that replaces $\nu_i \otimes \nu_j$ by $\tilde{\nu}_{i, j}$ on pairs $\{i, j\}$ ($i < j$) while keeping all pair-selection probabilities $q_\theta(\{a, b\})$ unchanged. On every finite prefix of length $m$, the exact Radon–Nikodym derivative is
$$\frac{d\tilde{\mathbb{P}}_{\theta_0'}}{d\mathbb{P}_{\theta_0'}^{\text{jump}}}\Big|_{\mathcal{F}_m'} = \exp\!\left(-\sum_{i=1}^{j-1}\frac{\lambda_i}{\eta}\sum_{k=0}^{m-1}\Delta\theta_k'(i)\,\mathbf{1}_{\{\{I_k', J_k'\} = \{i, j\}\}}\right). \tag{RN}$$

For large $T$, set $U := \frac{1 - 2\varepsilon}{K}\log T$, $N_{\text{tilt}} := \lceil \frac{4KU}{s\tilde{\delta}_{\min}} \rceil + 1$, and $\tau_{\text{hit}} := \inf\{n : \max_{a \neq j}\theta_n'(a) \le -U\}$. Define the tube event $\mathcal{T}$ requiring: (1) $j \in \{I_k', J_k'\}$ for all $k < \tau_{\text{hit}}$; (2) $\tau_{\text{hit}} \le N_{\text{tilt}}$; (3) $\max_{a \neq j}\theta_n'(a) - \min_{a \neq j}\theta_n'(a) \le \varepsilon U$ for all $n \le \tau_{\text{hit}}$; and (4) $\max_{a \neq j}\theta_n'(a) \le -C_{\text{cone}} / 2$ for all $n \le \tau_{\text{hit}}$.

**Lemma 4.2 (Tube Survival Under Tilting and Untilting).** *There exist $C_{\text{cone}} > B$ and $T_1 \ge 3$ such that for all $T \ge T_1$ and every $\theta_0' \in \mathcal{C}(C_{\text{cone}})$:*
1. *$\tilde{\mathbb{P}}_{\theta_0'}(\mathcal{T}) \ge \frac{1}{2}$;*
2. *$\mathbb{P}_{\theta_0'}^{\text{jump}}(\mathcal{T}) \ge \frac{1}{2}\exp\!\big(-\frac{\Lambda}{\eta}(1 + \varepsilon) U\big)$;*
3. *on $\mathcal{T}$, for every $n < \tau_{\text{hit}}$, $\pi_{\theta_n'}(j) > 1/K$ and $\theta_n'(j) - \max_{a \neq j}\theta_n'(a) \le (1 - \varepsilon)\log T$, while at $n = \tau_{\text{hit}}$, $\theta_{\tau_{\text{hit}}}'(j) - \theta_{\tau_{\text{hit}}}'(a) \ge (1 - 2\varepsilon)\log T$ for every $a \neq j$.*

*Proof.*
Under $\tilde{\mathbb{P}}_{\theta_0'}$:
- For each $a \neq j$, Hoeffding's lemma gives $\tilde{\mathbb{E}}[e^{c_{\min}\Delta\theta_k'(a)} \mid \mathcal{F}_k', \{a, j\}] < 1$, so Doob's maximal inequality bounds the upward excursion probability before a non-$j$ draw by $e^{-c_{\min} h}$.
- Azuma–Hoeffding on $\theta_n'(j)$ (which has tilted drift $\ge s\tilde{\delta}_{\min}$ while $j$ is drawn) shows $\theta_n'(j) \ge \frac{3(K-1)}{4}C_{\text{cone}} + \frac{1}{2}s\tilde{\delta}_{\min} n$ uniformly over $n \le N_{\text{tilt}}$ outside an event of probability $O(e^{-c_5 C_{\text{cone}}})$.
- On those two good events, non-$j$ pairs have probability $\le \exp(-C_{\text{cone}} - \frac{1}{2}s\tilde{\delta}_{\min} n)$, whose sum over $n \ge 0$ is $O(e^{-C_{\text{cone}}})$. Choosing $C_{\text{cone}} > B$ large makes the union of these three bad events have $\tilde{\mathbb{P}}_{\theta_0'}$-probability $\le 1/4$.
- Self-balancing: if $\max_{a \neq j}\theta_n'(a) - \min_{a \neq j}\theta_n'(a) > \varepsilon U$ while no arm has an upward excursion $\ge \frac{\varepsilon}{4}U$, the minimum non-$j$ arm must drop by $\ge \frac{\varepsilon}{8}U$ while lagging $\max_{a \neq j}\theta_k'(a)$ by $> \frac{\varepsilon}{2}U$ (where its draw probability is $< e^{-\frac{\varepsilon}{2}U}$); Lemma 1.5 bounds this probability by $o(1)$ as $T \to \infty$.
- At $N_{\text{tilt}}$, $\theta_{N_{\text{tilt}}}'(j) \ge 2 K U$ and spread $\le \varepsilon U$ force $\max_{a \neq j}\theta_{N_{\text{tilt}}}'(a) \le -U$, so $\tau_{\text{hit}} \le N_{\text{tilt}}$, yielding (1).

For (2), on $\mathcal{T}$ no pair avoiding $j$ occurs before $\tau_{\text{hit}}$, and since $\theta_0'(i) \le -C_{\text{cone}} < -B$ and $\theta_{\tau_{\text{hit}}}'(i) \ge -U - B - \varepsilon U$, we have $-(\theta_{\tau_{\text{hit}}}'(i) - \theta_0'(i)) \le (1 + \varepsilon) U$ for all $i < j$. By $(\text{RN})$, the likelihood ratio on $\mathcal{T}$ is at most $\exp(\frac{\Lambda}{\eta}(1 + \varepsilon) U)$, so dividing by it yields (2). Part (3) is direct zero-sum arithmetic. $\square$

**Proposition 4.3 (Lower Regret Exponent).** *For every $\Lambda < \infty$ and $\eta > 0$, $\liminf_{T \to \infty} \frac{\log R_T}{\log T} \ge 1 - \frac{\Lambda}{K\eta}$.*

*Proof.*
Concatenate $\mathcal{W}$ (Lemma 4.1) with the shifted tube event $\mathcal{T}'$ (Lemma 4.2) at $\tau_{\text{warm}}$ via the Markov property, forming $\mathcal{E}_{\text{jump}} := \mathcal{W} \cap \mathcal{T}'$ with $\mathbb{P}_0^{\text{jump}}(\mathcal{E}_{\text{jump}}) \ge \frac{1}{2} p_0 \exp(-\frac{\Lambda}{\eta}(1 + \varepsilon)U)$ and stopping index $m := \tau_{\text{warm}} + \tau_{\text{hit}}' \le N_{\text{warm}} + N_{\text{tilt}}$.

Apply the exact stuttering representation of Lemma 1.4(2). On $\mathcal{E}_{\text{jump}}$, conditional on the jump trajectory $\omega$:
- For $r < \tau_{\text{warm}}$, $p_{\text{nd}}(\hat{\theta}_r) \ge c_{\text{warm}} > 0$; for $\tau_{\text{warm}} \le r < m$, Lemma 4.2(3) gives $p_{\text{nd}}(\hat{\theta}_r) \ge \frac{2}{K^2} T^{-(1 - \varepsilon)}$. Hence $\mathbb{E}_g[T_m(g)] = \sum_{r < m} \frac{1}{p_{\text{nd}}(\hat{\theta}_r)} = O(T^{1 - \varepsilon}\log T) \le T / 4$ for large $T$, so Markov's inequality gives $\mathbb{P}_g(T_m(g) \le T/2) \ge 1/2$.
- At step $m$, Lemma 4.2(3) gives $1 - \pi_{\hat{\theta}_m}(j) \le (K - 1)T^{-(1 - 2\varepsilon)}$, so $p_{\text{nd}}(\hat{\theta}_m) \le 2 K T^{-(1 - 2\varepsilon)}$ and $\pi_{\hat{\theta}_m}(j) \ge 1/2$. Setting $H_T := \lfloor \frac{1}{2K} T^{1 - 2\varepsilon} \rfloor \le T/2$, the independent geometric count $g(m)$ satisfies $\mathbb{P}_g(g(m) \ge H_T) = (1 - p_{\text{nd}}(\hat{\theta}_m))^{H_T} \ge e^{-2}$ for large $T$.

Since $T_m(g)$ depends only on $g(0), \dots, g(m - 1)$ and is independent of $g(m)$, on $\{T_m(g) \le T/2,\, g(m) \ge H_T\}$ the chain stays frozen at $\hat{\theta}_m$ for at least $H_T$ rounds within $\{0, \dots, T - 1\}$, incurring regret at least $\frac{\mu_1 - \mu_j}{2} H_T$. Multiplying the lower bounds gives
$$R_T \ge c(\varepsilon)\, T^{1 - 2\varepsilon - \frac{\Lambda}{K\eta}(1 + \varepsilon)(1 - 2\varepsilon)},$$
so $\liminf_{T \to \infty} \frac{\log R_T}{\log T} \ge 1 - \frac{\Lambda}{K\eta} - 2\varepsilon$ (using $(1 + \varepsilon)(1 - 2\varepsilon) < 1$). Letting $\varepsilon \to 0^+$ completes the proof. $\square$

---

## 5. Main Theorem

**Theorem 5.1 (Resolution of FRL-578).** *For every $K \ge 3$, every tuple of Borel reward laws $\nu_1, \dots, \nu_K$ on $[-1, 1]$ with $\mu_1 > \dots > \mu_K$ and $\Lambda < \infty$, every $d \in \{1, 1/2\}$, and every fixed finite $\eta > \Lambda / K$,*
$$\lim_{T \to \infty} \frac{\log R_T}{\log T} = 1 - \frac{\Lambda}{K\eta}.$$

*Proof.*
Immediate from Corollary 3.7 ($\limsup \le 1 - \frac{\Lambda}{K\eta}$) and Proposition 4.3 ($\liminf \ge 1 - \frac{\Lambda}{K\eta}$). $\blacksquare$
