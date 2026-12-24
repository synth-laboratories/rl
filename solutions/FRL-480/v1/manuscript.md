# Sharp Finite-Time Accuracy of Constant-Step Linear TD with FIFO Experience Replay

**Yes.** For every finite irreducible aperiodic Markov chain started in its stationary law, bounded deterministic reward, discount $\gamma \in (0, 1)$, bounded linear features with positive-definite stationary covariance, and deterministic initial parameter $\theta_0 \in \mathbb{R}^d$, unprojected simultaneous minibatch linear temporal-difference (TD) learning from a continuously refreshed FIFO replay buffer achieves arbitrarily small long-run root-mean-square error at a **fixed** step size as both the buffer size $B$ and the batch size $L$ grow.

More precisely, we resolve [FRL-480 v1](../../../../FrontierRL-public/questions/FRL-480/v1/) in the affirmative and establish the strictly sharper parametric rate $B^{-1/2} + L^{-1/2}$ uniformly for all $L \ge 1$ (without requiring $L \le B$), improving on the $B^{-1/4} + L^{-1/4}$ benchmark inherited from Lim and Lee's tabular Theorem 3.6(1).

> **Theorem 1 (Main result).** Let $(\mathcal{S}, P, \pi, R, \gamma, \phi)$ be an admissible finite model and $\theta_0 \in \mathbb{R}^d$ be deterministic. There exists a step-size threshold $\alpha_0 > 0$ depending only on $(P, \gamma, \phi)$—independent of $B, L, k, \theta_0, R$—such that for every fixed $\alpha \in (0, \alpha_0]$, there exist constants $C > 0$, $q \in (0, 1)$, and $B_0(\alpha) \in \mathbb{Z}_{\ge 1}$ (uniform in $B, L, k$; with $C$ depending only on the model) such that for all integers $B \ge B_0(\alpha)$, all $L \ge 1$, and all $k \ge 0$,
> $$
> \bigl(\mathbb{E}\|\theta_k - \theta_*\|_2^2\bigr)^{1/2}
> \le C\bigl(q^k \|\theta_0 - \theta_*\|_2 + B^{-1/2} + L^{-1/2}\bigr)
> \le C\bigl(q^k \|\theta_0 - \theta_*\|_2 + B^{-1/4} + L^{-1/4}\bigr).
> $$

[Lean 4](Solution.lean) machine-checks every step of Sections 1–7, including primitivity from irreducibility and aperiodicity, unique existence of $\theta_*$, FIFO shift-convention invariance, non-vacuity, the sharper $B^{-1/2} + L^{-1/2}$ bound (`checkedStrongRateFRL480`), and the frozen FRL-480 v1 target (`checkedFRL480`). Section 8 provides a written exact 2-state analysis proving that both exponents in $B^{-1/2} + L^{-1/2}$ are tight and demonstrating why both $B$ and $L$ must grow. See [`review/scope.md`](review/scope.md) for the formal correspondence audit and [`review/literature.md`](review/literature.md) for the prior-work review.

---

## 1. Model, FIFO replay algorithm, and the stationary fixed point

Let $\mathcal{S}$ be a finite nonempty state space of cardinality $N := |\mathcal{S}| \ge 1$, and let $P \in [0, 1]^{\mathcal{S} \times \mathcal{S}}$ be the transition matrix of an irreducible, aperiodic Markov chain $(S_t)_{t \ge 0}$ with stationary distribution $\pi \in [0, 1]^{\mathcal{S}}$ ($\sum_{s \in \mathcal{S}} \pi(s) = 1$, $\pi P = \pi$). Start the chain in stationarity: $S_0 \sim \pi$. Let $R : \mathcal{S} \times \mathcal{S} \to \mathbb{R}$ be a deterministic transition reward (bounded since $\mathcal{S}$ is finite, with $R_{\max} := \max_{s, s'} |R(s, s')|$), let $\gamma \in (0, 1)$, and let $\phi : \mathcal{S} \to \mathbb{R}^d$ satisfy $\|\phi(s)\|_2 \le 1$ for every $s \in \mathcal{S}$ and
$$
\Sigma := \mathbb{E}_{S \sim \pi}\bigl[\phi(S)\phi(S)^\top\bigr] = \sum_{s \in \mathcal{S}} \pi(s)\phi(s)\phi(s)^\top \succ 0.
$$
By compactness of the unit sphere in $\mathbb{R}^d$, $\lambda_0 := \inf_{\|v\|_2 = 1} v^\top \Sigma v > 0$ (for the trivial case $d = 0$, all errors vanish identically and we take $\lambda_0 = 1$).

For each transition $z = (s, s') \in \mathcal{S}^2$, define
$$
A(z) := \phi(s)\bigl(\gamma \phi(s') - \phi(s)\bigr)^\top \in \mathbb{R}^{d \times d}, \qquad
b(z) := \phi(s) R(s, s') \in \mathbb{R}^d,
$$
and their stationary expectations
$$
\bar{A} := \mathbb{E}[A(S_0, S_1)], \qquad \bar{b} := \mathbb{E}[b(S_0, S_1)].
$$

**Lemma 1 (Primitivity, strict positivity, and unique TD fixed point).**
1. *Because $P$ is finite, irreducible, and aperiodic, $P$ is primitive: there exists $r \ge 1$ with $P^r(x, y) > 0$ for all $x, y \in \mathcal{S}$. Consequently $\pi_{\min} := \min_{s \in \mathcal{S}} \pi(s) > 0$.*
2. *For every $v \in \mathbb{R}^d$, $v^\top \bar{A} v \le -(1-\gamma)\lambda_0 \|v\|_2^2$. In particular, $\bar{A}$ is invertible and there is a unique $\theta_* \in \mathbb{R}^d$ solving $\bar{A}\theta_* + \bar{b} = 0$, with $\|\theta_*\|_2 \le \frac{R_{\max}}{(1-\gamma)\lambda_0}$.*

*Proof.*
(1) Fix $x_0 \in \mathcal{S}$ and let $S := \{t \in \mathbb{Z}_{\ge 1} : P^t(x_0, x_0) > 0\}$. Because $P^{a+b}(x_0, x_0) \ge P^a(x_0, x_0) P^b(x_0, x_0)$, $S$ is an additive subsemigroup of $\mathbb{Z}_{\ge 1}$. By aperiodicity, $\gcd(S) = 1$, so by Schur's theorem (combining Bézout's identity with division by a positive element of $S$), there exists $T_0 \ge 1$ such that $t \in S$ for all $t \ge T_0$. By irreducibility, for every $x, y \in \mathcal{S}$ there exist $a(x), b(y) \ge 0$ with $P^{a(x)}(x, x_0) > 0$ and $P^{b(y)}(x_0, y) > 0$. Taking $r := \max_x a(x) + T_0 + \max_y b(y) + 1$ gives $r - a(x) - b(y) \ge T_0$, hence
$$
P^r(x, y) \ge P^{a(x)}(x, x_0)\, P^{r - a(x) - b(y)}(x_0, x_0)\, P^{b(y)}(x_0, y) > 0 \qquad \forall x, y \in \mathcal{S}.
$$
Since $\sum_x \pi(x) = 1$, some $x$ has $\pi(x) > 0$, whence $\pi(s) = \sum_y \pi(y) P^r(y, s) \ge \pi(x) P^r(x, s) > 0$ for every $s \in \mathcal{S}$.

(2) For any $v \in \mathbb{R}^d$, let $X_0 := v^\top \phi(S_0)$ and $X_1 := v^\top \phi(S_1)$. By stationarity, $\mathbb{E}[X_0^2] = \mathbb{E}[X_1^2] = v^\top \Sigma v$. Using $X_0 X_1 \le \frac{1}{2}(X_0^2 + X_1^2)$ and $\gamma > 0$,
$$
v^\top \bar{A} v = \gamma \mathbb{E}[X_0 X_1] - \mathbb{E}[X_0^2] \le -(1-\gamma) v^\top \Sigma v \le -(1-\gamma)\lambda_0 \|v\|_2^2.
$$
Thus $\ker(\bar{A}) = \{0\}$; since $\mathbb{R}^d$ is finite-dimensional, $\bar{A}$ is bijective and $\theta_* = -\bar{A}^{-1}\bar{b}$ is unique. Evaluating at $v = \theta_*$ gives $(1-\gamma)\lambda_0 \|\theta_*\|_2^2 \le -\theta_*^\top \bar{A}\theta_* = \theta_*^\top \bar{b} \le \|\theta_*\|_2 \|\bar{b}\|_2 \le \|\theta_*\|_2 R_{\max}$, yielding $\|\theta_*\|_2 \le \frac{R_{\max}}{(1-\gamma)\lambda_0}$. $\blacksquare$

### FIFO replay procedure and shift-convention invariance

Write $Z_t := (S_t, S_{t+1})$ for $t \ge 0$, fix a deterministic $\theta_0 \in \mathbb{R}^d$, integers $B \ge 1$ and $L \ge 1$, and a constant step size $\alpha > 0$. Prefill the buffer with $B$ consecutive transitions $\{Z_0, \dots, Z_{B-1}\}$. At each step $k \ge 0$, advance the chain once and replace the oldest entry by the new transition, giving the rolling buffer
$$
\mathcal{B}_k := \{Z_{k+1}, Z_{k+2}, \dots, Z_{k+B}\}.
$$
Draw $L$ indices $I_{k, 1}, \dots, I_{k, L}$ i.i.d. uniformly from $\{1, \dots, B\}$, mutually independent across $k \ge 0$ and independent of $(S_t)_{t \ge 0}$. Setting $Z_{k, j} := Z_{k + I_{k, j}}$, perform the simultaneous unprojected update
$$
\theta_{k+1} = \theta_k + \frac{\alpha}{L} \sum_{j=1}^L \phi(S_{k + I_{k, j}})\bigl[R(Z_{k, j}) + \gamma \phi(S_{k + I_{k, j} + 1})^\top \theta_k - \phi(S_{k + I_{k, j}})^\top \theta_k\bigr].
$$

*Remark (Shift-convention invariance).* If step $k = 0$ instead samples from the prefilled buffer $\{Z_0, \dots, Z_{B-1}\}$ before the first FIFO shift (so $\mathcal{B}_k^{\mathrm{pre}} = \{Z_k, \dots, Z_{k+B-1}\}$), the iterate $\theta_k$ on trajectory $(S_t)_{t \ge 0}$ equals $\theta_k^{\mathrm{pre}}$ on the shifted trajectory $(S_{t+1})_{t \ge 0}$. Because $(S_t)_{t \ge 0}$ is stationary and the replay indices are independent of the chain, $\mathbb{E}\|\theta_k - \theta_*\|_2^2$ is identical under both conventions for every $B \ge 1, L, k$ (certified in Lean by `checkedShiftConventionInvariance`).

Define the zero-mean TD noise $\xi(z) := A(z)\theta_* + b(z)$, its maximum norm $M_\xi := \max_{z \in \mathcal{S}^2} \|\xi(z)\|_2 < \infty$, the centered error $e_k := \theta_k - \theta_*$, and the minibatch and buffer averages
$$
\hat{A}_k := \frac{1}{L}\sum_{j=1}^L A(Z_{k, j}), \qquad \hat{\xi}_k := \frac{1}{L}\sum_{j=1}^L \xi(Z_{k, j}),
$$
$$
\bar{A}_k := \frac{1}{B}\sum_{t=k+1}^{k+B} A(Z_t), \qquad \bar{\xi}_k := \frac{1}{B}\sum_{t=k+1}^{k+B} \xi(Z_t), \qquad \hat{\Sigma}_k := \frac{1}{B}\sum_{t=k+1}^{k+B} \phi(S_t)\phi(S_t)^\top.
$$
Then $e_{k+1} = e_k + \alpha(\hat{A}_k e_k + \hat{\xi}_k)$ and $\mathbb{E}[\xi(Z_t)] = \bar{A}\theta_* + \bar{b} = 0$.

---

## 2. Pathwise FIFO buffer telescoping

A single transition $z = (s, s')$ can have $v^\top A(z) v > 0$ when $\|\phi(s)\|_2 < \gamma \|\phi(s')\|_2$. Crucially, across any $B$ *consecutive* transitions in a FIFO buffer, intermediate states cancel pairwise, forcing both the empirical linear drift and the quadratic second moment to be controlled by $\hat{\Sigma}_{\mathrm{buf}}$ up to an $O(1/B)$ boundary error.

**Lemma 2 (Pathwise buffer telescoping).** *For any integer $B \ge 1$, any sequence of states $s_1, \dots, s_{B+1} \in \mathcal{S}$, and any $v \in \mathbb{R}^d$, define $\bar{A}_{\mathrm{buf}} := \frac{1}{B}\sum_{t=1}^B A(s_t, s_{t+1})$ and $\hat{\Sigma}_{\mathrm{buf}} := \frac{1}{B}\sum_{t=1}^B \phi(s_t)\phi(s_t)^\top$. Then:*
1. *(Linear drift)*
   $$
   v^\top \bar{A}_{\mathrm{buf}} v \le -(1-\gamma)\, v^\top \hat{\Sigma}_{\mathrm{buf}} v + \frac{\gamma}{2B}\|v\|_2^2.
   $$
2. *(Quadratic second moment)*
   $$
   \frac{1}{B}\sum_{t=1}^B \|A(s_t, s_{t+1}) v\|_2^2 \le 2(1+\gamma^2)\, v^\top \hat{\Sigma}_{\mathrm{buf}} v + \frac{2\gamma^2}{B}\|v\|_2^2.
   $$

*Proof.* Set $x_t := v^\top \phi(s_t)$ for $t = 1, \dots, B+1$. Since $\|\phi(s_{B+1})\|_2 \le 1$, Cauchy–Schwarz gives $x_{B+1}^2 \le \|v\|_2^2$, so $x_{B+1}^2 - x_1^2 \le \|v\|_2^2$. Also $\frac{1}{B}\sum_{t=1}^B x_t^2 = v^\top \hat{\Sigma}_{\mathrm{buf}} v$.

For (1), AM–GM ($x_t x_{t+1} \le \frac{1}{2}(x_t^2 + x_{t+1}^2)$) and $\gamma > 0$ give
$$
v^\top A(s_t, s_{t+1}) v = x_t(\gamma x_{t+1} - x_t) \le -(1-\gamma) x_t^2 + \frac{\gamma}{2}(x_{t+1}^2 - x_t^2).
$$
Averaging over $t = 1, \dots, B$ telescopes the boundary difference to $\frac{\gamma}{2B}(x_{B+1}^2 - x_1^2) \le \frac{\gamma}{2B}\|v\|_2^2$.

For (2), $A(s_t, s_{t+1}) v = (\gamma x_{t+1} - x_t)\phi(s_t)$. Since $\|\phi(s_t)\|_2 \le 1$ and $(a - b)^2 \le 2a^2 + 2b^2$,
$$
\|A(s_t, s_{t+1}) v\|_2^2 \le (\gamma x_{t+1} - x_t)^2 \le 2\gamma^2 x_{t+1}^2 + 2 x_t^2 = 2(1+\gamma^2) x_t^2 + 2\gamma^2(x_{t+1}^2 - x_t^2).
$$
Averaging over $t = 1, \dots, B$ telescopes the second term to $\frac{2\gamma^2}{B}(x_{B+1}^2 - x_1^2) \le \frac{2\gamma^2}{B}\|v\|_2^2$. $\blacksquare$

Notice that $\hat{\Sigma}_{\mathrm{buf}}$ depends **only** on the $B$ starting states $(s_1, \dots, s_B)$ and *not* on $s_{B+1}$. This single-index distinction ensures strictly zero overlap between residue-class blocks in Section 5.

---

## 3. Trajectory-conditioned variance recursion

Condition on the full Markov trajectory $\mathcal{Z} = (S_t)_{t \ge 0}$. Define $V_k := \mathbb{E}[\|e_k\|_2^2 \mid \mathcal{Z}]$ and the $\sigma(\mathcal{Z})$-measurable "good-buffer" event
$$
G_k := \left\{\forall s \in \mathcal{S},\; \frac{1}{B}\sum_{t=k+1}^{k+B} \mathbf{1}_{\{S_t = s\}} \ge \frac{1}{2}\pi(s)\right\},
$$
which depends solely on $(S_{k+1}, \dots, S_{k+B})$. Set $c_0 := \frac{(1-\gamma)\lambda_0}{4} > 0$.

**Lemma 3 (Conditional variance recursion).** *Suppose $0 < \alpha \le \min\bigl\{\frac{1-\gamma}{4(1+\gamma^2)},\, \frac{1}{2 c_0}\bigr\}$, $B \ge \frac{4}{c_0}$, and $L \ge 1$. Put $a := \frac{c_0 \alpha}{2} \in (0, \frac{1}{4}]$ and $b_{\mathrm{exp}} := \frac{3\alpha}{B} > 0$, and define*
$$
\rho_k := (1 - a)\mathbf{1}_{G_k} + (1 + b_{\mathrm{exp}})\mathbf{1}_{G_k^c},
$$
$$
u_k := \left(\frac{\alpha}{c_0} + 2\alpha^2\right)\|\bar{\xi}_k\|_2^2 + \alpha(B + 2\alpha) M_\xi^2 \mathbf{1}_{G_k^c} + \frac{2\alpha^2 M_\xi^2}{L}.
$$
*Then $V_{k+1} \le \rho_k V_k + u_k$ for every $k \ge 0$, and unrolling yields*
$$
\mathbb{E}\|e_k\|_2^2 \le \|\theta_0 - \theta_*\|_2^2\, \mathbb{E}\left[\prod_{j=0}^{k-1} \rho_j\right]
+ \sum_{m=0}^{k-1} \mathbb{E}\left[\left(\prod_{j=m+1}^{k-1} \rho_j\right) u_m\right].
$$

*Proof.* Pointwise, $\|e_k + \alpha(\hat{A}_k e_k + \hat{\xi}_k)\|_2^2 \le \|e_k\|_2^2 + 2\alpha e_k^\top \hat{A}_k e_k + 2\alpha e_k^\top \hat{\xi}_k + 2\alpha^2 \|\hat{A}_k e_k\|_2^2 + 2\alpha^2 \|\hat{\xi}_k\|_2^2$, which eliminates the shared-batch cross term $\langle \hat{A}_k e_k, \hat{\xi}_k\rangle$ unconditionally. Let $\mathcal{F}_{\mathcal{Z}, k} := \sigma(\mathcal{Z}, \{I_{m, j} : m < k\})$. Because $(I_{k, 1}, \dots, I_{k, L})$ are i.i.d. uniform on $\{1, \dots, B\}$ independent of $\mathcal{F}_{\mathcal{Z}, k}$:
- $\mathbb{E}[e_k^\top \hat{A}_k e_k \mid \mathcal{F}_{\mathcal{Z}, k}] = e_k^\top \bar{A}_k e_k$ and $\mathbb{E}[e_k^\top \hat{\xi}_k \mid \mathcal{F}_{\mathcal{Z}, k}] = e_k^\top \bar{\xi}_k$;
- by convexity of $\|\cdot\|_2^2$, $\mathbb{E}[\|\hat{A}_k e_k\|_2^2 \mid \mathcal{F}_{\mathcal{Z}, k}] \le \frac{1}{B}\sum_{t=k+1}^{k+B} \|A(Z_t) e_k\|_2^2$;
- by the exact variance identity for i.i.d. draws from a finite population,
  $$
  \mathbb{E}\bigl[\|\hat{\xi}_k\|_2^2 \mid \mathcal{F}_{\mathcal{Z}, k}\bigr]
  = \|\bar{\xi}_k\|_2^2 + \frac{1}{L}\left(\frac{1}{B}\sum_{t=k+1}^{k+B}\|\xi(Z_t)\|_2^2 - \|\bar{\xi}_k\|_2^2\right)
  \le \|\bar{\xi}_k\|_2^2 + \frac{M_\xi^2}{L}.
  $$

Applying Lemma 2 to $(S_{k+1}, \dots, S_{k+B+1})$ with $v = e_k$ and using $\alpha \le \frac{1-\gamma}{4(1+\gamma^2)} \le \frac{1}{4}$ (so $2\alpha(1-\gamma) - 4\alpha^2(1+\gamma^2) \ge \alpha(1-\gamma)$ and $\gamma + 4\alpha\gamma^2 \le 2$) gives
$$
\mathbb{E}\bigl[\|e_{k+1}\|_2^2 \mid \mathcal{F}_{\mathcal{Z}, k}\bigr]
\le \left(1 + \frac{2\alpha}{B}\right)\|e_k\|_2^2 - \alpha(1-\gamma) e_k^\top \hat{\Sigma}_k e_k + 2\alpha e_k^\top \bar{\xi}_k + 2\alpha^2 \|\bar{\xi}_k\|_2^2 + \frac{2\alpha^2 M_\xi^2}{L}.
$$
- **On $G_k$:** $\hat{\Sigma}_k \succeq \frac{1}{2}\Sigma \succeq \frac{\lambda_0}{2} I$, so $-\alpha(1-\gamma)e_k^\top \hat{\Sigma}_k e_k \le -2 c_0 \alpha \|e_k\|_2^2$. Applying Young's inequality $2 e_k^\top \bar{\xi}_k \le c_0 \|e_k\|_2^2 + c_0^{-1}\|\bar{\xi}_k\|_2^2$ and $B \ge 4/c_0$ (so $2\alpha/B \le c_0\alpha/2$) yields contraction by $1 - c_0\alpha/2 = 1 - a$.
- **On $G_k^c$:** Drop $-\alpha(1-\gamma)e_k^\top \hat{\Sigma}_k e_k \le 0$. Applying Young's inequality with weight $1/B$ gives $2 e_k^\top \bar{\xi}_k \le \frac{1}{B}\|e_k\|_2^2 + B\|\bar{\xi}_k\|_2^2$. Using $\|\bar{\xi}_k\|_2 \le M_\xi$ yields multiplier $1 + 3\alpha/B = 1 + b_{\mathrm{exp}}$ and additive term bounded by $u_k$.

Crucially, even on a bad buffer $G_k^c$, the expansion factor is only $1 + 3\alpha/B$ (not $1 + \Omega(\alpha)$). Taking $\mathbb{E}[\cdot \mid \mathcal{Z}]$ gives $V_{k+1} \le \rho_k V_k + u_k$; since $\rho_k \ge 1 - a \ge \frac{3}{4} > 0$, induction and taking total expectation finish the proof. $\blacksquare$

---

## 4. Uniform exponential concentration for finite irreducible aperiodic chains

Let $\mathbb{P}_x, \mathbb{E}_x$ denote probability and expectation started from deterministic $S_0 = x \in \mathcal{S}$.

**Lemma 4 (Doeblin mixing and uniform empirical-frequency concentration).** *There exists an integer $m_0 \ge 1$ depending only on $(\mathcal{S}, P)$ such that:*
1. $|P^{m_0}(x, s) - \pi(s)| \le \frac{1}{4}\pi(s)$ *for all $x, s \in \mathcal{S}$ (in particular $P^{m_0}(x, s) \ge \frac{3}{4}\pi(s)$).*
2. *With $c_* := \frac{3\pi_{\min}^2}{160 m_0} > 0$ and $K_1 := 2 N m_0 > 0$, for every integer $B \ge 1$,*
   $$
   p^*(B) := \max_{x \in \mathcal{S}} \mathbb{P}_x\left(\exists s \in \mathcal{S} : \frac{1}{B}\sum_{t=0}^{B-1} \mathbf{1}_{\{S_t = s\}} < \frac{1}{2}\pi(s)\right) \le K_1 e^{-c_* B}.
   $$

*Proof.*
(1) By Lemma 1(1), there exists $r \ge 1$ with $P^r(x, y) > 0$ everywhere. Set $\delta := \min_{x, y} P^r(x, y)/\pi(y) \in (0, 1]$. For any two probability vectors $\mu, \nu$ on $\mathcal{S}$, writing $R(x, y) := P^r(x, y) - \delta\pi(y) \ge 0$ (row sum $1 - \delta$) gives the Doeblin $\ell_1$ contraction
$$
\|(\mu - \nu) P^r\|_1 = \|(\mu - \nu) R\|_1 \le (1 - \delta)\|\mu - \nu\|_1.
$$
Iterating from $\mu = \delta_x, \nu = \pi$ gives $\|P^{kr}(x, \cdot) - \pi\|_1 \le 2(1-\delta)^k$. Choosing $k \ge 1$ such that $2(1-\delta)^k \le \frac{1}{4}\pi_{\min}$ and setting $m_0 := k r$ gives (1).

(2) First observe the elementary Bernoulli Hoeffding bound: for any $\mu \in (0, 1)$ and $\lambda \ge 0$, the function $\psi(\lambda) := \lambda\mu + \log(1 - \mu + \mu e^{-\lambda})$ satisfies $\psi(0) = \psi'(0) = 0$ and $\psi''(\lambda) = q(\lambda)(1 - q(\lambda)) \le \frac{1}{4}$, where $q(\lambda) = \frac{\mu e^{-\lambda}}{1 - \mu + \mu e^{-\lambda}}$, hence $\psi(\lambda) \le \frac{\lambda^2}{8}$. Consequently, if $Y \in \{0, 1\}$ has $\mathbb{P}(Y = 1 \mid \mathcal{G}) = p \ge \mu$, then
$$
\mathbb{E}\bigl[e^{\lambda(\mu - Y)} \mid \mathcal{G}\bigr] = e^{\lambda\mu}\bigl(1 - p(1 - e^{-\lambda})\bigr) \le e^{\psi(\lambda)} \le e^{\lambda^2/8}.
$$

Now consider $B \ge 5 m_0$, fix $x, s \in \mathcal{S}$, and set $\mu_s := \frac{3}{4}\pi(s) \in (0, \frac{3}{4}] \subset (0, 1)$. For each residue class $r \in \{0, \dots, m_0 - 1\}$, let $K_r := \lfloor (B - 1 - r)/m_0 \rfloor$, so the indices $t_{r, i} := r + i m_0$ for $i = 1, \dots, K_r$ lie in $\{m_0, \dots, B - 1\}$, satisfy $\sum_{r=0}^{m_0 - 1} K_r = B - m_0$, and each satisfies $K_r \ge \frac{B}{m_0} - 2 \ge \frac{3B}{5 m_0}$. Conditioning step by step on $\sigma(S_0, \dots, S_{r + (i-1)m_0})$, Part 1 ensures $\mathbb{P}_x(S_{r + i m_0} = s \mid S_0, \dots, S_{r + (i-1)m_0}) = P^{m_0}(S_{r+(i-1)m_0}, s) \ge \mu_s$. Peeling from $i = K_r$ down to $1$ with $\lambda = \frac{\pi(s)}{2}$ gives
$$
\mathbb{E}_x\left[\exp\left(\lambda \sum_{i=1}^{K_r} (\mu_s - \mathbf{1}_{\{S_{r + i m_0} = s\}})\right)\right] \le \exp\left(\frac{\lambda^2}{8} K_r\right).
$$
With $\epsilon_s := \frac{\pi(s)}{8} = \mu_s - \frac{5}{8}\pi(s)$, Markov's inequality yields
$$
\mathbb{P}_x\left(\sum_{i=1}^{K_r} \mathbf{1}_{\{S_{r + i m_0} = s\}} < \frac{5}{8}\pi(s) K_r\right)
\le \exp\left(\left(-\lambda \epsilon_s + \frac{\lambda^2}{8}\right) K_r\right)
= \exp\left(-\frac{\pi(s)^2}{32} K_r\right) \le e^{-c_* B}.
$$
If every $r \in \{0, \dots, m_0 - 1\}$ meets this threshold, then $\sum_{t=0}^{B-1} \mathbf{1}_{\{S_t = s\}} \ge \frac{5}{8}\pi(s)(B - m_0) \ge \frac{1}{2}\pi(s) B$ since $B \ge 5 m_0$. A union bound over $(s, r) \in \mathcal{S} \times \{0, \dots, m_0 - 1\}$ gives $p^*(B) \le N m_0 e^{-c_* B} \le K_1 e^{-c_* B}$.

Finally, if $1 \le B < 5 m_0$, then $c_* B \le \frac{3\pi_{\min}^2}{32} \le \frac{1}{2}$, so $e^{c_* B} \le e^{1/2} \le 2 \le K_1$ and $p^*(B) \le 1 \le K_1 e^{-c_* B}$. $\blacksquare$

---

## 5. Interleaved block product-moment bound

Define the fixed step-size threshold (depending only on $(P, \gamma, \phi)$):
$$
\alpha_0 := \min\left\{\frac{1-\gamma}{4(1+\gamma^2)},\; \frac{1}{2 c_0},\; \frac{c_*}{2(6 + 2 c_0)}\right\} > 0.
$$
For any fixed $\alpha \in (0, \alpha_0]$, with $a = \frac{c_0 \alpha}{2} \in (0, \frac{1}{4}]$, define the explicit buffer threshold
$$
B_0(\alpha) := \max\left\{1,\; \left\lceil \frac{4}{c_0}\right\rceil,\; \left\lceil \frac{2 K_1}{c_*}\right\rceil,\; \left\lceil \frac{2 K_1}{c_* a}\right\rceil\right\} \in \mathbb{Z}_{\ge 1}.
$$
Since $e^{-y} \le 1/y$ for $y > 0$, every $B \ge B_0(\alpha)$ satisfies $B \ge 4/c_0$, $K_1 e^{-c_* B/2} \le \frac{2 K_1}{c_* B} \le 1$, and $\frac{K_1 e^{-c_* B/2}}{B} \le K_1 e^{-c_* B/2} \le a$. *(Remark: Using the exponential decay directly would even permit $B_0(\alpha) = O(\log(1/\alpha))$; the explicit algebraic formula above is used verbatim in `Solution.lean`.)*

**Lemma 5 (Interleaved block stability).** *For every $\alpha \in (0, \alpha_0]$, every $B \ge B_0(\alpha)$, and all integers $m, n \ge 0$,*
$$
\mathbb{E}\left[\prod_{j=m}^{m+n-1} \rho_j^2\right] \le 2 e^{-a n}.
$$

*Proof.* By stationarity, it suffices to prove the case $m = 0$ (and $n = 0$ is immediate). Set $\beta := 2\log\bigl(\frac{1 + b_{\mathrm{exp}}}{1 - a}\bigr) > 0$ and $N_n := \sum_{j=0}^{n-1} \mathbf{1}_{G_j^c}$. Then
$$
\prod_{j=0}^{n-1} \rho_j^2 = (1 - a)^{2n} e^{\beta N_n} \le e^{-2 a n} e^{\beta N_n}.
$$
Using $\log(1 + x) \le x$ ($x \ge 0$), $-\log(1 - x) \le 2x$ ($x \in [0, \frac{1}{2}]$), $a \le \frac{1}{4}$, and $B \ge 1$,
$$
\beta \le 2 b_{\mathrm{exp}} + 4 a = \frac{6\alpha}{B} + 2 c_0 \alpha \le (6 + 2 c_0)\alpha_0 \le \frac{c_*}{2}.
$$

Partition $\{0, \dots, n-1\}$ into $B$ residue classes modulo $B$: let $I_s := \{j \in \{0, \dots, n-1\} : j \equiv s \pmod{B}\}$ and $N_n^{(s)} := \sum_{j \in I_s} \mathbf{1}_{G_j^c}$ for $s = 0, \dots, B-1$. Since $N_n = \frac{1}{B}\sum_{s=0}^{B-1} (B N_n^{(s)})$, convexity of $\exp$ (Jensen's inequality) yields
$$
\mathbb{E}\bigl[e^{\beta N_n}\bigr] \le \frac{1}{B}\sum_{s=0}^{B-1} \mathbb{E}\bigl[e^{\beta B N_n^{(s)}}\bigr].
$$
Fix $s \in \{0, \dots, B-1\}$ and write $I_s = \{s + \ell B : 0 \le \ell < c_s\}$, where $c_s \le \frac{n}{B} + 1$. Because $G_{s + \ell B}$ depends **only** on $(S_{s + \ell B + 1}, \dots, S_{s + (\ell + 1) B})$, the consecutive blocks in class $s$ have **strictly zero state overlap**: the previous block ends at time $s + \ell B$. Conditioning on $\mathcal{H}_\ell := \sigma(S_0, \dots, S_{s + \ell B})$, the Markov property and Lemma 4 give
$$
\mathbb{P}\bigl(G_{s+\ell B}^c \mid \mathcal{H}_\ell\bigr) = \sum_{y \in \mathcal{S}} P(S_{s+\ell B}, y)\, \mathbb{P}_y(\text{bad}_B) \le p^*(B),
$$
so $\mathbb{E}[e^{\beta B \mathbf{1}_{G_{s+\ell B}^c}} \mid \mathcal{H}_\ell] \le 1 + e^{\beta B} p^*(B)$. Peeling $\ell = c_s - 1, \dots, 0$ gives
$$
\mathbb{E}\bigl[e^{\beta B N_n^{(s)}}\bigr] \le \bigl(1 + e^{\beta B} p^*(B)\bigr)^{c_s} \le \bigl(1 + e^{\beta B} p^*(B)\bigr)^{\frac{n}{B} + 1}.
$$
Averaging over $s$, substituting $p^*(B) \le K_1 e^{-c_* B}$ and $\beta \le c_*/2$, we obtain $\eta := K_1 e^{-c_* B/2} \ge e^{\beta B} p^*(B)$. Because $B \ge B_0(\alpha)$ ensures $\eta \le 1$ and $\eta / B \le a$,
$$
\mathbb{E}\bigl[e^{\beta N_n}\bigr] \le (1 + \eta)(1 + \eta)^{n/B} \le 2 e^{\eta n / B} \le 2 e^{a n}.
$$
Multiplying by $e^{-2 a n}$ yields $\mathbb{E}[\prod_{j=0}^{n-1}\rho_j^2] \le 2 e^{-a n}$. $\blacksquare$

---

## 6. Fourth moment of empirical TD noise via the Poisson equation

**Lemma 6 (Poisson-equation fourth-moment bound).** *With $m_0$ from Lemma 4, define $\kappa := 4^{-1/m_0} \in (0, 1)$, $M_g := \frac{8 M_\xi}{1 - \kappa}$, $M_D := M_\xi + 2 M_g$, and $C_4 := 32 M_D^4 + 128 M_g^4$. Then for all $B \ge 1$ and $m \ge 0$,*
$$
\mathbb{E}\bigl[\|\bar{\xi}_m\|_2^4\bigr] \le \frac{C_4}{B^2}.
$$

*Proof.*
By Lemma 4(1), $P^{m_0}(x, y) \ge \frac{3}{4}\pi(y)$, so Doeblin $\ell_1$ contraction with $\delta = \frac{3}{4}$ plus non-expansiveness of $P^r$ gives, for every $t = q m_0 + r \ge 0$ ($0 \le r < m_0$),
$$
\|P^t(x, \cdot) - \pi\|_1 \le 2 \cdot 4^{-q} \le 8 \cdot 4^{-t/m_0} = 8 \kappa^t.
$$
Set $\bar{h}(s) := \sum_{s'} P(s, s')\xi(s, s')$, so $\|\bar{h}(s)\|_2 \le M_\xi$ and $\sum_s \pi(s)\bar{h}(s) = \mathbb{E}[\xi(S_0, S_1)] = 0$. Hence $\|(P^t \bar{h})(s)\|_2 = \|\sum_y (P^t(s, y) - \pi(y))\bar{h}(y)\|_2 \le 8 M_\xi \kappa^t$, so the Poisson potential $g(s) := \sum_{t=0}^\infty (P^t \bar{h})(s)$ converges absolutely, satisfies $\|g(s)\|_2 \le M_g$, and solves $g(s) - (Pg)(s) = \bar{h}(s)$.

By stationarity, $\mathbb{E}[\|\bar{\xi}_m\|_2^4] = \mathbb{E}[\|\bar{\xi}_0\|_2^4]$. Define martingale differences $D_{t+1} := \xi(S_t, S_{t+1}) + g(S_{t+1}) - g(S_t)$ and partial sums $W_n := \sum_{t=1}^n D_{t+1}$ ($W_0 = 0$). Then $\|D_{t+1}\|_2 \le M_D$, $\mathbb{E}[D_{t+1} \mid S_0, \dots, S_t] = \bar{h}(S_t) + (Pg)(S_t) - g(S_t) = 0$, and $\sum_{t=1}^B \xi(S_t, S_{t+1}) = W_B + g(S_1) - g(S_{B+1})$.

By orthogonality, $\mathbb{E}[\|W_n\|_2^2] \le n M_D^2$. Expanding $\|W_n\|_2^4 = (\|W_{n-1}\|_2^2 + 2 W_{n-1}^\top D_{n+1} + \|D_{n+1}\|_2^2)^2$, taking expectations (killing the $4\|W_{n-1}\|_2^2 W_{n-1}^\top D_{n+1}$ term), and bounding $4 W_{n-1}^\top D_{n+1} \|D_{n+1}\|_2^2 \le 2 M_D^2 \|W_{n-1}\|_2^2 + 2 M_D^4$ gives
$$
\mathbb{E}[\|W_n\|_2^4] \le \mathbb{E}[\|W_{n-1}\|_2^4] + 8 M_D^2 \mathbb{E}[\|W_{n-1}\|_2^2] + 3 M_D^4 \le \mathbb{E}[\|W_{n-1}\|_2^4] + (8(n-1) + 3) M_D^4.
$$
By induction, $\mathbb{E}[\|W_B\|_2^4] \le 4 B^2 M_D^4$. Using $\|u + v\|_2^4 \le 8(\|u\|_2^4 + \|v\|_2^4)$ and $\|g(S_1) - g(S_{B+1})\|_2 \le 2 M_g$ gives
$$
\mathbb{E}\bigl[\|\bar{\xi}_0\|_2^4\bigr] \le \frac{8}{B^4}\bigl(4 B^2 M_D^4 + 16 M_g^4\bigr) \le \frac{C_4}{B^2}. \qquad \blacksquare
$$

---

## 7. Proof of Theorem 1

Fix $\alpha \in (0, \alpha_0]$, $B \ge B_0(\alpha)$, $L \ge 1$, and $k \ge 0$. From Lemma 3:
$$
\mathbb{E}\|e_k\|_2^2 \le \|\theta_0 - \theta_*\|_2^2\, \mathbb{E}\left[\prod_{j=0}^{k-1} \rho_j\right]
+ \sum_{m=0}^{k-1} \mathbb{E}\left[\left(\prod_{j=m+1}^{k-1} \rho_j\right) u_m\right].
$$

1. **Transient term.** Cauchy–Schwarz and Lemma 5 give $\mathbb{E}[\prod_{j=0}^{k-1}\rho_j] \le \sqrt{2}\, e^{-a k / 2}$.
2. **$L^2$-norm of $u_m$.** Applying Minkowski's inequality to $u_m$, Lemma 6, Lemma 4 ($\mathbb{P}(G_m^c) \le p^*(B) \le K_1 e^{-c_* B}$), and the elementary bound $x^2 e^{-x} \le 1$ at $x = c_* B / 2$ (yielding $(B + 2\alpha_0) e^{-c_* B/2} \le \frac{4(1 + 2\alpha_0)}{c_*^2 B}$) gives
   $$
   \bigl(\mathbb{E}[u_m^2]\bigr)^{1/2} \le \alpha\left(\frac{K_B}{B} + \frac{K_L}{L}\right),
   $$
   with model-only constants $K_B := \bigl(\frac{1}{c_0} + 2\alpha_0\bigr)\sqrt{C_4} + \frac{4(1 + 2\alpha_0)M_\xi^2\sqrt{K_1}}{c_*^2}$ and $K_L := 2\alpha_0 M_\xi^2$.
3. **Accumulated noise sum with exact $\alpha$ cancellation.** Cauchy–Schwarz and Lemma 5 give
   $$
   \sum_{m=0}^{k-1} \mathbb{E}\left[\left(\prod_{j=m+1}^{k-1} \rho_j\right) u_m\right]
   \le \sqrt{2}\,\alpha\left(\frac{K_B}{B} + \frac{K_L}{L}\right)\sum_{j=0}^{k-1} e^{-a j / 2}
   \le \frac{\sqrt{2}\,\alpha}{1 - e^{-a/2}}\left(\frac{K_B}{B} + \frac{K_L}{L}\right).
   $$
   Since $a/2 \in (0, 1]$, we have $1 - e^{-a/2} \ge \frac{a}{4} = \frac{c_0 \alpha}{8}$, so $\alpha$ cancels identically and the sum is at most $\frac{8\sqrt{2}}{c_0}\bigl(\frac{K_B}{B} + \frac{K_L}{L}\bigr)$.
4. **Root-mean-square bound.** Taking square roots via $\sqrt{x + y + z} \le \sqrt{x} + \sqrt{y} + \sqrt{z}$ with
   $$
   q := e^{-a/4} = \exp\left(-\frac{(1-\gamma)\lambda_0 \alpha}{32}\right) \in (0, 1), \qquad
   C := \max\left\{2^{1/4},\; \sqrt{\frac{8\sqrt{2} K_B}{c_0}},\; \sqrt{\frac{8\sqrt{2} K_L}{c_0}}\right\} > 0, \qquad L_0 := 1
   $$
   yields
   $$
   \bigl(\mathbb{E}\|\theta_k - \theta_*\|_2^2\bigr)^{1/2}
   \le C\bigl(q^k \|\theta_0 - \theta_*\|_2 + B^{-1/2} + L^{-1/2}\bigr)
   \le C\bigl(q^k \|\theta_0 - \theta_*\|_2 + B^{-1/4} + L^{-1/4}\bigr)
   $$
   for all $B \ge B_0(\alpha)$, $L \ge 1$, and $k \ge 0$. $\blacksquare$

---

## 8. Tightness of both exponents and regime behavior (written analysis)

To test the sharpness of Theorem 1 (outside the Lean certificate), consider the admissible 2-state Markov chain $\mathcal{S} = \{0, 1\}$ with $P = \begin{pmatrix} 1 - p & p \\ p & 1 - p \end{pmatrix}$ ($p \in (0, 1/2]$), stationary law $\pi = (1/2, 1/2)$, autocorrelation $r := 1 - 2p \in [0, 1)$, discount $\gamma \in (0, 1)$, constant feature $\phi(0) = \phi(1) = 1 \in \mathbb{R}^1$ ($\|\phi\|_2 = 1$, $\Sigma = 1$), and rewards $R(0, s') = +1$, $R(1, s') = -1$. Here $\bar{A} = -(1-\gamma)$, $\theta_* = 0$, $X_t := \xi(S_t, S_{t+1}) \in \{\pm 1\}$ satisfies $\mathbb{E}[X_u X_v] = r^{|u-v|}$, and $A(z) = -(1-\gamma)$ is deterministic. For any $\alpha \in (0, 2/(1-\gamma))$, writing $\lambda := 1 - \alpha(1-\gamma) \in (-1, 1)$ and $\eta_k := \hat{\xi}_k - \bar{\xi}_k$,
$$
\theta_{k+1} = \lambda \theta_k + \alpha \bar{\xi}_k + \alpha \eta_k.
$$
Because $(\eta_k)_{k \ge 0}$ are conditionally independent and zero-mean given $\mathcal{Z}$ with $\mathbb{E}[\eta_k^2 \mid \mathcal{Z}] = (1 - \bar{\xi}_k^2)/L$, the stationary mean squared error splits **identically** with zero cross term:
$$
\lim_{k\to\infty}\mathbb{E}[\theta_k^2] = E_{\mathrm{buf}}(\alpha, B) + E_{\mathrm{batch}}(\alpha, B, L),
$$
where $c_h(B) := \mathbb{E}[\bar{\xi}_0 \bar{\xi}_h]$,
$$
E_{\mathrm{buf}}(\alpha, B) = \frac{\alpha^2}{1 - \lambda^2}\left(c_0(B) + 2\sum_{h=1}^\infty \lambda^h c_h(B)\right), \qquad
E_{\mathrm{batch}}(\alpha, B, L) = \frac{\alpha^2}{1 - \lambda^2}\cdot\frac{1 - c_0(B)}{L}.
$$

**Exact asymptotic behavior.** For every fixed lag $h \ge 0$, $B c_h(B) \to \frac{1+r}{1-r} = \frac{1-p}{p}$ monotonically from below as $B \to \infty$. By dominated convergence,
$$
B \cdot E_{\mathrm{buf}}(\alpha, B) \longrightarrow \frac{1-p}{p}\cdot\frac{\alpha^2}{1 - \lambda^2}\cdot\frac{1 + \lambda}{1 - \lambda} = \frac{1 - p}{p(1 - \gamma)^2},
$$
in which $\alpha$ cancels identically, while $E_{\mathrm{batch}}(\alpha, B, L) \to \frac{\alpha^2}{(1-\lambda^2)L} = \frac{\alpha}{(1-\gamma)(2 - \alpha(1-\gamma))L}$.

This exact identity establishes three consequences:
1. **Minimax tightness of $B^{-1/2} + L^{-1/2}$.** Since $\lim_{k\to\infty} (\mathbb{E}\|\theta_k - \theta_*\|_2^2)^{1/2} \sim \sqrt{\frac{1-p}{p(1-\gamma)^2 B} + \frac{\alpha}{(1-\gamma)(2-\alpha(1-\gamma)) L}}$, neither exponent $-1/2$ in Theorem 1 can be improved.
2. **Necessity of growing both $B$ and $L$.** Holding $B$ fixed while sending $L \to \infty$ leaves a strictly positive floor $\sqrt{E_{\mathrm{buf}}(\alpha, B)} > 0$; holding $L$ fixed while sending $B \to \infty$ leaves a strictly positive floor $\sqrt{\alpha^2/((1-\lambda^2)L)} > 0$.
3. **Crossover at $B \sim 1/(\alpha(1-\gamma))$ and necessity of $\alpha_0$.** For $B \ll 1/(\alpha(1-\gamma))$, TD's exponential filter smooths $\bar{\xi}_k$ so $E_{\mathrm{buf}} < \frac{1-p}{p(1-\gamma)^2 B}$; once $B \gg 1/(\alpha(1-\gamma))$, $\theta_k$ tracks the empirical buffer fixed point $\bar{\xi}_k/(1-\gamma)$ and the error follows the $\alpha$-independent asymptote $\sqrt{\frac{1-p}{p(1-\gamma)^2 B}}$. Conversely, if $\alpha > \alpha_0$ is chosen too large (for instance $|1 + \alpha \bar{A}| > 1$), iterates diverge exponentially regardless of how large $B$ and $L$ are made.

All results above concern stationary on-policy linear TD(0) with uniform-with-replacement FIFO replay. Off-policy TD, Q-learning, nonlinear function approximation, and non-stationary policy improvement remain distinct open problems.
