# Worked Example: Clipped Raw-Reward Ascent, Subspace Tracking, and Coverage Preservation

Consider a linear-softmax contextual bandit with prompt law $\mu$, finite response set $\mathcal{Y}$, known bounded features $\phi : \mathcal{X} \times \mathcal{Y} \to \mathbb{R}^d$ ($\|\phi(x, y)\|_2 \le B_\phi$), softmax policy $\pi_\theta(y \mid x) \propto \exp(\phi(x, y)^\top \theta)$, and unknown deterministic linear reward $r(x, y) = \phi(x, y)^\top \theta_* \in [0, 1]$ ($\|\theta_*\|_2 \le B_*$). Starting from $\pi_0 = \pi_{\theta_0}$ with base-policy response coverage
$$C_0 \ge \mathbb{E}_{x \sim \mu}\!\left[\frac{1}{\pi_0(Y^\star(x) \mid x)}\right],$$
each round $t$ samples a fresh batch $\mathcal{B}_t = \{(x_{t,i}, y_{t,i})\}_{i=1}^{m_t} \sim (\mu \otimes \pi_{\theta_t})^{\otimes m_t}$, observes $r_{t,i} = r(x_{t,i}, y_{t,i})$, and takes scalar-step subgradient ascent starting at $\theta_t$ on
$$\widehat{L}_t(\theta) := \frac{1}{m_t}\sum_{i=1}^{m_t} \min\Bigl\{w_{t,i}(\theta)\,r_{t,i},\; \mathrm{clip}_{[1-\tau_{t,-},\, 1+\tau_{t,+}]}\bigl(w_{t,i}(\theta)\bigr)\,r_{t,i}\Bigr\}, \qquad w_{t,i}(\theta) := \frac{\pi_\theta(y_{t,i} \mid x_{t,i})}{\pi_t(y_{t,i} \mid x_{t,i})}.$$

## Common Mistake

Two tempting shortcuts frequently fail when analyzing clipped fine-tuning under base-policy coverage $C_0$:

1. **Assuming ratio clipping alone prevents coverage collapse under fixed schedules.** Because $r(x, y) \ge 0$, the clipped objective simplifies identically to $\min\{w, 1 + \tau_+\} r$. If a frequent prompt $x_A$ pushes $\theta$ along a direction that decreases the optimal-response probability on a rare prompt $x_B$, a fixed step-size schedule (even with clipping) still moves $\theta$ repeatedly in $x_A$'s direction across rounds: resetting the ratio anchor $w = \pi_\theta/\pi_t$ at every round bounds *single-round* ratio change, not cumulative multi-round drift, so $\pi_t(Y^\star(x_B) \mid x_B)$ can still collapse exponentially to $0$.
2. **Naïvely appending every out-of-span feature from a freeze-test batch simultaneously.** In a multi-sample freeze-test batch of size $L_{\mathrm{test}}$, if two indices $i_1 \neq i_2$ both satisfy $\phi(x_{i_1}, y_{i_1}) \notin S_j$ and $\phi(x_{i_2}, y_{i_2}) \notin S_j$, they may still be linearly dependent (e.g., identical vectors!). Appending all such samples at once destroys linear independence of the basis rows $A$, makes the Gram matrix $A A^\top$ singular, and breaks the exact projection formula $\hat{\theta}_S = A^\top(A A^\top)^{-1} b$. Scanning the batch sequentially against the *dynamically updated* span $S$ fixes this completely.

SPMSCA overcomes coverage collapse by combining dynamic-span Gram-determinant subspace tracking with $\mathcal{F}_t$-adapted single-sample steps that descend a short-horizon proximal-mirror potential $\Phi_j(\theta) = \frac{1}{2}\|\theta - (\theta^{(j-1)} + \Delta\Lambda\,\hat{\theta}_{S_j})\|_2^2$.

## Questions

1. **Local smoothness and gradient of the raw-reward clipped objective at $w = 1$.**
   Fix $\tau_- \in (0, 1)$, $\tau_+ > 0$, $\theta_{\mathrm{ref}} \in \mathbb{R}^d$, and a finite batch $\{(x_i, y_i, r_i)\}_{i=1}^m$ with $r_i \in [0, 1]$.
   (a) Prove that $\widehat{L}(\theta)$ agrees with the unclipped objective $\frac{1}{m}\sum_{i=1}^m w_i(\theta) r_i$ on an open neighborhood of $\theta_{\mathrm{ref}}$, and compute $\nabla \widehat{L}(\theta_{\mathrm{ref}})$ explicitly.
   (b) Show that $\|\nabla \widehat{L}(\theta_{\mathrm{ref}})\|_2 \le 2 B_\phi$, and verify why $\tau_-$ never affects $\widehat{L}(\theta)$ anywhere when $r_i \ge 0$.

2. **Exact zero-oracle subspace projection via Gram determinants.**
   Suppose $d = 2$ and $\theta_* = (1/2, 1)^\top$ is unknown. Starting from $S = \{0\}$, a freeze-test batch observes three pairs:
   $$\phi_1 = (1, 0)^\top,\; r_1 = \tfrac{1}{2}; \qquad \phi_2 = (2, 0)^\top,\; r_2 = 1; \qquad \phi_3 = (0, 1)^\top,\; r_3 = 1.$$
   (a) Trace the sequential dynamic-span Gram-determinant scan (`extendBatch`) over $(\phi_1, r_1), (\phi_2, r_2), (\phi_3, r_3)$, explicitly computing $\det(A_v A_v^\top)$ at each step and confirming which pairs are appended.
   (b) Compute $\hat{\theta}_S = A^\top(A A^\top)^{-1} b$ after processing only $(\phi_1, r_1)$, and verify directly that it equals the orthogonal projection $P_{\mathrm{span}\{\phi_1\}} \theta_*$ without knowing $\theta_*$.
   (c) Explain what goes wrong if one instead tests all three vectors against the stale span $S = \{0\}$ and appends all of them at once.

3. **Fundamental softmax mirror identity and why $\mathrm{KL} \ge 0$ protects coverage.**
   Prove the identity
   $$\bigl(\phi(x, y) - \bar{\phi}_\theta(x)\bigr)^\top\bigl(\theta' + \Delta\Lambda\,v - \theta\bigr) = \Delta\Lambda\bigl(\phi(x, y)^\top v - \bar{\phi}_\theta(x)^\top v\bigr) + \mathrm{KL}\bigl(\pi_\theta(\cdot \mid x)\,\|\,\pi_{\theta'}(\cdot \mid x)\bigr) - \log\frac{\pi_\theta(y \mid x)}{\pi_{\theta'}(y \mid x)}.$$
   Now suppose $\theta = \tilde{\theta}^{(j)}$, $\theta' = \theta^{(j-1)}$, $v = \hat{\theta}_{S_j}$, $(x, y^\star)$ is optimal with $\phi(x, y^\star) \in S_j$, $\tilde{s}_j(x, y^\star; \theta) \le \nu$, and $\Delta\Lambda|\bar{\phi}_\theta(x)^\top \hat{\theta}_{S_j} - V_\theta(x)| \le \nu$. Deduce that
   $$\log\frac{\pi_\theta(y^\star \mid x)}{\pi_{\theta'}(y^\star \mid x)} \ge \Delta\Lambda\bigl(r^\star(x) - V_\theta(x)\bigr) - 2\nu \ge -2\nu,$$
   and explain why this prevents optimal-response coverage from collapsing across $M$ stages.

4. **Single-sample potential descent and reward cancellation.**
   Fix a stage target $\hat{\theta}_{\mathrm{target}}$ and quadratic potential $\Phi(\theta) = \frac{1}{2}\|\theta - \hat{\theta}_{\mathrm{target}}\|_2^2$. For a single-sample batch $(x, y, r)$ with $r \ge r_{\min} > 0$, let $\psi := \phi(x, y) - \bar{\phi}_\theta(x)$ (satisfying $\|\psi\|_2 \le 2 B_\phi'$) and $\tilde{s} := \psi^\top(\hat{\theta}_{\mathrm{target}} - \theta) > 0$.
   (a) Taking the scalar step size $\eta := \frac{\tilde{s}}{4(B_\phi')^2 r} > 0$ along the exact clipped gradient $g = r\psi$, compute $\Phi(\theta + \eta g) - \Phi(\theta)$ and prove
   $$\Phi(\theta + \eta g) - \Phi(\theta) \le -\frac{\tilde{s}^2}{8(B_\phi')^2}.$$
   (b) Explain why this step size is $\mathcal{F}_t$-adapted (depends on the current sample $(x, y, r)$) and why an $\mathcal{F}_{t-1}$-predictable scalar step size at $K_t = 1$ cannot replicate this descent direction.

5. **Information-theoretic necessity of supplying $C_0$.**
   Consider the 1-prompt, $d = 1$, $2$-action instance with $\mathcal{X} = \{x_0\}$, $\mathcal{Y} = \{0, 1\}$, $\phi(x_0, 0) = 0$, $\phi(x_0, 1) = 1$, $\theta_0 = -M$ ($M > 0$), $B_\phi = B_* = 1$, and $\varepsilon = \delta = 1/4$.
   Compare **Instance 0** ($\theta_* = 0$) and **Instance 1** ($\theta_* = 1$). Compute $Y^\star(x_0)$, $C_0$, and $J^\star - J(\pi_0)$ for both instances, and prove that no clipped-ascent algorithm ignorant of $C_0$ can achieve $N_{\mathrm{samples}} \le \operatorname{poly}(C_0, d, B_\phi, B_*, \varepsilon^{-1}, \log(1/\delta))$ with probability $\ge 1 - \delta$ on all finite-$C_0$ instances.

## Worked answers

**1.**
- *(a)* For every $i \in \{1, \dots, m\}$, $\theta \mapsto w_i(\theta) = \frac{\pi_\theta(y_i \mid x_i)}{\pi_{\theta_{\mathrm{ref}}}(y_i \mid x_i)}$ is smooth and equals $1$ at $\theta = \theta_{\mathrm{ref}}$. Since $1 - \tau_- < 1 < 1 + \tau_+$, each set $U_i := \{\theta \in \mathbb{R}^d : 1 - \tau_- < w_i(\theta) < 1 + \tau_+\}$ is an open neighborhood of $\theta_{\mathrm{ref}}$, and so is the finite intersection $U := \bigcap_{i=1}^m U_i$. On $U$, $\mathrm{clip}_{[1-\tau_-, 1+\tau_+]}(w_i(\theta)) = w_i(\theta)$ for every $i$, so $\widehat{L}(\theta) = \frac{1}{m}\sum_{i=1}^m w_i(\theta) r_i$ identically on $U$. Since $\nabla_\theta \pi_\theta(y \mid x) = \pi_\theta(y \mid x)(\phi(x, y) - \bar{\phi}_\theta(x))$ and $w_i(\theta_{\mathrm{ref}}) = 1$, evaluating at $\theta_{\mathrm{ref}}$ gives
  $$\nabla \widehat{L}(\theta_{\mathrm{ref}}) = \frac{1}{m}\sum_{i=1}^m r_i\bigl(\phi(x_i, y_i) - \bar{\phi}_{\theta_{\mathrm{ref}}}(x_i)\bigr).$$
- *(b)* Because $\|\bar{\phi}_{\theta_{\mathrm{ref}}}(x_i)\|_2 \le \sum_y \pi_{\theta_{\mathrm{ref}}}(y \mid x_i)\|\phi(x_i, y)\|_2 \le B_\phi$, the triangle inequality gives $\|\phi(x_i, y_i) - \bar{\phi}_{\theta_{\mathrm{ref}}}(x_i)\|_2 \le 2 B_\phi$, and since $r_i \in [0, 1]$, $\|\nabla \widehat{L}(\theta_{\mathrm{ref}})\|_2 \le \frac{1}{m}\sum_{i=1}^m 1 \cdot 2 B_\phi = 2 B_\phi$. Moreover, for any $w \in \mathbb{R}$ and $r \ge 0$: if $w < 1 - \tau_-$, then $\mathrm{clip}(w) = 1 - \tau_- > w$, so $\min\{w r, \mathrm{clip}(w) r\} = w r$; if $w \in [1 - \tau_-, 1 + \tau_+]$, both terms equal $w r$; if $w > 1 + \tau_+$, $\min\{w r, \mathrm{clip}(w) r\} = (1 + \tau_+) r$. Hence $\min\{w r, \mathrm{clip}(w) r\} = \min\{w, 1 + \tau_+\} r$ everywhere, completely independent of $\tau_-$.

**2.**
- *(a)* Start with $k = 0$, $S = \{0\}$.
  - Step 1 ($\phi_1 = (1, 0)^\top$): $A_{\phi_1} = \begin{pmatrix} 1 & 0 \end{pmatrix}$, $A_{\phi_1} A_{\phi_1}^\top = (1)$, $\det = 1 > 0$. Append $(\phi_1, 1/2)$; now $k = 1$, $A = \begin{pmatrix} 1 & 0 \end{pmatrix}$, $S = \mathrm{span}\{e_1\}$.
  - Step 2 ($\phi_2 = (2, 0)^\top$): $A_{\phi_2} = \begin{pmatrix} 1 & 0 \\ 2 & 0 \end{pmatrix}$, $A_{\phi_2} A_{\phi_2}^\top = \begin{pmatrix} 1 & 2 \\ 2 & 4 \end{pmatrix}$, $\det = 4 - 4 = 0$. Since $\det = 0$, $\phi_2 \in S$ and $(\phi_2, 1)$ is **skipped**.
  - Step 3 ($\phi_3 = (0, 1)^\top$): $A_{\phi_3} = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$, $A_{\phi_3} A_{\phi_3}^\top = I_2$, $\det = 1 > 0$. Append $(\phi_3, 1)$; now $k = 2 = d$, $S = \mathbb{R}^2$.
  Only $(\phi_1, 1/2)$ and $(\phi_3, 1)$ are appended, preserving linear independence.
- *(b)* After only $(\phi_1, 1/2)$, $A = \begin{pmatrix} 1 & 0 \end{pmatrix}$, $A A^\top = (1)$, $b = (1/2)$, so $\hat{\theta}_S = A^\top (A A^\top)^{-1} b = (1/2, 0)^\top$. Indeed, $P_{\mathrm{span}\{e_1\}} (1/2, 1)^\top = (1/2, 0)^\top$, computed without knowing $\theta_*$.
- *(c)* If all three vectors were tested against the stale $S = \{0\}$ and appended simultaneously, the row matrix would have $3$ rows in $\mathbb{R}^2$ (including linearly dependent rows $(1, 0)$ and $(2, 0)$), giving $\det(A A^\top) = 0$ so $(A A^\top)^{-1}$ does not exist.

**3.**
By definition of softmax, $\phi(x, y')^\top(\theta - \theta') = \log\frac{\pi_\theta(y' \mid x)}{\pi_{\theta'}(y' \mid x)} + \log\frac{Z(x; \theta)}{Z(x; \theta')}$ for every $y' \in \mathcal{Y}$. Subtracting the $\pi_\theta(\cdot \mid x)$-expectation over $y'$ cancels $\log(Z(x; \theta)/Z(x; \theta'))$, leaving
$$\bigl(\phi(x, y) - \bar{\phi}_\theta(x)\bigr)^\top(\theta - \theta') = \log\frac{\pi_\theta(y \mid x)}{\pi_{\theta'}(y \mid x)} - \mathrm{KL}\bigl(\pi_\theta(\cdot \mid x)\,\|\,\pi_{\theta'}(\cdot \mid x)\bigr).$$
Writing $\theta' + \Delta\Lambda\,v - \theta = \Delta\Lambda\,v - (\theta - \theta')$ and taking the inner product with $\phi(x, y) - \bar{\phi}_\theta(x)$ gives the exact mirror identity.

Under the stated hypotheses, $\phi(x, y^\star) \in S_j$ gives $\phi(x, y^\star)^\top \hat{\theta}_{S_j} = r(x, y^\star) = r^\star(x)$. Rearranging the mirror identity and dropping $\mathrm{KL}(\pi_\theta(\cdot \mid x)\,\|\,\pi_{\theta'}(\cdot \mid x)) \ge 0$:
$$\log\frac{\pi_\theta(y^\star \mid x)}{\pi_{\theta'}(y^\star \mid x)} \ge \Delta\Lambda\bigl(r^\star(x) - \bar{\phi}_\theta(x)^\top \hat{\theta}_{S_j}\bigr) - \tilde{s}_j(x, y^\star; \theta) \ge \Delta\Lambda\bigl(r^\star(x) - V_\theta(x)\bigr) - 2\nu \ge -2\nu,$$
since $V_\theta(x) \le r^\star(x)$. Because $\nu = \frac{\varepsilon}{40 M}$, summing $-2\nu$ (plus the tiny-step adjustment $-\nu$) over $M$ uninterrupted stages loses at most $\frac{3\varepsilon}{40}$ in log-probability (and at most $\frac{\varepsilon}{10}$ across at most $d$ interrupted stages), keeping $\pi_{\tilde{\theta}^{(j)}}(y^\star \mid x) \ge e^{-1/2}\pi_0(y^\star \mid x)$ uniformly without collapse.

**4.**
- *(a)* Since $\eta g = \frac{\tilde{s}}{4(B_\phi')^2 r}(r\psi) = \frac{\tilde{s}}{4(B_\phi')^2}\psi$ and $\|\psi\|_2 \le 2 B_\phi'$,
  $$\Phi(\theta + \eta g) - \Phi(\theta) = -(\eta g)^\top(\hat{\theta}_{\mathrm{target}} - \theta) + \frac{1}{2}\|\eta g\|_2^2 = -\frac{\tilde{s}^2}{4(B_\phi')^2} + \frac{\tilde{s}^2 \|\psi\|_2^2}{32(B_\phi')^4} \le -\frac{\tilde{s}^2}{4(B_\phi')^2} + \frac{\tilde{s}^2}{8(B_\phi')^2} = -\frac{\tilde{s}^2}{8(B_\phi')^2}.$$
- *(b)* The step size $\eta$ depends explicitly on the current round's sample $(x, y, r)$ (both through $1/r$ to cancel the raw reward factor and through the sign/magnitude of $\tilde{s} = \psi^\top(\hat{\theta}_{\mathrm{target}} - \theta)$ to select active descent vs. $\eta_{\mathrm{tiny}}$). If $\eta$ had to be $\mathcal{F}_{t-1}$-predictable (chosen before sampling $(x, y)$), then at $K_t = 1$ we would have $\mathbb{E}[\eta g \mid \mathcal{F}_{t-1}] = \eta \nabla J(\theta_t)$, which is strictly collinear with the ordinary policy gradient $\nabla J(\theta_t)$ and cannot align with $\hat{\theta}_{\mathrm{target}} - \theta_t$.

**5.**
- On **Instance 0** ($\theta_* = 0$): $r(x_0, 0) = r(x_0, 1) = 0$, so $Y^\star(x_0) = \{0, 1\}$, $\pi_0(Y^\star(x_0) \mid x_0) = 1$, $C_0 = 1$, and $J^\star - J(\pi_0) = 0$.
- On **Instance 1** ($\theta_* = 1$): $r(x_0, 0) = 0$, $r(x_0, 1) = 1$, so $Y^\star(x_0) = \{1\}$, $\pi_0(1 \mid x_0) = \frac{e^{-M}}{1 + e^{-M}} = \frac{1}{1 + e^M}$, $C_0 = 1 + e^M$, and $J^\star - J(\pi_0) = 1 - \frac{1}{1 + e^M}$.
- Suppose a clipped-ascent algorithm did not receive $C_0$ and achieved $N_{\mathrm{samples}} \le P(C_0, d, B_\phi, B_*, \varepsilon^{-1}, \log(1/\delta))$ with probability $\ge 1 - \delta = 3/4$. Let $N_0 := P(1, 1, 1, 1, 4, \log 4)$, and pick $M$ so that $N_0 e^{-M} < 0.01$ and $(1 + e^M)^{-1} < 1/4$. On Instance 0, every sample has $r = 0$, so $\widehat{L}_t \equiv 0$, $\partial \widehat{L}_t = \{0\}$, and $\theta_t \equiv \theta_0$; hence the algorithm stops within $N_0$ samples with probability $\ge 3/4$, and on the coupled event that all first $N_0$ draws yield $y = 0$ (which has probability $\ge 1 - N_0 e^{-M} > 0.99$ under both instances because $\theta_t \equiv \theta_0$ until $y = 1$ is drawn), both instances produce identical transcripts $(x_0, 0, r = 0)$. Thus on Instance 1 the algorithm stops at $\pi_0$ with probability $\ge 3/4 - 0.01 = 0.74 > \delta = 1/4$, incurring suboptimality $1 - (1 + e^M)^{-1} > 3/4 > \varepsilon = 1/4$ — contradiction.
