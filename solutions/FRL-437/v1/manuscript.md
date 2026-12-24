# Sharp Four-Regime Convergence Rates for Tabular Cross-Entropy Temporal-Difference Learning of Successor Measures

We resolve [FRL-437 v1](statement.md), establishing the exact instance-wise asymptotic order of the last-iterate mean squared probability error $R_k$ for the unmodified synchronous tabular cross-entropy temporal-difference (CETD) algorithm introduced by Thakoor et al. (2022) to learn geometric horizon models (discounted successor visitation distributions). Every finite instance falls into one of four exhaustive, mutually exclusive regimes determined solely by the transition-policy support graph: single-state triviality ($R_k \equiv 0$), strictly interior variance ($\Theta(k^{-b})$), deterministic-backup boundary damping ($\Theta(k^{-2(1-b)})$), and mixed boundary-plus-variance ($\Theta(k^{-\min(b, 2(1-b))})$) with a sharp crossover at $b = 2/3$. Whenever any target probability vanishes, the zero-entry squared error decays at the exact rate $\Theta(k^{-2(1-b)})$ for every $b \in (1/2, 1)$, both in aggregate and rowwise on every row with unreachable states.

All theorems in Sections 1–9 are formally verified in Lean 4.24.0 ([Solution.lean](Solution.lean); correspondence audit in [review/scope.md](review/scope.md)). Only the leading-constant ODE/Lyapunov remark in Section 10 lies outside the Lean certificate and is explicitly marked heuristic.

---

## 1. Setup, Notation, and Main Theorem

Fix nonempty finite state and action sets $X, A$ with $S := |X| \ge 1$, $M := |A| \ge 1$, and $N := S M$ state-action rows $\mathcal{R} := X \times A$. Fix a transition kernel $P(\cdot \mid x, a) \in \Delta(X)$, a Markov policy $\pi(\cdot \mid x) \in \Delta(A)$, a discount factor $\gamma \in (0, 1)$, deterministic finite initial logits $\phi_0 \in \mathbb{R}^{\mathcal{R} \times X}$, and power-law step sizes
$$
\alpha_k := c (k + 1)^{-b}, \qquad k \ge 0, \qquad c > 0,\quad b \in (1/2, 1).
$$
Let $\Gamma_k := \sum_{j=0}^{k-1} \alpha_j$ (so $\Gamma_0 = 0$ and $\Gamma_k = \frac{c}{1-b} k^{1-b}(1 + o(1))$ as $k \to \infty$). Define the row-to-row Markov transition matrix $Q \in \mathbb{R}^{\mathcal{R} \times \mathcal{R}}$ by $Q((x,a),(x',a')) := P(x' \mid x, a)\pi(a' \mid x')$, and view $P \in \mathbb{R}^{\mathcal{R} \times X}$ as a row-stochastic matrix. The target successor distribution matrix $\mu^* := \mu_\gamma^\pi \in \Delta(X)^{\mathcal{R}}$ is the law of $X_T$ starting from $(X_0, A_0) = r$ under $(P, \pi)$ for an independent geometric time $T \sim \mathrm{Geom}(1 - \gamma)$ on $\{1, 2, \dots\}$:
$$
\mu^* = (1 - \gamma) \sum_{t=0}^\infty \gamma^t Q^t P = (1 - \gamma)(I_{\mathcal{R}} - \gamma Q)^{-1} P,
$$
which is the unique fixed point of the Bellman operator $(T\mu)_r := (1 - \gamma) P(\cdot \mid r) + \gamma (Q\mu)_r$ (since $T$ is a $\gamma$-contraction in $\ell_\infty$). For each row $r \in \mathcal{R}$, denote its target row by $\mu_r^* := \mu^*(\cdot \mid r)$, positive support by $S_r := \{y \in X : \mu_r^*(y) > 0\}$ ($m_r := |S_r| \ge 1$), zero set by $Z_r := X \setminus S_r$ ($K_r := |Z_r| = S - m_r$), and the global positive-entry floor by
$$
p_{\min} := \min\{\mu_r^*(y) : r \in \mathcal{R},\, y \in S_r\} > 0.
$$

Let $\mathcal{F}_k := \sigma(\phi_0, \dots, \phi_k)$. At each synchronous step $k \ge 0$, set $\mu_k(\cdot \mid r) := \mathrm{softmax}(\phi_k(r))$ rowwise, draw independently across $r \in \mathcal{R}$ (conditional on $\mathcal{F}_k$) fresh samples
$$
X'_k(r) \sim P(\cdot \mid r), \qquad A'_k(r) \sim \pi(\cdot \mid X'_k(r)), \qquad Y_k(r) \sim \mu_k(\cdot \mid X'_k(r), A'_k(r)),
$$
and update the logits by
$$
\phi_{k+1}(r) = \phi_k(r) + \alpha_k \Big[(1 - \gamma) e_{X'_k(r)} + \gamma e_{Y_k(r)} - \mu_k(\cdot \mid r)\Big],
$$
where $e_z \in \mathbb{R}^X$ is the unit basis vector at $z$. Define the total, aggregate zero-entry, and rowwise zero-entry expected squared probability errors:
$$
R_k := \mathbb{E}\!\left[\sum_{r \in \mathcal{R}} \|\mu_k(\cdot \mid r) - \mu_r^*\|_2^2\right], \qquad
R_k^{(Z)} := \mathbb{E}\!\left[\sum_{r \in \mathcal{R}} \sum_{z \in Z_r} \mu_k(z \mid r)^2\right], \qquad
R_{k, r}^{(Z)} := \mathbb{E}\!\left[\sum_{z \in Z_r} \mu_k(z \mid r)^2\right].
$$

### Structural Dichotomy Predicates

For any fixed finite instance $(X, A, P, \pi, \gamma)$, define:
- **Boundary condition $(\mathrm{Z})$:** $\exists r \in \mathcal{R}, z \in X$ such that $\mu_r^*(z) = 0$.
- **Backup-variance condition $(\mathrm{V})$:** $\exists r \in \mathcal{R}$ such that the covariance matrix $\Sigma_r^* := \mathrm{Cov}_{\mu^*}((1-\gamma)e_{X'} + \gamma e_Y \mid r)$ of the sampled backup at $\mu^*$ is nonzero (equivalently, $\exists r \in \mathcal{R}, v \in \mathbb{R}^X$ with $v^\top \Sigma_r^* v \ne 0$).

### Main Theorem

*Fix any finite instance $(X, A, P, \pi, \gamma, \phi_0, c, b)$ with $\gamma \in (0, 1)$, $c > 0$, and $b \in (1/2, 1)$. No irreducibility, aperiodicity, ergodicity, or strict-positivity assumption is imposed. Writing $f_k = \Theta(g_k)$ for $0 < \liminf_{k \to \infty} f_k / g_k \le \limsup_{k \to \infty} f_k / g_k < \infty$ (with implicit constants depending only on the fixed instance), the sharp asymptotic order of $R_k$ falls into exactly four exhaustive, mutually exclusive regimes:*

1. **Regime 1 ($\neg(\mathrm{Z}) \wedge \neg(\mathrm{V})$, equivalently $|X| = 1$):**
   $$
   R_k = 0 \qquad \text{for all } k \ge 0.
   $$
2. **Regime 2 ($\neg(\mathrm{Z}) \wedge (\mathrm{V})$, i.e., $|X| \ge 2$ and $\mu_r^*(y) > 0$ for all $r, y$):**
   $$
   R_k = \Theta\big(k^{-b}\big) \qquad \text{for all } b \in (1/2, 1).
   $$
3. **Regime 3 ($(\mathrm{Z}) \wedge \neg(\mathrm{V})$):**
   $$
   R_k = \Theta\big(k^{-2(1-b)}\big) \qquad \text{for all } b \in (1/2, 1).
   $$
4. **Regime 4 ($(\mathrm{Z}) \wedge (\mathrm{V})$):**
   $$
   R_k = \Theta\!\big(k^{-\min(b,\, 2(1-b))}\big) =
   \begin{cases}
   \Theta(k^{-b}) & \text{if } b \in (1/2, 2/3),\\
   \Theta(k^{-2/3}) & \text{if } b = 2/3,\\
   \Theta(k^{-2(1-b)}) & \text{if } b \in (2/3, 1).
   \end{cases}
   $$

*Moreover, whenever $(\mathrm{Z})$ holds (Regimes 3 and 4) and for every $b \in (1/2, 1)$,*
$$
R_k^{(Z)} = \Theta\big(k^{-2(1-b)}\big), \qquad\text{and for every row } r \in \mathcal{R} \text{ with } Z_r \ne \emptyset, \quad R_{k, r}^{(Z)} = \Theta\big(k^{-2(1-b)}\big).
$$

---

## 2. Structural Classification (Lemma 1)

**Lemma 1 (Reachability, support monotonicity, and characterization of $(\mathrm{Z})$ and $(\mathrm{V})$).**
1. *For every $r \in \mathcal{R}$ and $z \in X$, $\mu_r^*(z) > 0$ if and only if $(Q^t P)(r, z) > 0$ for some $t \ge 0$ (i.e., $z$ is reachable from $r$ in $\ge 1$ steps under $(P, \pi)$). Hence $(\mathrm{Z})$ depends solely on $\mathrm{supp}(P, \pi)$ and is independent of $\gamma \in (0, 1)$. Whenever $Q(r, r') > 0$, we have $S_{r'} \subseteq S_r$ (equivalently $Z_r \subseteq Z_{r'}$) and $m_{r'} \le m_r$; and if $z \in Z_r$ then $P(z \mid r) = 0$.*
2. *For every $r \in \mathcal{R}$, $\Sigma_r^* = 0$ if and only if there exist states $x_1, x_2 \in X$ (possibly $x_1 = x_2$) such that $P(x_1 \mid r) = 1$, $P(x_2 \mid x_1, a') = 1$ for all $a' \in \mathrm{supp}(\pi(\cdot \mid x_1))$, and $P(x_2 \mid x_2, a'') = 1$ for all $a'' \in \mathrm{supp}(\pi(\cdot \mid x_2))$ (equivalently, starting from $r$ under $\pi$, $X_1 = x_1$ a.s. and $X_t = x_2$ a.s. for all $t \ge 2$). In particular, $(\mathrm{V})$ depends solely on $\mathrm{supp}(P, \pi)$ and is independent of $\gamma \in (0, 1)$.*
3. *$\neg(\mathrm{Z}) \wedge \neg(\mathrm{V})$ holds if and only if $|X| = 1$.*

*Proof.*
**(1)** In the convergent Neumann series $\mu^* = (1-\gamma)\sum_{t=0}^\infty \gamma^t Q^t P$, every coefficient $(1-\gamma)\gamma^t$ is strictly positive and every entry of $Q^t P$ is nonnegative. Hence $\mu_r^*(z) > 0 \iff \exists t \ge 0,\, (Q^t P)(r, z) > 0$, which depends only on $\mathrm{supp}(P, \pi)$. From the Bellman identity $\mu_r^*(z) = (1-\gamma)P(z \mid r) + \gamma \sum_{r''} Q(r, r'')\mu_{r''}^*(z)$ with $1-\gamma > 0$ and $\gamma > 0$, $\mu_r^*(z) = 0$ forces $P(z \mid r) = 0$ and $\mu_{r'}^*(z) = 0$ for every $r'$ with $Q(r, r') > 0$. Thus $Z_r \subseteq Z_{r'}$, $S_{r'} \subseteq S_r$, and $m_{r'} \le m_r$.

**(2)** If the deterministic one-step-to-absorbing condition holds, then $X' = x_1$ a.s. and $\mu^*(\cdot \mid x_1, a') = e_{x_2}$ for every $a' \in \mathrm{supp}(\pi(\cdot \mid x_1))$, so $(1-\gamma)e_{X'} + \gamma e_Y = (1-\gamma)e_{x_1} + \gamma e_{x_2}$ a.s. and $\Sigma_r^* = 0$.

Conversely, suppose $\Sigma_r^* = 0$, so $(1-\gamma)e_{X'} + \gamma e_Y = \mu_r^*$ almost surely under $Q(r, (X', A'))\mu^*(Y \mid X', A')$. Fix any $r' = (x', a')$ with $Q(r, r') > 0$. For every $y \in S_{r'}$, we have $e_y = \gamma^{-1}(\mu_r^* - (1-\gamma)e_{x'})$, so $S_{r'}$ must be a singleton $\{y(x')\}$ depending only on $x'$ (not $a'$), i.e., $\mu^*(\cdot \mid x', a') = e_{y(x')}$. By the Bellman equation at $(x', a')$, the convex combination $(1-\gamma)P(\cdot \mid x', a') + \gamma (Q\mu^*)(\cdot \mid x', a') = e_{y(x')}$ equals an extreme point of $\Delta(X)$, forcing $P(y(x') \mid x', a') = 1$ and $\mu^*(\cdot \mid y(x'), a'') = e_{y(x')}$ (hence $P(y(x') \mid y(x'), a'') = 1$) for every $a'' \in \mathrm{supp}(\pi(\cdot \mid y(x')))$. Thus $y(x')$ is absorbing under $\pi$.

We next show $P(\cdot \mid r)$ is a point mass. Suppose for contradiction that $P(x_1 \mid r) > 0$ and $P(x_2 \mid r) > 0$ for distinct states $x_1 \ne x_2$. Then
$$
(1 - \gamma) e_{x_1} + \gamma e_{y(x_1)} = \mu_r^* = (1 - \gamma) e_{x_2} + \gamma e_{y(x_2)}.
$$
Evaluating coordinate $x_1$ gives $\gamma \mathbf{1}_{\{y(x_2) = x_1\}} \ge 1 - \gamma > 0$, so $y(x_2) = x_1$. Symmetrically, evaluating coordinate $x_2$ gives $y(x_1) = x_2$. Because $x_1 = y(x_2)$ is absorbing under $\pi$, we must have $\mu^*(\cdot \mid x_1, a') = e_{x_1}$ for all $a' \in \mathrm{supp}(\pi(\cdot \mid x_1))$, forcing $y(x_1) = x_1$, which contradicts $y(x_1) = x_2 \ne x_1$. (Notice this eliminates even $\gamma = 1/2$ negative-correlation cancellation!) Hence $P(x_1 \mid r) = 1$ for a unique state $x_1$, and $x_2 := y(x_1)$ satisfies the claimed absorbing conditions.

**(3)** If $|X| = 1$, then $\mu_r^* = (1)$ has no zeros and backups are deterministic, giving $\neg(\mathrm{Z}) \wedge \neg(\mathrm{V})$. Conversely, if $|X| \ge 2$ and $\neg(\mathrm{Z})$, pick any $r \in \mathcal{R}$ and any $r'$ with $Q(r, r') > 0$; since $S_{r'} = X$ contains at least two distinct states, $Y \sim \mu_{r'}^*$ is non-degenerate conditional on $(X', A') = r'$, so $\Sigma_r^* \ne 0$ and $(\mathrm{V})$ holds. $\square$

In Regime 1 ($|X| = 1$), $\mu_k(\cdot \mid r) = \mu_r^* = (1)$ identically, so $R_k = 0$ for all $k \ge 0$. Henceforth we assume $|X| \ge 2$.

---

## 3. Neumann Contraction Weights and Global KL Drift (Lemmas 2–3)

Because $Q$ need not be irreducible or reversible, we construct positive row weights directly from a discounted Neumann series:
$$
w^\top := \mathbf{1}^\top (I_{\mathcal{R}} - \sqrt{\gamma}\, Q)^{-1} = \sum_{t=0}^\infty \gamma^{t/2} \mathbf{1}^\top Q^t \in \mathbb{R}_{>0}^{\mathcal{R}}, \qquad W := \sum_{r \in \mathcal{R}} w_r = \frac{N}{1 - \sqrt{\gamma}}.
$$
Clearly $w_r \ge 1$ for all $r \in \mathcal{R}$, and $w^\top Q = \gamma^{-1/2}(w^\top - \mathbf{1}^\top) \le \gamma^{-1/2} w^\top$ entrywise. Define also the support-scaled weights $\tilde{w}_r := w_r / m_r > 0$. By Lemma 1(1), whenever $Q(r, r') > 0$ we have $m_{r'} \le m_r$, so $1/m_r \le 1/m_{r'}$ and hence
$$
(\tilde{w}^\top Q)_{r'} = \sum_{r \in \mathcal{R}} \frac{w_r}{m_r} Q(r, r') \le \frac{1}{m_{r'}} \sum_{r \in \mathcal{R}} w_r Q(r, r') \le \gamma^{-1/2} \tilde{w}_{r'}.
$$

**Lemma 2 (Weighted Cauchy–Schwarz contraction).** *For any weight vector $\omega \in \mathbb{R}_{>0}^{\mathcal{R}}$ satisfying $\omega^\top Q \le \gamma^{-1/2} \omega^\top$ entrywise (in particular $\omega = w$ or $\omega = \tilde{w}$) and any vectors $\{u_r\}_{r \in \mathcal{R}} \subset \mathbb{R}^d$,*
$$
\sum_{r, r' \in \mathcal{R}} \omega_r Q(r, r') u_r^\top u_{r'} \le \gamma^{-1/4} \sum_{r \in \mathcal{R}} \omega_r \|u_r\|_2^2.
$$

*Proof.* By Cauchy–Schwarz and AM–GM, $u_r^\top u_{r'} \le \frac{1}{2}(\gamma^{-1/4}\|u_r\|_2^2 + \gamma^{1/4}\|u_{r'}\|_2^2)$. Multiplying by $\omega_r Q(r, r')$ and summing over $r, r'$, using $\sum_{r'} Q(r, r') = 1$ and $\sum_r \omega_r Q(r, r') \le \gamma^{-1/2}\omega_{r'}$, yields the bound. $\square$

Define the global weighted KL Lyapunov function
$$
\mathcal{L}(\phi) := \sum_{r \in \mathcal{R}} w_r D(\mu_r^* \| \mu_r), \qquad D(\mu_r^* \| \mu_r) := \sum_{y \in S_r} \mu_r^*(y) \log\frac{\mu_r^*(y)}{\mu_r(y)} \ge 0,
$$
where $\mu_r = \mathrm{softmax}(\phi(r))$. As a function of $\phi(r) \in \mathbb{R}^X$, $D(\mu_r^* \| \mathrm{softmax}(\phi(r)))$ is smooth and convex even when $Z_r \ne \emptyset$, with gradient $\mu_r - \mu_r^*$ and Hessian $H(\mu_r) = \mathrm{diag}(\mu_r) - \mu_r \mu_r^\top \preceq I_X$ everywhere (since $v^\top H(\mu_r) v = \mathrm{Var}_{\mu_r}(v) \le \sum_y \mu_r(y) v_y^2 \le \|v\|_2^2$).

**Lemma 3 (Global one-step KL drift inequality).** *With $\Delta \phi_k(r) := \phi_{k+1}(r) - \phi_k(r)$ and martingale difference*
$$
\xi_{k+1} := \alpha_k \sum_{r \in \mathcal{R}} w_r (\mu_{k, r} - \mu_r^*)^\top \big[(1 - \gamma)e_{X'_k(r)} + \gamma e_{Y_k(r)} - (T\mu_k)_r\big],
$$
*we have $\mathbb{E}[\xi_{k+1} \mid \mathcal{F}_k] = 0$, $|\xi_{k+1}| \le 2 W \alpha_k$ a.s., and for every $k \ge 0$,*
$$
\mathcal{L}(\phi_{k+1}) - \mathcal{L}(\phi_k) \le -\alpha_k (1 - \gamma^{3/4}) \sum_{r \in \mathcal{R}} w_r \|\mu_{k, r} - \mu_r^*\|_2^2 + W \alpha_k^2 + \xi_{k+1}.
$$
*In particular, with $A_2 := \sum_{j=0}^\infty \alpha_j^2 < \infty$ and $C_{\mathcal{L}} := \mathcal{L}(\phi_0) + W A_2$, $\mathbb{E}[\mathcal{L}(\phi_k)] \le C_{\mathcal{L}}$ for all $k \ge 0$.*

*Proof.* By $1$-smoothness of $D(\mu_r^* \| \mathrm{softmax}(\cdot))$,
$$
D(\mu_r^* \| \mu_{k+1, r}) - D(\mu_r^* \| \mu_{k, r}) \le (\mu_{k, r} - \mu_r^*)^\top \Delta \phi_k(r) + \frac{1}{2} \|\Delta \phi_k(r)\|_2^2.
$$
Since both $(1-\gamma)e_{X'} + \gamma e_Y$ and $\mu_{k, r}$ belong to $\Delta(X)$, $\|\Delta \phi_k(r)\|_2^2 \le 2\alpha_k^2$ a.s. Writing $\Delta \phi_k(r) = \alpha_k[\gamma(Q(\mu_k - \mu^*))_r - (\mu_{k, r} - \mu_r^*)] + \alpha_k[(1-\gamma)e_{X'_k(r)} + \gamma e_{Y_k(r)} - (T\mu_k)_r]$, multiplying by $w_r$, summing over $r$, and applying Lemma 2 to $u_r = \mu_{k, r} - \mu_r^*$ gives the one-step inequality. Cauchy–Schwarz gives $|\xi_{k+1}| \le \alpha_k \sum_r w_r \sqrt{2}\cdot\sqrt{2} = 2 W \alpha_k$, and $\mathbb{E}[\xi_{k+1} \mid \mathcal{F}_k] = 0$ follows from $\mathbb{E}[(1-\gamma)e_{X'_k(r)} + \gamma e_{Y_k(r)} \mid \mathcal{F}_k] = (T\mu_k)_r$. Taking expectations and summing yields $\mathbb{E}[\mathcal{L}(\phi_k)] \le C_{\mathcal{L}}$. $\square$

---

## 4. Shifted Zero-Entry Logits and Universal Boundary Lower Bound (Lemma 4 & Proposition 1)

For each row $r \in \mathcal{R}$ and step $k \ge 0$, define the zero-entry mass, the positive-support geometric mean, and (when $Z_r \ne \emptyset$) the shifted zero-entry logits:
$$
\epsilon_k(r) := \sum_{z \in Z_r} \mu_k(z \mid r), \qquad
G_r(\mu_k) := \left(\prod_{j \in S_r} \mu_k(j \mid r)\right)^{1/m_r}, \qquad
\ell_k(r, z) := \phi_k(r, z) - \frac{1}{m_r} \sum_{j \in S_r} \phi_k(r, j) \quad (z \in Z_r).
$$
Notice that $G_r(\mu_k)$ equals $(1 - \epsilon_k(r))(\prod_{j \in S_r} \tilde{\mu}_k(j \mid r))^{1/m_r}$ where $\tilde{\mu}_k(j \mid r) := \mu_k(j \mid r)/(1 - \epsilon_k(r))$ for $j \in S_r$, and converges to $G_r^* := (\prod_{j \in S_r} \mu_r^*(j))^{1/m_r} > 0$ as $\mu_k \to \mu^*$.

**Lemma 4 (Exact pathwise cancellation of positive-support noise in $\ell_k$).** *For every $r \in \mathcal{R}$ with $Z_r \ne \emptyset$, every $z \in Z_r$, and every $k \ge 0$, almost surely:*
1. $\mu_k(z \mid r) = G_r(\mu_k) \, e^{\ell_k(r, z)}$.
2. $\Delta \ell_k(r, z) := \ell_{k+1}(r, z) - \ell_k(r, z) = \alpha_k \Big[\big(\gamma \mathbf{1}_{\{Y_k(r) = z\}} - \mu_k(z \mid r)\big) + \frac{1}{m_r} \sum_{w \in Z_r} \big(\gamma \mathbf{1}_{\{Y_k(r) = w\}} - \mu_k(w \mid r)\big)\Big]$.

*Proof.*
**(1)** Writing $Z := \sum_{y \in X} e^{\phi_k(r, y)}$, we have $\prod_{j \in S_r} \mu_k(j \mid r) = \exp(\sum_{j \in S_r} \phi_k(r, j)) / Z^{m_r}$, so taking the $m_r$-th root gives $G_r(\mu_k) = \exp(\frac{1}{m_r}\sum_{j \in S_r}\phi_k(r, j)) / Z$. Multiplying by $e^{\ell_k(r, z)}$ cancels the average and returns $e^{\phi_k(r, z)}/Z = \mu_k(z \mid r)$.

**(2)** By Lemma 1(1), $P(Z_r \mid r) = 0$, so $X'_k(r) \in S_r$ almost surely. Hence for $z \in Z_r$, $\Delta \phi_k(r, z) = \alpha_k[\gamma \mathbf{1}_{\{Y_k(r) = z\}} - \mu_k(z \mid r)]$ a.s., while summing $\Delta \phi_k(r, j)$ over $j \in S_r$ gives
$$
\sum_{j \in S_r} \Delta \phi_k(r, j)
= \alpha_k\Big[(1-\gamma)\cdot 1 + \gamma\Big(1 - \sum_{w \in Z_r}\mathbf{1}_{\{Y_k(r)=w\}}\Big) - (1 - \epsilon_k(r))\Big]
= -\alpha_k \sum_{w \in Z_r} \big(\gamma \mathbf{1}_{\{Y_k(r) = w\}} - \mu_k(w \mid r)\big).
$$
Subtracting $\frac{1}{m_r}$ times this sum from $\Delta \phi_k(r, z)$ yields (2). Remarkably, **every** random fluctuation of $(X'_k(r), Y_k(r))$ within $S_r$ cancels identically pathwise! $\square$

**Proposition 1 (Universal non-asymptotic boundary lower bound).** *For every row $r \in \mathcal{R}$ with $Z_r \ne \emptyset$, there exists $c_{\mathrm{lb}}(r) > 0$ (depending only on the fixed instance) such that for every $k \ge 0$,*
$$
R_{k, r}^{(Z)} = \mathbb{E}\!\left[\sum_{z \in Z_r} \mu_k(z \mid r)^2\right] \ge \frac{1}{K_r} \mathbb{E}\big[\epsilon_k(r)^2\big] \ge \frac{c_{\mathrm{lb}}(r)}{(1 + \Gamma_k)^2}.
$$
*In particular, whenever $(\mathrm{Z})$ holds, $R_k \ge R_k^{(Z)} \ge R_{k, r}^{(Z)} = \Omega(k^{-2(1-b)})$ for every $b \in (1/2, 1)$.*

*Proof.* Fix $r$ with $Z_r \ne \emptyset$, and define $L_k(r) := \log\big(\sum_{z \in Z_r} e^{\ell_k(r, z)}\big)$. By Lemma 4(1), $\epsilon_k(r) = G_r(\mu_k) e^{L_k(r)}$. By AM–GM, $G_r(\mu_k) \le \frac{1}{m_r}\sum_{j \in S_r} \mu_k(j \mid r) \le \frac{1}{m_r}$, so $e^{-L_k(r)} \epsilon_k(r) = G_r(\mu_k) \le \frac{1}{m_r}$.

By convexity of $\log \sum_{z \in Z_r} e^{x_z}$ and $\Delta \ell_k(r, z) \ge -\alpha_k(\mu_k(z \mid r) + \frac{1}{m_r}\epsilon_k(r))$ a.s. (from Lemma 4(2) dropping nonnegative indicator terms),
$$
L_{k+1}(r) - L_k(r)
\ge \sum_{z \in Z_r} \frac{\mu_k(z \mid r)}{\epsilon_k(r)} \Delta \ell_k(r, z)
\ge -\alpha_k \left(\sum_{z \in Z_r} \frac{\mu_k(z \mid r)^2}{\epsilon_k(r)} + \frac{1}{m_r}\epsilon_k(r)\right)
\ge -\alpha_k\left(1 + \frac{1}{m_r}\right)\epsilon_k(r) \ge -2 \alpha_k \epsilon_k(r) \quad \text{a.s.}
$$
Put $u := -(L_{k+1}(r) - L_k(r))$ and $v := 2\alpha_k \epsilon_k(r) \in [0, 2c]$, so $u \le v$ a.s. By monotonicity of $x \mapsto e^x - 1$ and the mean value theorem on $[0, v] \subseteq [0, 2c]$, we obtain $e^u - 1 \le e^v - 1 \le e^{2c} v = 2 e^{2c} \alpha_k \epsilon_k(r)$ a.s. (valid for all signs of $u$, including $u < 0$ when $Y_k(r) \in Z_r$). Setting $U_k := e^{-L_k(r)}$ and using $U_k \epsilon_k(r) \le 1/m_r$ yields
$$
U_{k+1} - U_k = U_k (e^u - 1) \le 2 e^{2c} \alpha_k U_k \epsilon_k(r) \le \frac{2 e^{2c}}{m_r} \alpha_k \quad \text{a.s.}
$$
Summing from $0$ to $k - 1$ gives the **deterministic pathwise upper bound**
$$
e^{-L_k(r)} \le e^{-L_0(r)} + \frac{2 e^{2c}}{m_r} \Gamma_k \quad \text{a.s.}
$$

Meanwhile, by Lemma 3 and Markov's inequality, the event $E_k^{\mathrm{M}} := \{\mathcal{L}(\phi_k) \le 2 C_{\mathcal{L}}\}$ has $\mathbb{P}(E_k^{\mathrm{M}}) \ge 1/2$. On $E_k^{\mathrm{M}}$, $w_r \ge 1$ gives $D(\mu_r^* \| \mu_{k, r}) \le 2 C_{\mathcal{L}}$, whence
$$
2 C_{\mathcal{L}} \ge \sum_{j \in S_r} \mu_r^*(j)\log\mu_r^*(j) + \sum_{j \in S_r} \mu_r^*(j)\log\frac{1}{\mu_k(j \mid r)}
\ge -\log S + p_{\min} \sum_{j \in S_r} \log\frac{1}{\mu_k(j \mid r)},
$$
so $G_r(\mu_k) \ge \exp\!\big(-\frac{2 C_{\mathcal{L}} + \log S}{m_r p_{\min}}\big) =: g_0 > 0$ on $E_k^{\mathrm{M}}$. Therefore on $E_k^{\mathrm{M}}$,
$$
\epsilon_k(r) = G_r(\mu_k) e^{L_k(r)} \ge \frac{g_0}{e^{-L_0(r)} + \frac{2 e^{2c}}{m_r}\Gamma_k} \ge \frac{g_0}{D_0 (1 + \Gamma_k)}, \qquad D_0 := \max\!\left(e^{-L_0(r)},\, \frac{2 e^{2c}}{m_r}\right).
$$
Applying Cauchy–Schwarz $\sum_{z \in Z_r} \mu_k(z \mid r)^2 \ge \frac{1}{K_r}\epsilon_k(r)^2$ and integrating over $E_k^{\mathrm{M}}$ yields the bound with $c_{\mathrm{lb}}(r) := g_0^2 / (2 K_r D_0^2) > 0$. $\square$

---

## 5. Super-Polynomial High-Probability Localization (Proposition 2)

To linearize the positive-support dynamics and control the zero-entry cubic drift without incurring a slow polynomial localization remainder, we prove super-polynomial concentration of $\mu_j$ around $\mu^*$ uniformly across the block $[\lfloor k/4 \rfloor, k]$.

**Proposition 2 (High-probability localization).** *For every $\delta > 0$, there exist constants $k_0(\delta) \ge 16$ and $c_1, c_2 > 0$ (depending only on the fixed instance and $\delta$) such that for every $k \ge k_0(\delta)$, setting $k_2 := \lfloor k/4 \rfloor$,*
$$
\mathbb{P}\!\left(\max_{k_2 \le j \le k} \max_{r \in \mathcal{R}} \|\mu_j(\cdot \mid r) - \mu_r^*\|_1 > \delta\right)
\le \exp\!\big(-c_1 (\log k)^2\big) + 2 \exp\!\big(-c_2 k^{2b-1}\big) = o(k^{-p}) \qquad \forall p > 0.
$$

*Proof.* Set $\varepsilon := \delta^2 / 2$. Since $w_r \ge 1$, Pinsker's inequality gives $\max_r \|\mu_{j, r} - \mu_r^*\|_1 \le \sqrt{2 \mathcal{L}(\phi_j)}$, so it suffices to bound $\mathbb{P}(\max_{k_2 \le j \le k} \mathcal{L}(\phi_j) > \varepsilon)$.

Let $M_n := \sum_{j=0}^{n-1} \xi_{j+1}$ be the martingale from Lemma 3 (with $|\xi_{j+1}| \le 2 W \alpha_j$). By Hoeffding's lemma, $\mathbb{E}[\exp(\theta \xi_{j+1}) \mid \mathcal{F}_j] \le \exp(2\theta^2 W^2 \alpha_j^2)$, so optional stopping of the nonnegative supermartingale $\exp(\theta(M_n - M_m) - 2\theta^2 W^2 \sum_{j=m}^{n-1} \alpha_j^2)$ at $\sigma := \inf\{n \in [m, K] : M_n - M_m \ge \lambda\} \wedge K$ and optimization over $\theta > 0$ yields the maximal Azuma–Hoeffding inequality
$$
\mathbb{P}\!\left(\max_{m \le n \le K} (M_n - M_m) \ge \lambda\right) \le \exp\!\left(-\frac{\lambda^2}{8 W^2 \sum_{j=m}^{K-1} \alpha_j^2}\right) \qquad \forall \lambda > 0.
$$

Put $k_1 := \lfloor k/8 \rfloor$, $\eta := \frac{1-b}{4} > 0$, $L_{\max}(k) := C_{\mathcal{L}} + \eta p_{\min} \log k$, and $A_2(k_1) := \sum_{j=k_1}^\infty \alpha_j^2 \le \frac{c^2}{2b-1} k_1^{1-2b}$. Define the good event
$$
G_k := \left\{\max_{0 \le n \le k} M_n < \eta p_{\min} \log k\right\} \cap \left\{\max_{k_1 \le n \le k} |M_n - M_{k_1}| < \frac{\varepsilon}{8}\right\}.
$$
By the maximal Azuma–Hoeffding bound applied to $M_n$ on $[0, k]$ and to $\pm(M_n - M_{k_1})$ on $[k_1, k]$,
$$
\mathbb{P}(G_k^c) \le \exp\!\big(-c_1 (\log k)^2\big) + 2 \exp\!\big(-c_2 k^{2b-1}\big)
$$
for explicit instance-dependent constants $c_1, c_2 > 0$. On $G_k$, Lemma 3 implies $\mathcal{L}(\phi_n) \le L_{\max}(k)$ for all $0 \le n \le k$, and $|M_n - M_m| < \varepsilon/4$ for all $k_1 \le m \le n \le k$.

Whenever $\mathcal{L}(\phi) \le L_{\max}(k)$, for every $r \in \mathcal{R}$ and $j \in S_r$ we have $p_{\min}\log(1/\mu_r(j)) \le D(\mu_r^* \| \mu_r) + \log S \le L_{\max}(k) + \log S$, whence $\mu_r(j) \ge c_\rho k^{-\eta}$ with $c_\rho := \exp(-(C_{\mathcal{L}} + \log S)/p_{\min})$. Using the elementary bound $\log(u/v) \le (u-v)/v \le |u-v|/v$ (crucially avoiding a broken $\chi^2$ expansion on $S_r$, where $\sum_{j \in S_r}(\mu_r^*(j) - \mu_r(j)) = \epsilon(r) > 0$) and Cauchy–Schwarz twice gives
$$
D(\mu_r^* \| \mu_r) = \sum_{j \in S_r} \mu_r^*(j)\log\frac{\mu_r^*(j)}{\mu_r(j)}
\le \frac{1}{c_\rho k^{-\eta}} \sum_{j \in S_r} |\mu_r^*(j) - \mu_r(j)|
\le \frac{\sqrt{S}}{c_\rho k^{-\eta}} \|\mu_r - \mu_r^*\|_2,
$$
and therefore
$$
\sum_{r \in \mathcal{R}} w_r \|\mu_r - \mu_r^*\|_2^2 \ge \frac{c_\rho^2 k^{-2\eta}}{S W} \mathcal{L}(\phi)^2 \qquad \text{whenever } \mathcal{L}(\phi) \le L_{\max}(k).
$$

Now choose $k$ large enough that $W A_2(k_1) < \varepsilon/4$. If on $G_k$ we had $\mathcal{L}(\phi_j) \ge \varepsilon/2$ for all $j \in \{k_1, \dots, k_2 - 1\}$, telescoping Lemma 3 from $k_1$ to $k_2$ would yield
$$
0 \le \mathcal{L}(\phi_{k_2}) \le L_{\max}(k) - (1 - \gamma^{3/4}) \frac{c_\rho^2 k^{-2\eta}}{S W} \frac{\varepsilon^2}{4} \sum_{j=k_1}^{k_2 - 1} \alpha_j + \frac{\varepsilon}{2}.
$$
Since $\sum_{j=k_1}^{k_2-1} \alpha_j \ge \frac{c}{16} k^{1-b}$ (for $k \ge 16$) and $1 - b - 2\eta = \frac{1-b}{2} > 0$, the negative drift is $-\Omega(\varepsilon^2 k^{(1-b)/2})$, strictly beating $L_{\max}(k) + \varepsilon/2 = O(\log k)$ for all $k \ge k_0(\delta)$—a contradiction. Thus on $G_k$ there exists $\tau_0 \in \{k_1, \dots, k_2 - 1\}$ with $\mathcal{L}(\phi_{\tau_0}) < \varepsilon/2$. Dropping the nonpositive drift in Lemma 3 from $\tau_0$ to any $j \in \{k_2, \dots, k\}$ gives $\mathcal{L}(\phi_j) < \frac{\varepsilon}{2} + \frac{\varepsilon}{4} + \frac{\varepsilon}{4} = \varepsilon$. Hence $\{\max_{k_2 \le j \le k} \mathcal{L}(\phi_j) \ge \varepsilon\} \subseteq G_k^c$. $\square$

---

## 6. Sharp Upper Bound on All Zero Entries via Cubic Drift (Proposition 3)

**Proposition 3 (Zero-entry upper bound).** *For every fixed finite instance and every $b \in (1/2, 1)$,*
$$
\mathbb{E}\!\left[\sum_{r \in \mathcal{R}} \epsilon_k(r)^2\right] = O\big(k^{-2(1-b)}\big) \mathbf{1}_{(\mathrm{Z})}, \qquad
\mathbb{E}\!\left[\sum_{r \in \mathcal{R}} \epsilon_k(r)\right] = O\big(k^{-(1-b)}\big) \mathbf{1}_{(\mathrm{Z})}.
$$

*Proof.* If $\neg(\mathrm{Z})$, $\epsilon_k(r) \equiv 0$. Assume $(\mathrm{Z})$ holds, and define the pure-boundary Lyapunov potential
$$
\mathcal{B}(\phi) := \sum_{r : Z_r \ne \emptyset} w_r G_r^* \sum_{z \in Z_r} e^{\ell(r, z)} =: \sum_{r \in \mathcal{R}} w_r V_r(\phi),
$$
where $v_{r, z}(\phi) := G_r^* e^{\ell(r, z)}$ for $z \in Z_r$ (and $0$ for $z \in S_r$), and $V_r(\phi) := \sum_{z \in Z_r} v_{r, z}(\phi)$.

Set $\kappa := \frac{1 - \gamma^{3/4}}{4} \in (0, 1/4)$. Choose $\delta_1 := \kappa p_{\min} > 0$, so that $\max_r \|\mu_r - \mu_r^*\|_1 \le \delta_1$ implies $G_r(\mu) / G_r^* \in [1 - \kappa, 1 + \kappa]$ for all $r \in \mathcal{R}$ (since for $j \in S_r$, $|\mu_r(j)/\mu_r^*(j) - 1| \le \delta_1 / p_{\min} = \kappa$). Fix $k$ large, set $k_2 := \lfloor k/4 \rfloor$, and define the stopping time $\tau := \inf\{j \ge k_2 : \max_r \|\mu_{j, r} - \mu_r^*\|_1 > \delta_1\}$. By Proposition 2, $\mathbb{P}(\tau \le k) = o(k^{-p})$ for all $p > 0$. On $\{j < \tau\}$, $\mu_j(z \mid r) \in [(1-\kappa)v_{r, z}(\phi_j), (1+\kappa)v_{r, z}(\phi_j)]$ and $\epsilon_j(r) \in [(1-\kappa)V_r(\phi_j), (1+\kappa)V_r(\phi_j)]$.

Abbreviate $\delta_{j, r, z} := \Delta \ell_j(r, z)$. By Lemma 4(2), $|\delta_{j, r, z}| \le 2\alpha_j(\mathbf{1}_{\{Y_j(r) \in Z_r\}} + \epsilon_j(r)) \le 4\alpha_j \le 4c$ pathwise. Expanding $e^u - 1 \le u + \frac{e^{4c}}{2} u^2$ for $|u| \le 4c$ and taking conditional expectation given $\mathcal{F}_j$ on $\{j < \tau\}$:

1. **First-order drift.** Using Lemma 4(2),
   $$
   \mathbb{E}[\delta_{j, r, z} \mid \mathcal{F}_j] = -\alpha_j\left[\big(\mu_j(z \mid r) - \gamma(Q\mu_j)(z \mid r)\big) + \frac{1}{m_r}\sum_{w \in Z_r}\big(\mu_j(w \mid r) - \gamma(Q\mu_j)(w \mid r)\big)\right].
   $$
   Multiplying by $w_r v_{r, z}$ and summing over $r$ and $z \in Z_r$ produces two terms. In the first term, Lemma 1(1) ($Q(r, r') > 0,\, z \in Z_r \implies z \in Z_{r'}$) and Lemma 2 (with $\omega = w$) yield
   $$
   \sum_r w_r \sum_{z \in Z_r} v_{r, z}\big(\mu_j(z \mid r) - \gamma(Q\mu_j)(z \mid r)\big)
   \ge \big((1-\kappa) - \gamma^{3/4}(1+\kappa)\big)\sum_r w_r \sum_{z \in Z_r} v_{r, z}^2
   \ge \frac{1-\gamma^{3/4}}{2}\sum_r w_r \sum_{z \in Z_r} v_{r, z}^2.
   $$
   In the second term, $Z_r \subseteq Z_{r'}$ whenever $Q(r, r') > 0$ gives $\sum_{w \in Z_r} \mu_j(w \mid r') \le \epsilon_j(r') \le (1+\kappa)V_{r'}$, so Lemma 2 with the support-monotone weights $\omega = \tilde{w}$ ($\tilde{w}_r = w_r / m_r$) ensures that the second term is nonnegative.

2. **Second-order drift.** Using $\delta_{j, r, z}^2 \le 8\alpha_j^2(\mathbf{1}_{\{Y_j(r) \in Z_r\}} + \epsilon_j(r)^2)$, $\mathbb{E}[\mathbf{1}_{\{Y_j(r) \in Z_r\}} \mid \mathcal{F}_j] \le (Q\epsilon_j)(r) \le 2(QV)_r$, $\epsilon_j(r)^2 \le \epsilon_j(r) \le 2 V_r$, Lemma 2, and $V_r^2 \le S \sum_{z \in Z_r} v_{r, z}^2$, the second-order term is bounded by $8 e^{4c}(\gamma^{-1/4} + 1) S \alpha_j^2 \sum_r w_r \sum_{z \in Z_r} v_{r, z}^2$.

Hence for all $j \ge j_1$ (where $8 e^{4c}(\gamma^{-1/4}+1) S \alpha_{j_1} \le \frac{1-\gamma^{3/4}}{4}$), on $\{j < \tau\}$,
$$
\mathbb{E}[\mathcal{B}(\phi_{j+1}) - \mathcal{B}(\phi_j) \mid \mathcal{F}_j]
\le -\frac{1-\gamma^{3/4}}{4}\alpha_j \sum_r w_r \sum_{z \in Z_r} v_{r, z}^2
\le -c_3 \alpha_j \mathcal{B}(\phi_j)^2, \qquad c_3 := \frac{1-\gamma^{3/4}}{4 S W} > 0.
$$

3. **Cubic drift of $\mathcal{B}(\phi_j)^2$.** Using $|e^u - 1| \le e^{4c}|u|$ for $|u| \le 4c$, squaring via $(\sum_r a_r)^2 \le N \sum_r a_r^2$, and using $(Q\epsilon_j)(r) \le 2\mathcal{B}(\phi_j)$, $\epsilon_j(r)^2 \le 2\mathcal{B}(\phi_j)$, and $\sum_r w_r^2 V_r^2 \le \mathcal{B}(\phi_j)^2$, we obtain $\mathbb{E}[(\mathcal{B}(\phi_{j+1}) - \mathcal{B}(\phi_j))^2 \mid \mathcal{F}_j] \le 32 N e^{8c} \alpha_j^2 \mathcal{B}(\phi_j)^3$. Combining with $\mathcal{B}(\phi_{j+1})^2 - \mathcal{B}(\phi_j)^2 = 2\mathcal{B}(\phi_j)(\mathcal{B}(\phi_{j+1}) - \mathcal{B}(\phi_j)) + (\mathcal{B}(\phi_{j+1}) - \mathcal{B}(\phi_j))^2$ yields, for all $j \ge j_2 \ge j_1$ (where $32 N e^{8c} \alpha_{j_2} \le c_3$), on $\{j < \tau\}$:
$$
\mathbb{E}\big[\mathcal{B}(\phi_{j+1})^2 \mid \mathcal{F}_j\big] \le \mathcal{B}(\phi_j)^2 - c_3 \alpha_j \mathcal{B}(\phi_j)^3.
$$

Now set $X_j := \mathcal{B}(\phi_j)\mathbf{1}_{\{j < \tau\}} \ge 0$ and $y_j := \mathbb{E}[X_j^2]$ for $j \in [k_2, k]$. Since $\{j+1 < \tau\} \subseteq \{j < \tau\} \in \mathcal{F}_j$, taking expectations and applying Jensen's inequality $\mathbb{E}[X_j^3] \ge y_j^{3/2}$ gives
$$
y_{j+1} \le y_j - c_3 \alpha_j y_j^{3/2} = y_j (1 - c_3 \alpha_j y_j^{1/2}), \qquad k_2 \le j \le k - 1.
$$
If $y_k = 0$ the bound is trivial; otherwise $y_j > 0$ and $u_j := c_3 \alpha_j y_j^{1/2} \in [0, 1)$, so $(1 - u_j)^{-1/2} \ge 1 + \frac{1}{2} u_j$ yields $y_{j+1}^{-1/2} \ge y_j^{-1/2} + \frac{c_3}{2}\alpha_j$. Summing over $j \in [k_2, k-1]$ gives $y_k^{-1/2} \ge \frac{c_3}{2}(\Gamma_k - \Gamma_{k_2}) \ge \frac{3 c c_3}{8} k^{1-b}$, hence $\mathbb{E}[X_k^2] \le \frac{64}{9 c^2 c_3^2} k^{-2(1-b)}$. Combining $\{k < \tau\}$ (where $\epsilon_k(r) \le 2 X_k$) with $\{k \ge \tau\}$ (where $\epsilon_k(r) \le 1$ and $\mathbb{P}(\tau \le k) = o(k^{-2(1-b)})$) yields $\mathbb{E}[\sum_r \epsilon_k(r)^2] = O(k^{-2(1-b)})$, and Cauchy–Schwarz gives $\mathbb{E}[\sum_r \epsilon_k(r)] = O(k^{-(1-b)})$. $\square$

---

## 7. Positive-Support KL and Universal Upper Bound on $R_k$ (Proposition 4)

**Proposition 4 (Universal upper bound).** *For every fixed finite instance and every $b \in (1/2, 1)$,*
$$
R_k = O\!\big(k^{-2(1-b)}\mathbf{1}_{(\mathrm{Z})} + k^{-b}\mathbf{1}_{(\mathrm{V})}\big).
$$

*Proof.* For $|X| = 1$, $R_k \equiv 0$; assume $|X| \ge 2$, so $(\mathrm{Z}) \vee (\mathrm{V})$ holds by Lemma 1(3). Define the positive-support KL Lyapunov function
$$
\widetilde{\mathcal{L}}(\phi) := \sum_{r \in \mathcal{R}} w_r D(\mu_r^* \| \tilde{\mu}_r), \qquad \tilde{\mu}_r(j) := \frac{e^{\phi(r, j)}}{\sum_{i \in S_r} e^{\phi(r, i)}} \mathbf{1}_{\{j \in S_r\}}.
$$
Because $D(\mu_r^* \| \tilde{\mu}_r)$ is $1$-smooth in $\phi(r, S_r)$ with gradient $\tilde{\mu}_r - \mu_r^*$, decomposing $\mu_{j, r} - \mu_r^* = \Delta_r + \zeta_{j, r}$ with $\Delta_r := \tilde{\mu}_{j, r} - \mu_r^*$ and $\zeta_{j, r} := \mu_{j, r} - \tilde{\mu}_{j, r}$ ($\|\zeta_{j, r}\|_2 \le \|\zeta_{j, r}\|_1 = 2\epsilon_j(r)$), and applying Lemma 2 plus Young's inequality ($\eta = 1 - \gamma^{3/4}$) and Jensen's inequality for row-stochastic $Q$ gives the first-order bound:
$$
\sum_r w_r \Delta_r^\top \big[\gamma(Q(\Delta + \zeta_j))_r - (\Delta_r + \zeta_{j, r})\big]
\le -\frac{1 - \gamma^{3/4}}{2}\sum_r w_r \|\Delta_r\|_2^2 + C_1 \sum_r w_r \epsilon_j(r)^2,
$$
where $C_1 := \frac{4(\gamma^{3/2} + 1)}{1 - \gamma^{3/4}}$.

For the second-order term $\frac{1}{2}\sum_r w_r \mathbb{E}[\|\Delta \phi_j(r)\|_2^2 \mid \mathcal{F}_j]$:
- If $(\mathrm{V})$ holds, bound it directly by $W \alpha_j^2$.
- If $\neg(\mathrm{V})$ holds, Lemma 1(2) gives $X'_j(r) = x_1(r)$ a.s., $\mu_r^* = (1-\gamma)e_{x_1(r)} + \gamma e_{x_2(r)}$, and $\mathbb{P}(Y_j(r) \ne x_2(r) \mid \mathcal{F}_j) = (Q\epsilon_j)(r)$. Writing $\Delta \phi_j(r) = \alpha_j[\gamma(e_{Y_j(r)} - e_{x_2(r)}) + (\mu_r^* - \mu_{j, r})]$ yields
  $$
  \frac{1}{2}\sum_r w_r \mathbb{E}[\|\Delta \phi_j(r)\|_2^2 \mid \mathcal{F}_j]
  \le C_2 \alpha_j^2 \sum_r w_r \epsilon_j(r) + 2\alpha_j^2 \sum_r w_r \|\Delta_r\|_2^2, \qquad C_2 := 2\gamma^{3/2} + 8.
  $$

Set $\delta_2 := p_{\min}/2$, $k_2 := \lfloor k/4 \rfloor$, and $\tau' := \inf\{j \ge k_2 : \max_r \|\mu_{j, r} - \mu_r^*\|_1 > \delta_2\}$. On $\{j < \tau'\}$, $\tilde{\mu}_{j, r}(i) \ge \mu_{j, r}(i) \ge p_{\min}/2$ for all $i \in S_r$, so $u\log(u/v) + v - u \le (u-v)^2/v$ implies $D(\mu_r^* \| \tilde{\mu}_{j, r}) \le \frac{2}{p_{\min}}\|\Delta_r\|_2^2$, whence $\sum_r w_r \|\Delta_r\|_2^2 \ge \frac{p_{\min}}{2}\widetilde{\mathcal{L}}(\phi_j)$. Putting $Z_j := \widetilde{\mathcal{L}}(\phi_j)\mathbf{1}_{\{j < \tau'\}}$ and $\lambda_0 := \frac{(1-\gamma^{3/4})p_{\min}}{8} > 0$, for all sufficiently large $k$ and $j \in [k_2, k-1]$,
$$
\mathbb{E}[Z_{j+1}] \le (1 - \lambda_0 \alpha_j)\mathbb{E}[Z_j] + \alpha_j \Big(C_1 W\,\mathbb{E}\!\left[\sum_r \epsilon_j(r)^2\right] + W\alpha_j\mathbf{1}_{(\mathrm{V})} + C_2 W\alpha_j\mathbf{1}_{\neg(\mathrm{V})}\mathbb{E}\!\left[\sum_r \epsilon_j(r)\right]\Big).
$$
By Proposition 3, since $b \in (1/2, 1)$ implies $2(1-b) < 1$, the forcing bracket on $[k_2, k]$ is bounded by $B_k := C_4(k^{-2(1-b)}\mathbf{1}_{(\mathrm{Z})} + k^{-b}\mathbf{1}_{(\mathrm{V})})$. Unrolling the linear recursion from $k_2$ to $k$ via the telescoping identity $\sum_{j=k_2}^{k-1} \alpha_j \prod_{i=j+1}^{k-1}(1 - \lambda_0 \alpha_i) \le 1/\lambda_0$ yields
$$
\mathbb{E}[Z_k] \le \frac{4 W}{p_{\min}} \exp\!\big(-\lambda_0(\Gamma_k - \Gamma_{k_2})\big) + \frac{B_k}{\lambda_0} = O\big(k^{-2(1-b)}\mathbf{1}_{(\mathrm{Z})} + k^{-b}\mathbf{1}_{(\mathrm{V})}\big).
$$
Finally, Pinsker's inequality $\|\tilde{\mu}_{k, r} - \mu_r^*\|_2^2 \le 2\widetilde{\mathcal{L}}(\phi_k)$, the triangle bound $\|\mu_{k, r} - \mu_r^*\|_2^2 \le 2\|\tilde{\mu}_{k, r} - \mu_r^*\|_2^2 + 8\epsilon_k(r)^2$, Proposition 2 ($\mathbb{P}(\tau' \le k) = o(k^{-1})$), and Proposition 3 yield the result. $\square$

---

## 8. Backup-Variance Lower Bound (Proposition 5)

**Proposition 5 (Variance-driven lower bound).** *Assume $(\mathrm{V})$ holds, and suppose either $\neg(\mathrm{Z})$ holds or $b \in (1/2, 2/3]$. Then $R_k = \Omega(k^{-b})$.*

*Proof.* Under the hypotheses, Proposition 4 yields $C_{\mathrm{up}} > 0$ such that $R_j \le C_{\mathrm{up}}(j+1)^{-b} = \frac{C_{\mathrm{up}}}{c}\alpha_j$ for all $j \ge 0$.

By $(\mathrm{V})$, choose $r_0 \in \mathcal{R}$ with $\Sigma_{r_0}^* \ne 0$. At $\mu^*$, the backup fluctuation $(1-\gamma)e_{X'} + \gamma e_Y - \mu_{r_0}^*$ sums to zero and is supported on $S_{r_0}$ a.s. (by Lemma 1(1)). Thus there exists a unit vector $v \in \mathbb{R}^X$ with $\|v\|_2 = 1$, $\mathrm{supp}(v) \subseteq S_{r_0}$, $\sum_{i \in S_{r_0}} v_i = 0$, and $\sigma_0^2 := v^\top \Sigma_{r_0}^* v > 0$. Setting $\delta_3 := \min(p_{\min}/2, \sigma_0^2/16) > 0$, Lipschitz continuity of $\mu \mapsto v^\top \Sigma_{r_0}(\mu) v$ ensures $v^\top \Sigma_{r_0}(\mu) v \ge \sigma_0^2/2$ whenever $\max_r \|\mu_r - \mu_r^*\|_1 \le \delta_3$.

Define the positive-support log-contrast $\psi_j := v^\top \phi_j(r_0) = \sum_{i \in S_{r_0}} v_i \log \mu_j(i \mid r_0)$ (canceling the softmax normalizer via $\sum v_i = 0$) and $\psi^* := \sum_{i \in S_{r_0}} v_i \log \mu_{r_0}^*(i)$. Its exact one-step increment is $\psi_{j+1} - \psi_j = \alpha_j d_j + \alpha_j \eta_{j+1}$, where $d_j := v^\top[\gamma(Q(\mu_j - \mu^*))_{r_0} - (\mu_{j, r_0} - \mu_{r_0}^*)]$ satisfies $\mathbb{E}[d_j^2] \le 4 R_j$ and $\eta_{j+1} := v^\top[(1-\gamma)e_{X'_j(r_0)} + \gamma e_{Y_j(r_0)} - (T\mu_j)_{r_0}]$ is a martingale difference with $\mathbb{E}[\eta_{j+1}^2 \mid \mathcal{F}_j] = v^\top \Sigma_{r_0}(\mu_j) v$.

Put $\varepsilon_0 := \frac{c \sigma_0^2}{1024 C_{\mathrm{up}}} > 0$. For large $k$, set $L := \lfloor \varepsilon_0 / \alpha_k \rfloor$ and $m := k - L$. Since $b < 1$, $L \asymp k^b = o(k)$, so $m \ge \lfloor k/4 \rfloor$, $\alpha_k \le \alpha_j \le 2\alpha_k$ for $j \in [m, k-1]$, $\sum_{j=m}^{k-1} \alpha_j \le 2\varepsilon_0$, and $\sum_{j=m}^{k-1} \alpha_j^2 \ge \frac{\varepsilon_0}{2}\alpha_k$. Telescoping from $m$ to $k$ gives
$$
(\psi_k - \psi^*) - \sum_{j=m}^{k-1} \alpha_j d_j = (\psi_m - \psi^*) + \sum_{j=m}^{k-1} \alpha_j \eta_{j+1}.
$$
Squaring and taking expectations, martingale orthogonality on the right-hand side plus Proposition 2 ($\mathbb{P}(\text{BadLoc}(\delta_3, k)) \le 1/2$ for large $k$) gives
$$
\mathbb{E}\!\left[\left((\psi_m - \psi^*) + \sum_{j=m}^{k-1} \alpha_j \eta_{j+1}\right)^2\right]
= \mathbb{E}[(\psi_m - \psi^*)^2] + \sum_{j=m}^{k-1} \alpha_j^2 \mathbb{E}[\eta_{j+1}^2]
\ge \frac{\sigma_0^2}{4} \sum_{j=m}^{k-1} \alpha_j^2
\ge \frac{\sigma_0^2 \varepsilon_0}{8} \alpha_k.
$$
On the left-hand side, $(a-b)^2 \le 2a^2 + 2b^2$ and Cauchy–Schwarz give an upper bound of $2\mathbb{E}[(\psi_k - \psi^*)^2] + 2(\sum_{j=m}^{k-1} \alpha_j)\sum_{j=m}^{k-1}\alpha_j \mathbb{E}[d_j^2]$. For the drift term, $\mathbb{E}[d_j^2] \le 4 R_j \le \frac{8 C_{\mathrm{up}}}{c}\alpha_k$ gives
$$
2\left(\sum_{j=m}^{k-1}\alpha_j\right)\sum_{j=m}^{k-1}\alpha_j \mathbb{E}[d_j^2] \le \frac{64 C_{\mathrm{up}}}{c}\varepsilon_0^2 \alpha_k = \frac{\sigma_0^2 \varepsilon_0}{16}\alpha_k.
$$
For the terminal term, on the localized event $\mu_k(i \mid r_0) \ge p_{\min}/2$ for all $i \in S_{r_0}$, so $|\psi_k - \psi^*| \le \frac{2}{p_{\min}}\|\mu_{k, r_0} - \mu_{r_0}^*\|_2$; on the bad event, pathwise $|\psi_k - \psi^*| = O(k)$ while $\mathbb{P}(\text{BadLoc}(\delta_3, k)) = o(k^{-3})$ (Proposition 2), contributing at most $\frac{\sigma_0^2 \varepsilon_0}{32}\alpha_k$ for large $k$. Hence
$$
\frac{8}{p_{\min}^2} R_k + \frac{\sigma_0^2 \varepsilon_0}{32}\alpha_k + \frac{\sigma_0^2 \varepsilon_0}{16}\alpha_k \ge \frac{\sigma_0^2 \varepsilon_0}{8}\alpha_k,
$$
yielding $R_k \ge \frac{p_{\min}^2 \sigma_0^2 \varepsilon_0}{256}\alpha_k = \Omega(k^{-b})$. $\square$

---

## 9. Proof of the Main Theorem

Combining Lemma 1 and Propositions 1, 3, 4, and 5 closes all four regimes immediately:
- **Regime 1 ($\neg(\mathrm{Z}) \wedge \neg(\mathrm{V}) \iff |X| = 1$):** $R_k = 0$ for all $k \ge 0$.
- **Regime 2 ($\neg(\mathrm{Z}) \wedge (\mathrm{V})$):** $R_k = O(k^{-b})$ (Proposition 4) and $R_k = \Omega(k^{-b})$ (Proposition 5).
- **Regime 3 ($(\mathrm{Z}) \wedge \neg(\mathrm{V})$):** $R_k = O(k^{-2(1-b)})$ (Proposition 4) and $R_k \ge R_k^{(Z)} = \Omega(k^{-2(1-b)})$ (Proposition 1).
- **Regime 4 ($(\mathrm{Z}) \wedge (\mathrm{V})$):** $R_k = O(k^{-\min(b, 2(1-b))})$ (Proposition 4). For $b \in (1/2, 2/3]$, Proposition 5 gives $R_k = \Omega(k^{-b})$; for $b \in [2/3, 1)$, Proposition 1 gives $R_k \ge R_k^{(Z)} = \Omega(k^{-2(1-b)})$.
- **Zero-entry refinement:** Whenever $(\mathrm{Z})$ holds, Propositions 1 and 3 yield $R_k^{(Z)} = \Theta(k^{-2(1-b)})$ and $R_{k, r}^{(Z)} = \Theta(k^{-2(1-b)})$ for every row $r$ with $Z_r \ne \emptyset$ and every $b \in (1/2, 1)$. $\square$

---

## 10. Heuristic Remark on Leading Constants (Outside Lean Certificate)

*The following leading-constant refinement is derived via mean-field ODE and linearized Lyapunov heuristics and is **not** part of the formally proved theorem or Lean certificate; it is provided for quantitative intuition and tested numerically in [exercise.md](exercise.md).*

Consider the mean-field ODE $\dot{\phi} = T\mu - \mu$ in cumulative step-size time $t \approx \Gamma_k = \frac{c}{1-b} k^{1-b}$. Suppose $\mu_r(z) \sim B_{r, z}/t$ for every $z \in Z_r$. Then $\frac{d}{dt}\log \mu_r(z) \sim -1/t$, while $\frac{d}{dt}\log \mu_r(j) = o(1/t)$ for $j \in S_r$, forcing $\dot{\phi}(r, z) - \dot{\phi}(r, j) \sim -1/t$. Combining this with the row-sum invariant $\sum_{y \in X}\dot{\phi}(r, y) = 0$ uniquely fixes $\dot{\phi}(r, y) \sim -D_{r, y}/t$, where
$$
D_{r, y} := \mathbf{1}_{\{y \in Z_r\}} - \frac{K_r}{S}.
$$
Equating $-\dot{\phi} = \mu - T\mu = (I_{\mathcal{R}} - \gamma Q)(\mu - \mu^*)$ gives the leading deterministic boundary bias matrix
$$
\mu(t) - \mu^* \sim \frac{B}{t}, \qquad B := (I_{\mathcal{R}} - \gamma Q)^{-1} D.
$$
Note two striking consequences of this formula: (i) $\|B\|_F^2 = 0 \iff \neg(\mathrm{Z})$, and $\|B\|_F^2 = \Theta((1-\gamma)^{-2})$ as $\gamma \uparrow 1$ because $(I_{\mathcal{R}} - \gamma Q)^{-1}$ amplifies boundary bias across the horizon; (ii) even a strictly interior row $r$ with $Z_r = \emptyset$ (so $D_r = 0$) can have $B_r \ne 0$ whenever it can reach a boundary row $r'$ ($Z_{r'} \ne \emptyset$), because upstream bootstrapping propagates $O(1/\Gamma_k)$ boundary bias through $(I_{\mathcal{R}} - \gamma Q)^{-1}$.

Adding the linearized stochastic fluctuation covariance $V$ on the positive-support tangent space $\mathcal{T}_+ := \bigoplus_r \mathrm{range}(H(\mu_r^*))$—solving the continuous Lyapunov equation $A_+ V + V A_+^\top = H^* \Sigma^* H^*$ with $A_+ := H^*((I_{\mathcal{R}} - \gamma Q) \otimes I_X)|_{\mathcal{T}_+}$—predicts the additive decomposition
$$
R_k \approx \frac{\|B\|_F^2}{\Gamma_k^2} + \alpha_k \operatorname{tr}(V)
\sim \frac{(1-b)^2}{c^2} \|B\|_F^2 \, k^{-2(1-b)} + c \operatorname{tr}(V) \, k^{-b}.
$$
Note that $\operatorname{tr}(V) = 0 \iff \neg(\mathrm{V})$. In Regime 4 at $b \in (1/2, 2/3)$, the heuristic crossover step where interior variance overtakes boundary bias is
$$
k_{\mathrm{cross}} \approx \left(\frac{(1-b)^2 \|B\|_F^2}{c^3 \operatorname{tr}(V)}\right)^{\!\frac{1}{2 - 3b}},
$$
which scales as $(1-\gamma)^{-2/(2-3b)}$—for the authors' $b = 0.6$, that exponent is $(1-\gamma)^{-10}$! Thus high discounts postpone the $k^{-0.6}$ asymptotic regime far beyond practical horizons, directly explaining the persistent boundary slowdown observed by Thakoor et al. (2022, Fig. 9).
