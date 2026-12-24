# Can sampled Retrace converge without commuting transition operators?

**No.** Removing the asymptotic commutation hypothesis from Theorem 3 of Munos et al. (2016) breaks the almost-sure convergence guarantee $Q_k \xrightarrow{\mathrm{a.s.}} Q^*$ of sampled every-visit episodic Retrace.

We construct an explicit $2$-state, $2$-action finite episodic MDP with deterministic integer rewards $r = (-2, 1, 5, -10)^T$, discount $\gamma = \frac{18}{19}$, trace parameter $\lambda = 1$, and i.i.d. $\operatorname{Geom}(\frac{1}{20})$ episode lengths (exact conditional second moment $780$). Using exact greedy target policies $\pi_k$ (automatically satisfying both increasing greediness and greediness in the limit), strictly positive behavior policies $\mu_k(a \mid s) \ge \frac{1}{9}$ with expected visits $\ge \frac{1880}{1791} > 1$ per pair per episode and uniform non-commutation
$$\|P^{\pi_k} P^{\pi_k \wedge \mu_k} - P^{\pi_k \wedge \mu_k} P^{\pi_k}\|_\infty \ge \frac{361}{1200} > 0 \qquad (\forall k \ge 0),$$
and predictable per-pair Robbins–Monro gains $\alpha_k(x) = (k + k_0)^{-1} W_{m_k}(x)$ with $W_{m_k}(x) \in [\frac{1}{10}, 13]$, the sampled Retrace iterates initialized at the spurious point $\bar{Q} = (0, 0, 0, -10)^T$ remain within $\ell_\infty$-distance $\frac{1}{100}$ of $\bar{Q}$ forever and converge almost surely to $\bar{Q}$ on an event of probability at least $1 - \varepsilon$ (for any prescribed $\varepsilon \in (0, 1)$, and strictly exceeding $\frac{4}{5}$ at $k_0 = 10^{20}$). Meanwhile the unique optimal table is
$$Q^* = \left(\frac{457}{19},\; \frac{550}{19},\; \frac{590}{19},\; \frac{305}{19}\right)^T \approx (24.05,\; 28.95,\; 31.05,\; 16.05)^T,$$
so on the trapped event $\|Q_k - Q^*\|_\infty > 31$ for every $k \ge 0$, and $\mathbb{P}(Q_k \to Q^*) \le \varepsilon < 1$.

## How a spurious Filippov sliding equilibrium traps sampled Retrace

For a frozen table $Q_k$, the exact conditional drift of the every-visit sampled Retrace update is
$$\mathbb{E}[Q_{k+1} - Q_k \mid \mathcal{F}_k] = \eta_k \operatorname{diag}(D_{m_k}) (I - \gamma \lambda P^{\pi_k \wedge \mu_k})^{-1} (T^{\pi_k} Q_k - Q_k),$$
where $D_{m_k}(x) = W_{m_k}(x) N_{m_k}(x)$ is the effective coordinatewise rate vector. Near $\bar{Q} = (0, 0, 0, -10)^T$, action $0$ is strictly dominant at state $1$ ($Q(1,0) \approx 0 \gg -10 \approx Q(1,1)$), while state $0$ sits on the tie hyperplane $\{Q(0,0) = Q(0,1)\}$ separating two greedy modes:
- **Mode 1** ($Q_k(0,0) \ge Q_k(0,1)$): the trace inverse $B_1^{-1} = (I - \gamma P^{\pi_1 \wedge \mu_1})^{-1}$ turns the Bellman residual $\delta_{\bar{Q}} = (-2, 1, 5, 0)^T$ into an all-negative vector $u^{(1)} = (-10, -\frac{1}{2}, -3, -8)^T$.
- **Mode 2** ($Q_k(0,0) < Q_k(0,1)$): the trace inverse $B_2^{-1} = (I - \gamma P^{\pi_2 \wedge \mu_2})^{-1}$ turns the *same* residual $\delta_{\bar{Q}}$ into an all-positive vector $u^{(2)} = (\frac{8}{3}, \frac{35}{6}, \frac{29}{3}, \frac{14}{3})^T$.

Choosing positive weights $W_1, W_2 \in [\frac{1}{10}, 13]^4$ so that $f_1(\bar{Q}) = \operatorname{diag}(D_1) u^{(1)} = v_0$ and $f_2(\bar{Q}) = \operatorname{diag}(D_2) u^{(2)} = -v_0$ produces exact Filippov cancellation at $\bar{Q}$, while the transverse push satisfies $v_{0,0} - v_{0,1} = -\frac{61}{6} < 0$. Whenever $Q_k(0,0) \ge Q_k(0,1)$ the drift pushes $Q_k(0,0) - Q_k(0,1)$ downward; whenever $Q_k(0,0) < Q_k(0,1)$ it pushes $Q_k(0,0) - Q_k(0,1)$ upward, pinning the iterates to the tie hyperplane. Along that $3$-dimensional sliding manifold, the averaged sliding Jacobian $A_{\mathrm{slide}} = \frac{1}{2}(A_1 + A_2)$ is strictly coercive ($2 h^T A_{\mathrm{slide}} h \le -\frac{7}{5}\|h\|_2^2$, proved by an exact rational $L D L^T$ sum of squares). A smooth degree-$4$ polynomial Lyapunov function $L(y) = \|h - t \Delta_A h\|_2^2 + 10^4 t^2$ cancels the discontinuous tangential jump $\pm \Delta_A$ across the tie boundary, yielding strict negative drift $\nabla L(y) \cdot f_{m}(\bar{Q}+y) \le -\frac{4}{9} L(y)$ on $\Omega = \{L \le 10^{-6}\}$. Stopping at exit time $T$, Markov's inequality traps the stochastic process inside $\Omega$ with probability $\ge 1 - r_0^{-1} \sum_k \beta_k$, and Doob's supermartingale convergence theorem drives $L(y_k) \to 0$ (hence $Q_k \to \bar{Q}$) almost surely on $\{T = \infty\}$.

## Quantitative trapping guarantees and structural scope

| Initial clock offset $k_0$ | Certified escape bound $r_0^{-1} \sum_{k=0}^\infty \beta_k$ | Lower bound on $\mathbb{P}(Q_k \to \bar{Q})$ | Upper bound on $\mathbb{P}(Q_k \to Q^*)$ |
| --- | --- | --- | --- |
| $10^{20}$ | $\le 0.187200 < \frac{1}{5}$ | $> 0.8128 > \frac{4}{5}$ | $< 0.1872 < \frac{1}{5}$ |
| $10^{21}$ | $\le 0.018720$ | $\ge 0.98128$ | $\le 0.01872$ |
| $10^{22}$ | $\le 0.001872$ | $\ge 0.99812$ | $\le 0.001872$ |
| $\lceil 10^{20} / \varepsilon \rceil$ | $< \varepsilon$ | $\ge 1 - \varepsilon$ | $\le \varepsilon$ |

Two structural remarks clarify the exact mechanism: (i) the obstruction is not a boundary artifact of $\lambda = 1$ (shifting to $(\gamma, \lambda) = (\frac{180}{181}, \frac{181}{190})$ preserves $\gamma \lambda p = \frac{9}{10}$ and negative-definite $A_{\mathrm{slide}} + A_{\mathrm{slide}}^T$); and (ii) the predictable per-pair Robbins–Monro gains explicitly permitted by `question.json` are essential for a *sliding equilibrium*—mode-independent relative gains $\alpha_k(x) = \eta_k w(x)$ preclude sliding equilibria via an AM–GM positivity bound even without commutation, whereas mode-dependent per-pair gains can create a sliding trap even under commuting operators.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
