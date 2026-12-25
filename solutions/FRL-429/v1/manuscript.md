# Adversarially Robust Bandits Attain the Exact Stochastic Small-Gap Regret Constant $1/2$

*Resolution of FrontierRL open question `FRL-429`. Human technical review is pending; no priority claim is made.*

---

## Abstract

We resolve positively the open question posed by Zimmert and Seldin (`arXiv:1807.07623`, 2018; *JMLR* 2021) asking whether a single anytime Best-of-Both-Worlds bandit policy can simultaneously attain universal minimax-order adversarial pseudo-regret $R(T) \le C\sqrt{KT}$ against all adaptive adversaries, universal $O(\log T)$ regret on every fixed i.i.d. stochastic $[0, 1]^K$ bandit instance with a unique best arm, and the exact Lai–Robbins small-gap Bernoulli leading coefficient $1/2$, uniformly over all gap orientations. For every integer $K \ge 2$, we construct an explicit anytime policy $\Pi_K$ combining an adaptive Tsallis regularizer (with a sub-critical $\sqrt{t}/\log\log(t+100)$ floor), monotone non-decreasing epoch-adaptive log-barrier weights driven by upper confidence bounds on suboptimality gaps on double-exponential epochs (with zero FTRL restarts), and a vanishing $O(1/(t\sqrt{\log(t+10)}))$ exploration floor. We prove that $\Pi_K$ achieves $R(T) \le 50\sqrt{KT}$ for all $T \ge 1$ and all randomized adaptive adversaries, $R(T) = O(\log T)$ on every fixed i.i.d. $[0, 1]^K$ instance with a unique best arm, and $\limsup_{T\to\infty} R(T)/\log T \le \frac{1/4 + 2^{1 - 1/(4\delta)}}{1/2 - 2\delta}\sum_{i:\Delta_i > 0} 1/\Delta_i$ whenever $\delta = \|\Delta\|_\infty \le 1/20$, yielding $\limsup_{\|\Delta\|\to 0} \frac{\limsup_{T\to\infty} R(T)/\log T}{\sum_{i:\Delta_i > 0} 1/\Delta_i} \le \frac{1}{2}$ uniformly over all gap orientations. Every theorem and lemma is machine-checked in standalone Lean 4.24.0 + Mathlib (`Solution.lean`).

---

## 1. Setup and Main Theorem

Consider the $K$-armed bandit problem with $K \ge 2$ and losses $\ell_t = (\ell_{t,1}, \dots, \ell_{t,K}) \in [0, 1]^K$ for rounds $t = 1, 2, \dots$. At each round $t$, the learner selects a probability distribution $\tilde{p}_t \in \Delta_K$ measurable with respect to the past bandit observations $\{(I_s, \ell_{s, I_s})\}_{s=1}^{t-1}$, draws $I_t \sim \tilde{p}_t$, and observes only $\ell_{t, I_t}$.

- In the **adaptive adversarial** regime, before $I_t$ is drawn, an adversary selects $\ell_t \in [0, 1]^K$ as a measurable function of past learner actions $(I_1, \dots, I_{t-1})$ and its own private randomness $\xi_{\mathrm{adv}}$ (independent of the learner's randomization). Letting $\mathcal{H}_{t-1} := \sigma(\xi_{\mathrm{adv}}, I_1, \dots, I_{t-1})$, both $\tilde{p}_t$ and $\ell_t$ are $\mathcal{H}_{t-1}$-measurable, and $I_t \mid \mathcal{H}_{t-1} \sim \tilde{p}_t$.
- In the **i.i.d. stochastic** regime, $\ell_1, \ell_2, \dots$ are drawn i.i.d. from an unknown probability distribution $\nu$ on $[0, 1]^K$ with mean vector $\mu = \mathbb{E}[\ell_1]$, unique optimal arm $i^* = \arg\min_{i \in [K]} \mu_i$, and positive suboptimality gaps $\Delta_i := \mu_i - \mu_{i^*} > 0$ for all $i \ne i^*$ (and $\Delta_{i^*} = 0$).

The performance criterion is the pseudo-regret against the best fixed arm in hindsight:
$$R(T) := \max_{i \in [K]} \mathbb{E}\!\left[\sum_{t=1}^T \ell_{t, I_t} - \sum_{t=1}^T \ell_{t, i}\right].$$
In the i.i.d. stochastic regime with unique best arm $i^*$, this equals $R(T) = \mathbb{E}[\sum_{t=1}^T \Delta_{I_t}] = \sum_{i \ne i^*} \Delta_i \mathbb{E}[N_i(T)]$, where $N_i(T) := \sum_{t=1}^T \mathbf{1}\{I_t = i\}$.

**Theorem 1 (Main Result).** *For every integer $K \ge 2$, the anytime policy $\Pi_K$ defined in Section 3 (Hybrid Ada-Tsallis + Monotone Epoch-Adaptive Log-Barrier FTRL with Vanishing Exploration Floor) satisfies:*
1. *(Adversarial minimax robustness)* *For every randomized adaptive adversary and every horizon $T \ge 1$,*
   $$R(T) \le 50\sqrt{KT}.$$
2. *(Universal stochastic logarithmic regret)* *For every fixed i.i.d. distribution $\nu$ on $[0, 1]^K$ with a unique best arm $i^*$ and gaps $\Delta_i > 0$ ($i \ne i^*$), there exists $C = C(K, \nu) < \infty$ such that*
   $$R(T) \le C \log T \qquad \forall T \ge 2.$$
3. *(Exact small-gap constant)* *For every fixed $K \ge 2$ and every fixed i.i.d. distribution $\nu$ on $[0, 1]^K$ with a unique best arm $i^*$ and $\delta := \|\Delta\|_\infty = \max_{i \ne i^*} \Delta_i \in (0, 1/20]$,*
   $$\limsup_{T \to \infty} \frac{R(T)}{\log T} \le \frac{\frac{1}{4} + 2^{1 - \frac{1}{4\delta}}}{\frac{1}{2} - 2\delta} \sum_{i : \Delta_i > 0} \frac{1}{\Delta_i}.$$
   *In particular, for independent Bernoulli losses with means $\mu_i = \frac{1}{2} + \Delta_i$ ($\Delta_{i^*} = 0$, $\Delta_i \in (0, 1/2]$ for $i \ne i^*$), uniformly over all orientations of $\Delta$,*
   $$\limsup_{\|\Delta\| \to 0} \frac{\limsup_{T \to \infty} R(T)/\log T}{\sum_{i : \Delta_i > 0} 1/\Delta_i} \le \frac{1}{2}.$$

*Remark (Sharpness and scope boundary).* Because $\mathrm{kl}(\frac{1}{2} + \Delta, \frac{1}{2}) = 2\Delta^2 + O(\Delta^4)$ as $\Delta \to 0$, the Lai–Robbins lower bound gives $\liminf_{T\to\infty} R(T)/\log T \ge \sum_{i:\Delta_i>0} \frac{\Delta_i}{\mathrm{kl}(1/2+\Delta_i, 1/2)} = (\frac{1}{2} + O(\|\Delta\|^2))\sum_{i:\Delta_i>0} \frac{1}{\Delta_i}$, matching Theorem 1(3) with equality. Consistent with the problem formulation, Theorem 1 establishes pseudo-regret against fixed comparator arms; the stronger expected regret against the realized hindsight-best arm under an adaptive adversary is known to be incompatible with simultaneous logarithmic stochastic regret (Auer & Chiang 2016).

---

## 2. Conceptual Overview: Overcoming the Factor-of-2 Barrier

Standard fixed-scale $1/2$-Tsallis-INF ($\eta_t = c/\sqrt{t}$) with reduced-variance estimators yields a self-bounding small-gap constant of $1$—twice the Lai–Robbins constant $1/2$—because both penalty and stability scale as $O(\sqrt{p_{t,i}}/\sqrt{t})$ and importance-weighted cumulative losses retain $\Theta(1)$ relative variance when $p_{t,i} \asymp a/t$.

By contrast, **Log-Barrier FTRL** with regularizer $\Psi_{\mathrm{LB}}(p) = -\sum_{i=1}^K \gamma_i \log p_i$ and centered ($B = 1/2$) estimators naturally achieves the exact constant $1/2$ via self-bounding when $\gamma_i = \frac{1}{4\Delta_i}$ ($i \ne i^*$) and $\gamma_{i^*} \to \infty$:
- Its penalty against $q = (1 - 1/T)e_{i^*} + \frac{1}{KT}\mathbf{1}$ is $\sum_{i \ne i^*} \gamma_i \log(KT) \approx \sum_{i \ne i^*} \frac{1}{4\Delta_i}\log T$.
- Its exact simplex stability (using the variance-minimizing scalar shift $c^*$) is at most $\frac{1}{8}\sum_{i \ne i^*} \frac{p_{t,i}}{\gamma_i}(1 + \frac{1}{2}\sqrt{\gamma_i/\gamma_{i^*}} + O(\delta)) \approx \frac{1}{2}\sum_{i \ne i^*} \Delta_i p_{t,i}$.
- Subtracting $\frac{1}{2} R(T)$ from both sides leaves $\frac{1}{2} R(T) \le (\frac{1}{4} + o(1))\sum_{i \ne i^*} \frac{1}{\Delta_i}\log T$, hence $R(T) \le (\frac{1}{2} + o(1))\sum_{i \ne i^*} \frac{1}{\Delta_i}\log T$.

Combining Log-Barrier FTRL with Tsallis regularization while preserving universal $O(\sqrt{KT})$ adversarial regret and the exact stochastic constant $1/2$ requires solving four structural obstacles simultaneously:
1. **Small-$T$ adversarial $K\log T$ blowup:** We hold $\gamma_{k,i} = 0$ (with nonnegative baseline $B_t = 0$) on initial epochs $k < m^*(K)$ where $K\log T_k \gg \sqrt{KT_{k-1}}$. For $k \ge m^*(K)$ on double-exponential epochs $T_k = 2^{2^k}$, capping $\gamma_{k,i} \le c_k = \min(k, \frac{\sqrt{T_{k-1}}}{4\sqrt{K}\log(T_k+2)})$ enforces $K c_k \log(KT) \le \frac{1}{2}\sqrt{KT}$ universally—even at $T = T_{k-1} + 1$—while $c_k = k \to \infty$ for large $k$.
2. **Epoch-transition penalties and weight overshooting:** Restarting FTRL at epoch boundaries would double the leading stochastic constant just after an epoch boundary ($T \approx T_{k-1}^{1.01}$), whereas decreasing $\gamma_{k,i}$ would produce uncontrolled positive jumps $(\gamma_{k-1,i} - \gamma_{k,i})\log(1/p_i)$. Policy $\Pi_K$ **never restarts FTRL** and enforces **monotone non-decreasing** weights $\gamma_{k,i} = \max(\gamma_{k-1,i}, \tilde{\gamma}_{k,i})$, so every epoch increment $(\gamma_{k,i} - \gamma_{k-1,i})\log p_i \le 0$ drops out pathwise. To prevent premature overshooting of $\frac{1}{4\Delta_i}$, $\tilde{\gamma}_{k,i} \approx \frac{1}{4\overline{\Delta}_{k,i}}$ uses an **upper confidence bound** $\overline{\Delta}_{k,i}$ on $\Delta_i$: on the high-probability concentration event $\mathcal{G}_k$, $\overline{\Delta}_{k,i} \ge \Delta_i$, so $\tilde{\gamma}_{k,i}$ never overshoots $\frac{1}{4\Delta_i}$ regardless of sample size.
3. **Stochastic Tsallis penalty vs. adversarial minimax stability:** Fixed-scale Tsallis $\beta_t \asymp \sqrt{t}$ would add $\Omega(\frac{1}{\Delta}\log T)$ stochastic penalty, destroying the constant $1/2$. Instead, **Ada-Tsallis** sets $\beta_t = \max(\sqrt{U_t}, b_t)$ with $U_t = 36 + \frac{1}{\sqrt{K}}\sum_{s=1}^{t-1} z(p_s)$ and sub-critical floor $b_t = \frac{\sqrt{t}}{\log\log(t+100)}$. Adversarially, $\sqrt{U_t}$ telescopes stability and penalty to $O(\sqrt{KT})$ with a universal constant. Stochastically, $b_t$ overtakes $\sqrt{U_t}$, bootstrapping $\mathrm{Pen}_{\mathrm{Ts}}(T)$ to $\eta R_T^{\mathrm{int}} + o(\log T)$, while keeping bad-event stability $\sum \mathbb{E}[\mathrm{Stab}_t \mathbf{1}_{\mathcal{E}_k^c}]$ at $\frac{1}{4} R_T^{\mathrm{int}} + \eta(\sum 1/\Delta_i)\log T$ because $(\log\log T_k)^2 \mathbb{P}(\mathcal{E}_k^c) \to 0$.
4. **Universal pull-count lower bound:** Mixing a vanishing exploration floor $\varepsilon_t = \min(\frac{1}{4}, \frac{1}{t\sqrt{\log(t+10)}})$ costs only $\sum_{t=1}^T \varepsilon_t = O(\sqrt{\log T})$ while guaranteeing via a martingale Chernoff bound that every arm is pulled $\Omega(2^{k/2}/K)$ times by round $T_{k-1}$ with probability $1 - K\exp(-\Omega(2^{k/2}/K))$, even on degenerate distributions with $\mu_{i^*} = 0$.

---

## 3. Algorithm Specification

Fix an integer $K \ge 2$. Define the double-exponential epoch schedule
$$T_0 := 0, \qquad T_k := 2^{2^k} \quad (k \ge 1), \qquad E_k := \{T_{k-1} + 1, \dots, T_k\}.$$
Define $h_1(K) := 0$ and, for each $k \ge 2$,
$$h_k(K) := \frac{\sqrt{T_{k-1}}}{4\sqrt{K}\log(T_k + 2)}, \qquad m^*(K) := \min\{k \ge 2 : h_k(K) \ge 4\},$$
and the epoch cap
$$c_k := \begin{cases} 0, & 1 \le k < m^*(K), \\ \min\big(k,\, h_k(K)\big), & k \ge m^*(K). \end{cases}$$
Define the deterministic sequences (for $t \ge 1$, with $\log$ the natural logarithm):
$$b_t := \frac{\sqrt{t}}{\log\log(t + 100)}, \qquad \varepsilon_t := \min\!\left(\frac{1}{4},\; \frac{1}{t\sqrt{\log(t + 10)}}\right),$$
and the Tsallis potential summary $z(p) := \sum_{i=1}^K \sqrt{p_i} - 1 \in [0, \sqrt{K} - 1]$ for $p \in \Delta_K$.

### Policy $\Pi_K$
Initialize $\hat{L}_0 := 0 \in \mathbb{R}^K$, $U_1 := 36$, $N_i(0) := 0$, $S_i(0) := 0$, and $\gamma_{0,i} := 0$ for all $i \in [K]$.

- **Epoch-start update** (performed once before round $T_{k-1} + 1$, for each $k \ge 1$):
  - If $k < m^*(K)$, set $\gamma_{k,i} := 0$ for all $i \in [K]$.
  - If $k \ge m^*(K)$, compute for every $i \in [K]$:
    $$\hat{\mu}_{k,i} := \begin{cases} S_i(T_{k-1})/N_i(T_{k-1}), & N_i(T_{k-1}) \ge 1, \\ 1/2, & N_i(T_{k-1}) = 0, \end{cases} \qquad r_{k,i} := \sqrt{\frac{\log\!\big(4K \cdot 2^k \cdot \max(N_i(T_{k-1}), 1)^2\big)}{2\max(N_i(T_{k-1}), 1)}},$$
    $$\overline{\Delta}_{k,i} := \max_{j \in [K]} \Big((\hat{\mu}_{k,i} + r_{k,i}) - (\hat{\mu}_{k,j} - r_{k,j})\Big)_+,$$
    $$\tilde{\gamma}_{k,i} := \begin{cases} c_k, & \overline{\Delta}_{k,i} = 0, \\ \min\!\left(c_k,\, \max\!\left(4,\, \dfrac{1}{4\overline{\Delta}_{k,i}}\right)\right), & \overline{\Delta}_{k,i} > 0, \end{cases} \qquad \gamma_{k,i} := \max(\gamma_{k-1,i},\, \tilde{\gamma}_{k,i}).$$
- **Round $t \ge 1$** (letting $k = k(t)$ be the unique epoch with $t \in E_k$):
  1. Set $\beta_t := \max(\sqrt{U_t}, b_t)$ and $\gamma_t := \gamma_k = (\gamma_{k,1}, \dots, \gamma_{k,K})$.
  2. Compute the unique FTRL minimizer $p_t \in \mathrm{int}(\Delta_K)$:
     $$p_t := \arg\min_{p \in \Delta_K} \Big\{\langle \hat{L}_{t-1}, p \rangle + \Psi_t(p)\Big\}, \qquad \Psi_t(p) := \beta_t\left(2 - 2\sum_{i=1}^K \sqrt{p_i}\right) - \sum_{i=1}^K \gamma_{t,i}\log p_i.$$
  3. Sample $I_t \sim \tilde{p}_t := (1 - \varepsilon_t) p_t + \frac{\varepsilon_t}{K}\mathbf{1}$ and observe $\ell_{t, I_t} \in [0, 1]$.
  4. Update $N_{I_t}(t) = N_{I_t}(t-1) + 1$ and $S_{I_t}(t) = S_{I_t}(t-1) + \ell_{t, I_t}$ (leaving $N_j, S_j$ unchanged for $j \ne I_t$).
  5. Set $B_t := 0$ if $k(t) < m^*(K)$ and $B_t := \frac{1}{2}$ if $k(t) \ge m^*(K)$. Form the unbiased loss estimator and cumulative sum:
     $$\hat{\ell}_{t,i} := B_t + \frac{\ell_{t,i} - B_t}{\tilde{p}_{t,i}}\mathbf{1}\{I_t = i\}, \qquad \hat{L}_t := \hat{L}_{t-1} + \hat{\ell}_t.$$
  6. Update $U_{t+1} := U_t + \dfrac{z(p_t)}{\sqrt{K}}$.

**Lemma 1 (Well-Posedness and Monotonicity).** *For every $K \ge 2$:*
1. *$h_k(K)$ is strictly increasing for $k \ge 2$ with $\lim_{k\to\infty} h_k(K) = +\infty$. Moreover, $m^*(K) \ge 6$ and $T_{m^*(K)-1} > 256 K$.*
2. *$c_k$ is non-decreasing in $k \ge 1$, satisfies $0 \le c_k \le \min(k, h_k(K))$ for all $k \ge 1$, satisfies $c_k \ge 4$ for all $k \ge m^*(K)$, and satisfies $c_k = k$ for all sufficiently large $k$.*
3. *For every arm $i \in [K]$, $\gamma_{k,i}$ is $\mathcal{H}_{T_{k-1}}$-measurable, non-decreasing in $k \ge 1$, equals $0$ for $k < m^*(K)$, and satisfies $4 \le \gamma_{k,i} \le c_k$ for $k \ge m^*(K)$.*
4. *$b_t$ is strictly increasing in $t \ge 1$ with $0 < b_{t+1} - b_t < \frac{1}{2\sqrt{t}\log\log(t+100)}$ for all $t \ge 1$, and $b_1 < 1 < 6 = \sqrt{U_1}$. Consequently $\beta_t$ is $\mathcal{H}_{t-1}$-measurable, non-decreasing in $t \ge 1$, and satisfies $\beta_1 = 6$ and $\beta_t \ge 6$ for all $t \ge 1$.*
5. *For every $t \ge 1$, $\langle \hat{L}_{t-1}, p \rangle + \Psi_t(p)$ has a unique minimizer $p_t \in \mathrm{int}(\Delta_K)$, given by $p_{t,i} = \left(\frac{\beta_t + \sqrt{\beta_t^2 + 4\gamma_{t,i}(\hat{L}_{t-1,i} - \lambda_t)}}{2(\hat{L}_{t-1,i} - \lambda_t)}\right)^2$ for the unique $\lambda_t < \min_{i \in [K]} \hat{L}_{t-1,i}$ solving $\sum_{i=1}^K p_{t,i} = 1$.*

*Proof.*
(1) For $k \ge 2$, $(T_k + 2)^2 = T_k^2 + 4T_k + 4 > T_k^2 + 2 = T_{k+1} + 2$, so $\log(T_{k+1}+2) < 2\log(T_k+2)$ and
$$\frac{h_{k+1}(K)}{h_k(K)} = \frac{\sqrt{T_k}}{\sqrt{T_{k-1}}} \cdot \frac{\log(T_k + 2)}{\log(T_{k+1} + 2)} > \frac{2^{2^{k-1}}}{2 \cdot 2^{2^{k-2}}} = 2^{2^{k-2}-1} \ge 1,$$
strictly increasing for $k \ge 2$ and diverging to $+\infty$. At $k = 5$ and any $K \ge 2$, $h_5(K) \le h_5(2) = \frac{256}{4\sqrt{2}\log(2^{32}+2)} < 2.05 < 4$, so $m^*(K) \ge 6$. At $k = m^*(K) \ge 6$, $\log(T_k + 2) > 1$ and $h_k(K) \ge 4$ give $\sqrt{T_{k-1}} > 16\sqrt{K}$, i.e., $T_{m^*(K)-1} > 256 K$.

(2) Immediate from (1), $h_1(K) = 0$, $m^*(K) \ge 6 > 4$, and $h_k(K) \gg k$ for large $k$.

(3) Measurability follows from dependence on rounds $1, \dots, T_{k-1}$ only; monotonicity and bounds follow by induction on $k$ using $c_{k-1} \le c_k$ and $4 \le \tilde{\gamma}_{k,i} \le c_k$ for $k \ge m^*(K)$.

(4) For $f(x) := \frac{\sqrt{x}}{g(x)}$ with $g(x) := \log\log(x+100)$ on $[1, \infty)$,
$$f'(x) = \frac{1}{2\sqrt{x}\,g(x)}\left(1 - \frac{2x}{(x+100)\log(x+100)\log\log(x+100)}\right).$$
Since $\frac{x}{x+100} < 1$, $\log(x+100) \ge \log(101) > 4$, and $\log\log(x+100) \ge \log\log(101) > 1$, the subtracted fraction is strictly below $1/2$, so $0 < f'(x) < \frac{1}{2\sqrt{x}\,g(x)}$. The Mean Value Theorem and monotonicity of $\sqrt{x}\,g(x)$ yield $0 < b_{t+1} - b_t < \frac{1}{2\sqrt{t}\,g(t)}$. Moreover $b_1 = 1/\log\log(101) < 1 < 6 = \sqrt{U_1}$ and $U_{t+1} \ge U_t$ since $z(p_t) \ge 0$.

(5) Setting $A_i = \hat{L}_{t-1,i} - \lambda > 0$ for $\lambda < \min_i \hat{L}_{t-1,i}$, the KKT equation $\frac{\beta_t}{\sqrt{p_i}} + \frac{\gamma_{t,i}}{p_i} = A_i$ has unique positive solution $p_i(\lambda) = \big(\frac{\beta_t + \sqrt{\beta_t^2 + 4\gamma_{t,i} A_i}}{2A_i}\big)^2$ (valid for both $\gamma_{t,i} = 0$ and $\gamma_{t,i} > 0$). The sum $\lambda \mapsto \sum_{i=1}^K p_i(\lambda)$ is continuous and strictly increasing on $(-\infty, \min_i \hat{L}_{t-1,i})$, taking values $< 1$ as $\lambda \to -\infty$ and $> 1$ at $\lambda = \min_i \hat{L}_{t-1,i} - \beta_t/2$, yielding a unique $\lambda_t$ and hence a unique interior minimizer $p_t \in \mathrm{int}(\Delta_K)$ by strict convexity (`ftrl_is_minimizer`). $\blacksquare$

---

## 4. Core FTRL Decomposition and Elementary Inequalities

Write $\Psi_t(p) = \beta_t \Psi_{\mathrm{Ts}}(p) + \Psi_{\mathrm{LB},t}(p)$, where $\Psi_{\mathrm{Ts}}(p) := 2 - 2\sum_{i=1}^K \sqrt{p_i} = -2z(p)$ and $\Psi_{\mathrm{LB},t}(p) := -\sum_{i=1}^K \gamma_{t,i}\log p_i$. Its separable Bregman divergence on $\mathrm{int}(\Delta_K)$ is
$$D_{\Psi_t}(q, p) = \sum_{i=1}^K \Big(\beta_t\, d_{\mathrm{Ts}}(q_i, p_i) + \gamma_{t,i}\, d_{\mathrm{LB}}(q_i, p_i)\Big),$$
where $d_{\mathrm{Ts}}(q, p) := 2(-\sqrt{q} + \sqrt{p} + \frac{q-p}{2\sqrt{p}}) = \frac{(\sqrt{q}-\sqrt{p})^2}{\sqrt{p}} \ge 0$ and $d_{\mathrm{LB}}(q, p) := \frac{q}{p} - 1 - \log\frac{q}{p} \ge 0$.

**Lemma 2 (Pathwise Time-Varying FTRL Regret Identity).** *For every horizon $T \ge 1$ (in epoch $m = k(T)$), every $q \in \mathrm{int}(\Delta_K)$, and every sample path of Policy $\Pi_K$,*
$$\sum_{t=1}^T \langle \hat{\ell}_t, p_t - q \rangle \le \Psi_{\mathrm{LB},m}(q) + \mathrm{Pen}_{\mathrm{Ts}}(T) + \sum_{t=1}^T \mathrm{Stab}_t,$$
*where*
$$\mathrm{Pen}_{\mathrm{Ts}}(T) := 2\beta_1 z(p_1) + 2\sum_{t=1}^{T-1} (\beta_{t+1} - \beta_t) z(p_{t+1}), \qquad \mathrm{Stab}_t := \sup_{u \in \mathrm{int}(\Delta_K)} \Big\{\langle \hat{\ell}_t, p_t - u \rangle - D_{\Psi_t}(u, p_t)\Big\}.$$

*Proof.* Set $\Psi_{T+1} := \Psi_T$ and $F_t(u) := \langle \hat{L}_{t-1}, u \rangle + \Psi_t(u)$ with minimizer $p_t \in \mathrm{int}(\Delta_K)$ for $1 \le t \le T+1$. By the KKT Bregman identity $F_t(u) - F_t(p_t) = D_{\Psi_t}(u, p_t)$ for $u \in \mathrm{int}(\Delta_K)$,
$$\langle \hat{\ell}_t, p_t \rangle + F_t(p_t) - F_{t+1}(p_{t+1}) = \big(\langle \hat{\ell}_t, p_t - p_{t+1} \rangle - D_{\Psi_t}(p_{t+1}, p_t)\big) + \big(\Psi_t(p_{t+1}) - \Psi_{t+1}(p_{t+1})\big) \le \mathrm{Stab}_t + \big(\Psi_t(p_{t+1}) - \Psi_{t+1}(p_{t+1})\big).$$
Summing over $t = 1, \dots, T$ and using $F_1(p_1) = \Psi_1(p_1)$, $\Psi_T - \Psi_{T+1} = 0$, and $F_{T+1}(p_{T+1}) \le F_{T+1}(q) = \langle \hat{L}_T, q \rangle + \Psi_T(q)$ gives
$$\sum_{t=1}^T \langle \hat{\ell}_t, p_t - q \rangle \le \Psi_T(q) - \Psi_1(p_1) + \sum_{t=1}^{T-1}\big(\Psi_t(p_{t+1}) - \Psi_{t+1}(p_{t+1})\big) + \sum_{t=1}^T \mathrm{Stab}_t.$$
For the Tsallis terms, $\beta_T \Psi_{\mathrm{Ts}}(q) = -2\beta_T z(q) \le 0$, $-\beta_1 \Psi_{\mathrm{Ts}}(p_1) = 2\beta_1 z(p_1)$, and $(\beta_t - \beta_{t+1})\Psi_{\mathrm{Ts}}(p_{t+1}) = 2(\beta_{t+1} - \beta_t)z(p_{t+1})$. For the log-barrier terms, Lemma 1(3) gives $\gamma_{1,i} = 0$ (as $m^*(K) \ge 6 > 1$), so $\Psi_{\mathrm{LB},1}(p_1) = 0$; and for every $t \ge 1$, $\gamma_{t+1,i} \ge \gamma_{t,i}$ and $\log p_{t+1,i} \le 0$, so
$$\Psi_{\mathrm{LB},t}(p_{t+1}) - \Psi_{\mathrm{LB},t+1}(p_{t+1}) = \sum_{i=1}^K (\gamma_{t+1,i} - \gamma_{t,i})\log p_{t+1,i} \le 0.$$
Dropping these non-positive terms completes the proof. $\blacksquare$

**Lemma 3 (1D Dual Bounds and Log Taylor Inequality).** *For all $p > 0$, $\beta > 0$, $\gamma > 0$, $u > 0$, and $y \in \mathbb{R}$:*
1. *If $\beta + y\sqrt{p} > 0$, then $y(p - u) - \beta\, d_{\mathrm{Ts}}(u, p) \le \dfrac{y^2 p^{3/2}}{\beta + y\sqrt{p}}$.*
2. *If $x := py/\gamma > -1$, then $y(p - u) - \gamma\, d_{\mathrm{LB}}(u, p) \le \gamma\big(x - \log(1 + x)\big)$.*
3. *For all $x \in [-1/4, 1/4]$, $x - \log(1 + x) \le \dfrac{x^2}{2}(1 + |x|)$.*

*Proof.*
(1) Setting $r = \sqrt{p}$, $s = \sqrt{u}$, and $D = \beta + y r > 0$, direct algebra yields $\frac{y^2 r^3}{D} - (y(r^2 - s^2) - \beta\frac{(s-r)^2}{r}) = \frac{(Ds - \beta r)^2}{Dr} \ge 0$.
(2) Applying $\log((1+x)\frac{u}{p}) \le (1+x)\frac{u}{p} - 1$ gives $\log(1+x) + \log\frac{u}{p} \le \frac{u}{p} + x\frac{u}{p} - 1$, which rearranges to $x(1 - \frac{u}{p}) - (\frac{u}{p} - 1 - \log\frac{u}{p}) \le x - \log(1+x)$; multiplying by $\gamma > 0$ yields (2).
(3) For $x \in [0, 1/4]$, $f(t) := \frac{t^2}{2} - (t - \log(1+t))$ satisfies $f(0) = 0$ and $f'(t) = \frac{t^2}{1+t} \ge 0$, so $x - \log(1+x) \le \frac{x^2}{2} \le \frac{x^2}{2}(1 + |x|)$. For $x = -a$ with $a \in (0, 1/4]$, $g(t) := \frac{t^2}{2} + \frac{t^3}{2} + t + \log(1 - t)$ satisfies $g(0) = 0$ and $g'(t) = \frac{t^2(1 - 3t)}{2(1 - t)} \ge 0$ on $[0, 1/4]$, so $-a - \log(1 - a) \le \frac{a^2}{2}(1 + a)$. $\blacksquare$

**Lemma 4 (Simplex Identities).** *For every $p \in \Delta_K$:*
1. *Let $i_0 \in \arg\max_{i \in [K]} p_i$. Then $z(p) \ge \frac{1}{2}\sum_{i \ne i_0}\sqrt{p_i}$. Moreover, if $p_{i_0} < 1/2$, then $\sum_{i=1}^K \sqrt{p_i} \le (2 + \sqrt{2})\,z(p)$.*
2. *For every $i^* \in [K]$, $z(p) \le \sum_{i \ne i^*}\sqrt{p_i} \le \sqrt{K}\sqrt{1 - p_{i^*}}$.*
3. *For every $\gamma \in \mathbb{R}_{>0}^K$ and $i^* \in [K]$, letting $v_i := p_i^2/\gamma_i$ and $V := \sum_{j=1}^K v_j$,*
   $$\sum_{i=1}^K \frac{p_i}{\gamma_i}\left(1 - \frac{v_i}{V}\right) \le \sum_{i \ne i^*} \frac{p_i}{\gamma_i}\left(1 + \frac{1}{2}\sqrt{\frac{\gamma_i}{\gamma_{i^*}}}\right).$$

*Proof.*
(1) $1 - \sqrt{p_{i_0}} = \frac{\sum_{i \ne i_0} p_i}{1 + \sqrt{p_{i_0}}} \le \frac{\sqrt{p_{i_0}}}{1 + \sqrt{p_{i_0}}}\sum_{i \ne i_0}\sqrt{p_i} \le \frac{1}{2}\sum_{i \ne i_0}\sqrt{p_i}$, so $z(p) = \sum_{i \ne i_0}\sqrt{p_i} - (1 - \sqrt{p_{i_0}}) \ge \frac{1}{2}\sum_{i \ne i_0}\sqrt{p_i}$. If $p_{i_0} < 1/2$, then for every $i \in [K]$ we have $(\sqrt{2}\,p_i)^2 = 2 p_i^2 \le p_i$ (avoiding any division by $0$ on $\partial\Delta_K$), hence $\sqrt{p_i} \ge \sqrt{2}\,p_i$ and $\sum_{i=1}^K \sqrt{p_i} \ge \sqrt{2}\sum_{i=1}^K p_i = \sqrt{2}$, so $(2 + \sqrt{2})z(p) = (2 + \sqrt{2})(\sum \sqrt{p_i} - 1) \ge \sum \sqrt{p_i}$.
(2) $z(p) = \sum_{i \ne i^*}\sqrt{p_i} - (1 - \sqrt{p_{i^*}}) \le \sum_{i \ne i^*}\sqrt{p_i} \le \sqrt{K}\sqrt{1 - p_{i^*}}$ by Cauchy–Schwarz (using $|[K]\setminus\{i^*\}| = K - 1 \le K$).
(3) For $i \ne i^*$, $1 - v_i/V \le 1$. For $i = i^*$,
$$\frac{p_{i^*}}{\gamma_{i^*}}\left(1 - \frac{v_{i^*}}{V}\right) = \sum_{j \ne i^*} \frac{(p_{i^*}/\gamma_{i^*})v_j}{V} \le \sum_{j \ne i^*} \frac{(p_{i^*}/\gamma_{i^*})v_j}{2\sqrt{v_{i^*} v_j}} = \sum_{j \ne i^*} \frac{p_j}{2\sqrt{\gamma_j\gamma_{i^*}}},$$
where terms with $p_{i^*} = 0$ or $p_j = 0$ hold trivially, and otherwise $V \ge v_{i^*} + v_j \ge 2\sqrt{v_{i^*} v_j} = 2\frac{p_{i^*} p_j}{\sqrt{\gamma_{i^*}\gamma_j}}$. Summing over all $i \in [K]$ yields (3). $\blacksquare$

---

## 5. Proof of Theorem 1(1): Minimax Adversarial Robustness

**Lemma 5 (Unified Adversarial Stability Bound).** *For every $K \ge 2$, every adaptive adversary, and every round $t \ge 1$,*
$$\mathbb{E}\big[\mathrm{Stab}_t \,\big|\, \mathcal{H}_{t-1}\big] \le \frac{7\,z(p_t)}{\beta_t}.$$

*Proof.* Condition on $\mathcal{H}_{t-1}$, so $p_t, \tilde{p}_t, \beta_t, \gamma_t, B_t, \ell_t$ are fixed, with $\beta_t \ge 6$ (Lemma 1(4)) and $\varepsilon_t \le 1/4$, hence $p_{t,i}/\tilde{p}_{t,i} \le \frac{1}{1-\varepsilon_t} \le \frac{4}{3}$ for all $i \in [K]$. For any scalar shift $c \in \mathbb{R}$ (possibly depending on $I_t$ and $\mathcal{H}_{t-1}$) and any $u \in \mathrm{int}(\Delta_K)$, writing $y_i := \hat{\ell}_{t,i} - c$ gives
$$\langle \hat{\ell}_t, p_t - u \rangle - D_{\Psi_t}(u, p_t) = \sum_{i=1}^K \Big(y_i(p_{t,i} - u_i) - \big(\beta_t d_{\mathrm{Ts}}(u_i, p_{t,i}) + \gamma_{t,i} d_{\mathrm{LB}}(u_i, p_{t,i})\big)\Big).$$
Each coordinatewise summand can be bounded independently by dropping either the nonnegative log-barrier term (using Lemma 3(1)) or, when $\gamma_{t,i} \ge 4$, dropping the nonnegative Tsallis term (using Lemma 3(2)–(3)), without forming any ill-posed supremum when $\gamma_{t,i} = 0$.

First, for the diagonal term $I_t = i$ with $c = B_t$ and $y_i = (\ell_{t,i} - B_t)/\tilde{p}_{t,i}$:
- If $k(t) < m^*(K)$, then $B_t = 0$ and $\ell_{t,i} \in [0, 1]$, so $y_i \ge 0$ and $\beta_t + y_i\sqrt{p_{t,i}} \ge \beta_t$. Lemma 3(1) gives $\tilde{p}_{t,i} \cdot \frac{(\ell_{t,i}/\tilde{p}_{t,i})^2 p_{t,i}^{3/2}}{\beta_t} \le \frac{4\sqrt{p_{t,i}}}{3\beta_t}$.
- If $k(t) \ge m^*(K)$, then $B_t = 1/2$, $\gamma_{t,i} \ge 4$, and $|d_i| := |\ell_{t,i} - 1/2| \le 1/2$:
  - When $p_{t,i} \ge 4/\beta_t^2$, $|y_i|\sqrt{p_{t,i}} \le \frac{1/2}{\frac{3}{4}p_{t,i}}\sqrt{p_{t,i}} \le \frac{1}{3}\beta_t$, so $\beta_t + y_i\sqrt{p_{t,i}} \ge \frac{2}{3}\beta_t$, and Lemma 3(1) gives $\le \frac{\sqrt{p_{t,i}}}{2\beta_t} \le \frac{4\sqrt{p_{t,i}}}{3\beta_t}$.
  - When $p_{t,i} < 4/\beta_t^2$, $|x_i| := \frac{p_{t,i}|d_i|}{\tilde{p}_{t,i}\gamma_{t,i}} \le \frac{4}{3}\cdot\frac{1}{8} = \frac{1}{6} < \frac{1}{4}$, so Lemma 3(2)–(3) yields $\tilde{p}_{t,i}\gamma_{t,i}\frac{x_i^2}{2}\cdot\frac{7}{6} \le \frac{7}{144}p_{t,i} < \frac{7}{72}\frac{\sqrt{p_{t,i}}}{\beta_t} < \frac{\sqrt{p_{t,i}}}{2\beta_t} \le \frac{4\sqrt{p_{t,i}}}{3\beta_t}$.
Thus in every epoch regime, $\tilde{p}_{t,j}\,\mathrm{Stab}_t(I_t = j) \le \frac{4\sqrt{p_{t,j}}}{3\beta_t}$ for every arm $j \in [K]$.

Let $i_0 \in \arg\max_{i \in [K]} p_{t,i}$:
- **Subcase A ($p_{t,i_0} < 1/2$):** Summing over all $j \in [K]$ and applying Lemma 4(1) gives
  $$\mathbb{E}[\mathrm{Stab}_t \mid \mathcal{H}_{t-1}] \le \frac{4}{3\beta_t}\sum_{j=1}^K \sqrt{p_{t,j}} \le \frac{4(2+\sqrt{2})}{3}\frac{z(p_t)}{\beta_t} < \frac{7\,z(p_t)}{\beta_t}.$$
- **Subcase B ($p_{t,i_0} \ge 1/2$):** Use the bound $\frac{4\sqrt{p_{t,j}}}{3\beta_t}$ for all $j \ne i_0$. For $I_t = i_0$, choose the shift $c_0 = B_t + \frac{d_{i_0}}{\tilde{p}_{t,i_0}}$, where $d_{i_0} := \ell_{t,i_0} - B_t$ satisfies $|d_{i_0}| \le 1$. Then $y_{i_0} = 0$, while for every $i \ne i_0$, $y_i = -d_{i_0}/\tilde{p}_{t,i_0}$. Since $\tilde{p}_{t,i_0} \ge \frac{3}{4} p_{t,i_0} \ge \frac{3}{8}$ and $p_{t,i} \le 1 - p_{t,i_0} \le \frac{1}{2}$, we have $\sqrt{p_{t,i}} \le \frac{3}{4}$ and $|y_i|\sqrt{p_{t,i}} \le \frac{8}{3}\cdot\frac{3}{4} = 2 \le \frac{1}{3}\beta_t$, so $\beta_t + y_i\sqrt{p_{t,i}} \ge \frac{2}{3}\beta_t$. By Lemma 3(1),
  $$\tilde{p}_{t,i_0}\,\mathrm{Stab}_t(I_t = i_0) \le \sum_{i \ne i_0} \frac{d_{i_0}^2}{\tilde{p}_{t,i_0}}\cdot\frac{p_{t,i}^{3/2}}{\frac{2}{3}\beta_t} \le \sum_{i \ne i_0} \frac{4 p_{t,i}^{3/2}}{\beta_t} \le \sum_{i \ne i_0} \frac{2\sqrt{p_{t,i}}}{\beta_t}.$$
  Summing over $I_t = i_0$ and all $I_t = j \ne i_0$, then applying Lemma 4(1) ($\sum_{i \ne i_0}\sqrt{p_{t,i}} \le 2z(p_t)$), gives
  $$\mathbb{E}[\mathrm{Stab}_t \mid \mathcal{H}_{t-1}] \le \left(2 + \frac{4}{3}\right)\frac{\sum_{i \ne i_0}\sqrt{p_{t,i}}}{\beta_t} \le \frac{20}{3}\frac{z(p_t)}{\beta_t} \le \frac{7\,z(p_t)}{\beta_t}. \quad \blacksquare$$

**Lemma 6 (Exploration Floor Sum Bounds).** *For every integer $N \ge 1$, $\sum_{t=1}^N \varepsilon_t \le 1 + 2\sqrt{\log(N + 1)}$. Furthermore, for every integer $N \ge 256$, $\sum_{t=1}^N \varepsilon_t \ge \frac{1}{2}\sqrt{\log N}$.*

*Proof.* For $N \le 2$, $\sum_{t=1}^N \varepsilon_t \le N/4 \le 1$. For $N \ge 3$ and $a \ge 2$, the Mean Value Theorem on $x \mapsto 2\sqrt{\log x}$ yields $\frac{1}{(a+1)\sqrt{\log(a+1)}} \le 2\sqrt{\log(a+1)} - 2\sqrt{\log a} \le \frac{1}{a\sqrt{\log a}}$. Summing the left inequality over $a = 2, \dots, N-1$ gives
$$\sum_{t=1}^N \varepsilon_t \le \frac{1}{4} + \frac{1}{4} + \sum_{t=3}^N \frac{1}{t\sqrt{\log t}} \le \frac{1}{2} + 2\sqrt{\log N} - 2\sqrt{\log 2} \le 1 + 2\sqrt{\log(N+1)}.$$
For the lower bound ($N \ge 256$), every $t \ge 10$ satisfies $t + 10 \le t^2$, hence $\log(t+10) \le 2\log t$ and $\varepsilon_t = \frac{1}{t\sqrt{\log(t+10)}} \ge \frac{1}{\sqrt{2}\,t\sqrt{\log t}}$. Summing the right MVT inequality over $t = 10, \dots, N$ gives
$$\sum_{t=1}^N \varepsilon_t \ge \frac{1}{\sqrt{2}}\sum_{t=10}^N \big(2\sqrt{\log(t+1)} - 2\sqrt{\log t}\big) = \sqrt{2}\big(\sqrt{\log(N+1)} - \sqrt{\log 10}\big).$$
Since $\log 256 = 8\log 2 > 5.544$ and $\log 10 < 2.304$, we have $\frac{\sqrt{\log 10}}{\sqrt{\log N}} \le \frac{\sqrt{\log 10}}{\sqrt{\log 256}} < 0.645 < 1 - \frac{1}{2\sqrt{2}}$, so $\sqrt{2}(\sqrt{\log(N+1)} - \sqrt{\log 10}) \ge \sqrt{2}(1 - 0.645)\sqrt{\log N} \ge \frac{1}{2}\sqrt{\log N}$. $\blacksquare$

*Proof of Theorem 1(1).* By conditioning on $\xi_{\mathrm{adv}}$, it suffices to prove the bound for every deterministic adaptive adversary, every horizon $T \ge 1$, and every fixed comparator arm $i^* \in [K]$. Let $m = k(T)$ and define the deterministic interior comparator $q := (1 - \frac{1}{T})e_{i^*} + \frac{1}{KT}\mathbf{1} \in \mathrm{int}(\Delta_K)$. Unbiasedness $\mathbb{E}[\hat{\ell}_t \mid \mathcal{H}_{t-1}] = \ell_t$, $\langle \ell_t, \tilde{p}_t \rangle \le \langle \ell_t, p_t \rangle + \varepsilon_t$, and $\langle \ell_t, q - e_{i^*} \rangle \le 1/T$ give
$$\mathbb{E}\!\left[\sum_{t=1}^T (\ell_{t, I_t} - \ell_{t, i^*})\right] \le \sum_{t=1}^T \varepsilon_t + 1 + \mathbb{E}\!\left[\sum_{t=1}^T \langle \hat{\ell}_t, p_t - q \rangle\right].$$
Applying Lemma 2 and bounding each term:
1. **Exploration floor and discretization:** By Lemma 6, $\sum_{t=1}^T \varepsilon_t + 1 \le 2 + 2\sqrt{\log(T+1)} \le 4\sqrt{KT}$.
2. **Log-Barrier penalty:** If $m < m^*(K)$, $\Psi_{\mathrm{LB},m}(q) = 0$. If $m \ge m^*(K)$, Lemma 1(1)–(3) yields $T > T_{m-1} > 256 K$, so $KT < T^2 \le (T_m + 2)^2$, $\log(KT) \le 2\log(T_m + 2)$, $-\log(1 - 1/T) \le 2/T$, and $\gamma_{m,i} \le c_m \le h_m(K) = \frac{\sqrt{T_{m-1}}}{4\sqrt{K}\log(T_m+2)}$. Hence
   $$\Psi_{\mathrm{LB},m}(q) \le \frac{2 c_m}{T} + K c_m \cdot 2\log(T_m + 2) \le \frac{1}{2}\sqrt{KT} + \frac{1}{2}\sqrt{K T_{m-1}} \le \frac{3}{2}\sqrt{KT}.$$
3. **Tsallis penalty:** Since $0 \le \beta_{t+1} - \beta_t \le (\sqrt{U_{t+1}} - \sqrt{U_t}) + (b_{t+1} - b_t)$, $z(p) \le \sqrt{K}$, $\beta_1 = 6$, and $U_T \le 36 + T$ (giving $\sqrt{U_T} - 6 \le \sqrt{T}$ and $b_T \le \sqrt{T}$),
   $$\mathrm{Pen}_{\mathrm{Ts}}(T) \le 12\sqrt{K} + 2\sqrt{K}(\sqrt{U_T} - 6 + b_T - b_1) \le 16\sqrt{KT}.$$
4. **Stability sum:** Writing $\Delta U_t := U_{t+1} - U_t = z(p_t)/\sqrt{K} \in [0, 1]$, we have $U_{t+1} \le \frac{37}{36} U_t$, so $\frac{1}{\sqrt{U_t}} \le \sqrt{\frac{37}{36}}\frac{1}{\sqrt{U_{t+1}}}$ and $\frac{\Delta U_t}{\sqrt{U_{t+1}}} \le 2(\sqrt{U_{t+1}} - \sqrt{U_t})$. Applying Lemma 5 and $\beta_t \ge \sqrt{U_t}$ gives
   $$\sum_{t=1}^T \mathbb{E}[\mathrm{Stab}_t] \le 14\sqrt{\frac{37}{36}}\sqrt{K}\,\mathbb{E}[\sqrt{U_{T+1}} - 6] \le 15\sqrt{KT}.$$
Summing (1)–(4) gives $(4 + 1.5 + 16 + 15)\sqrt{KT} = 36.5\sqrt{KT} \le 50\sqrt{KT}$ for all $i^* \in [K]$, $T \ge 1$, $K \ge 2$, and all adaptive adversaries. $\blacksquare$

---

## 6. Proof of Theorem 1(2)–(3): Stochastic Regret and Exact Constant $1/2$

Fix $K \ge 2$ and an i.i.d. law $\nu$ on $[0, 1]^K$ with unique best arm $i^*$, gaps $\Delta_i = \mu_i - \mu_{i^*} > 0$ ($i \ne i^*$), $\Delta_{\min} := \min_{i \ne i^*} \Delta_i > 0$, and $\delta := \|\Delta\|_\infty = \max_{i \ne i^*} \Delta_i \in (0, 1]$. Define the pathwise and expected internal regrets
$$\hat{R}_T^{\mathrm{int}} := \sum_{t=1}^T \sum_{i \ne i^*} \Delta_i p_{t,i}, \qquad R_T^{\mathrm{int}} := \mathbb{E}[\hat{R}_T^{\mathrm{int}}], \qquad S_T := \sum_{t=1}^T (1 - p_{t,i^*}) = \sum_{t=1}^T \sum_{i \ne i^*} p_{t,i}.$$
Then $\Delta_{\min} S_T \le \hat{R}_T^{\mathrm{int}}$, and by Lemma 6, $R(T) \le R_T^{\mathrm{int}} + 1 + 2\sqrt{\log(T+1)}$.

**Lemma 7 (Pathwise Stochastic Ada-Tsallis Penalty Bound).** *For every horizon $T \ge 2$, every $\eta > 0$, and every sample path of Policy $\Pi_K$,*
$$\mathrm{Pen}_{\mathrm{Ts}}(T) \le \eta\,\hat{R}_T^{\mathrm{int}} + 77\sqrt{K} + \frac{I_T}{2\eta}\sum_{i \ne i^*} \frac{1}{\Delta_i} + \frac{8K(\log\log(T+100))^2}{\eta \Delta_{\min}},$$
*where $I_T := \sum_{t=1}^{T-1} \frac{1}{t(\log\log(t+100))^2}$ satisfies $\lim_{T\to\infty} I_T/\log T = 0$ and $\lim_{T\to\infty} (\log\log(T+100))^2/\log T = 0$.*

*Proof.* Partition $\{1, \dots, T-1\}$ into $A_b := \{t : \sqrt{U_{t+1}} \le b_{t+1}\}$ and $A_U := \{t : \sqrt{U_{t+1}} > b_{t+1}\}$.
- **On $A_b$:** Since $\beta_{t+1} = b_{t+1}$ and $\beta_t \ge b_t$, Lemma 1(4) gives $2(\beta_{t+1} - \beta_t) \le \frac{1}{\sqrt{t}\log\log(t+100)} =: w_t^{-1}$. By Lemma 4(2) and weighted AM–GM ($\sqrt{p_{t+1,i}}\,w_t^{-1} \le \frac{\eta}{2}\Delta_i p_{t+1,i} + \frac{1}{2\eta\Delta_i w_t^2}$),
  $$2\sum_{t \in A_b} (\beta_{t+1} - \beta_t)z(p_{t+1}) \le \frac{\eta}{2}\hat{R}_T^{\mathrm{int}} + \frac{I_T}{2\eta}\sum_{i \ne i^*} \frac{1}{\Delta_i}.$$
- **On $A_U$:** Let $\tau := \max\{s \in \{1, \dots, T\} : \sqrt{U_s} > b_s\}$ (well-defined since $\sqrt{U_1} = 6 > b_1$). Then $t + 1 \le \tau$ and $\beta_{t+1} - \beta_t \le \sqrt{U_{t+1}} - \sqrt{U_t}$ for all $t \in A_U$, so telescoping yields $2\sum_{t \in A_U} (\beta_{t+1} - \beta_t)z(p_{t+1}) \le 2\sqrt{K}\sqrt{U_\tau}$.
  - If $\tau < 1000$, then $U_\tau \le 36 + 1000 = 1036$, so $2\sqrt{K}\sqrt{U_\tau} \le 65\sqrt{K}$.
  - If $\tau \ge 1000$, then $\log\log(1100) < 3$ implies $U_\tau > b_\tau^2 \ge b_{1000}^2 = \frac{1000}{(\log\log 1100)^2} > 72 = 2 U_1$, so $U_1 < \frac{1}{2}U_\tau$. On the other hand, Lemma 4(2) and Cauchy–Schwarz give $U_\tau \le U_1 + \sum_{s=1}^{\tau-1}\sqrt{1 - p_{s,i^*}} \le U_1 + \sqrt{(\tau-1) S_T}$, whence $U_\tau < 2\sqrt{(\tau-1) S_T}$. Combining with $U_\tau > \frac{\tau-1}{(\log\log(T+100))^2}$ gives $\sqrt{\tau-1} < 2(\log\log(T+100))^2\sqrt{S_T}$ and hence $U_\tau < 4(\log\log(T+100))^2 S_T$. Applying AM–GM to $2\sqrt{K}\sqrt{U_\tau} \le 4\sqrt{K}\log\log(T+100)\sqrt{S_T}$ with weight $\frac{\eta}{2}\Delta_{\min}$ yields
    $$2\sqrt{K}\sqrt{U_\tau} \le \frac{\eta}{2}\Delta_{\min} S_T + \frac{8K(\log\log(T+100))^2}{\eta\Delta_{\min}} \le \frac{\eta}{2}\hat{R}_T^{\mathrm{int}} + \frac{8K(\log\log(T+100))^2}{\eta\Delta_{\min}}.$$
Adding $2\beta_1 z(p_1) \le 12\sqrt{K}$ completes the pathwise inequality ($12 + 65 = 77$). For the limits: given $\varepsilon > 0$, choosing $M$ with $(\log\log(M+100))^{-2} \le \varepsilon/2$ bounds $I_T \le M + \frac{\varepsilon}{2}\log T$ via the harmonic sum $\sum_{t=M+1}^{T-1} 1/t \le \log T$, proving $I_T/\log T \to 0$; and $(\log u)^2 \le 16\sqrt{u}$ for $u > 1$ gives $(\log\log(T+100))^2/\log T \le 16\sqrt{2/\log T} \to 0$. $\blacksquare$

**Lemma 8 (Exact Simplex Log-Barrier Stability Bound).** *For any round $t$ in epoch $k \ge m^*(K)$ (so $B_t = 1/2$ and $\gamma_{k,i} \ge 4$ for all $i \in [K]$), define*
$$\chi_{k,t} := \max\!\left\{\max_{i \in [K]} \frac{1}{2(1-\varepsilon_t)\gamma_{k,i}},\; \max_{i, j \in [K]} \frac{1}{4(1-\varepsilon_t)\sqrt{\gamma_{k,i}\gamma_{k,j}}}\right\} \le \frac{1}{6}.$$
*Then for every loss vector $\ell_t \in [0, 1]^K$ and every arm $i^* \in [K]$,*
$$\mathbb{E}\big[\mathrm{Stab}_t \,\big|\, \mathcal{H}_{t-1}\big] \le \frac{1 + \chi_{k,t}}{8(1 - \varepsilon_t)}\sum_{i \ne i^*} p_{t,i}\left(\frac{1}{\gamma_{k,i}} + \frac{1}{2\sqrt{\gamma_{k,i}\gamma_{k,i^*}}}\right).$$

*Proof.* Condition on $\mathcal{H}_{t-1}$. Drop the nonnegative Tsallis Bregman divergence $\beta_t D_{\Psi_{\mathrm{Ts}}}(u, p_t)$. Set $v_i := p_{t,i}^2/\gamma_{k,i}$, $V := \sum_{j=1}^K v_j$, and choose the variance-minimizing shift
$$c^* := \frac{v_{I_t}}{V}\cdot\frac{\ell_{t,I_t} - 1/2}{\tilde{p}_{t,I_t}}, \qquad y_i := \frac{\ell_{t,i} - 1/2}{\tilde{p}_{t,i}}\mathbf{1}\{I_t = i\} - c^*, \qquad x_i := \frac{p_{t,i} y_i}{\gamma_{k,i}}.$$
Using $|\ell_{t,I_t} - 1/2| \le 1/2$, $p_{t,j}/\tilde{p}_{t,j} \le 1/(1-\varepsilon_t)$, and $\frac{\sqrt{v_i v_{I_t}}}{V} \le \frac{1}{2}$ (for $i \ne I_t$):
- For $i = I_t$: $|x_{I_t}| \le \frac{1}{2(1-\varepsilon_t)\gamma_{k,I_t}} \le \chi_{k,t}$.
- For $i \ne I_t$: $|x_i| = \frac{p_{t,I_t}}{\tilde{p}_{t,I_t}}\cdot\frac{|\ell_{t,I_t}-1/2|}{\sqrt{\gamma_{k,i}\gamma_{k,I_t}}}\cdot\frac{\sqrt{v_i v_{I_t}}}{V} \le \frac{1}{4(1-\varepsilon_t)\sqrt{\gamma_{k,i}\gamma_{k,I_t}}} \le \chi_{k,t}$.
Since $\varepsilon_t \le 1/4$ and $\gamma_{k,j} \ge 4$, $\chi_{k,t} \le \frac{1}{6} < \frac{1}{4}$. Lemma 3(2)–(3) yields
$$\mathrm{Stab}_t \le \frac{1 + \chi_{k,t}}{2}\sum_{i=1}^K v_i y_i^2 = \frac{1 + \chi_{k,t}}{2}\cdot\frac{(\ell_{t,I_t} - 1/2)^2}{\tilde{p}_{t,I_t}^2}\, v_{I_t}\left(1 - \frac{v_{I_t}}{V}\right).$$
Taking expectation over $I_t \sim \tilde{p}_t$, using $(\ell_{t,i} - 1/2)^2 \le 1/4$, $p_{t,i}/\tilde{p}_{t,i} \le 1/(1-\varepsilon_t)$, and Lemma 4(3) completes the proof. $\blacksquare$

**Lemma 9 (Epoch Concentration and Pull-Count Floor).** *For each epoch $k \ge m^*(K)$, set $M_{k-1} := \frac{1}{K}\sum_{t=1}^{T_{k-1}} \varepsilon_t$ and define the $\mathcal{H}_{T_{k-1}}$-measurable events*
$$\mathcal{G}_k := \big\{\forall i \in [K]:\; |\hat{\mu}_{k,i} - \mu_i| \le r_{k,i}\big\}, \qquad \mathcal{N}_k := \big\{\forall i \in [K]:\; N_i(T_{k-1}) \ge \tfrac{1}{2} M_{k-1}\big\}, \qquad \mathcal{E}_k := \mathcal{G}_k \cap \mathcal{N}_k.$$
*Then:*
1. *$\mathbb{P}(\mathcal{G}_k^c) < 2^{-k}$, $\mathbb{P}(\mathcal{N}_k^c) \le K\exp(-0.15 M_{k-1})$, and $M_{k-1} \ge \frac{\sqrt{\log 2}}{2K}\,2^{(k-1)/2}$.*
2. *$\lim_{k\to\infty} (\log\log(T_k + 100))^2 \mathbb{P}(\mathcal{E}_k^c) = 0$.*
3. *For $k \ge m^*(K)$ with $M_{k-1} \ge 2$, define $\rho_k := \sqrt{\frac{\log(K \cdot 2^k \cdot M_{k-1}^2)}{M_{k-1}}}$. Then $\lim_{k\to\infty} \rho_k = 0$, $\lim_{k\to\infty} \rho_k c_k = 0$, and on $\mathcal{E}_k$:*
   - *$r_{k,i} \le \rho_k$ and $\Delta_i \le \overline{\Delta}_{k,i} \le \Delta_i + 4\rho_k$ for all $i \in [K]$;*
   - *whenever $16\rho_k c_k \le 1$, $\gamma_{k,i^*} = c_k$ and $\gamma_{k,i} \ge \min\!\big(c_k, \max(4, \frac{1}{4(\Delta_i + 4\rho_k)})\big)$ for all $i \in [K]$.*

*Proof.*
(1) For any arm $i \in [K]$ and any $\lambda \in \mathbb{R}$, since $\ell_{t,i} \in [0, 1]$ has $1/4$-sub-Gaussian MGF $\mathbb{E}[e^{\lambda(\ell_{t,i}-\mu_i)}] \le e^{\lambda^2/8}$ (Hoeffding's lemma), induction on $T$ via Fubini peel-off on the product law $\nu^{\otimes T}$ proves the stopped exponential supermartingale bound
$$\mathbb{E}\!\left[\exp\!\Big(\lambda\big(S_i(T) - \mu_i N_i(T)\big) - \frac{\lambda^2}{8} N_i(T)\Big)\right] \le 1.$$
Applying this at $T = T_{k-1}$ with $\lambda = \pm 4 r_{k,n}$ where $r_{k,n} := \sqrt{\frac{\log(D_n)}{2n}}$ and $D_n := 4K \cdot 2^k n^2$: whenever $N_i(T_{k-1}) = n \ge 1$ and $|S_i(T_{k-1}) - \mu_i n| > n r_{k,n}$, one of the two exponentials exceeds $D_n$. (When $N_i(T_{k-1}) = 0$, $|\frac{1}{2} - \mu_i| \le \frac{1}{2} < \sqrt{\frac{\log(4K\cdot 2^k)}{2}} = r_{k,i}$ holds deterministically.) Summing over all $i \in [K]$ and $1 \le n \le T_{k-1}$ and using $\sum_{n=1}^{T_{k-1}} \frac{1}{n^2} < 2$ gives
$$\mathbb{P}(\mathcal{G}_k^c) \le \sum_{i=1}^K \sum_{n=1}^{T_{k-1}} \frac{2}{4K \cdot 2^k n^2} = \frac{2^{-k}}{2}\sum_{n=1}^{T_{k-1}} \frac{1}{n^2} < 2^{-k}.$$
For $\mathcal{N}_k^c$, let $Z_t := \mathbf{1}\{I_t = i\}$. Since $\tilde{p}_{t,i} \ge \varepsilon_t/K$, induction on $t$ with $\lambda = \log 2$ uses $\mathbb{E}[e^{-\lambda Z_t} \mid \mathcal{H}_{t-1}] = 1 - \frac{1}{2}\tilde{p}_{t,i} \le \exp(-\frac{\varepsilon_t}{2K})$ to give $\mathbb{E}[e^{-(\log 2) N_i(T_{k-1})}] \le \exp(-\frac{1}{2} M_{k-1})$. Markov's inequality and $\frac{1 - \log 2}{2} > 0.15$ yield $\mathbb{P}(N_i(T_{k-1}) < \frac{1}{2} M_{k-1}) \le \exp(-0.15 M_{k-1})$, and a union bound gives $\mathbb{P}(\mathcal{N}_k^c) \le K\exp(-0.15 M_{k-1})$. The lower bound on $M_{k-1}$ follows from Lemma 6 since $T_{k-1} \ge T_5 = 2^{32} \ge 256$.

(2) Immediate from (1) since $\log\log(T_k + 100) \le k$ for $k \ge 10$ while $M_{k-1}$ grows exponentially in $k$.

(3) For $A := 4K\cdot 2^k > e^2$, $x \mapsto \frac{\log(Ax^2)}{2x}$ is decreasing on $[1, \infty)$ (derivative $\frac{2 - \log(Ax^2)}{2x^2} < 0$). On $\mathcal{N}_k$ (with $M_{k-1} \ge 2$), $N_i(T_{k-1}) \ge \frac{1}{2} M_{k-1} \ge 1$, giving $r_{k,i} \le \rho_k$. Since $M_{k-1}$ grows faster than any polynomial in $k$, $\rho_k k \to 0$ and hence $\rho_k \to 0$ and $\rho_k c_k \to 0$. On $\mathcal{E}_k = \mathcal{G}_k \cap \mathcal{N}_k$:
$$\overline{\Delta}_{k,i} \ge (\hat{\mu}_{k,i} + r_{k,i}) - (\hat{\mu}_{k,i^*} - r_{k,i^*}) \ge \mu_i - \mu_{i^*} = \Delta_i, \qquad \overline{\Delta}_{k,i} \le \max_{j \in [K]} (\mu_i - \mu_j + 4\rho_k)_+ = \Delta_i + 4\rho_k.$$
Substituting into $\tilde{\gamma}_{k,i}$ and using $\gamma_{k,i} \ge \tilde{\gamma}_{k,i}$ (with $\Delta_{i^*} = 0$ and $16\rho_k c_k \le 1 \implies \frac{1}{4(4\rho_k)} \ge c_k$) completes (3). $\blacksquare$

**Lemma 10 (Expected Log-Barrier Weight Bound).** *For every epoch $m \ge 1$ and every suboptimal arm $i \ne i^*$,*
$$\mathbb{E}[\gamma_{m,i}] \le 6 + \frac{1}{4\Delta_i}.$$
*Moreover, if $\delta \in (0, 1/20]$ satisfies $\Delta_i \le \delta$, then for every $m \ge 1$,*
$$\mathbb{E}[\gamma_{m,i}] \le \left(\frac{1}{4} + 2^{1 - \frac{1}{4\delta}}\right)\frac{1}{\Delta_i}.$$

*Proof.* Set $m_1 := \min\{k \ge m^*(K) : c_k > \max(4, \frac{1}{4\Delta_i})\}$. By induction on $m \ge 0$, pathwise
$$\gamma_{m,i} \le \max\!\left(4, \frac{1}{4\Delta_i}\right) + \sum_{k=m_1}^m c_k \mathbf{1}\{\mathcal{G}_k^c\}:$$
for $m < m_1$, $\gamma_{m,i} \le c_m \le \max(4, \frac{1}{4\Delta_i})$ deterministically; for $m \ge m_1$, on $\mathcal{G}_m$ we have $\overline{\Delta}_{m,i} \ge \Delta_i$ and hence $\tilde{\gamma}_{m,i} \le \max(4, \frac{1}{4\Delta_i})$, while on $\mathcal{G}_m^c$ we have $\tilde{\gamma}_{m,i} \le c_m$. Taking expectations with $c_k \le k$ and $\mathbb{P}(\mathcal{G}_k^c) < 2^{-k}$ (Lemma 9(1)), and using the finite weighted geometric identity $\sum_{k=M}^m k 2^{-k} \le (M + 1)2^{1 - M}$ (decreasing in $M \ge 2$):
- Since $m_1 \ge m^*(K) \ge 6 \ge 2$, $(m_1 + 1)2^{1 - m_1} \le 3 \cdot 2^{-1} < 2$, giving $\mathbb{E}[\gamma_{m,i}] \le 4 + \frac{1}{4\Delta_i} + 2 = 6 + \frac{1}{4\Delta_i}$.
- If $\Delta_i \le \delta \le 1/20$, then $x := \frac{1}{4\Delta_i} \ge 5 > 4$, so $\max(4, x) = x < c_{m_1} \le m_1$, and monotonicity of $(u + 1)2^{1 - u}$ gives
  $$\sum_{k=m_1}^m k 2^{-k} \le (x + 1)2^{1 - x} \le \frac{1}{\Delta_i}\cdot 2^{1 - \frac{1}{4\delta}},$$
  using $x + 1 = \frac{1}{4\Delta_i} + 1 < \frac{1}{\Delta_i}$ and $x \ge \frac{1}{4\delta}$. Adding $x = \frac{1}{4\Delta_i}$ gives the second bound. $\blacksquare$

### Proof of Theorem 1(2) and 1(3)

Fix $K \ge 2$, an i.i.d. law $\nu$ on $[0, 1]^K$ with unique best arm $i^*$, and $\eta \in (0, 1/20]$. By Lemmas 1 and 9, there exists a finite epoch index $m_2 = m_2(K, \Delta, \eta) \ge m^*(K)$ such that for all $k \ge m_2$:
1. $c_k = k > \max\!\big(4, \frac{1}{4\Delta_{\min}}, \frac{1}{\eta^2 \Delta_{\min}}\big)$, $M_{k-1} \ge 2$, and $16\rho_k c_k \le 1$;
2. $\varepsilon_{T_{k-1}} \le \min(\eta, \frac{1}{100})$;
3. $4\rho_k \le \eta\Delta_{\min}$;
4. $(\log\log(T_k + 100))^2(2^{-k} + K\exp(-0.15 M_{k-1})) \le \frac{\eta}{49}$.

Consider any horizon $T > T_{m_2}$ in epoch $m = k(T) > m_2$. Applying Lemma 2 with deterministic comparator $q = (1 - \frac{1}{T})e_{i^*} + \frac{1}{KT}\mathbf{1}$ and taking expectations gives
$$R_T^{\mathrm{int}} - 1 \le \mathbb{E}[\Psi_{\mathrm{LB},m}(q)] + \mathbb{E}[\mathrm{Pen}_{\mathrm{Ts}}(T)] + \sum_{t=1}^T \mathbb{E}[\mathrm{Stab}_t].$$
Bounding each term:
- **Log-Barrier penalty:** Since $T > T_{m_2} \ge 256$ and $c_m \le h_m(K) \le T/2$, $-\gamma_{m,i^*}\log(q_{i^*}) \le \frac{2c_m}{T} \le 1$, so $\mathbb{E}[\Psi_{\mathrm{LB},m}(q)] \le 1 + \sum_{i \ne i^*} \mathbb{E}[\gamma_{m,i}]\log(KT)$.
- **Tsallis penalty:** By Lemma 7, $\mathbb{E}[\mathrm{Pen}_{\mathrm{Ts}}(T)] \le \eta R_T^{\mathrm{int}} + 77\sqrt{K} + \frac{I_T}{2\eta}\sum_{i \ne i^*} \frac{1}{\Delta_i} + \frac{8K(\log\log(T+100))^2}{\eta\Delta_{\min}}$.
- **Stability sum:** Split at $T_{m_2 - 1}$:
  - *Prefix $t \le T_{m_2 - 1}$:* By Lemma 5, $z(p_t) \le \sqrt{K}$, and $\beta_t \ge 6$, $\sum_{t=1}^{T_{m_2 - 1}} \mathbb{E}[\mathrm{Stab}_t] \le T_{m_2 - 1}\cdot\frac{7\sqrt{K}}{6}$.
  - *Tail $t \in E_k \cap \{1, \dots, T\}$ ($m_2 \le k \le m$):* Partition by $\mathcal{E}_k \cup \mathcal{E}_k^c \in \mathcal{H}_{T_{k-1}} \subseteq \mathcal{H}_{t-1}$.
    - On $\mathcal{E}_k^c$: Lemma 5, $\beta_t \ge b_t \ge \frac{\sqrt{t}}{\log\log(T_k + 100)}$, Lemma 4(2), and weighted AM–GM ($\sqrt{p_{t,i}}\cdot\frac{7\log\log(T_k+100)}{\sqrt{t}} \le \frac{\Delta_i}{4} p_{t,i} + \frac{49(\log\log(T_k+100))^2}{t\Delta_i}$) yield, after taking expectation with property (4) and summing $\sum_{t = T_{m_2-1}+1}^T \frac{1}{t} \le \log T$,
      $$\sum_{k=m_2}^m \sum_{t \in E_k(T)} \mathbb{E}[\mathrm{Stab}_t \mathbf{1}_{\mathcal{E}_k^c}] \le \frac{1}{4}\sum_{k=m_2}^m \sum_{t \in E_k(T)} \sum_{i \ne i^*} \Delta_i \mathbb{E}[p_{t,i}\mathbf{1}_{\mathcal{E}_k^c}] + \eta\left(\sum_{i \ne i^*} \frac{1}{\Delta_i}\right)\log T.$$
    - On $\mathcal{E}_k$: By Lemmas 8 and 9(3), $\gamma_{k,i^*} = c_k$ and $\gamma_{k,i} \ge \max(4, \frac{1}{4(\Delta_i + 4\rho_k)}) \ge \max(4, \frac{1}{4(1+\eta)\Delta_i})$. Whenever a constant $\alpha \ge 1/4$ satisfies $\frac{1+\chi_{k,t}}{8(1-\varepsilon_t)}(\frac{1}{\gamma_{k,i}} + \frac{1}{2\sqrt{\gamma_{k,i}\gamma_{k,i^*}}}) \le \alpha\Delta_i$ on $\mathcal{E}_k$ for all $k \ge m_2$ and $i \ne i^*$, combining $\mathcal{E}_k$ and $\mathcal{E}_k^c$ yields the master inequality (`stoch_master_bound`):
      $$(1 - \alpha - \eta) R_T^{\mathrm{int}} \le \left(\sum_{i \ne i^*} \mathbb{E}[\gamma_{m,i}]\right)\log(KT) + \eta\left(\sum_{i \ne i^*} \frac{1}{\Delta_i}\right)\log T + o_{K,\Delta,\eta}(\log T).$$

**Part 2 (General $[0, 1]^K$ instance):** Choose $\eta = 1/20$ and $\alpha = 0.61$. For $k \ge m_2$ on $\mathcal{E}_k$, $\varepsilon_t \le 1/100$ and $\gamma_{k,j} \ge 4$ give $\chi_{k,t} \le 0.127$ and $\frac{1+\chi_{k,t}}{8(1-\varepsilon_t)} \le 0.143$. For $\Delta_i \ge 1/16$, $\gamma_{k,i} \ge 4$ and $c_k \ge 400$ give $0.143(\frac{1}{4} + \frac{1}{80}) < 0.038 < 0.61\Delta_i$; for $\Delta_i < 1/16$, $\gamma_{k,i} \ge \frac{1}{4.2\Delta_i}$ and $c_k \ge \frac{400}{\Delta_i}$ give $0.143(4.2 + \frac{2.1}{40})\Delta_i < 0.61\Delta_i$. Substituting Lemma 10 ($\mathbb{E}[\gamma_{m,i}] \le 6 + \frac{1}{4\Delta_i}$) into the master inequality with $1 - \alpha - \eta = 0.34 > 0$, combining with $|R(T) - R_T^{\mathrm{int}}| = O(\sqrt{\log T})$ for large $T$ and Theorem 1(1) for bounded $T$, gives $R(T) \le C\log T$ for all $T \ge 2$.

**Part 3 (Small-gap regime $\delta = \|\Delta\|_\infty \le 1/20$):** Let $\eta \in (0, 1/20]$ be arbitrary and set $\alpha := \frac{1}{2} + 2\delta + 3\eta$. For $k \ge m_2$ on $\mathcal{E}_k$, $\gamma_{k,i} \ge \frac{1}{4(1+\eta)\Delta_i}$ ($i \ne i^*$) and $\gamma_{k,i^*} = c_k > \frac{1}{\eta^2 \Delta_{\min}}$. Hence for every $j \in [K]$, $\frac{1}{2(1-\varepsilon_t)\gamma_{k,j}} \le 2.22\delta + \eta =: B$ (for $j \ne i^*$, $\frac{2(1+\eta)\Delta_j}{1-\eta} \le 2.22\delta$; for $j = i^*$, $\frac{\eta^2\Delta_{\min}}{2(1-\eta)} \le \eta$), and consequently $\chi_{k,t} \le B$. Moreover, $\frac{1}{2\sqrt{\gamma_{k,i}c_k}} \le \sqrt{1+\eta}\,\eta\Delta_i \le 1.03\eta\Delta_i$ for every $i \ne i^*$, so
$$\frac{1 + \chi_{k,t}}{8(1 - \varepsilon_t)}\left(\frac{1}{\gamma_{k,i}} + \frac{1}{2\sqrt{\gamma_{k,i}c_k}}\right) \le \frac{1 + 2.22\delta + \eta}{8(1 - \eta)}(4 + 5.03\eta)\Delta_i \le \left(\frac{1}{2} + 2\delta + 3\eta\right)\Delta_i,$$
where the final inequality holds algebraically on $(\delta, \eta) \in (0, 1/20]^2$ (noting $(4 + 5.03\eta)/8 = (1 + 1.2575\eta)/2 \le (1 + 1.26\eta)/2$). Substituting Lemma 10 ($\mathbb{E}[\gamma_{m,i}] \le (\frac{1}{4} + 2^{1 - 1/(4\delta)})/\Delta_i$) into the master inequality with $1 - \alpha - \eta = \frac{1}{2} - 2\delta - 4\eta \ge \frac{1}{5} > 0$, dividing by $(\frac{1}{2} - 2\delta - 4\eta)\log T$, using $R(T) \le R_T^{\mathrm{int}} + 1 + 2\sqrt{\log(T+1)}$, and taking $\limsup_{T\to\infty}$ at fixed $(K, \nu, \eta)$ gives
$$\limsup_{T \to \infty} \frac{R(T)}{\log T} \le \frac{\frac{1}{4} + 2^{1 - \frac{1}{4\delta}} + \eta}{\frac{1}{2} - 2\delta - 4\eta}\sum_{i \ne i^*} \frac{1}{\Delta_i}.$$
Letting $\eta \downarrow 0$ yields the quantitative small-gap bound
$$\limsup_{T \to \infty} \frac{R(T)}{\log T} \le \frac{\frac{1}{4} + 2^{1 - \frac{1}{4\delta}}}{\frac{1}{2} - 2\delta}\sum_{i \ne i^*} \frac{1}{\Delta_i}.$$
Because the prefactor depends solely on $\delta = \|\Delta\|_\infty$ (uniformly over all gap orientations) and converges to $\frac{1/4}{1/2} = \frac{1}{2}$ as $\delta \to 0^+$, specializing to independent $\mathrm{Bernoulli}(\frac{1}{2} + \Delta_i)$ losses gives
$$\limsup_{\|\Delta\| \to 0} \frac{\limsup_{T \to \infty} R(T)/\log T}{\sum_{i : \Delta_i > 0} 1/\Delta_i} \le \frac{1}{2}. \qquad \blacksquare$$

---

## 7. Formal Verification Summary

The complete proof above is formalized and machine-checked in standalone Lean 4.24.0 + Mathlib (`Solution.lean`, `236,505` bytes, `2,271` lines, SHA-256 `1af7938ac0a92ad247c4760bc4e582e9435718f9f88c2bc0c13ae8a6f25a30e0`), certifying all four targets in `targets.json` (`policyPi_adversarial`, `policyPi_stochastic_log`, `policyPi_small_gap_bernoulli`, and `main_theorem`) under `lean --trust=0 -M3600 -j2 -DwarningAsError=true` with exit code `0`, empty `stderr`, and only the three standard axioms `["propext", "Classical.choice", "Quot.sound"]`. Detailed clause-by-clause correspondence is documented in [review/scope.md](review/scope.md).
