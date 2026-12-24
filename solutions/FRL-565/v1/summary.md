# Can regret track slow loss changes with only episode totals?

**Yes.** One parameter-free learner—**Kaczmarz-Optimistic Occupancy Mirror Descent (KO-OMD)**—given only the layered MDP shape and horizon $T \ge \max\{2, S, A\}$ (and neither $V_1$ nor $Q$), observing only the visited trajectory $x_t$ and the exact undiscounted scalar episode total $L_t = \langle x_t, \ell_t \rangle$ at the end of each episode, achieves for every layered tabular MDP with unknown transition kernel $P$, every randomized adaptive adversary, and every fixed Markov comparator $\pi$:
$$\mathbb{E}\!\left[\sum_{t=1}^T \bigl(V^{\pi_t}(s_0; \ell_t) - V^\pi(s_0; \ell_t)\bigr)\right] \le 1000(\ln T)^{3/2}\sqrt{H^3 S^2 A V_1} + 24(\ln T)\sqrt{S^2 A Q} + 320000(\ln T)^3 H^2 S^2 A + 85000(\ln T)^2 H S^3 A,$$
which implies the exact target guarantee with strictly smaller lower-order terms, explicit universal constants, and only $(\ln T)^3$ logarithmic factors (no hidden $\ln S, \ln A, \ln H$):
$$\mathbb{E}\!\left[\sum_{t=1}^T \bigl(V^{\pi_t}(s_0; \ell_t) - V^\pi(s_0; \ell_t)\bigr)\right] \le 320000(\ln T)^3\!\left(\sqrt{H^3 S^2 A V_1} + \sqrt{S^2 A Q} + H^3 S^2 A + H^{3/2} S^3 A + H^{3/2} S^{5/2} A^{3/2}\right).$$

This positively resolves the open question posed in Section 6 (p. 10; with the path-length branch in Theorem 4.2, p. 9, and Sections 2.1–2.3, pp. 3–5) of Mingyi Li, Taira Tsuchiya, and Kenji Yamanishi, *Policy Optimization Achieves Data-Dependent Regret Bounds in MDPs with Unknown Transitions* (`arXiv:2606.31769v2`, NeurIPS 2026). The entire proof—including i.i.d. transition-tape concentration, randomized adaptive adversaries on arbitrary probability spaces, shifted log-barrier OMD with analytic-center epoch resets, and explicit universal constants—is machine-checked end-to-end in standalone Lean 4.24.0 (`Solution.lean`, 9 certified targets, standard axioms only).

## How the proof works

KO-OMD avoids inverting trajectory covariance matrices (which breaks down under unknown transitions and non-explorative policies) by coupling four self-contained mechanisms:

1. **Pathwise Kaczmarz / Projected-OGD Trajectory Predictor (Lemma 3 & Lemma 4).** Maintaining a loss predictor $m_t \in [0, 1]^{\mathcal{S} \times \mathcal{A}}$ initialized at $m_1 = \frac{1}{2}\mathbf{1}$ and updated using only the trajectory indicator $x_t$ and exact scalar total $L_t = \langle x_t, \ell_t \rangle$ via
   $$m_{t+1} = \Pi_{[0, 1]^{\mathcal{S} \times \mathcal{A}}}\!\left(m_t + \frac{\Delta L_t}{H} x_t\right), \qquad \Delta L_t := L_t - \langle x_t, m_t \rangle = \langle x_t, \ell_t - m_t \rangle,$$
   uses $\|x_t\|_2^2 = H$ (from disjoint layers) and non-expansiveness of coordinatewise projection onto $[0, 1]^{\mathcal{S} \times \mathcal{A}}$ to obtain the deterministic pathwise energy bound
   $$G_T := \sum_{t=1}^T (\Delta L_t)^2 \le \frac{1}{4} H S A + 2 H \sum_{t=1}^{T-1} \|\ell_{t+1} - \ell_t\|_1$$
   for every kernel $P$ and every adversary. By the Law of Total Variance on the episode Doob martingale (Lemma 4), the expected transition variance of $V^{\pi_t}(\cdot; \delta_t; P)$ (where $\delta_t := \ell_t - m_t$) is bounded by $\mathbb{E}[(\Delta L_t)^2 \mid \mathcal{H}_{t-1}]$, controlling the transition-estimation error $\langle r_t - \widehat{r}_t, m_t \rangle$ on $m_t = \ell_t - \delta_t$ by $\widetilde{O}(\sqrt{S^2 A Q} + \sqrt{H S^2 A V_1} + H S^2 A)$ (Lemma 7).

2. **Pointwise Sign-Split Optimistic Advantage Estimator (Lemma 8).** By the Markov property at layer $h$, the prefix residual $\sum_{k < h} \delta_t(s_{t,k}, a_{t,k})$ is conditionally independent of $a_{t,h}$ given $s_{t,h} = s$, yielding the exact identity
   $$\mathbb{E}\!\left[\left(\frac{\mathbf{1}\{(s, a) \in x_t\}}{\pi_t(a \mid s)} - \mathbf{1}\{s \in x_t\}\right)\Delta L_t \,\middle|\, \mathcal{H}_{t-1}\right] = d^{\pi_t}(s; P)\, A^{\pi_t}(s, a; \delta_t; P).$$
   Under nested Bernstein transition confidence sets $\mathcal{P}_t$ with occupancy envelopes $l_t(s) \le d^{\pi_t}(s; P) \le u_t(s)$, splitting $\Delta L_t = (\Delta L_t)_+ - (\Delta L_t)_-$ and applying opposite denominators ($u_t(s)$ vs. $l_t(s)$) to the $Q$-term and baseline $V$-term produces an estimator $g_t(s, a) = \widetilde{A}_t^{\mathrm{opt}}(s, a)$ on well-estimated states $s \notin \mathcal{B}_t$ (and $-2H$ on bad states $s \in \mathcal{B}_t$) that simultaneously satisfies:
   - **Pointwise optimism:** $\mathbb{E}[g_t(s, a) \mid \mathcal{H}_{t-1}] \le A^{\pi_t}(s, a; \delta_t; P)$ on the good event $\mathcal{E}_t$ (zero positive bias against the comparator $\pi'$);
   - **Exact learner-side cancellation:** $-\langle \widehat{r}_t, g_t \rangle = 2 H \sum_{s \in \mathcal{B}_t} \widehat{r}_t(s) + \sum_{s \notin \mathcal{B}_t} \mathbf{1}\{s \in x_t\}\widehat{r}_t(s)\frac{u_t(s) - l_t(s)}{l_t(s) u_t(s)} |\Delta L_t|$;
   - **Tight shifted log-barrier local norms:** $(\widehat{r}_t(s, a) + \varepsilon)|g_t(s, a)| \le 4 H$ coordinatewise and $\sum_{(s,a)} (\widehat{r}_t(s, a) + \varepsilon)^2 g_t(s, a)^2 \le 32 H (\Delta L_t)^2 + 8 H^2 \sum_{s \in \mathcal{B}_t} u_t(s) + 8 H^2 S A \varepsilon^2$.

3. **Shifted Log-Barrier Optimistic OMD with Analytic-Center Epoch Resets (Lemma 9).** Running optimistic OMD with predictor $m_t$, shifted log-barrier $\psi(r) = -\sum_{(s,a)} \ln(r(s, a) + \varepsilon)$ ($\varepsilon = \frac{1}{2 S A T^2}$), and shrinking marginal occupancy polytopes $\mathcal{R}_1 \supseteq \dots \supseteq \mathcal{R}_T$ avoids singularities at unreachable states while preserving generalized Pythagorean projection monotonicity on shrinking domains. Doubling epochs in $G_t = \sum_{\tau \le t} (\Delta L_\tau)^2$ keep the learning rate $\eta_r$ constant within each epoch and reset to the analytic center $p_{t_r}^* = \arg\min_{p \in \mathcal{R}_{t_r}} \psi(p)$, whose Bregman diameter is bounded by $D_{\max} = S A \ln(1 + \varepsilon^{-1}) \le 6 S A \ln T$ for every comparator $r^* \in \mathcal{R}_{t_r}$.

4. **Sharp $x \ln x$ Doob-Martingale Confidence-Width Bound (Lemma 6).** Decomposing $u_t(s) - l_t(s)$ via the Forward Value Difference Lemma into a centered first-order term $D_1^{\mathrm{centered}}(s)$, an inverse-count term $D_2(s)$, and a second-order term $\overline{T}_2(s)$, applying the KL $\ge$ triangular-discrimination inequality $x \ln(x/y) - (x - y) \ge \frac{(x - y)^2}{2(x + y)}$ to the Doob martingale of $\mathbf{1}\{s_h = s\}$ shaves an entire factor of $H$, proving
   $$\mathbb{E}\!\left[\sum_{t=1}^T \sum_{s : u_t(s) \ge \frac{1}{ST}} \mathbf{1}\{\mathcal{E}_t\}\,\frac{D_1^{\mathrm{centered}}(s)^2}{u_t(s)}\right] \le 120 H S^2 A (\ln T)^3.$$
   Combining this via Cauchy–Schwarz with $\sqrt{H \cdot \mathbb{E}[G_T]} \le \sqrt{2 H^2 V_1 + \frac{1}{4} H^2 S A}$ delivers $\widetilde{O}(\sqrt{H^3 S^2 A V_1})$ to the exact exponent, while all bad-state and second-order remainders total at most $O(H^2 S^2 A (\ln T)^3 + H S^3 A (\ln T)^2)$.

## Comparison with Prior Work

| Work | Transitions | Loss Feedback | Adversarial / Data-Dependent Guarantee | Scope vs. FRL-565 |
| --- | --- | --- | --- | --- |
| Li, Tsuchiya, & Yamanishi (`arXiv:2602.01903`, ICML 2026) | Known | Per-step bandit | Path-length, first-/second-order, variance-aware BOBW | Requires known $P$ and all $H$ step losses |
| Li, Tsuchiya, & Yamanishi (`arXiv:2606.31769v2`, NeurIPS 2026, Thm. 4.2) | Unknown | Per-step bandit | $\widetilde{O}(\sqrt{H^3 S^2 A V_1} + \sqrt{S^2 A Q} + \text{lower-order})$ | Reveals all $H$ step losses; poses aggregate feedback open in §6 |
| Cohen et al. (COLT 2021); Lancewicki & Mansour (ICML 2025) | Known / Unknown | Aggregate (episode total) | Worst-case $\widetilde{O}(H^3 S \sqrt{A T})$ (unknown $P$) | No temporal variation ($V_1$) or transition-variance ($Q$) adaptivity |
| Ito, Jamieson, Luo, Maiti, & Tsuchiya (`arXiv:2510.17103v2`, COLT 2026) | Known / Unknown | Noisy aggregate (unit normalized) | Stochastic gap-dependent + worst-case $\widetilde{O}(\sqrt{T})$ adversarial | No temporal variation ($V_1$) bound |
| Levy, Rosenberg, Cohen, & Mansour (`arXiv:2611.36067v2`, Thm. 6.1) | Unknown | Aggregate (episode total) | High-probability worst-case $\widetilde{O}(H^{11/4}\sqrt{S A T})$ | Worst-case adversarial only; no $V_1$ or $Q$ adaptivity |
| **This resolution (KO-OMD, Theorem 1)** | **Unknown** | **Aggregate (exact episode total)** | **$\widetilde{O}(\sqrt{H^3 S^2 A V_1} + \sqrt{S^2 A Q} + H^2 S^2 A + H S^3 A)$ with explicit constants and $(\ln T)^3$** | **Complete affirmative resolution of FRL-565, machine-checked in Lean 4.24.0** |

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
