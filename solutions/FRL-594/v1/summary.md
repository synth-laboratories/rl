# Can REINFORCE with an exploration bonus learn from episode totals in polynomially many episodes?

**Yes.** A single deterministic, path-only controller driving the exact full-score Euclidean softmax REINFORCE update learns an $\varepsilon$-optimal policy with probability at least $5/6 > 2/3$ in polynomially many episodes for **every** finite episodic tabular MDP ($S, A, H \ge 1$) and every $\varepsilon \in (0, 1)$, using nonnegative exploration bonuses bounded by a fixed polynomial on every history.

Specifically, with explicit monomial bounds
$$Q(S, A, H, 1/\varepsilon) = 4 \cdot 10^{43}\, S^{23} A^{17} H^{48} \varepsilon^{-18}, \qquad P(S, A, H, 1/\varepsilon) = 10^{74}\, S^{37} A^{29} H^{77} \varepsilon^{-30},$$
every chosen bonus table entry lies in $[0, Q(S, A, H, 1/\varepsilon)]$ on every path history, the episode total satisfies $\sum_k B_k \le P(S, A, H, 1/\varepsilon)$ deterministically (hence almost surely), every batch decision uses only $(S, A, H, \varepsilon, s_1)$ and prior state-action paths (never directly reading prior returns $Y$, and needing no private random seed), and the final iterate $\theta^{(K)}$ ($w_K = 1$) satisfies
$$\Pr_M\!\left(J^\star - J(\pi_{\theta^{(K)}}) \le \varepsilon\right) \ge \frac{5}{6} > \frac{2}{3}$$
uniformly across MDPs with arbitrarily small action gaps, ties, stochastic Borel rewards in $[0, 1]$, and arbitrarily rare transitions.

## Why naive REINFORCE stalls—and how four mechanisms overcome it

Vanilla softmax REINFORCE suffers two well-known obstructions in episodic MDPs: (1) exploration bottlenecks where rare states receive vanishing gradient signal, causing exponential iteration complexity even with exact gradients, and (2) under episode-total feedback $Y$, every step's log-gradient is multiplied by the full trajectory return, coupling stages and hiding per-step rewards.

The affirmative construction turns the actor's own softmax parameters into both a **programmable policy-deployment engine** and a **reward side-channel**, using four elementary mechanisms:

1. **Deterministic shadow-logit contraction.** The controller maintains a path-only shadow copy $\widehat{\theta}^{(k)}$ updated by dropping the unseen return $Y$ from the REINFORCE update. Because $f_\alpha(z) := z - \alpha\,\mathrm{softmax}(z)$ is $1$-Lipschitz in Euclidean norm for every $\alpha \in [0, 2]$ (proved directly from $q_a^2 \le q_a$ on the simplex), enforcing $\eta_k \max_\tau B^{\mathrm{path}}_k(\tau) \le 1$ in every batch yields the deterministic, history-wise tracking bound
   $$\|\theta^{(k)}_{h, s} - \widehat{\theta}^{(k)}_{h, s}\|_2 \le \sqrt{2}\, H \sum_{j=0}^{k-1} \eta_j,$$
   completely preventing drift amplification across polynomially many batches.
2. **Stage-isolated surgical laser steering (`Steer`).** Scaling a normalized $[0, 1]$-valued bonus table $\tilde{b}$ by a large polynomial $C_{\mathrm{scale}}$ and taking step size $\eta = 1/C_{\mathrm{scale}}$ keeps $\eta \max B^{\mathrm{path}} \le 1$, bounds per-episode variance by $O(1)$, and shrinks unknown-$Y$ drift to $O(H/C_{\mathrm{scale}})$. Setting $\tilde{b}_{h^*, s, a} = \frac{1}{2} + v_{s, a}/\widehat{p}_{h^*, s, a}$ (with $\sum_a v_{s, a} = 0$) at stage $h^*$ and $0$ at all other stages makes the expected stage-$h^*$ bonus identically $\frac{1}{2}$ across all states up to $O(\epsilon_\theta)$. Consequently, expected bonus gradients vanish at every stage $h \ne h^*$ (up to $O(\epsilon_\theta)$), while all reachable states at stage $h^*$ move in parallel toward any smoothed target policy. Sweeping forward $h = 1, \dots, H$ installs any target Markov policy within total variation $\varepsilon_{\mathrm{steer}}$.
3. **Model-based reward-free exploration (`RewardFreeExplore`).** Using `Steer` together with zero-step ($\eta = 0$) measurement batches, the controller runs an R-max escape-MDP exploration loop strictly on observed transitions $(s_h, a_h, s_{h+1})$. On a high-probability good event $\mathcal{E}_{\mathrm{good}}$ ($\Pr_M(\mathcal{E}_{\mathrm{good}}) \ge 5/6$), this terminates in at most $R_{\max} = SAm + 1$ rounds with accurate transitions on all reachable pairs and explicit cover policies $\pi^{\mathrm{cov}}_{h, s}$ for every $(h, s)$ reachable with probability $\ge 4\delta_{\mathrm{esc}}$.
4. **Backward-induction side-channel readout (`BackwardInduction`).** Moving backward $h = H, \dots, 1$, for each reachable $(h, s)$ the controller steers to a probe policy that reaches $(h, s)$ via $\pi^{\mathrm{cov}}_{h, s}$, plays uniform $1/A$ at $(h, s)$, and executes the already-learned tail $\widehat{\pi}_{h+1:H}$ thereafter. One pure-REINFORCE ($b \equiv 0$, $\eta = \eta_{\mathrm{probe}}$) batch flanked by two zero-step ($\eta = 0$) action-frequency measurement batches moves $\theta_{h, s}$ by $\Delta = \eta_{\mathrm{probe}} \widehat{g}_{h, s} \in \mathbf{1}^\perp$. The exact log-ratio centering identity
   $$\eta_{\mathrm{probe}}\,\widehat{g}_{h, s, a} = \log\frac{p^{(1)}_a}{p^{(0)}_a} - \frac{1}{A}\sum_{a' \in \mathcal{A}} \log\frac{p^{(1)}_{a'}}{p^{(0)}_{a'}}$$
   decodes the action advantages $Q^{\widehat{\pi}}_h(s, a) - V^{\widehat{\pi}}_h(s)$ solely from observed state-action paths, identifying an $(\varepsilon / 5H)$-optimal action $\widehat{\pi}_h(s)$. A final `Steer` call writes $\widehat{\pi}$ into $\theta^{(K)}$.

## Summary of the three batch types

| Batch type | Bonus table $b^{(k)}$ | Step size $\eta_k$ | Batch size $B_k$ | Purpose |
| --- | --- | --- | --- | --- |
| **Type A** (Measurement) | $0$ | $0$ | $B_{\mathrm{occ}}, N_{\mathrm{exp}}, B_{\mathrm{meas}}$ | Estimate occupancies, collect transitions, or measure pre/post-probe action laws without changing $\theta^{(k)}$ |
| **Type B** (Surgical laser) | $C_{\mathrm{scale}}\tilde{b}^{(k)} \in [0, C_{\mathrm{scale}}]$ | $1 / C_{\mathrm{scale}}$ | $B_{\mathrm{steer}}$ | Steer stage-$h^*$ logits toward target while isolating stages $h \ne h^*$ and suppressing $Y$-drift |
| **Type C** (Reward probe) | $0$ | $\eta_{\mathrm{probe}}$ | $B_{\mathrm{probe}}$ | Encode stage-$h$ advantages of $Y$ into $\theta^{(k+1)}_{h, s} - \theta^{(k)}_{h, s}$ for path-only log-ratio decoding |

Notice that every batch satisfies $\eta_k \max_\tau B^{\mathrm{path}}_k(\tau) \le 1$ deterministically, and the controller obeys the strict path-only information barrier of FRL-594 at every step—reward information flows solely through the actor's own Type C REINFORCE updates, as expressly permitted by the problem boundary.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
