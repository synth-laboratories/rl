# Worked Example: Stage-Isolated Steering and Side-Channel Readout in a Two-Stage MDP

Consider a $2$-state, $2$-action, horizon-$2$ episodic tabular MDP ($\mathcal{S} = \{s_1, s_2\}$, $\mathcal{A} = \{1, 2\}$, $H = 2$) with fixed starting state $s_1$, deterministic time-independent transitions
$$P(s_1 \mid s_1, 1) = 1, \qquad P(s_2 \mid s_1, 2) = 1, \qquad P(s_2 \mid s_2, 1) = P(s_2 \mid s_2, 2) = 1,$$
and deterministic time-independent local rewards in $[0, 1]$:
$$r(s_1, 1) = 0.1, \qquad r(s_1, 2) = 0.0, \qquad r(s_2, 1) = 0.8, \qquad r(s_2, 2) = 0.2.$$
Observe that at $s_1$, action $1$ gives the higher immediate reward ($0.1 > 0.0$), whereas action $2$ pays $0.0$ immediately to reach $s_2$, where stage-$2$ action $1$ pays $0.8$. Hence the optimal Markov policy is non-stationary at $s_1$: $\pi^\star_1(s_1) = 2$, $\pi^\star_2(s_1) = 1$, $\pi^\star_2(s_2) = 1$, with optimal expected return $J^\star = 0.0 + 0.8 = 0.8$.

## Common Mistake

Suppose a learner tries to steer stage-$2$ logits at $s_2$ toward action $1$ by placing a raw positive exploration bonus $b_{2, s_2, 1} = C$, $b_{2, s_2, 2} = 0$, and $b_{2, s_1, \cdot} = 0$, $b_{1, \cdot, \cdot} = 0$ (with step size $\eta = 1/C$ under the initial uniform policy $\theta^{(0)} = 0$). Why does this fail to isolate stage $2$?

Under $\pi^{(0)} = \mathrm{Unif}(\{1, 2\})$, the stage-$2$ expected bonus values are $V^{\tilde{b}}_2(s_2) = \frac{1}{2}$ and $V^{\tilde{b}}_2(s_1) = 0$ (where $\tilde{b} = b / C$). By the full-score REINFORCE expectation identity (Lemma 3(1)), stage $1$ sees $Q^{\tilde{b}}_1(s_1, 1) = 0$, $Q^{\tilde{b}}_1(s_1, 2) = \frac{1}{2}$, and $V^{\tilde{b}}_1(s_1) = \frac{1}{4}$, producing an unintended stage-$1$ expected update of
$$\mathbb{E}\!\left[\tilde{B}^{\mathrm{path}} g_{1, s_1}(\theta^{(0)}, \tau)\right] = \left(-\frac{1}{8},\; +\frac{1}{8}\right) \ne (0, 0).$$
Every batch aimed at shaping stage $2$ simultaneously pushes stage $1$ away from its previously steered target. The surgical laser construction fixes this by adding a baseline $\frac{1}{2}$ to **every** state at stage $h^* = 2$ and centering the perturbation via $v_{s_2} \in \mathbf{1}^\perp$ divided by $\widehat{p}_{2, s_2, a}$, forcing $V^{\tilde{b}}_2(s) = \frac{1}{2}$ identically across all states $s \in \mathcal{S}$ when $\widehat{\theta} = \theta$.

## Questions

1. **Shadow-logit contraction (Lemma 1(2)).** For $A = 2$, evaluate $f_\alpha(z) := z - \alpha\,\sigma(z)$ at $z = (0, 0)$ and $z' = (0.01, -0.01)$ for $\alpha \in \{1, 2, 5\}$, and compare $\|f_\alpha(z') - f_\alpha(z)\|_2 / \|z' - z\|_2$ against the non-expansiveness guarantee for $\alpha \in [0, 2]$. Why is enforcing $\eta_k \max_\tau B^{\mathrm{path}}_k(\tau) \le 1$ essential in Lemma 2?
2. **Exact surgical laser isolation (Lemma 3(2)).** Suppose $\theta = \widehat{\theta} = 0$, active set $\mathcal{A}_2 = \{s_1, s_2\}$, and stage-$2$ targets $\theta^{\mathrm{target}}_{2, s_2} = (1, -1) \in \mathbf{1}^\perp$ and $\theta^{\mathrm{target}}_{2, s_1} = (0, 0) \in \mathbf{1}^\perp$. Compute $\beta_{s_2}$, $v_{s_2}$, and the normalized bonus table $\tilde{b}_{h, s, a}$ from equation (4) of `manuscript.md`. Verify explicitly that $\tilde{b}_{h, s, a} \in [0, 1]$, that $V^{\tilde{b}, \pi_\theta}_2(s_1) = V^{\tilde{b}, \pi_\theta}_2(s_2) = \frac{1}{2}$, that the expected stage-$1$ bonus gradient is identically $(0, 0)$, and that the expected update at $(2, s_2)$ equals $d^{\pi_\theta}_2(s_2) v_{s_2}$.
3. **Side-channel advantage readout at stage $2$ (Lemma 9).** Suppose the actor has been steered to a stage-$2$ probe policy for $s_2$ that chooses action $2$ at $(1, s_1)$ with probability $0.9$ (so $d_2(s_2) = 0.9$) and plays uniform $p^{(0)} = (0.5, 0.5)$ at $(2, s_2)$ ($\theta_{2, s_2} = (0, 0)$). Run one pure-REINFORCE Type C batch ($b \equiv 0$, $\eta_{\mathrm{probe}} = 0.1$) in the noiseless population limit ($\widehat{g}_{2, s_2, a} = \mathbb{E}[Y g_{2, s_2, a}]$). Compute the post-probe action probabilities $p^{(1)}_a = \sigma(\theta_{2, s_2} + \eta_{\mathrm{probe}}\widehat{g}_{2, s_2})_a$, then apply the path-only log-ratio decoder
   $$\widehat{\Delta}_a = \log\frac{p^{(1)}_a}{p^{(0)}_a} - \frac{1}{2}\sum_{a' \in \{1, 2\}} \log\frac{p^{(1)}_{a'}}{p^{(0)}_{a'}}, \qquad \widehat{\mathrm{adv}}_a = \frac{\widehat{\Delta}_a}{\eta_{\mathrm{probe}}\,p^{(0)}_a}$$
   to confirm it recovers $d_2(s_2)(Q_2(s_2, a) - V_2(s_2))$ **exactly** without reading $Y$.
4. **Backward induction to stage $1$.** Using the decoded stage-$2$ greedy actions $\widehat{\pi}_2(s_1) = 1$ and $\widehat{\pi}_2(s_2) = 1$, steer to the stage-$1$ probe policy (uniform $p^{(0)} = (0.5, 0.5)$ at $(1, s_1)$, following $\widehat{\pi}_2$ at stage $2$) and repeat the noiseless Type C probe with $\eta_{\mathrm{probe}} = 0.1$. Verify that the log-ratio decoder selects $\widehat{\pi}_1(s_1) = 2$ even though $r(s_1, 2) = 0.0 < 0.1 = r(s_1, 1)$.
5. **Residual leakage under shadow mismatch.** Repeat Question 2 when the true logits have drifted slightly to $\theta_{2, s_2} = (0.1, -0.1)$ while $\widehat{\theta} = 0$, $\theta_{1, s_1} = (0, 0)$, and $\theta_{2, s_1} = (0, 0)$ (so $\epsilon_\theta = \|\theta_{2, s_2} - \widehat{\theta}_{2, s_2}\|_2 = 0.1\sqrt{2} \approx 0.141421$). Compute the exact stage-$1$ leakage norm $\|\mathbb{E}[\tilde{B}^{\mathrm{path}} g_{1, s_1}]\|_2$ and on-target deviation norm $\|\mathbb{E}[\tilde{B}^{\mathrm{path}} g_{2, s_2}] - d_2(s_2) v_{s_2}\|_2$, and check both against Lemma 3(2)'s upper bound $\epsilon_\theta$.

## Worked answers
**1.** Here $\|z' - z\|_2 = \sqrt{0.01^2 + (-0.01)^2} = 0.01\sqrt{2} \approx 0.014142$, and at $q = \sigma(0, 0) = (\frac{1}{2}, \frac{1}{2})$ the Jacobian of $f_\alpha$ is $I - \alpha M_q$, where $M_q(v_1, v_2) = (\frac{v_1 - v_2}{4}, \frac{v_2 - v_1}{4})$ acts on $v = (1, -1) \in \mathbf{1}^\perp$ as $M_q v = \frac{1}{2} v$. Evaluating $\|f_\alpha(z') - f_\alpha(z)\|_2 / \|z' - z\|_2$:
- $\alpha = 1$: ratio $\approx 0.500017 \le 1$ (matches $|1 - \frac{1}{2}| = 0.5$).
- $\alpha = 2$: ratio $\approx 0.000033 \le 1$ (matches $|1 - 1| = 0$).
- $\alpha = 5$: ratio $\approx 1.499917 > 1$ (matches $|1 - \frac{5}{2}| = 1.5$, violating non-expansiveness).

In Lemma 2, the difference $\theta^{(k+1)}_{h, s} - \widehat{\theta}^{(k+1)}_{h, s}$ propagates through $f_{\alpha_{k, h, s}}$ with effective multiplier $\alpha_{k, h, s} = \frac{\eta_k}{B_k}\sum_{i=1}^{B_k} B^{\mathrm{path}}_{k, i}\mathbf{1}[s_h^{k, i} = s]$. Enforcing $\eta_k \max_\tau B^{\mathrm{path}}_k(\tau) \le 1$ guarantees $\alpha_{k, h, s} \in [0, 1] \subseteq [0, 2]$ deterministically on every realization, so existing shadow error never amplifies and only the additive $Y$-term ($\le \sqrt{2}\,H\eta_k$) accumulates.

**2.** At $s_2$, $\widehat{u}_{s_2} = (1, -1)$ has $\|\widehat{u}_{s_2}\|_\infty = 1$ and $\min_a \widehat{p}_{2, s_2, a} = \frac{1}{2}$, so
$$\beta_{s_2} = \min\!\left(\frac{1/2}{2 \cdot 1},\; \frac{1}{2}\right) = \frac{1}{4}, \qquad v_{s_2} = \left(\frac{1}{4},\; -\frac{1}{4}\right).$$
At $s_1$, $\widehat{u}_{s_1} = (0, 0)$, so $\beta_{s_1} = 0$ and $v_{s_1} = (0, 0)$. The normalized laser bonus table is therefore:
- $\tilde{b}_{1, s, a} = 0$ for all $(s, a)$;
- $\tilde{b}_{2, s_1, 1} = \tilde{b}_{2, s_1, 2} = \frac{1}{2}$;
- $\tilde{b}_{2, s_2, 1} = \frac{1}{2} + \frac{1/4}{1/2} = 1$, $\tilde{b}_{2, s_2, 2} = \frac{1}{2} + \frac{-1/4}{1/2} = 0$.

Clearly every entry lies in $[0, 1]$. Under $\pi_\theta = \mathrm{Unif}(\{1, 2\})$:
- $V^{\tilde{b}, \pi_\theta}_2(s_1) = \frac{1}{2}\cdot\frac{1}{2} + \frac{1}{2}\cdot\frac{1}{2} = \frac{1}{2}$ and $V^{\tilde{b}, \pi_\theta}_2(s_2) = \frac{1}{2}\cdot 1 + \frac{1}{2}\cdot 0 = \frac{1}{2}$.
- Hence $Q^{\tilde{b}, \pi_\theta}_1(s_1, 1) = 0 + V^{\tilde{b}}_2(s_1) = \frac{1}{2}$ and $Q^{\tilde{b}, \pi_\theta}_1(s_1, 2) = 0 + V^{\tilde{b}}_2(s_2) = \frac{1}{2}$, giving $Q^{\tilde{b}}_1(s_1, a) - V^{\tilde{b}}_1(s_1) = 0$ for both $a \in \{1, 2\}$ and exact zero expected gradient at stage $1$.
- At $(2, s_2)$, $d^{\pi_\theta}_2(s_2) = \frac{1}{2}$ and $p_{2, s_2, a}(\tilde{b}_{2, s_2, a} - \frac{1}{2}) = (\frac{1}{4}, -\frac{1}{4}) = v_{s_2}$, so the expected gradient is exactly $d^{\pi_\theta}_2(s_2) v_{s_2} = (\frac{1}{8}, -\frac{1}{8})$.

**3.** At stage $2$ in $s_2$, $Q_2(s_2, 1) = 0.8$, $Q_2(s_2, 2) = 0.2$, and under uniform $p^{(0)} = (0.5, 0.5)$, $V_2(s_2) = 0.5$. Thus the advantages are $(+0.3, -0.3)$, and Lemma 3(1) (with $b \equiv 0$) gives
$$\widehat{g}_{2, s_2} = 0.9 \cdot 0.5 \cdot (+0.3, -0.3) = (+0.135,\; -0.135), \qquad \Delta_2 = \eta_{\mathrm{probe}}\widehat{g}_{2, s_2} = (+0.0135,\; -0.0135).$$
The post-probe softmax probabilities at $(2, s_2)$ are
$$p^{(1)} = \sigma(+0.0135, -0.0135) \approx (0.506750,\; 0.493250).$$
Computing $\log(p^{(1)}_1 / 0.5) \approx +0.013409$ and $\log(p^{(1)}_2 / 0.5) \approx -0.013591$, their mean is $-\log Z \approx -0.000091$; subtracting this mean cancels $-\log Z$ identically and recovers
$$\widehat{\Delta}_2 = (+0.0135,\; -0.0135), \qquad \widehat{\mathrm{adv}}_2 = \frac{\widehat{\Delta}_2}{0.1 \cdot 0.5} = (+0.27,\; -0.27) = 0.9 \cdot (+0.3,\; -0.3),$$
identifying $\widehat{\pi}_2(s_2) = \arg\max_a \widehat{\mathrm{adv}}_{2, a} = 1$.

**4.** With $\widehat{\pi}_2(s_1) = 1$ and $\widehat{\pi}_2(s_2) = 1$ installed at stage $2$ and $p^{(0)} = (0.5, 0.5)$ at $(1, s_1)$, we have $d_1(s_1) = 1$, $Q^{\widehat{\pi}}_1(s_1, 1) = 0.1 + 0.1 = 0.2$, $Q^{\widehat{\pi}}_1(s_1, 2) = 0.0 + 0.8 = 0.8$, and $V^{\widehat{\pi}}_1(s_1) = 0.5$. Thus
$$\widehat{g}_{1, s_1} = 1 \cdot 0.5 \cdot (-0.3,\; +0.3) = (-0.15,\; +0.15), \qquad \Delta_1 = (-0.015,\; +0.015),$$
producing post-probe action probabilities $p^{(1)} = \sigma(-0.015, +0.015) \approx (0.492501,\; 0.507499)$. The centered log-ratio decoder recovers $\widehat{\Delta}_1 = (-0.015, +0.015)$ and $\widehat{\mathrm{adv}}_1 = (-0.30, +0.30)$, selecting $\widehat{\pi}_1(s_1) = 2$ and completing the recovery of $\pi^\star$.

**5.** With $\theta_{2, s_2} = (0.1, -0.1)$ and $\widehat{\theta}_{2, s_2} = (0, 0)$, the true stage-$2$ policy at $s_2$ is $p_{2, s_2} = \sigma(0.1, -0.1) \approx (0.549834,\; 0.450166)$. Using the same shadow-computed laser bonus $\tilde{b}_{2, s_2} = (1, 0)$ and $\tilde{b}_{2, s_1} = (\frac{1}{2}, \frac{1}{2})$:
- $V^{\tilde{b}, \pi_\theta}_2(s_2) = p_{2, s_2, 1} \cdot 1 + p_{2, s_2, 2} \cdot 0 \approx 0.549834$, so the value mismatch is $\rho_{s_2} = V^{\tilde{b}}_2(s_2) - \frac{1}{2} \approx +0.049834$ (indeed $|\rho_{s_2}| \le \frac{1}{2}\epsilon_\theta \approx 0.070711$).
- At stage $1$ ($p_{1, s_1} = (0.5, 0.5)$), $V^{\tilde{b}}_1(s_1) = \frac{1}{2}(0.5 + 0.549834) \approx 0.524917$, so the leaked stage-$1$ expected gradient is $\mathbb{E}[\tilde{B}^{\mathrm{path}} g_{1, s_1}] \approx (-0.012458,\; +0.012458)$, whose Euclidean norm is $0.017619 \le 0.141421 = \epsilon_\theta$.
- At $(2, s_2)$, $\mathbb{E}[\tilde{B}^{\mathrm{path}} g_{2, s_2}] = 0.5 \cdot (p_{2, s_2, 1}(1 - 0.549834),\; p_{2, s_2, 2}(0 - 0.549834)) \approx (+0.123758,\; -0.123758)$, differing from $d_2(s_2) v_{s_2} = (+0.125, -0.125)$ by Euclidean norm $0.001756 \le 0.141421 = \epsilon_\theta$.

Both off-target isolation and on-target accuracy degrade at most linearly in $\epsilon_\theta$, which Lemma 2 keeps polynomially small throughout the entire run.
