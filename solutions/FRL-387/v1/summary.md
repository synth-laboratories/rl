# Can goal-reaching regret depend only on the optimal policy's return scale?

**Sharp characterization.** The answer splits cleanly between the literal burn-in-free all-$K$ reading and the minimax leading-term question of Dann, Wei, and Zimmert (ALT 2023, Section 3.1):

- **Burn-in-free all-$K$ inequality (`No`):** Taken literally for every admissible signed-reward stochastic-path MDP and *every* positive episode budget $K \ge 1$ with no additive lower-order term, the bound $\mathbb{E}[\operatorname{Reg}_K] \le \widetilde O(R_\star \sqrt{S A K})$ is **false**. Even at $K = 1$ (and hence for every $K \ge 1$, since expected regret is monotone in $K$), every randomized learner—knowing $S, A, s_0, g, r, K, R_\star$ and even the hard instance family—incurs worst-case expected regret $\Omega(R_\star A)$ at $S = 1$ for arbitrary $A \ge 2, R_\star \ge 1$ (Theorem 1A) and $\Omega(S A)$ at $R_\star = 1$ for arbitrary $S \ge 3, A \ge 2$ via a signed-reward alternating lock chain (Theorem 1B). Both families have $T_{\max}, R_{\max} = \operatorname{poly}(S, A, R_\star)$, refuting every universal constant and every polylogarithmic factor in $(S, A, K, R_\star, R_{\max}, T_{\max})$ whenever $K = o(S A / \operatorname{polylog}(S A))$ (Corollary 1C).
- **Optimal-policy return scale in the minimax rate (`Yes`):** Resolving the substantive open problem of Dann, Wei, and Zimmert (ALT 2023), supplying the scalar $R_\star$ **does** completely eliminate all polynomial dependence on the all-policy return scale $R_{\max}$ and worst-case expected hitting time $T_{\max}$ from *both* the leading $\sqrt{K}$ term and the lower-order burn-in term. We construct an explicit learner, **SM-OVO** (Second-Moment-Constrained Optimistic Value Optimization), that receives only $(S, A, s_0, g, r, K, R_\star)$ and guarantees, for every admissible signed-reward stochastic-path MDP and every $K \ge 1$:
  $$\mathbb{E}[\operatorname{Reg}_K] \le 130\, R_\star \sqrt{S A K}\, \Lambda_{\max} + 102000\, R_\star S^2 A\, \Lambda_{\max}^2, \qquad \Lambda_{\max} := \ln\!\big(e^6 + 3 S A K^2 T_{\max}\big).$$
  Thus SM-OVO achieves the minimax-optimal leading term $\widetilde O(R_\star \sqrt{S A K})$ with purely logarithmic dependence on $T_{\max}$ (and zero dependence on $R_{\max}$), and satisfies the literal inequality $\mathbb{E}[\operatorname{Reg}_K] \le 102130\, R_\star \sqrt{S A K}\, \Lambda_{\max}$ for every $K \ge S^3 A\, \Lambda_{\max}^2$ as well as for every $K \ge 1$ at any fixed $(S, A)$ (Theorem 2, Corollary 2A).

## Why value clipping fails while second-moment constraints succeed

In positive-cost stochastic shortest paths, clipping optimistic value estimates to $[0, B_\star]$ forces every optimistic policy to incur bounded variance along its trajectory. With signed rewards $r(s, a) \in [-1, 1]$, value clipping alone breaks down: a suboptimal exploratory policy $\pi_2$ can oscillate between $+1$ and $-1$ states for $\Theta(\varepsilon^{-1})$ steps while maintaining expected return $O(1)$, yielding an all-policy RMS return $R_{\max} = \Theta(\varepsilon^{-1/2}) \gg R_\star = 1$. An algorithm that constrains only $|V(s)| \le R_\star$ cannot reject $\pi_2$ until its tiny expected drift $\delta = \sqrt{\varepsilon / K}$ becomes statistically detectable, incurring $\Theta(R_{\max}\sqrt{K})$ regret.

SM-OVO resolves this failure by optimizing jointly over triples $(\pi, V, \Sigma)$ satisfying three empirical constraints at every state $s$:
1. the exact second-moment envelope $V(s)^2 + \Sigma(s) \le R_\star^2$,
2. an $S$-free empirical-Bernstein value Bellman consistency band for $V$, and
3. a two-sided variance Bellman consistency band coupling $\Sigma(s) - \widehat{P}_{s,\pi(s)}^\top \Sigma$ to $\operatorname{Var}_{\widehat{P}_{s,\pi(s)}}(V)$.

Because the optimal stationary policy satisfies the exact identity $\Sigma_\star(s) = \operatorname{Var}_{P_{s,\pi_\star(s)}}(V_\star) + P_{s,\pi_\star(s)}^\top \Sigma_\star$ with $V_\star(s)^2 + \Sigma_\star(s) \le R_\star^2$, the true triple $(\pi_\star, V_\star, \Sigma_\star)$ remains feasible on every post-failure interval, preserving optimism $\widetilde{V}_m(s_0) \ge V_\star(s_0)$. Conversely, any high-variance oscillating policy violates the second-moment envelope after $\widetilde O(S)$ visits, long before small mean drifts become detectable. Two further proof ingredients make the rate sharp: a higher-order variance recursion on $f_{m, i} = \widetilde{\Sigma}_m^{2^i}$ bounds total post-failure variance by $O(K + S^2 A \Lambda^2)$, and a sign-free variance telescoping identity on $\Delta_m = \widetilde{V}_m - V_\star$—exploiting exact cancellation of $r(s, a)$ in $\Delta_m(s) - P_{s,a}^\top \Delta_m = \epsilon_m(s, a) - \operatorname{gap}(s, a)$—eliminates the extraneous $\sqrt{S}$ factor from the leading term without assuming $\Delta_m \ge 0$.

## Minimax landscape across $K$, $S$, $A$, and $R_\star$

| Regime | Lower bound (all learners knowing $R_\star, K$) | SM-OVO upper bound | Scale dependence on $(R_{\max}, T_{\max})$ |
| --- | --- | --- | --- |
| Small $K = 1$, $S = 1$, $A \ge 8$, $R_\star \ge \sqrt{6}$ | $\ge \big(\frac{3A}{8e} - 1\big)\frac{R_\star}{\sqrt{2}} = \Omega(R_\star A)$ | $\widetilde O(R_\star A)$ | $O(\ln^2(A T_{\max}))$ |
| Small $K = 1$, $S \ge 3$, $A \ge 2$, $R_\star = 1$ | $\ge \frac{3}{8}\lfloor\frac{S-1}{2}\rfloor(A-1) = \Omega(SA)$ | $\widetilde O(S^2 A)$ | $O(\ln^2(SA T_{\max}))$ |
| Large $K \ge S^3 A\, \Lambda_{\max}^2$ | $\Omega(R_\star \sqrt{SAK})$ | $\le 102130\, R_\star \sqrt{SAK}\, \Lambda_{\max}$ | $O(\ln(SAK^2 T_{\max}))$ |
| Fixed $(S, A)$, all $K \ge 1$ | $\Omega_{S,A}(R_\star \sqrt{K})$ | $O_{S,A}(R_\star \sqrt{K}\ln^2(K T_{\max}))$ | $O(\ln^2(K T_{\max}))$ |

Every hypothesis in the frozen problem matches this sharp boundary: without knowledge of $R_\star$, Dann–Wei–Zimmert Theorem 4 already forces $\widetilde\Omega(R_{\max}\sqrt{SAK})$ regret; with signed rewards and known $R_\star$, the minimax leading term drops cleanly to $\widetilde\Theta(R_\star\sqrt{SAK})$, while an additive $\Omega(SA + R_\star A)$ burn-in cost remains unavoidable at small $K$.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
