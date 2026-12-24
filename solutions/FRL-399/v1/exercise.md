# Worked Example: Constant-Tail Subspaces, Wild Linear-Span Iterates, and Ergodic Poisson Loss

To see every piece of Theorems 1 and 2 in concrete exact rational arithmetic, we trace three small instances covering $k = 1$, $k = 2$, and the edge case $k = 0$.

### Instance A: Deterministic Communicating Chain $M_1^{\mathrm{det}}(1, \frac{1}{2})$ ($k = 1$, $L = 2$, $3$ states)

Set $k = 1$, $L = k + 1 = 2$, $\delta = \frac{2}{1 + 1} = 1$, and $\eta = \frac{1}{2}$ (corresponding to $c = 1$ in Theorem 1(1)). The MDP has state space $\mathcal{S} = \{0, 1, 2\}$ and action space $\mathcal{A} = \{a_0, a_1\}$:
- At $s = 0$: $a_0$ stays at $0$ with reward $1$; $a_1$ resets $0 \to 2$ with reward $0$.
- At $s = 1$: $a_0$ stays at $1$ with reward $\frac{1}{2}$; $a_1$ steps $1 \to 0$ with reward $0$.
- At $s = 2$: $a_0$ stays at $2$ with reward $\frac{1}{2}$; $a_1$ steps $2 \to 1$ with reward $0$.

The unique minimum-sup-norm Bellman solution is $h^* = (1, 0, -1)$ with $\rho^* = 1$ and $D = \|h^*\|_\infty = 1$, attained by $\pi^* = (a_0, a_1, a_1)$.

### Instance B: Explicit Ergodic Chain $M_2^{\mathrm{erg}}$ from Theorem 2(1) ($k = 2$, $L = 3$, $4$ states)

Set $k = 2$, $L = k + 1 = 3$, and substitute Theorem 2(1)'s explicit parameters:
$$q = \frac{1}{2L} = \frac{1}{6}, \qquad \delta = \frac{3}{L} = 1, \qquad \varepsilon = \frac{1}{12L + 1} = \frac{1}{37}, \qquad \eta = \frac{6}{12L + 1} = \frac{6}{37}.$$
Then $\rho^* = \frac{1}{1 + 3/6} = \frac{2}{3}$, $D = \frac{3 \cdot (2/3)}{2} = 1$, $B = \frac{1}{q} + L = 9$, and $W = \frac{1}{\varepsilon} - 1 = 36$. Every stationary deterministic policy satisfies $(P_\pi^6)(s, s') > 0$ for all $s, s' \in \{0, 1, 2, 3\}$.

### Instance C: Edge Case $k = 0$ ($L = 1$, $2$ states)

When $k = 0$, the planner initializes at $V^0 = 0$ and immediately outputs $\pi_0 \in \mathrm{Greedy}(0)$ (the iterate-span condition for $1 \le i \le k$ is vacuous):
- **Deterministic $M_0^{\mathrm{det}}(1, \frac{1}{2})$:** $\rho^* = 1$, $h^* = (\frac{1}{2}, -\frac{1}{2})$, $D = \frac{1}{2} \in (0, 1]$.
- **Ergodic $M_0^{\mathrm{erg}}$ from Theorem 2(1):** $q = \frac{1}{4}$, $\delta = 1$, $\varepsilon = \frac{1}{21}$, $\eta = \frac{4}{21}$, $\rho^* = \frac{4}{5}$, $D = \frac{2}{5} \in (0, 1]$, $B = 5$, and $W = 20$.

## Common Mistakes

1. **Placing the suboptimal lure reward $\eta > 0$ only at the final state $s = L$:** On a $3$-state chain ($k = 1$) where state $0$ has reward $1$, state $1$ has reward $0$ for both actions, and *only* state $2$ has a stay reward $\eta = \frac{1}{2}$, we get $T V^0 = (1, 0, \frac{1}{2}) \notin E_1$. Because the span condition allows **negative** real coefficients, the planner can set $V^1 := -2(T V^0 - V^0) = (-2, 0, -1)$, obtaining $Q_{V^1}(2, a_0) = \frac{1}{2} - 1 = -\frac{1}{2} < 0 = Q_{V^1}(2, a_1)$ and escaping the lure at step $k = 1$. Giving **every** chain state $s \in \{1, \dots, L\}$ the same local lure reward $\eta$ makes $v(s) = v(s - 1)$ cancel identically on $E_j$ regardless of the sign or magnitude of $v(j)$.
2. **Leaving a tie at state $L$ ($\eta = 0$):** Because the problem takes $\inf_{\pi_k \in \mathrm{Greedy}(V^k)}$, any tie $Q_{V^k}(L, a_0) = Q_{V^k}(L, a_1)$ is broken in favor of the optimal progress action $a_1$, collapsing the lower bound to zero. Strict positivity $\eta > 0$ makes $a_0$ the **unique** maximizer at state $L$ with zero ties.
3. **Forgetting to prove bias uniqueness when computing $D$:** Verifying $T h^* = h^* + \rho^* \mathbf{1}$ with $\|h^*\|_\infty = 1$ proves only the *upper* bound $D \le 1$; it does not rule out a nonlinear Bellman solution with smaller sup-norm (which could make $D = 0$, violating $D \in (0, 1]$, or weaken the normalized bound $c D / (k + 1)$). Lemmas 2.2 and 3.2 explicitly prove that *every* solution to $Th = h + \rho^*\mathbf{1}$ is an additive shift of $h^*$, establishing exact $D = \frac{L\rho^*}{2}$ without circularity.

## Questions

1. **Adversarial negative scaling on Instance A:** Starting from $V^0 = (0, 0, 0)$ on Instance A ($M_1^{\mathrm{det}}(1, \frac{1}{2})$), compute $r^0 := T V^0 - V^0$. Now choose the wild negative iterate $V^1 := -10 r^0$. Verify $V^1 \in E_1$, compute $Q_{V^1}(2, a_0)$ and $Q_{V^1}(2, a_1)$ explicitly, verify that $\pi_1(2) = a_0$ is strictly forced, and check both $\|\rho^* \mathbf{1} - \rho^{\pi_1}\|_\infty \ge \frac{1}{2}$ and $\|T V^1 - V^1 - \rho^* \mathbf{1}\|_\infty \ge \frac{1}{2}$.
2. **Escaping at step $k + 1 = 2$ (exact sharpness of $n = k + 2$):** On Instance A, instead choose the positive scaling $V^1 := 2 r^0 = (2, 1, 1)$. Compute $T V^1$ and $r^1 := T V^1 - V^1$. Verify that $V^2 := 2 r^0 + 2 r^1 \in \mathrm{span}_{\mathbb{R}}\{r^0, r^1\}$ equals $h^* + 3\mathbf{1}$, and confirm that its unique greedy policy $\pi_2 \in \mathrm{Greedy}(V^2)$ equals $\pi^* = (a_0, a_1, a_1)$ with zero policy loss.
3. **Closed-form Poisson loss across all $m \in \{0, 1, 2, 3\}$ on Instance B:** Using Lemma 3.3 on Instance B ($B = 9, W = 36, \delta = 1, q = \frac{1}{6}, \varepsilon = \frac{1}{37}, \eta = \frac{6}{37}, \rho^* = \frac{2}{3}$), compute the exact average reward $\rho_\pi$ and exact uniform state-wise loss $\rho^* - \rho_\pi$ for each lingering count $m \in \{0, 1, 2, 3\}$, and verify that $m \ge 1$ guarantees $\rho^* - \rho_\pi \ge \frac{2}{5} = \frac{6}{5(2 + 1)}$.
4. **Direct Poisson equation verification on Instance B ($m = 1$):** For the policy $\pi = (a_0, a_1, a_1, a_0)$ on Instance B (lingering only at state $s = 3$, so $m = 1$ and $\rho_\pi = \frac{4}{15}$), compute the explicit prefix-sum potential $h_\pi$ from Lemma 3.3 and verify $r_\pi(s) + (P_\pi h_\pi)(s) = h_\pi(s) + \frac{4}{15}$ at every state $s \in \{0, 1, 2, 3\}$.
5. **Checking the edge case $k = 0$ (Instance C):** On both the deterministic and ergodic MDPs of Instance C, verify $D \in (0, 1]$, compute $Q_{V^0}(1, a_0)$ vs. $Q_{V^0}(1, a_1)$ at $V^0 = 0$, confirm $\pi_0(1) = a_0$ uniquely, and calculate the exact policy loss on both MDPs.

## Worked answers

**1.** Starting at $V^0 = (0, 0, 0)$ on Instance A ($\delta = 1, \eta = \frac{1}{2}$):
- $(T V^0)(0) = \max(1 + 0, 0) = 1$, $(T V^0)(1) = \max(\frac{1}{2} + 0, 0) = \frac{1}{2}$, $(T V^0)(2) = \max(\frac{1}{2} + 0, 0) = \frac{1}{2}$.
- Hence $r^0 = T V^0 - V^0 = (1, \frac{1}{2}, \frac{1}{2}) \in E_1$.
- Setting $V^1 = -10 r^0 = (-10, -5, -5)$, we have $V^1(1) = V^1(2) = -5$, so $V^1 \in E_1$.
- At state $s = 2$:
  $$Q_{V^1}(2, a_0) = \frac{1}{2} + V^1(2) = -\frac{9}{2}, \qquad Q_{V^1}(2, a_1) = 0 + V^1(1) = -5.$$
  Since $-\frac{9}{2} > -5$, action $a_0$ is the strict unique maximizer, forcing $\pi_1(2) = a_0$.
- Under $\pi_1(2) = a_0$, state $2$ is absorbing with reward $\frac{1}{2}$ forever, so $\rho^{\pi_1}(2) = \frac{1}{2}$ and $\|\rho^*\mathbf{1} - \rho^{\pi_1}\|_\infty \ge 1 - \frac{1}{2} = \frac{1}{2}$.
- Moreover $(T V^1)(2) = -\frac{9}{2}$, so $(T V^1 - V^1)(2) = -\frac{9}{2} - (-5) = \frac{1}{2}$, giving $\|T V^1 - V^1 - \rho^*\mathbf{1}\|_\infty \ge |\frac{1}{2} - 1| = \frac{1}{2}$.

**2.** Setting $V^1 = 2 r^0 = (2, 1, 1)$ on Instance A:
- $(T V^1)(0) = \max(1 + 2, 1) = 3$, $(T V^1)(1) = \max(\frac{1}{2} + 1, 2) = 2$, $(T V^1)(2) = \max(\frac{1}{2} + 1, 1) = \frac{3}{2}$.
- Hence $r^1 = T V^1 - V^1 = (1, 1, \frac{1}{2})$. Notice $r^1(1) = 1 \neq \frac{1}{2} = r^1(2)$: information from state $0$ has now reached state $1$, breaking out of $E_1$.
- Forming $V^2 = 2 r^0 + 2 r^1 = (2, 1, 1) + (2, 2, 1) = (4, 3, 2) = (1, 0, -1) + (3, 3, 3) = h^* + 3\mathbf{1}$ gives:
  - $s = 0$: $Q_{V^2}(0, a_0) = 1 + 4 = 5 > 2 = Q_{V^2}(0, a_1) \implies \pi_2(0) = a_0$;
  - $s = 1$: $Q_{V^2}(1, a_0) = \frac{1}{2} + 3 = \frac{7}{2} < 4 = Q_{V^2}(1, a_1) \implies \pi_2(1) = a_1$;
  - $s = 2$: $Q_{V^2}(2, a_0) = \frac{1}{2} + 2 = \frac{5}{2} < 3 = Q_{V^2}(2, a_1) \implies \pi_2(2) = a_1$.
  Thus $\pi_2 = \pi^*$ uniquely, attaining zero policy loss at step $k + 1 = 2$.

**3.** On Instance B, $\frac{\delta}{q} = 6$, $\frac{\eta}{\varepsilon} = 6$, $\frac{\eta}{1 - \varepsilon} = \frac{6/37}{36/37} = \frac{1}{6}$, and $\rho^* - \frac{\eta}{1 - \varepsilon} = \frac{2}{3} - \frac{1}{6} = \frac{1}{2}$. By Lemma 3.3, $\rho_\pi = \frac{6 + 6m}{9 + 36m} = \frac{2(1 + m)}{3(1 + 4m)}$ and $\rho^* - \rho_\pi = \frac{36m}{9 + 36m} \cdot \frac{1}{2} = \frac{2m}{1 + 4m}$:
- $m = 0$: $\rho_\pi = \frac{2}{3}$, loss $= 0$;
- $m = 1$: $\rho_\pi = \frac{4}{15}$, loss $= \frac{2}{5} = \frac{6}{5(2 + 1)}$;
- $m = 2$: $\rho_\pi = \frac{2}{9}$, loss $= \frac{4}{9} > \frac{2}{5}$;
- $m = 3$: $\rho_\pi = \frac{8}{39}$, loss $= \frac{6}{13} > \frac{2}{5}$.
Since $\frac{2m}{1 + 4m}$ increases strictly with $m$, every policy with $m \ge 1$ suffers uniform loss at least $\frac{2}{5}$ at every state.

**4.** For $\pi = (a_0, a_1, a_1, a_0)$ ($m = 1$, $\rho_\pi = \frac{4}{15}$), we have $(\tau_1, \tau_2, \tau_3) = (1, 1, 37)$ and $(\bar{r}_1, \bar{r}_2, \bar{r}_3) = (0, 0, 6)$. The prefix sums of Lemma 3.3 give:
- $h_\pi(0) = 0$;
- $h_\pi(1) = 0 - \frac{4}{15} = -\frac{4}{15}$;
- $h_\pi(2) = -\frac{4}{15} - \frac{4}{15} = -\frac{8}{15}$;
- $h_\pi(3) = -\frac{8}{15} + 6 - 37 \cdot \frac{4}{15} = \frac{-8 + 90 - 148}{15} = -\frac{66}{15} = -\frac{22}{5}$.
Direct substitution confirms $r_\pi(s) + (P_\pi h_\pi)(s) = h_\pi(s) + \frac{4}{15}$ at every state:
- $s = 0$: $1 + \frac{5}{6}(0) + \frac{1}{6}\left(-\frac{22}{5}\right) = 1 - \frac{11}{15} = \frac{4}{15} = h_\pi(0) + \frac{4}{15}$;
- $s = 1$: $0 + h_\pi(0) = 0 = -\frac{4}{15} + \frac{4}{15} = h_\pi(1) + \frac{4}{15}$;
- $s = 2$: $0 + h_\pi(1) = -\frac{4}{15} = -\frac{8}{15} + \frac{4}{15} = h_\pi(2) + \frac{4}{15}$;
- $s = 3$: $\frac{6}{37} + \frac{36}{37}\left(-\frac{22}{5}\right) + \frac{1}{37}\left(-\frac{8}{15}\right) = \frac{90 - 792 \cdot 3 - 8}{555} = -\frac{2294}{555} = -\frac{62}{15} = -\frac{22}{5} + \frac{4}{15} = h_\pi(3) + \frac{4}{15}$.

**5.** At $k = 0$ ($L = 1$, $V^0 = (0, 0)$):
- **Deterministic $M_0^{\mathrm{det}}(1, \frac{1}{2})$:** $D = \frac{1 \cdot 1}{2} = \frac{1}{2} \in (0, 1]$. At state $1$: $Q_0(1, a_0) = \frac{1}{2} > 0 = Q_0(1, a_1)$, forcing $\pi_0(1) = a_0$ uniquely with $\rho^{\pi_0}(1) = \frac{1}{2}$ and loss $1 - \frac{1}{2} = \frac{1}{2}$.
- **Ergodic $M_0^{\mathrm{erg}}$:** $D = \frac{1 \cdot (4/5)}{2} = \frac{2}{5} \in (0, 1]$. At state $1$: $Q_0(1, a_0) = \frac{4}{21} > 0 = Q_0(1, a_1)$, forcing $\pi_0(1) = a_0$ uniquely ($m = 1$). By Lemma 3.3, $\rho_{\pi_0} = \frac{4 + 4}{5 + 20} = \frac{8}{25}$ at both states $s \in \{0, 1\}$, yielding uniform loss $\frac{4}{5} - \frac{8}{25} = \frac{12}{25}$.
