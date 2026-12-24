# Worked Exercise: Tracing the $m = 1$ vs. $m = 2$ Split in KL-Regularized Policy Iteration

Consider the four-state deterministic MDP $s_{\mathrm{pre}} \to s_0 \to \{s_1, s_2\}$ with two actions $\{a_0, a_1\}$, discount $\gamma = 9/10$, KL weight $\lambda = 1$, rewards $r(s_0, a_0) = 1$ and $0$ elsewhere ($R = 1$), initial uniform policy $\pi_0 \equiv 1/2$, initial value $q_0 \equiv 0$, and alternating errors
$$\varepsilon_j(s_1, a_0) = (-1)^{j-1}, \qquad \varepsilon_j(s_1, a_1) = -(-1)^{j-1}, \qquad \varepsilon_j(s, a) = 0 \text{ for } s \neq s_1.$$

## Common Mistake to Watch For

A natural intuition from Vieillard et al.'s Theorem 1 ($m = 1$) is: *"Taking $m \ge 2$ evaluation steps makes $q_{j+1}$ closer to the true regularized action-value function of $\pi_{j+1}$, so signed error cancellation should stay just as strong—or even improve."*

**Why that intuition fails:** At $m = 1$, the single KL penalty $-\gamma \lambda P\,\mathrm{KL}(\pi_{j+1} \| \pi_j)$ pairs with $\gamma P E_{\pi_{j+1}} q_j$ via the Gibbs identity and telescopes across rounds. At $m \ge 2$, the $m - 1$ outer Bellman steps apply $-\lambda\,\mathrm{KL}(\pi_{j+1} \| \pi_j)$ again without a matching Gibbs partner. Because KL divergence is nonnegative and strictly convex, zero-mean oscillations at a downstream state ($s_1$) create a strictly negative, non-telescoping value bias $-\alpha_m d_j$ that flows backward to the decision state ($s_0$) and overturns the optimal action.

## Questions

1. **First two rounds ($j = 1, 2$) at $s_1$ and $s_0$:** Compute $\pi_1, q_1, \pi_2$, and the scalar offset $v_2 = q_1^{(m)}(s_1, a)$ for both $m = 1$ and $m = 2$, in terms of $L = \log\cosh(1) \approx 0.4338$ and $d_{\mathrm{odd}} = \tanh(1) - L \approx 0.3278$.
2. **Even-round cancellation vs. odd-round bias:** Compute $v_3$ for both $m = 1$ and $m = 2$, and explain why the sum $v_2 + v_3$ stays positive for $m = 1$ but turns negative for $m = 2$.
3. **Falsifiable early-training trap:** On this MDP with $m = 2$, what happens to $\pi_k(a_0 \mid s_0)$ during the first 5 iterations versus after iteration 14? Why would stopping an empirical check at $k = 5$ give the wrong conclusion?
4. **Falsifiable discount prediction:** Keeping $m = 2$, $\lambda = 1$, $r(s_0, a_0) = 1$, and $\varepsilon_j(s_1, \cdot) = \pm(1, -1)$ fixed, predict whether $\pi_k(a_0 \mid s_0)$ converges to $1$ or to $0$ when (a) $\gamma = 4/5 = 0.80$ and (b) $\gamma = 9/10 = 0.90$.
5. **Diagnostic ablation (operator change):** Suppose we keep $m = 2$, $\gamma = 9/10$, and the exact same alternating errors $\varepsilon_j$, but remove the $-\lambda\,\mathrm{KL}(\pi_{j+1} \| \pi_j)$ term from the evaluation operator (using ordinary unregularized Bellman evaluation $(T_{\pi_{j+1}})^2 q_j + \varepsilon_{j+1}$). What happens to $v_j$ and $\pi_k(a_0 \mid s_0)$?

---

## Worked answers
**1.** Since $\pi_0 \equiv u = (\tfrac{1}{2}, \tfrac{1}{2})$ and $q_0 \equiv 0$, we get $\pi_1 \equiv u$ and $\mathrm{KL}(\pi_1 \| \pi_0) \equiv 0$. Hence $q_0^{(m)}(s_1, \cdot) = 0$ and $q_0^{(m)}(s_0, \cdot) = (1, 0)$ for every $m \ge 1$. Adding $\varepsilon_1$ gives $q_1(s_1, \cdot) = (+1, -1)$ and $q_1(s_0, \cdot) = (1, 0)$, so $v_1 = 0$.

Updating the policy from $(\pi_1, q_1)$ gives $\pi_2(\cdot \mid s_1) = p = (e/(e+e^{-1}), e^{-1}/(e+e^{-1}))$, with $\mathrm{KL}(p \| u) = d_{\mathrm{odd}} = \tanh(1) - L$. Applying $T^1_{\pi_2 \mid \pi_1}$ once at $s_1$ gives
$$q_1^{(1)}(s_1, a) = \gamma\bigl((E_p q_1)(s_1) - d_{\mathrm{odd}}\bigr) = \gamma\bigl(\tanh(1) - (\tanh(1) - L)\bigr) = \gamma L \approx +0.3904.$$
Thus for $m = 1$, $v_2 = \gamma L \approx +0.3904$. Applying $T^1_{\pi_2 \mid \pi_1}$ a second time subtracts $d_{\mathrm{odd}}$ again without any fresh advantage term:
$$q_1^{(2)}(s_1, a) = \gamma\bigl(q_1^{(1)}(s_1, a) - d_{\mathrm{odd}}\bigr) = \gamma^2 L - \gamma d_{\mathrm{odd}} \approx 0.3514 - 0.2950 = +0.0563.$$
Thus for $m = 2$, $v_2 = \gamma^2 L - \gamma d_{\mathrm{odd}} \approx +0.0563$. Notice that the extra step already shrank $v_2$ by $\gamma d_{\mathrm{odd}} \approx 0.2950$.

**2.** At $j = 2$, $q_2(s_1, \cdot) = (v_2 - 1, v_2 + 1)$, so $\pi_3(\cdot \mid s_1)$ returns to uniform $u$, with $\mathrm{KL}(u \| p) = d_{\mathrm{even}} = L$ and $(E_u q_2)(s_1) - d_{\mathrm{even}} = v_2 - L$.
- For $m = 1$: $v_3 = \gamma(v_2 - L) = \gamma(\gamma L - L) = -\gamma(1-\gamma) L \approx -0.0390$, so $v_2 + v_3 = \gamma^2 L \approx +0.3514 > 0$. The oscillations stay small and cancel cleanly over two steps.
- For $m = 2$: $v_3 = \gamma^2 v_2 - \gamma d_{\mathrm{even}} - \gamma^2 L = \gamma^2 v_2 - \gamma(1 + \gamma) L \approx 0.0456 - 0.7418 = -0.6961$, so $v_2 + v_3 \approx -0.6398 < 0$. Each even round pays *both* the negative Gibbs term $-\gamma^2 L$ and the extra unpaired KL penalty $-\gamma L$.

**3.** Because $v_1 = 0$, $v_2 \approx +0.0563$, $v_3 \approx -0.6961$, and $v_4 \approx -0.5075$, the increments $1 + v_j$ to $\log\frac{\pi_k(a_0 \mid s_0)}{\pi_k(a_1 \mid s_0)}$ are all **positive** for $j = 1, 2, 3, 4$! Consequently, $\pi_k(a_0 \mid s_0)$ climbs from $0.5000$ ($k = 1$) to $0.9455$ ($k = 5$, suboptimality $0.0491$). Only at $j = 5$ does $v_5 \approx -1.1529$ drop below $-1$, turning the increments negative. The cumulative log-odds finally crosses $0$ between $k = 13$ ($+0.1588$, $\pi_{13}(a_0 \mid s_0) \approx 0.5396$) and $k = 14$ ($-0.7040$, $\pi_{14}(a_0 \mid s_0) \approx 0.3309$), after which it diverges linearly to $-\infty$ at rate $\approx -1.6076$ per two rounds. Stopping at $k = 5$ would mistake the initial transient for convergence.

**4.** From the telescoping identity in [manuscript.md](manuscript.md), the asymptotic two-step log-odds drift at $s_0$ for $m = 2$ is
$$\Delta_2(\gamma) = 2 - \frac{\gamma}{1 - \gamma^2}\tanh(1).$$
- **(a) At $\gamma = 4/5 = 0.80$:** $\frac{\gamma}{1 - \gamma^2}\tanh(1) = \frac{0.80}{0.36}\tanh(1) \approx 2.2222 \times 0.7616 \approx 1.6924 < 2$, so $\Delta_2(0.80) \approx +0.3076 > 0$. Thus $\pi_k(a_0 \mid s_0) \to 1$!
- **(b) At $\gamma = 9/10 = 0.90$:** $\frac{\gamma}{1 - \gamma^2}\tanh(1) = \frac{0.90}{0.19}\tanh(1) \approx 4.7368 \times 0.7616 \approx 3.6076 > 2$, so $\Delta_2(0.90) \approx -1.6076 < 0$. Thus $\pi_k(a_0 \mid s_0) \to 0$!

The exact critical discount separating the two regimes on this chain is $\gamma_*(2) = \frac{-\tanh(1) + \sqrt{\tanh(1)^2 + 16}}{4} \approx 0.8276$.

**5.** Without the $-\lambda\,\mathrm{KL}(\pi_{j+1} \| \pi_j)$ term in the evaluation operator, $(E_{\pi_{j+1}} q_j)(s_1)$ is $v_j + \tanh(1)$ for odd $j$ and $v_j + 0 = v_j$ for even $j$ (still no negative KL penalty at all!). Hence $v_{j+1} = \gamma^2 v_j + \gamma^2 \tanh(1)$ when $j$ is odd and $v_{j+1} = \gamma^2 v_j$ when $j$ is even, so $v_j \ge 0$ for every $j \ge 1$! Therefore $1 + v_j \ge 1$ every round and $\pi_k(a_0 \mid s_0) \to 1$ monotonically. This confirms that the failure is caused specifically by repeating the KL-penalized evaluation operator $T^\lambda_{\pi_{j+1} \mid \pi_j}$ for $m \ge 2$ steps.
