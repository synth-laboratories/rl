# Can regularized policy iteration preserve signed error cancellation after multiple evaluation steps?

**No.** For every fixed finite integer $m \ge 2$, no constant $C_m$ (indeed, no constant independent of the iteration count $k$) can make the [signed-error bound in FRL-443](https://frontierrltheory.com/questions/frl-443.html) hold across all finite discounted MDPs and admissible error sequences. A single deterministic four-state, two-action chain with exact reward bound $R = \|r\|_\infty = 1$, discount $\gamma = 9/10$, KL weight $\lambda = 1$, zero initialization $q_0 \equiv 0$, and alternating zero-mean errors $\varepsilon_j \in \{-1, 0, +1\}$ breaks the bound for every $m \ge 2$ as $k = 2n \to \infty$.

At every even iteration $k = 2n$, the signed errors cancel identically ($\frac{1}{2n}\sum_{j=1}^{2n} \varepsilon_j = 0$), so the right-hand side of the proposed bound decays as $O(1/k) \to 0$. Yet the policy converges exponentially fast to a strictly suboptimal action, driving the unregularized suboptimality $\|q^* - q^{\pi_{2n}}\|_\infty$ strictly above $9/20$ for every $n \ge 19$ and exponentially close to $9/10$.

## Why $m = 1$ cancels errors while $m \ge 2$ fails

In one-step KL-regularized value iteration ($m = 1$), each round subtracts the KL penalty once:
$$q_{j+1} = r + \gamma P\bigl(E_{\pi_{j+1}} q_j - \lambda\,\mathrm{KL}(\pi_{j+1}\|\pi_j)\bigr) + \varepsilon_{j+1}.$$
Because $\pi_{j+1}(\cdot \mid s) \propto \pi_j(\cdot \mid s)\exp(q_j(s,\cdot)/\lambda)$, the Gibbs variational identity pairs $E_{\pi_{j+1}} q_j$ with $-\lambda\,\mathrm{KL}(\pi_{j+1}\|\pi_j)$ so that, for any comparator policy $\pi$,
$$E_{\pi_{j+1}} q_j - \lambda\,\mathrm{KL}(\pi_{j+1}\|\pi_j) = E_\pi q_j + \lambda\bigl(\mathrm{KL}(\pi\|\pi_{j+1}) - \mathrm{KL}(\pi\|\pi_j)\bigr).$$
The divergence differences telescope across rounds $j$, yielding the signed-average bound of Vieillard et al. (Theorem 1).

When $m \ge 2$, applying $T^\lambda_{\pi_{j+1} \mid \pi_j}$ repeatedly adds $m - 1 \ge 1$ **extra** copies of $-\gamma \lambda P\,\mathrm{KL}(\pi_{j+1}\|\pi_j)$ propagated forward along $P^{\pi_{j+1}}$. These extra penalties have no matching $E_{\pi_{j+1}} q_j$ partner, are strictly nonpositive, and **never telescope**.

## The four-state mechanism

Consider four states $s_{\mathrm{pre}} \to s_0 \to \{s_1, s_2\}$ with two actions $\{a_0, a_1\}$:

- From $s_{\mathrm{pre}}$, either action moves deterministically to $s_0$ with reward $0$.
- From $s_0$, action $a_0$ earns reward $1$ and enters absorbing state $s_1$; action $a_1$ earns reward $0$ and enters absorbing state $s_2$.
- Both $s_1$ and $s_2$ are zero-reward absorbing states.

The unique optimal action at $s_0$ is $a_0$, and for every policy $\pi$ the unregularized suboptimality is $\|q^* - q^\pi\|_\infty = \frac{9}{10}(1 - \pi(a_0 \mid s_0))$.

Now add period-2 zero-mean errors only at the absorbing state $s_1$: $\varepsilon_j(s_1, a_0) = (-1)^{j-1}$ and $\varepsilon_j(s_1, a_1) = -(-1)^{j-1}$. These errors cause $\pi_j(\cdot \mid s_1)$ to oscillate every round between the uniform distribution $u = (\tfrac{1}{2}, \tfrac{1}{2})$ and the tilted distribution $p \propto (e, e^{-1})$, generating positive KL divergence $d_{\mathrm{odd}} + d_{\mathrm{even}} = \tanh(1) \approx 0.7616$ every two rounds.

- For $m = 1$, the single KL penalty at $s_1$ cancels cleanly against the alternating reward-free advantage via the Gibbs identity; the value offset $v_j$ at $s_1$ stays bounded and centered, so $q_j(s_0, a_0) = 1 + v_j$ averages $+1$ and $\pi_k(a_0 \mid s_0) \to 1$.
- For $m \ge 2$, the $m - 1$ extra backups accumulate a permanent negative KL debt at $s_1$ with average two-step slope strictly less than $-7/2$ at $\gamma = 9/10$. That debt flows back into $q_j(s_0, a_0) = 1 + v_j$, dragging its two-step sum strictly below $-3/2$. After a brief transient where $\pi_k(a_0 \mid s_0)$ initially rises (peaking at $0.9455$ at $k = 5$ for $m = 2$), the negative bias overwhelms the $+1$ reward and drives $\pi_k(a_0 \mid s_0) \to 0$.

## Controlled comparison on the same four-state MDP

All runs below use the identical MDP ($\gamma = 9/10$, $\lambda = 1$, $q_0 \equiv 0$) and identical zero-mean errors $\varepsilon_j$, with $\|q_j\|_\infty < 10 = R/(1-\gamma)$ throughout and $\bigl\|\frac{1}{k}\sum_{j=1}^k \varepsilon_j\bigr\|_\infty = 0$ at every even $k$:

| Evaluation steps $m$ | Asymptotic log-odds drift per 2 rounds | $\log\frac{\pi_{38}(a_0 \mid s_0)}{\pi_{38}(a_1 \mid s_0)}$ | $\|q^* - q^{\pi_{38}}\|_\infty$ | $\|q^* - q^{\pi_{1000}}\|_\infty$ |
| --- | ---: | ---: | ---: | ---: |
| $m = 1$ (control) | $+2.0000$ | $+38.81$ | $0.000000$ | $0.000000$ |
| $m = 2$ | $-1.6076$ | $-19.31$ | $0.900000$ | $0.900000$ |
| $m = 3$ | $-2.8056$ | $-42.40$ | $0.900000$ | $0.900000$ |
| $m = 10$ | $-4.4466$ | $-77.14$ | $0.900000$ | $0.900000$ |

## Verification and scope

- **Formal verification:** [Lean 4](Solution.lean) verifies the entire disproof of FRL-443 v1 end-to-end across all 8 certified targets in [targets.json](targets.json), with zero prose bridge and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). See [review/scope.md](review/scope.md) for the line-by-line correspondence audit.
- **Prior work:** [review/literature.md](review/literature.md) documents our search through 2026-12-23 across regularized dynamic programming, policy mirror descent, finite-memory and multi-step TD variants, and negative results; no prior resolution of FRL-443 v1 was located.
- **Full argument and practice:** [manuscript.md](manuscript.md) presents the complete self-contained proof and structural remarks; [exercise.md](exercise.md) provides a worked step-by-step calculation and falsifiable threshold predictions. Human technical review and independent priority confirmation remain pending.
