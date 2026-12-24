# Can adaptive level sampling make the final policy nearly stationary?

**No.** No choice of constant step sizes $(\eta_x, \eta_y)$, batch sizes $(b_x, b_y)$, and deterministic stopping index $K$ selected from the public bounds and accuracy $\varepsilon$ can guarantee $\mathbb{E}\,\|\nabla \Phi(x_K)\|_2 \le \varepsilon$ under the [frozen FRL-220 v2 specification](../../../../../FrontierRL-public/questions/FRL-220/v2/question.json).

We exhibit a fixed $C^\infty$ one-level, one-step, two-action POMDP ($N=H=d=|S|=|O|=1$, $|A|=2$, $\gamma=1/2$, $\alpha=\xi=R_{\max}=L_1=L_2=\Delta_0=1$, $\zeta=1/4$) with rewards $\pm 1$ and smooth action probabilities
$$
\pi_x(1) = \frac{1}{2} + \frac{x^2}{4(1+x^2)}, \qquad \pi_x(0) = \frac{1}{2} - \frac{x^2}{4(1+x^2)}.
$$
For **every** $\eta_x, \eta_y > 0$ and **every** $b_x, b_y, K \in \mathbb{Z}_{\ge 1}$, starting at the compatible point $x_0 = \frac{1}{2}(1+\eta_x)^{-K}$ forces
$$
\frac{5}{16} < x_K \le \frac{1}{2} \qquad \text{and} \qquad |\Phi'(x_K)| > \frac{1}{5}
$$
**deterministically on every stochastic sample path**, so $\mathbb{E}\,|\Phi'(x_K)| > \frac{1}{5}$.

## Why on-policy noise fails to save the last iterate

At $x = 0$, the expected return $J(x) = \frac{x^2}{2(1+x^2)}$ has a flat local minimum (an unstable local maximum of $\Phi(x) = -J(x)$). An iterate started exponentially close to $0$ creeps along the flat plateau for almost all $K$ updates before accelerating onto the steep flank around $x \approx 1/2$ precisely at update $K$.

In a general policy-gradient problem with action probabilities bounded below by $\zeta > 0$, every action has positive probability, so the REINFORCE estimator $\nabla_x \log \pi_x(a) \cdot r(a)$ is genuinely noisy—preventing a black-box reduction from deterministic first-order lower bounds such as Drori & Shamir (ICML 2020, Theorem 1). Here, **symmetric zero-variance cancellation** at the uniform policy neutralizes that noise: because $\pi_x(1)$ and $\pi_x(0)$ move equally in opposite directions and carry opposite rewards $+1$ and $-1$, both score realizations are strictly positive for $x > 0$ and satisfy
$$
\frac{x}{(1+x^2)\!\left(1+\frac{3}{2}x^2\right)} = g(x;1) \le g(x;a) \le g(x;0) = \frac{x}{(1+x^2)\!\left(1+\frac{1}{2}x^2\right)} \le x.
$$
Along the geometric reference path $r_k = \frac{1}{2}(1+\eta_x)^{-(K-k)}$, the per-step multiplicative shortfall is $O\!\left(\frac{\eta_x}{1+\eta_x} r_k^2\right)$, whose sum over $k=0,\dots,K-1$ cancels $\eta_x$ identically and stays strictly below $3/8$. Thus **every** realization—no matter how large $b_x$ or how small or large $\eta_x$—lands in $(5/16, 1/2]$ at step $K$.

## Average iterate versus predetermined last iterate

The witness does **not** contradict the best-iterate or average-iterate bounds of Monette et al. (RLJ 2025, Theorem 5.1) and Lin, Jin & Jordan (JMLR 2025, Theorem 17):

| Regime $(\eta_x, K)$ | Time-averaged $\frac{1}{K}\sum_{k=0}^{K-1}|\Phi'(x_k)|^2$ | Worst-case terminal $|\Phi'(x_K)|$ |
| --- | --- | --- |
| $(10^{-2}, 1000)$ | $< 1.25 \times 10^{-2}$ | $\ge 0.298768 > 0.2$ |
| $(2\times 10^{-4}, 50000)$ | $< 1.25 \times 10^{-2}$ | $\ge 0.298511 > 0.2$ |
| Arbitrary $(\eta_x > 0, K \ge 1)$ | $< \frac{1}{8\eta_x K}$ (pathwise) | $> \frac{1}{5} = 0.2$ (pathwise) |

An average bound guarantees a good index somewhere along the run, but that index depends on the unknown instance and initialization; evaluating the policy at a fixed terminal checkpoint $K$ can catch the learner right in the middle of a delayed escape.

## What is verified and what extends further

[Lean 4](Solution.lean) (independently replayed under `--trust=0 -DwarningAsError=true`; see [scope review](review/scope.md)) machine-checks the complete Theorem 1 refutation from first principles, including genuine calculus derivatives, `LipschitzWith 1` regularity, the simplex supremum definition of $\Phi$, `sInf (Set.range Phi) = -1/2`, the exact `Real.log` score estimator, finite-horizon path probability normalization, and the strict expectation lower bound. The [manuscript](manuscript.md) also proves **Theorem 2**, extending the same dimensionless obstruction to arbitrary non-degenerate public bounds ($N \ge 1, H \ge 1, d \ge 1, |A| \ge 2, \zeta < 1/|A|$, with $|S| \ge 2$ for $H \ge 2$) even under nontrivial noisy teacher updates on $\Delta_\xi$. The [literature audit](review/literature.md) records the comparison with Monette et al. (2025), Drori & Shamir (2020), and 2025–2026 minimax and policy-gradient work; priority confirmation and human technical review remain pending.
