# Can bigger buffers and batches make fixed-step linear TD arbitrarily accurate?

**Yes.** For every finite irreducible aperiodic Markov chain started in its stationary law, bounded deterministic reward, discount $\gamma \in (0, 1)$, bounded linear features with positive-definite stationary covariance, and deterministic initialization $\theta_0$, there is a fixed step-size threshold $\alpha_0 > 0$—depending only on the transition law, discount, and features, and completely independent of buffer size $B$ and batch size $L$—such that for every constant step size $\alpha \in (0, \alpha_0]$, unprojected simultaneous minibatch linear TD from a continuously refreshed FIFO replay buffer satisfies
$$
\bigl(\mathbb{E}\|\theta_k - \theta_*\|_2^2\bigr)^{1/2}
\le C\bigl(q^k \|\theta_0 - \theta_*\|_2 + B^{-1/2} + L^{-1/2}\bigr)
\le C\bigl(q^k \|\theta_0 - \theta_*\|_2 + B^{-1/4} + L^{-1/4}\bigr)
$$
uniformly for all $B \ge B_0(\alpha)$, all $L \ge 1$ (in particular all $1 \le L \le B$), and all $k \ge 0$.

This resolves [FRL-480 v1](../../../../FrontierRL-public/questions/FRL-480/v1/) in the affirmative and sharpens the frozen $B^{-1/4} + L^{-1/4}$ benchmark (inherited from Lim and Lee's tabular Theorem 3.6(1)) to the tight parametric rate $B^{-1/2} + L^{-1/2}$.

## Why the naive barrier breaks down

Standard Markovian linear stochastic approximation theory cannot resolve this question by treating the rolling FIFO buffer $(Z_{k+1}, \dots, Z_{k+B})$ as an augmented Markov chain: that augmented chain has mixing time $\Theta(B)$, which would force the step size $\alpha$ to shrink like $O(1/B)$ instead of remaining fixed. Moreover, with linear features, a single transition $(s, s')$ can produce a locally expansive TD operator $\phi(s)(\gamma \phi(s') - \phi(s))^\top$ with positive eigenvalues, threatening instability for unprojected iterates.

Two structural properties of consecutive FIFO replay overcome both obstacles simultaneously:

1. **Pathwise FIFO buffer telescoping.** Because the buffer holds $B$ *consecutive* transitions along a single trajectory, every interior state enters once as a next-state and leaves once as a current-state. Applying AM–GM step by step telescopes both the empirical drift $v^\top \bar{A}_k v$ and the minibatch second moment $\frac{1}{B}\sum \|A(Z_t)v\|_2^2$ directly against the empirical feature covariance $\hat{\Sigma}_k$, leaving only an $O(1/B)$ boundary error from the two endpoints. For $\alpha \le \frac{1-\gamma}{4(1+\gamma^2)}$, no atypical Markov trajectory can cause $O(\alpha)$ expansion—only at most $1 + 3\alpha/B$ on rare poorly mixed buffers.
2. **Interleaved non-overlapping blocks and Poisson fourth moments.** Conditioning on the Markov trajectory turns the error into a scalar recursion $V_{k+1} \le \rho_k V_k + u_k$. Partitioning time indices into $B$ residue classes modulo $B$ separates every overlapping sequence of buffers into strictly non-overlapping Markov blocks of length $B$. Jensen's inequality plus exponential Markov concentration controls the random product $\mathbb{E}[\prod \rho_j^2] \le 2 e^{-a n}$ with a step-size threshold $\alpha_0$ determined solely by the base chain's mixing exponent $c_*$, independent of $B$. Pairing this with a Poisson-equation martingale fourth-moment bound $\mathbb{E}\|\bar{\xi}_m\|_2^4 \le C_4 / B^2$ cancels $\alpha$ in the geometric noise sum and delivers the sharp $B^{-1/2} + L^{-1/2}$ rate.

## Growing the batch alone is not enough

Both $B$ and $L$ must grow to drive the error to zero. On a 2-state Markov chain ($P_{01} = P_{10} = 1/4$, $\phi(0) = \phi(1) = 1$, $\gamma = 1/2$, $R(0,\cdot)=+1$, $R(1,\cdot)=-1$) at fixed step size $\alpha = 1/5$, the exact stationary root-mean-square error decomposes cleanly into buffer-induced error and minibatch sampling variance:

| Replay regime | $(B, L)$ | Exact stationary RMS | Bottleneck |
| --- | --- | --- | --- |
| Baseline | $(4, 4)$ | $0.74011$ | Both terms present |
| Grow only batch $L$ | $(4, 64) \to (4, \infty)$ | $0.72379 \to 0.72268$ | Stuck at strict buffer floor $\sqrt{1149/2200}$ |
| Grow only buffer $B$ | $(256, 4) \to (\infty, 4)$ | $0.31165 \to 0.22942$ | Stuck at strict minibatch floor $\sqrt{1/19}$ |
| Grow both $B$ and $L$ | $(256, 256) \to (1024, 1024)$ | $0.21429 \to 0.10869$ | Halves on every $4\times$ increase ($\Theta(B^{-1/2}+L^{-1/2})$) |

In the large-buffer regime $B \gg 1/(\alpha(1-\gamma))$, the exact stationary MSE approaches $12/B + \frac{4}{19 L}$, proving that both exponents in our sharper $B^{-1/2} + L^{-1/2}$ theorem are tight.

## Verification and scope

[Lean 4](review/scope.md) machine-checks the full theorem—including primitivity from irreducibility and aperiodicity, unique $\theta_*$, FIFO shift-convention invariance, non-vacuity, the sharper $B^{-1/2} + L^{-1/2}$ bound (`checkedStrongRateFRL480`), and the frozen FRL-480 v1 target (`checkedFRL480`)—using only the standard axioms `[propext, Classical.choice, Quot.sound]`. The [literature audit](review/literature.md) found no prior matching resolution through 22 December 2026. The complete proof and the 2-state tightness analysis appear in [`manuscript.md`](manuscript.md), with worked calculations in [`exercise.md`](exercise.md). These results apply to stationary on-policy linear TD(0); off-policy TD, Q-learning, nonlinear function approximation, and non-stationary policy updates remain separate questions.
