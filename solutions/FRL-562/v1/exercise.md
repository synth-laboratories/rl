# Worked Example: Rank-1 Reset MDPs, Sharp 3-SAT Gaps, and the Policy-Triple LP Decomposition

To see every piece of Theorems 1–2 and Remark 5 in concrete exact arithmetic, we trace three small instances of the reduction $I_\beta(\Phi)$ alongside a constant-state instance.

### Instance A: Satisfiable Distinct-Variable 3-SAT Formula ($\beta = \frac{1}{2}$)

Take $k = 3$ variables $(x_1, x_2, x_3)$ and $m = 2$ clauses:
$$C_1 = (x_1 \vee x_2 \vee x_3), \qquad C_2 = (\neg x_1 \vee \neg x_2 \vee x_3).$$
The reduction $I_{1/2}(\Phi)$ has:
- $N = 1 + k + 2m = 8$ functional pairs, $|\mathcal{S}| = 2N = 16$ states, $|\mathcal{A}| = 2$ actions, and feature dimension $d = 2 + k + m = 7$, with coordinates $\theta = (z, u_0, u_1, u_2, u_3, w_1, w_2)$;
- initial distribution $\mu(s) = \frac{1}{16}$ and transitions $P(s' \mid s, a) = \frac{1}{16}$ for all $s, s', a$;
- clause balances $t_1(\theta) = -(u_0 + u_1 + u_2 + u_3 + w_1)$ and $t_2(\theta) = -(u_0 - u_1 - u_2 + u_3 + w_2)$;
- feature map $\phi(s, 0) = 0$ and $\phi(s, 1) = \frac{1}{2}(e_1 \pm a_p) \in \{-\frac{1}{2}, 0, +\frac{1}{2}\}^7$;
- expert policy $\pi \equiv 1$, center $c = e_1 = (1, 0, 0, 0, 0, 0, 0)$, and threshold $b = 1$.

### Instance B: Minimal Repeated-Variable Unsatisfiable Formula ($\beta = \frac{1}{3}$)

Take $k = 1$ variable $x_1$ and $m = 2$ clauses:
$$C_1 = (x_1 \vee x_1 \vee x_1), \qquad C_2 = (\neg x_1 \vee \neg x_1 \vee \neg x_1).$$
Here $N = 1 + 1 + 4 = 6$, $|\mathcal{S}| = 12$, $d = 5$, $\theta = (z, u_0, u_1, w_1, w_2)$, and the six linear functionals are
$$g_1 = u_0,\quad g_2 = u_1,\quad g_3 = w_1,\quad g_4 = w_2,\quad g_5 = -(u_0 + 3u_1 + w_1),\quad g_6 = -(u_0 - 3u_1 + w_2).$$
Theorem 1 guarantees $s_{\max}(\pi, c) \le 1 - \frac{2}{3N} = 1 - \frac{2}{18} = \frac{8}{9}$.

### Instance C: All-Eight-Clauses Distinct-Variable Unsatisfiable Formula ($\beta = \frac{1}{2}$)

Take $k = 3$ variables $(x_1, x_2, x_3)$ and $m = 8$ clauses consisting of all $2^3 = 8$ sign combinations $(\pm x_1 \vee \pm x_2 \vee \pm x_3)$. Here $N = 1 + 3 + 16 = 20$, $|\mathcal{S}| = 40$, $d = 13$, and Theorem 1 guarantees $s_{\max}(\pi, c) \le 1 - \frac{2}{N} = 1 - \frac{2}{20} = \frac{9}{10}$.

## Common Mistakes

1. **Treating $K(\pi)$ as an arbitrary polytope without embedding the span seminorm:** Maximizing an explicit $\ell_1$ norm over a general $\mathcal{H}$-polytope is classically $\mathrm{NP}$-hard, but FRL-562 restricts both the constraint set ($K(\pi)$ must be the Bellman optimality cone of a tabular discounted MDP) and the objective (both normalization $\|\theta\|_D = 1$ and distance $\|\theta - c\|_D$ are the *same* implicit MDP policy-return span seminorm $\max_\sigma J_\theta(\sigma) - \min_\sigma J_\theta(\sigma)$). Without the rank-1 reset MDP construction (Lemma 2) and paired functionals $z \pm g_p(\theta)$ (Claim 3), the normalization surface $\|\theta\|_D = 1$ is nonlinear and nonconvex on $\mathbb{R}^d$, and the cone constraints do not decouple.
2. **Omitting the spin-reference variable $u_0$ in the clause balance $t_r(\theta)$:** Because $\|\theta - c\|_D = \frac{1}{N}\sum_p |g_p(\theta)|$ is invariant under simultaneously negating $(u_0, u_1, \dots, u_k, w_1, \dots, w_m)$, a clause sum without $u_0$ could not distinguish the all-false literal pattern $(-1, -1, -1)$ from the all-true literal pattern $(+1, +1, +1)$! Including $u_0$ breaks sign symmetry by encoding each variable's truth value as the *relative* sign $-\hat{u}_0 \hat{u}_j \in \{-1, +1\}$, forcing an all-false clause to satisfy $|\hat{u}_0 + \sum_{q=1}^3 \epsilon_{r,q}\hat{u}_{j_{r,q}}| = 4$ while all three satisfied cases have sum in $\{-2, 0, +2\}$ (matching $|w_r + t_r| \le 2$).
3. **Assuming the normalized compatible set is compact in Theorem 2:** Whenever $\ker(\|\cdot\|_D) \neq \{0\}$ (for example under potential-based reward shaping or unreachable states), $\{\theta \in K(\pi) : \|\theta\|_D = 1\}$ is **unbounded**, so compactness (Weierstrass' theorem) cannot prove attainment of $s_{\max}(\pi, c)$. Theorem 2 resolves this cleanly via finite policy-triple LP decomposition and rational Fourier–Motzkin elimination (or LP strong duality), proving rational attainment even on unbounded polyhedra.

## Questions

1. **Verifying all three completeness cases on Instance A:** Construct the Theorem 1 witness $\theta^*$ for two distinct satisfying assignments of Instance A: (a) $\alpha^*(x_1, x_2, x_3) = (\mathrm{True}, \mathrm{True}, \mathrm{True})$ and (b) $\alpha'(x_1, x_2, x_3) = (\mathrm{True}, \mathrm{False}, \mathrm{True})$. For each witness, compute $S_1^*, S_2^*, w_1^*, w_2^*, t_1(\theta^*), t_2(\theta^*)$, confirm $\theta^* \in K(\pi)$ and $\|\theta^*\|_D = 1$, and verify $\|\theta^* - c\|_D = 1$.
2. **Checking exact tightness of $1 - \frac{2}{3N}$ on Instance B:** Evaluate the vector $\theta = (z, u_0, u_1, w_1, w_2) = (1, 1, \frac{1}{3}, -1, 1)$ on Instance B. Verify that $\theta \in K(\pi)$, $\|\theta\|_D = 1$, and $\|\theta - c\|_D = \frac{8}{9} = 1 - \frac{2}{3N}$. Compute the rounded spins $(\hat{u}_0, \hat{u}_1)$ and the induced assignment $\alpha$, identify the falsified clause, and check that the clause-violation inequality (9) holds with exact equality.
3. **Checking exact tightness of $1 - \frac{2}{N}$ on Instance C:** Set $z = 1$, $u_0 = 0$, $u = (0, 1, 1)$, and for each of the $8$ clauses $C_r$ with literal sum $S_r := \sum_{q=1}^3 \epsilon_{r,q} u_q \in \{-2, 0, +2\}$, set $w_r = -1$ when $S_r = +2$ and $w_r = +1$ otherwise. Verify that $\theta \in K(\pi)$, $\|\theta\|_D = 1$, and $\|\theta - c\|_D = \frac{9}{10} = 1 - \frac{2}{N}$, and check the clause-violation inequality (9) on the falsified clause $(x_1 \vee x_2 \vee x_3)$.
4. **Checking the Sherman–Morrison cancellation directly ($\beta = \frac{1}{2}$):** On a $2$-state rank-1 reset MDP ($n = 2$, $\mu = (\frac{1}{2}, \frac{1}{2})$, $P = \mathbf{1}\mu^\top$, $\beta = \frac{1}{2}$) with $m_1^\top \theta = 2$ and $m_2^\top \theta = -4$, compute $(I - \beta P_\sigma)^{-1}$ explicitly, compute $V_\theta^\sigma$ and $J_\theta(\sigma)$ for all four deterministic stationary policies $\sigma \in \{0, 1\}^2$, and verify Lemma 2(2): $\|\theta\|_D = \frac{1}{2}(|2| + |-4|) = 3$.
5. **Counting the policy-triple LPs in Remark 5:** For a $1$-state, $2$-action, $2$-feature MDP (matching Chi's Appendix D setting), compute the exact number of policy triples $|\Pi_{\det}^3|$, the number of LP variables $n_{\mathrm{var}} = 2d + 4|\mathcal{S}|$, and the number of constraints $m_{\mathrm{con}} = d + 4|\mathcal{S}| + 2|\mathcal{S}||\mathcal{A}| + 2$ in $\mathcal{L}_b(\sigma_0, \sigma_+, \sigma_-)$. Compare $|\Pi_{\det}^3|$ against the Instance B count ($|\mathcal{S}| = 12, |\mathcal{A}| = 2$).

## Worked answers

**1.** For both assignments, $z^* = 1$ and $u_0^* = -1$:
- **(a) $\alpha^* = (\mathrm{True}, \mathrm{True}, \mathrm{True})$:** $u^* = (+1, +1, +1)$.
  - Clause $C_1$: $S_1^* = 1 + 1 + 1 = +3 \implies w_1^* = -1$, so $t_1(\theta^*) = -(-1 + 3 - 1) = -1$.
  - Clause $C_2$: $S_2^* = -1 - 1 + 1 = -1 \implies w_2^* = +1$, so $t_2(\theta^*) = -(-1 - 1 + 1) = +1$.
  - All 8 functionals $g(\theta^*) = (-1, 1, 1, 1, -1, 1, -1, 1)$ satisfy $|g_p(\theta^*)| = 1 \le 1 = z^*$, so $\theta^* \in K(\pi)$, $\|\theta^*\|_D = z^* = 1$, and $\|\theta^* - c\|_D = \frac{1}{8}\sum_{p=1}^8 1 = 1$.
- **(b) $\alpha' = (\mathrm{True}, \mathrm{False}, \mathrm{True})$:** $u' = (+1, -1, +1)$.
  - Clause $C_1$: $S_1' = 1 - 1 + 1 = +1 \implies w_1' = +1$, so $t_1(\theta') = -(-1 + 1 + 1) = -1$.
  - Clause $C_2$: $S_2' = -1 + 1 + 1 = +1 \implies w_2' = +1$, so $t_2(\theta') = -(-1 + 1 + 1) = -1$.
  - All 8 functionals $g(\theta') = (-1, 1, -1, 1, 1, 1, -1, -1)$ satisfy $|g_p(\theta')| = 1$, giving $\theta' \in K(\pi)$, $\|\theta'\|_D = 1$, and $\|\theta' - c\|_D = 1$. (Together, (a) and (b) exercise all three completeness cases $S_r^* \in \{-1, +1, +3\}$.)

**2.** At $\theta = (1, 1, \frac{1}{3}, -1, 1)$ on Instance B ($N = 6$):
- $g_1 = u_0 = 1$, $g_2 = u_1 = \frac{1}{3}$, $g_3 = w_1 = -1$, $g_4 = w_2 = 1$,
- $g_5 = t_1(\theta) = -(1 + 3(\frac{1}{3}) + (-1)) = -1$,
- $g_6 = t_2(\theta) = -(1 - 3(\frac{1}{3}) + 1) = -1$.
Every $|g_p(\theta)| \le 1 = z$, so $\theta \in K(\pi)$ and $\|\theta\|_D = z = 1$. The distance to $c = e_1$ is
$$\|\theta - c\|_D = \frac{1}{6}\!\left(1 + \frac{1}{3} + 1 + 1 + 1 + 1\right) = \frac{16/3}{6} = \frac{8}{9} = 1 - \frac{2}{3 \cdot 6}.$$
The rounded spins are $\hat{u}_0 = +1$ and $\hat{u}_1 = +1$, giving $\alpha(x_1) = (-1 \cdot 1 = +1) = \mathrm{False}$, which falsifies $C_1 = (x_1 \vee x_1 \vee x_1)$. On $C_1$, the left-hand side of inequality (9) is $(1 - |1|) + 3(1 - |\frac{1}{3}|) = 0 + 3 \cdot \frac{2}{3} = 2$, achieving exact equality. Thus $s_{\max}(\pi, c) = \frac{8}{9}$, confirming sharpness of Theorem 1's general bound $1 - \frac{2}{3N}$.

**3.** At $z = 1$, $u_0 = 0$, $u = (0, 1, 1)$ on Instance C ($N = 20$):
- Because $u_1 = 0$, for every clause $C_r = (\epsilon_1 x_1 \vee \epsilon_2 x_2 \vee \epsilon_3 x_3)$, the literal sum is $S_r = \epsilon_2 + \epsilon_3 \in \{-2, 0, +2\}$:
  - if $S_r = +2$, $w_r = -1$ and $t_r(\theta) = -(0 + 2 - 1) = -1$;
  - if $S_r = 0$, $w_r = +1$ and $t_r(\theta) = -(0 + 0 + 1) = -1$;
  - if $S_r = -2$, $w_r = +1$ and $t_r(\theta) = -(0 - 2 + 1) = +1$.
- Hence $|w_r| = |t_r(\theta)| = 1$ for all $8$ clauses, $|u_2| = |u_3| = 1$, and $|u_0| = |u_1| = 0$. All $20$ functionals satisfy $|g_p(\theta)| \le 1$, so $\theta \in K(\pi)$ and $\|\theta\|_D = 1$, while exactly $2$ functionals vanish and $18$ have absolute value $1$:
  $$\|\theta - c\|_D = \frac{18}{20} = \frac{9}{10} = 1 - \frac{2}{20}.$$
- The rounded spins are $\hat{u}_0 = +1$ and $\hat{u} = (+1, +1, +1)$, giving $\alpha = (\mathrm{False}, \mathrm{False}, \mathrm{False})$, which falsifies $C_1 = (x_1 \vee x_2 \vee x_3)$. On $C_1$, $(1 - |u_0|) + (1 - |u_1|) + (1 - |u_2|) + (1 - |u_3|) = 1 + 1 + 0 + 0 = 2$, again hitting exact equality in (9) and proving $s_{\max}(\pi, c) = \frac{9}{10} = 1 - \frac{2}{N}$.

**4.** With $n = 2$, $\beta = \frac{1}{2}$, and $\mu = (\frac{1}{2}, \frac{1}{2})$, we have $\frac{\beta}{1-\beta} = 1$, so
$$(I - \tfrac{1}{2}\mathbf{1}\mu^\top)^{-1} = I + \mathbf{1}\mu^\top = \begin{pmatrix} \frac{3}{2} & \frac{1}{2} \\ \frac{1}{2} & \frac{3}{2} \end{pmatrix},$$
which indeed satisfies $\begin{pmatrix} \frac{3}{4} & -\frac{1}{4} \\ -\frac{1}{4} & \frac{3}{4} \end{pmatrix}\begin{pmatrix} \frac{3}{2} & \frac{1}{2} \\ \frac{1}{2} & \frac{3}{2} \end{pmatrix} = I$. The immediate rewards at action $1$ are $r_\theta(1, 1) = \frac{1}{2} \cdot 2 = 1$ and $r_\theta(2, 1) = \frac{1}{2}(-4) = -2$ (and $0$ at action $0$). Evaluating $V_\theta^\sigma = (I + \mathbf{1}\mu^\top) r^\sigma$ and $J_\theta(\sigma) = \frac{1}{2}(V_\theta^\sigma(1) + V_\theta^\sigma(2))$ across all four policies:
- $\sigma = (0, 0)$: $r^\sigma = (0, 0) \implies V = (0, 0),\; J = 0$;
- $\sigma = (1, 0)$: $r^\sigma = (1, 0) \implies V = (\frac{3}{2}, \frac{1}{2}),\; J = 1$;
- $\sigma = (0, 1)$: $r^\sigma = (0, -2) \implies V = (-1, -3),\; J = -2$;
- $\sigma = (1, 1)$: $r^\sigma = (1, -2) \implies V = (\frac{1}{2}, -\frac{5}{2}),\; J = -1$.
Hence $\|\theta\|_D = \max_\sigma J_\theta(\sigma) - \min_\sigma J_\theta(\sigma) = 1 - (-2) = 3 = \frac{1}{2}(|2| + |-4|)$, matching Lemma 2(2) identically.

**5.** For $|\mathcal{S}| = 1$, $|\mathcal{A}| = 2$, $d = 2$:
- Policy triples: $|\Pi_{\det}^3| = 2^{3 \cdot 1} = 8$ LPs total.
- LP dimensions per triple: $n_{\mathrm{var}} = 2(2) + 4(1) = 8$ variables, $m_{\mathrm{con}} = 2 + 4(1) + 2(1)(2) + 2 = 12$ constraints.
By contrast, on Instance B ($|\mathcal{S}| = 12, |\mathcal{A}| = 2$), the number of deterministic stationary policy triples already explodes to $2^{36} = 68{,}719{,}476{,}736$, illustrating why Remark 5 yields polynomial time for fixed $|\mathcal{S}|$ while Theorem 1 forces exponential blowup when $|\mathcal{S}|$ grows.
