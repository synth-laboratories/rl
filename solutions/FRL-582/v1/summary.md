# Can we decide in polynomial time whether a committed negative-inspection contract meets a utility threshold?

**No (unless $\mathbf{P} = \mathbf{NP}$).** Deciding whether a committed negative-inspection contract meets a utility threshold $\max_{C \in \mathcal{C}} U(C) \ge \tau$ is **strongly NP-hard**—even when restricted to binary refined outcomes ($r = 2$), strictly positive probability tables satisfying weak monotone likelihood ratios (MLRP), strictly increasing nonnegative action costs, uniform unit inspection costs ($\gamma_k = 1$), and nonnegative outcome-monotone customer rewards.

An explicit deterministic polynomial-time Karp reduction from **Exact Cover by 3-Sets (X3C)** maps any instance with $3q$ elements and $M$ triples into a valid contract instance with $n \le 8M + 3$ actions, $m \le 2M + 2$ coarse signals, $r = 2$ refined outcomes, and all rational numerators and denominators bounded linearly in $M$ (at most $\max(1, 3072 M)$ and $\max(2, 128 M)$). On every YES instance, an explicit deterministic rational contract ($p_k \in \{0, 1\}$) attains exact optimal utility $\max_{C \in \mathcal{C}} U(C) = \tau$. On every NO instance, **every** real contract—including arbitrary randomized inspection policies—falls strictly short by an inverse-quadratic margin:
$$\sup_{C \in \mathcal{C}} U(C) < \tau - \frac{1}{6 m^2} \qquad \left(\text{and } \le \tau - \frac{1}{24 M^2} \text{ in the main regime } 1 \le q \le M\right).$$
Consequently, even approximating the optimal utility within additive error $\frac{1}{12 m^2}$ is strongly NP-hard. Conversely, the decision problem lies in the existential theory of the reals $\exists \mathbb{R} \subseteq \mathbf{PSPACE}$, so strong NP-hardness is the sharpest negative resolution possible without separating $\mathbf{P}$ from $\mathbf{PSPACE}$.

## Why the negative-inspection cap creates combinatorial hardness

In a committed negative-inspection contract ($0 \le t_{k, j} \le s_k$), rewriting the expected transfer in **expected deduction coordinates** $x_{k, j} := p_k (s_k - t_{k, j}) \in [0, p_k s_k]$ exposes a hidden nonconvexity. When the target action $i^*$ has uniform refined outcomes $q^k_{i^*, 0} = q^k_{i^*, 1} = \frac{1}{2}$ and unit inspection cost $\gamma_k = 1$, each coarse signal $k$ enters incentive compatibility solely through the signed difference $y_k := x_{k, 0} - x_{k, 1} \in \mathbb{R}$, while its exact minimum cost in $\mathrm{Pay}_{i^*} + \mathrm{Insp}_{i^*}$ is governed by the penalty function
$$\Phi(y) := \begin{cases} 2\sqrt{|y|} - \dfrac{1}{2}|y| & \text{if } |y| \le 1, \\[4pt] 1 + \dfrac{1}{2}|y| & \text{if } |y| > 1. \end{cases}$$

Because $\Phi$ is strictly concave on $[0, 1]$ and affine beyond $1$, pairing complementary signals $(y, \bar{y})$ subject to $y + \bar{y} = 1$ enforces integrality over all of $\mathbb{R}$: $\Phi(y) + \Phi(\bar{y}) \ge \frac{3}{2}$, with equality **if and only if** $(y, \bar{y}) \in \{(1, 0), (0, 1)\}$, and with linear rounding stability $\min(|y|, |y - 1|) \le 2\Delta + \eta$ under perturbations $y + \bar{y} \ge 1 - \eta$.

| Signed difference $y$ | Complement $\bar{y} = 1 - y$ | Optimal inspection $p^*(y)$ | $\Phi(y)$ | $\Phi(\bar{y})$ | Pair cost $\Phi(y) + \Phi(\bar{y})$ | Excess $\Delta$ above $\frac{3}{2}$ |
| --- | --- | --- | --- | --- | --- | --- |
| $0.00$ | $1.00$ | $0.0000$ | $0.0000$ | $1.5000$ | $1.5000$ | $0.0000$ |
| $0.10$ | $0.90$ | $0.3162$ | $0.5825$ | $1.4474$ | $2.0298$ | $+0.5298$ |
| $0.25$ | $0.75$ | $0.5000$ | $0.8750$ | $1.3571$ | $2.2321$ | $+0.7321$ |
| $0.50$ | $0.50$ | $0.7071$ | $1.1642$ | $1.1642$ | $2.3284$ | $+0.8284$ |
| $1.00$ | $0.00$ | $1.0000$ | $1.5000$ | $0.0000$ | $1.5000$ | $0.0000$ |
| $1.50$ | $-0.50$ | $1.0000$ | $1.7500$ | $1.1642$ | $2.9142$ | $+1.4142$ |

To embed arbitrary $0/1$ exact-cover equations without violating **weak MLRP**, the reduction uses three interlocking gadgets:

1. **Symmetric sandwiching around a central target action:** Setting identical rows in $q^0$ satisfies weak MLRP trivially and cancels skip transfers $s_k$ from every IC difference. Placing the target action $i^* = L + 2$ in the middle of $2L + 3$ symmetrically paired actions $(\ell,\, 2L + 4 - \ell)$ converts monotone suffix sums $u_{\ell, k} = \frac{1}{16}\sum_{h=\ell}^L W^0_{h, k}$ into two-sided linear equalities; taking consecutive differences $\ell$ vs. $\ell + 1$ recovers the arbitrary $0/1$ incidence system $W^0 y = \mathbf{1}$.
2. **Endogenous action isolation:** Two auxiliary coarse signals ($k = 1$ carrying all customer reward with a tiny MLRP tilt $\epsilon = \frac{1}{128 M}$, and $k = 2$ creating a cost jump of $3$ above $i^*$) strictly eliminate every action $i < i^*$ by a reward deficit of $6$ and every action $i > i^*$ by limited liability ($\mathrm{Pay}_i \ge c_i > 6$), leaving a utility deficit of at least $\frac{11}{8}$ on every non-target action.
3. **Self-penalizing slack:** Any attempt to use signal $k = 1$ ($y_1 > 0$) to loosen the paired IC inequalities costs at least $\frac{1}{8} y_1$ on signal $k = 1$ while saving strictly less than $\frac{1}{16} y_1$ across all other signals, preserving a net cost penalty of at least $\frac{1}{16} y_1$ and forcing quantitative binary rounding on NO instances.

This explains the sharp complexity split in Saig et al. (2026): removing the transfer cap $t_{k, j} \le s_k$ (CoMI, Corollary 5.2) collapses the problem to a linear program because arbitrarily large penalties at vanishing inspection probability $p_k \to 0$ eliminate the $\sqrt{|y|}$ term; restoring the cap $t_{k, j} \le s_k$ (CoNI) simultaneously restores maximum attainment (Theorem 5.3) and makes the optimization strongly NP-hard even under weak MLRP.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
