# Can we decide the exact worst-case value across hidden environments?

**No.** No halting algorithm can decide the exact universal threshold inequality
$$V_{\mathrm{uni}} = \sup_{\sigma} \min_{e \in E} \Pr^\sigma_{P_e, s_0}(\Omega) \;\ge\; \lambda$$
on all finite rational multiple-environment Markov decision processes (MEMDPs).

More sharply, the exact threshold problem $V_{\mathrm{uni}} \ge \lambda$ is **$\Pi_1^0$-complete** (hence undecidable) even when restricted simultaneously to:
- **pure reachability** (a 2-priority parity objective with a single absorbing target $\top$ of priority $0$ and all other states of priority $1$),
- a fixed constant **$|E| = 16$ environments**,
- a binary action set **$|A| = 2$**,
- the fixed threshold **$\lambda = \tfrac{1}{2}$**, and
- **either** full state-action-history strategies $\sigma : (S \times A)^* S \to \Delta(A)$ or state-history-only strategies $\sigma : S^+ \to \Delta(A)$ (settling Raskin's CONCUR 2026 Problem 9 for exact comparison).

The exact same reduction also proves undecidability of **strategy existence** ($\exists \sigma,\, \min_{e \in E} \Pr^\sigma_{P_e, s_0}(\Omega) \ge \lambda$) and of **exact fixed-prior comparison** ($\sup_\sigma \frac{1}{16}\sum_{e \in E} \Pr^\sigma_{P_e, s_0}(\Omega) \ge \frac{1}{2}$), showing that even the tractable "non-increasing belief entropy" subclass of POMDPs captured by prior-MEMDPs crosses into undecidability at exact quantitative thresholds.

## Why exact comparison breaks where approximation succeeds

The quantitative $\varepsilon$-gap problem for MEMDPs is decidable (in `2EXPSPACE` via Chatterjee–Doyen–Raskin–Sankur, ICALP 2025, and in `EXPSPACE` / `PSPACE` via Bordais–Raskin, ICALP 2026), and limit-sure parity ($V_{\mathrm{uni}} = 1$) is `PSPACE`-complete (and in `P` for fixed $|E|$). Why does removing the precision promise $\varepsilon > 0$ at an interior threshold $\lambda = \frac{1}{2}$ jump all the way to $\Pi_1^0$-completeness?

We give an explicit polynomial-time reduction $M \mapsto \mathcal{M}_M$ from the non-halting problem of deterministic 2-counter Minsky machines using three elementary mechanisms (no minimax duality or Hahn–Banach required):

1. **Quadratic tensor-product environments ($E = \{0, 1, 2, 3\}^2$).** Four positive base weights $(v_0, v_1, v_2, v_3)$ track $(z, 2^{c_1} z, 2^{c_2} z, 2^{-d} z)$—the two Minsky counters $(c_1, c_2)$ plus a scratch counter $d$. Under the uniform prior $\mu^* = (\frac{1}{16}, \dots, \frac{1}{16})$, every scaling step multiplies the continuation probability of environment $(i, j)$ by $\rho_i \rho_j$ and splits the remaining mass $1 - \rho_i \rho_j$ equally between $\top$ and $\bot$, preserving the rank-1 unnormalized belief $B_{(i,j)}(h) = \frac{1}{16} R_\sigma(h)\kappa(h) v_i(h) v_j(h)$ with **zero** net drift relative to $\frac{1}{2}$. A single `Check` transition testing $v_\ell = v_0$ sends $(0, 0), (\ell, \ell)$ to $\bot$ with probability $\frac{1}{2}$, sends $(0, \ell), (\ell, 0)$ to $\top$ with probability $\frac{1}{2}$, and splits the other $12$ environments $\frac{1}{4}\top + \frac{1}{4}\bot$, creating the exact nonpositive quadratic drift
   $$\mathrm{drift}_\sigma(h, a) = -\frac{1}{64} R_\sigma(h)\kappa(h)\big(v_\ell(h) - v_0(h)\big)^2 \;\le\; 0,$$
   which vanishes if and only if $v_\ell(h) = v_0(h)$.
2. **Two-phase non-decaying decrement-and-restore loops.** To force honest simulation of `DEC` without letting a cheating controller either loop arbitrarily long to wash out penalties or loop forever to evade `HALT`, Phase 1 (`loop1`) decrements $c_\ell$ into scratch $d$ with $\rho_0 = 1$ (so $v_0$ never decays and environment $(0, 0)$ stays in `loop1` with probability $1$), and Phase 2 (`loop2`) restores $d$ into $c_\ell$ with $\rho_3 = 1$ (so $v_3$ never decays and environment $(3, 3)$ stays in `loop2` with probability $1$). Any premature or late exit incurs a uniform quadratic penalty via $(2^n - 1)^2 \ge \frac{1}{4}$ ($n \neq 0$), while infinite looping traps $(0, 0)$ or $(3, 3)$ forever and incurs a uniform $-\frac{1}{32} R_\sigma \kappa v^2$ stay loss. Reaching $q_{\mathrm{halt}}$ sends all $16$ environments to $\bot$ with probability $1$. Thus when $M$ halts in $T$ steps, finite backward induction yields an explicit strategy-independent constant $\delta_0(M) \in \mathbb{Q}_{>0}$ bounding every strategy's uniform-prior value below $\frac{1}{2} - \delta_0(M)$.
3. **Depth-8 binary primal-compensation check tree.** Even when $M$ does not halt and the honest strategy $\sigma^*$ achieves zero total drift—giving exact uniform-prior average $\frac{1}{2}$—individual environments still deviate from $\frac{1}{2}$ by $d_e \in [-\frac{1}{2}, \frac{1}{2}]$ with $\sum_e d_e = 0$. Mixing from $s_0$ with probability $\frac{1}{9}$ to $q_0$ and $\frac{8}{9}$ to a depth-$8$ binary tree whose $2^8 = 256 = |E \times E|$ leaves offer pairwise bets $(e_1, e_2)$ keeps every strategy's uniform-prior average on the tree fixed at $\frac{1}{2}$ (preserving soundness $V_{\mathrm{uni}} \le \frac{1}{2} - \delta_0(M)/9$), while allowing an explicit memoryless compensation strategy $\tau_d$ to achieve $\frac{1}{2} - \frac{1}{8} d_e$ in every environment—canceling $d_e$ identically so $\Pr^{\hat{\sigma}}_{P_e, s_0}(\Omega) = \frac{1}{2}$ for all $16$ environments simultaneously.

## Behavior on two minimal machines

| Machine $M$ | Execution from $(q_0, 0, 0)$ | Uniform-prior value at $q_0$ | Universal value $V_{\mathrm{uni}}(\mathcal{M}_M)$ at $s_0$ | Verdict for $V_{\mathrm{uni}} \ge \frac{1}{2}$ |
| --- | --- | --- | --- | --- |
| $M_{\mathrm{loop}}$ ($q_0$: `INC` $c_1$; $q_1$: `DEC` $c_1 \to q_0 / q_1$) | Non-halting period-$3$ cycle $(0,0) \to (1,0) \to (0,0) \dots$ | $= \frac{1}{2}$ (individual $d_e \in [-\frac{1}{146}, +\frac{5}{1022}]$) | $= \frac{1}{2}$ (attained in all $16$ envs by state-history $\hat{\sigma}$) | **YES** |
| $M_{\mathrm{halt}}$ ($q_0$: `INC` $c_1$; $q_1$: `DEC` $c_1 \to q_{\mathrm{halt}}$) | Halts at $T = 2$ with $\delta_0 = \frac{1}{32768}$ | $\le \frac{1}{2} - \frac{1}{32768}$ | $\le \frac{1}{2} - \frac{1}{294912} = \frac{147455}{294912} < \frac{1}{2}$ | **NO** |

Every boundary clause in the frozen question is sharply separated from decidable neighbors: adding a precision promise $\varepsilon > 0$ drops the problem to `EXPSPACE` (`PSPACE` in unary), restricting to $\lambda = 1$ drops it to `PSPACE`-complete (`P` for fixed $|E|$), and restricting to finite horizons drops it to `PSPACE`-complete; conversely, moving from continuous non-rectangular polytopes to an explicit finite list of just $16$ kernels does **not** restore decidability of exact threshold comparison.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)
