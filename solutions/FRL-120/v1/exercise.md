# Worked Examples: Bellman Conjugacy, Sharp $\gamma = 1/3$ vs. $1/2$ Thresholds, Polyhedral Cones, and Cantor Barriers

To make Theorems 1–5 and Corollaries 3.1–3.4 concrete in exact rational arithmetic, we work through five small finite MDPs that exhibit every structural phenomenon in the characterization of $R \equiv_{\mathrm{ord}} R'$.

### Instance A: Complete 2-State Graph at $\gamma = \frac{1}{3}$ (Corollary 3.3(2)–(3) & Counterexample 1)

Take $S = S_0 = \{0, 1\}$, $A = \{0, 1\}$, complete transition support $E = S \times A \times S$, and discount factor $\gamma = \frac{1}{3}$. Define the **successor-independent** reward $R \in \mathcal{R}_{\mathrm{SI}}$ by
$$R(s, a, s') := s \qquad \forall s, s' \in \{0, 1\},\; a \in \{0, 1\}.$$
Because $\gamma = \frac{1}{3} \in [\frac{1}{3}, \frac{1}{2})$, Corollary 3.3(2) guarantees that every successor-independent equivalent $R' \in [R]_{\equiv_{\mathrm{ord}}} \cap \mathcal{R}_{\mathrm{SI}}$ must be positive affine ($R' = c R + k$), whereas Corollary 3.3(3) predicts that the full successor-dependent class $[R]_{\equiv_{\mathrm{ord}}} \subseteq \mathcal{R}$ strictly exceeds $\mathbb{R}_{>0} R + V_0$.

### Instance B: Touching-Interval Slope Kink at $\gamma = \frac{1}{2}$ (Corollary 3.2 & Counterexample 2)

Take $S = \{s_0, s_1, s_2\}$, $S_0 = \{s_0\}$, $A = \{0, 1\}$, and $\gamma = \frac{1}{2}$. From $s_0$, action $0$ moves deterministically to $s_1$ (reward $0$) and action $1$ moves deterministically to $s_2$ (reward $1$). At both $s_1$ and $s_2$, every action self-loops with reward $R(s_i, a, s_i) = a$. Define $R'$ identically to $R$ except $R'(s_2, 1, s_2) = 10$.

### Instance C: Non-Lexicographic Finite-Lookahead Open Polyhedral Cone at $\gamma = \frac{1}{4}$ (Theorem 4 & Example 7.4)

Take a single-state 3-action MDP ($|S| = 1$, $A = \{0, 1, 2\}$, $E = S \times A \times S$, $\gamma = \frac{1}{4}$) with reward $R = (0, \frac{1}{8}, 1)$ and normalized competitor family $R'_{t'} = (0, t', 1)$.

### Instance D: Strongly Connected 2-State SCC at $\gamma = \frac{1}{3}$ (Corollary 3.4 / Counterexample 3)

Take $S = \{s_0, s_1\}$, $S_0 = \{s_0\}$, $A = \{0, 1, 2\}$, and $\gamma = \frac{1}{3}$ (so $L = 2$ satisfies $2\gamma + \gamma^2 = \frac{7}{9} < 1$). At $s_0$, action $0$ self-loops with reward $0$, action $1$ self-loops with reward $1$, and action $2$ moves to $s_1$ with reward $w$. At $s_1$, all three actions move deterministically back to $s_0$ with reward $0$. Thus $G$ is strongly connected ($C = S$).

### Instance E: Deterministic 4-State `TDS` Reduction at $\gamma = \frac{2}{3}$ (Theorem 5(1))

Take $\gamma = \frac{2}{3}$ and $L = 2$, so $\beta := \gamma^2 = \frac{4}{9} < \frac{1}{2}$ even though $\gamma > \frac{1}{2}$. Let $M_2(\frac{2}{3})$ have $4 = L + 2$ states $S = \{s_0, s_\bot, c_0, c_1\}$, $S_0 = \{s_0\}$, $A = \{0, 1\}$, deterministic transitions $(s_0, 0, c_0)$, $(s_0, 1, s_\bot)$, $(s_\bot, a, s_\bot)$, $(c_0, a, c_1)$, $(c_1, a, c_0)$, and successor-independent reward family $R_t$ with $R_t(s_0, 1, s') = \frac{2}{3} t$, $R_t(c_0, 1, s') = 1$, and $0$ elsewhere.

## Common Mistakes

1. **Assuming $\gamma \ge \frac{1}{3}$ gives full-$\mathcal{R}$ cardinal rigidity on complete graphs with $|S| \ge 2$:** The signed-digit lemma ($\gamma \ge \frac{1}{3}$) establishes affine rigidity for single-state MDPs ($|S| = 1$) in full $\mathcal{R}$ and for complete-graph MDPs *within* the successor-independent subspace $\mathcal{R}_{\mathrm{SI}}$ (Corollary 3.3(1)–(2)). Once $|S| \ge 2$ and successor-dependent equivalents $R' \in \mathcal{R}$ are allowed, a successor-independent reward $R(s, a, s') = \mathbf{1}\{s \in S_1\}$ can keep initial return sets $K_s(R)$ disjoint whenever $\gamma < \frac{1}{2}$, letting non-constant initial potential shifts $\Phi|_{S_0}$ preserve the weak order without lying in $\mathbb{R}_{>0} R + V_0$ (Corollary 3.3(3)).
2. **Assuming $\operatorname{int}(K_s(R)) \neq \emptyset$ suffices for affinity even if the interval comes from exits:** Theorem 3 requires an interval inside the *internal* SCC return set $K_{u_0}^C(R)$, not merely in the full return set $K_{u_0}(R)$. In Instance B, $K_{s_0}(R) = [0, 2]$ is a full interval, yet $s_0$ is a transient state whose return set is a union of two touching intervals $[0, 1]$ and $[1, 2]$ entering distinct terminal SCCs, allowing a non-affine slope kink at $x = 1$.
3. **Confusing an interval difference set $K^C - K^C$ with an interval return set $K^C$:** In Instance D at $\gamma = \frac{1}{3}$, the difference set $K_{s_0}^C(R_w) - K_{s_0}^C(R_w)$ contains the full interval $[-\frac{3}{2}, \frac{3}{2}]$, yet $K_{s_0}^C(R_w)$ itself has Cantor gaps wide enough to accommodate the third cycle branch $w$ anywhere in $(\frac{1}{2}, \frac{5}{6})$, breaking cardinal rigidity.
4. **Assuming $\gamma$ close to $1$ forces cardinal rigidity or algebraic equivalence classes:** Even when $\gamma = 0.99$, a cycle of length $L$ creates an effective discount factor $\beta = \gamma^L$. As soon as $\gamma^L < \frac{1}{2}$ (resp. $< \frac{1}{7}$), Theorem 5 embeds the full Cantor set $C_\beta$ and measure-zero fractal rigid locus $\mathcal{Q}_\beta$ into a finite deterministic MDP, destroying semialgebraicity.

## Questions

1. **Separating $\mathcal{R}_{\mathrm{SI}}$ from full $\mathcal{R}$ on Instance A:** Compute the exact extreme values of $K_0(R)$ and $K_1(R)$ on Instance A, find the extended-real gap margins $\ell_{01}$ and $u_{01}$ from Corollary 3.1, and verify that $\Phi(0) = 0$, $\Phi(1) = \frac{1}{4}$ produces a successor-dependent reward $R' \equiv_{\mathrm{ord}} R$ with $R' \notin \mathbb{R}_{>0} R + V_0$ (exhibiting three concrete trajectories that refute $G_{R'} = c G_R - k$).
2. **Explicit Bellman conjugacy with a slope kink on Instance B:** Compute the return sets $K_{s_1}(R)$, $K_{s_2}(R)$, $K_{s_0}(R)$ and the unique Bellman-conjugacy maps $f_{s_0}, f_{s_1}, f_{s_2}$ of Theorem 1 for $(R, R')$. Verify directly that the touching tie at return $1$ is preserved and that $f_{s_0}$ is strictly increasing yet non-affine.
3. **Deriving the exact open polyhedral cone on Instance C:** Show that $R = (0, \frac{1}{8}, 1)$ at $\gamma = \frac{1}{4}$ is not lexicographic by comparing $(1, 0^\omega)$ and $(0, 2, 0^\omega)$. Then derive the two tight $D = 1$ prefix-plus-lasso inequalities defining $t' \in (\frac{1}{9}, \frac{2}{15})$ and determine the exact discount threshold $\gamma_* \in (0, 1)$ at which these two facets collide.
4. **Checking the interval difference set and non-affine open interval on Instance D:** For $\gamma = \frac{1}{3}$ and $L = 2$, verify that the three branches from $s_0$ are strictly pairwise disjoint for every $w \in (\frac{1}{2}, \frac{5}{6})$, compute the three branch intervals at $w = \frac{2}{3}$, explain why $K_{s_0}^C(R_w) - K_{s_0}^C(R_w) \supseteq [-\frac{3}{2}, \frac{3}{2}]$, and verify using three trajectories that $R_{w'} \notin \mathbb{R}_{>0} R_w + V_0$ whenever $w \neq w'$.
5. **Testing rigid vs. non-rigid parameters in the `TDS` reduction on Instance E:** On $M_2(\frac{2}{3})$ ($\beta = \frac{4}{9}$), compute the largest central gap of $C_{4/9}$. Show that $R_{9/10}$ is *not* cardinally rigid (finding an explicit open interval of equivalent parameters $t'$), whereas $R_{4/9}$ *is* cardinally rigid (exhibiting an exact trajectory tie that pins down $t' = \frac{4}{9}$).

## Worked answers

**1.** On Instance A ($\gamma = \frac{1}{3}$, $R(s, a, s') = s$):
- Every trajectory starting at $0$ gets reward $0$ at $t = 0$ and at most $1$ at every $t \ge 1$, so $K_0(R) \subseteq [0, \frac{\gamma}{1-\gamma}] = [0, \frac{1}{2}]$, with endpoints attained by $(0, 0, 0)^\omega$ (return $0$) and $(0, 0, 1)(1, 0, 1)^\omega$ (return $\frac{1/3}{1 - 1/3} = \frac{1}{2}$).
- Every trajectory starting at $1$ gets reward $1$ at $t = 0$ and at least $0$ thereafter, so $K_1(R) \subseteq [1, \frac{1}{1-\gamma}] = [1, \frac{3}{2}]$, with endpoints attained by $(1, 0, 0)(0, 0, 0)^\omega$ (return $1$) and $(1, 0, 1)^\omega$ (return $\frac{3}{2}$).
- Thus $K_0(R) \cap K_1(R) = \emptyset$, every $x_1 \in K_0(R)$ and $x_2 \in K_1(R)$ satisfy $x_1 < x_2$, so the Corollary 3.1 gap margins are $\ell_{01} = -\infty$ and $u_{01} = \min K_1(R) - \max K_0(R) = 1 - \frac{1}{2} = \frac{1}{2}$.
- Setting $\Phi(0) = 0$ and $\Phi(1) = \frac{1}{4}$ gives $\frac{\Phi(1) - \Phi(0)}{1} = \frac{1}{4} \in (-\infty, \frac{1}{2})$ and the successor-dependent reward $R'(s, a, s') = s + \frac{1}{3}\Phi(s') - \Phi(s)$, explicitly:
  $$R'(0, a, 0) = 0,\quad R'(0, a, 1) = \tfrac{1}{12},\quad R'(1, a, 0) = \tfrac{3}{4},\quad R'(1, a, 1) = \tfrac{5}{6}.$$
  By telescoping, $G_{R'}(\xi) = G_R(\xi) - \Phi(s_0)$, so $K_0(R') = K_0(R) \subseteq [0, \frac{1}{2}]$ and $K_1(R') = K_1(R) - \frac{1}{4} \subseteq [\frac{3}{4}, \frac{5}{4}]$. Since $\frac{1}{2} < \frac{3}{4}$ and $G_{R'}$ shifts each set by a constant, $R' \equiv_{\mathrm{ord}} R$.
- To see $R' \notin \mathbb{R}_{>0} R + V_0$: if $G_{R'}(\xi) = c G_R(\xi) - k$ held for all $\xi \in \Xi$, evaluating on $\xi_1 = (0, 0, 0)^\omega$ gives $0 = -k$; evaluating on $\xi_2 = (0, 0, 1)(1, 0, 1)^\omega$ gives $\frac{1}{2} = \frac{c}{2}$ ($c = 1$); and evaluating on $\xi_3 = (1, 0, 1)^\omega$ gives $\frac{5}{4} = \frac{3}{2}$, contradiction.

**2.** On Instance B ($\gamma = \frac{1}{2}$):
- Under $R$, both terminal SCCs $\{s_1\}$ and $\{s_2\}$ have binary-expansion return sets $K_{s_1}(R) = K_{s_2}(R) = [0, 2]$, so $K_{s_0}(R) = (0 + \frac{1}{2}[0, 2]) \cup (1 + \frac{1}{2}[0, 2]) = [0, 1] \cup [1, 2] = [0, 2]$.
- Under $R'$, $K_{s_1}(R') = [0, 2]$ and $K_{s_2}(R') = [0, 20]$, so the unique Bellman-conjugacy maps are $f_{s_1}(x) = x$ on $[0, 2]$, $f_{s_2}(x) = 10x$ on $[0, 2]$, and
  $$f_{s_0}(x) = \begin{cases} x, & x \in [0, 1], \\ 1 + 10(x - 1) = 10x - 9, & x \in [1, 2]. \end{cases}$$
- Check Bellman conjugacy on the two transitions from $s_0$: for $x \in [0, 2]$, $f_{s_0}(0 + \frac{1}{2} x) = \frac{1}{2} x = 0 + \frac{1}{2} f_{s_1}(x)$ and $f_{s_0}(1 + \frac{1}{2} x) = 1 + 10(\frac{1}{2} x) = 1 + \frac{1}{2}(10x) = 1 + \frac{1}{2} f_{s_2}(x)$.
- At the touching point $x = 1$, $\xi_0 = (s_0, 0, s_1)(s_1, 1, s_1)^\omega$ and $\xi_1 = (s_0, 1, s_2)(s_2, 0, s_2)^\omega$ both have $G_R = 1$ and both have $G_{R'} = 1$. Since $f_{s_0}$ is strictly increasing on $[0, 2]$ with slope $1$ on $[0, 1]$ and slope $10$ on $[1, 2]$, Theorem 1 gives $R' \equiv_{\mathrm{ord}} R$ while $R' \notin \mathbb{R}_{>0} R + V_0$.

**3.** On Instance C ($\gamma = \frac{1}{4}$, $R = (0, \frac{1}{8}, 1)$):
- Comparing $(1, 0^\omega)$ and $(0, 2, 0^\omega)$ gives $G_R(1, 0^\omega) = \frac{1}{8} < \frac{1}{4} = G_R(0, 2, 0^\omega)$, even though action $1 > 0$ at step $0$, proving the order is not lexicographic.
- For general $\gamma \in (0, \frac{1}{2})$ and $R'_{t'} = (0, t', 1)$, the two tight $D = 1$ prefix-plus-lasso inequalities are:
  - $(1, 0, 0^\omega) > (0, 1, 2^\omega) \iff t' > \gamma t' + \frac{\gamma^2}{1-\gamma} \iff t' > \frac{\gamma^2}{(1-\gamma)^2}$;
  - $(1, 1, 2^\omega) < (0, 2, 0^\omega) \iff (1 + \gamma)t' + \frac{\gamma^2}{1-\gamma} < \gamma \iff t' < \frac{\gamma(1 - 2\gamma)}{1 - \gamma^2}$.
- At $\gamma = \frac{1}{4}$, $\frac{\gamma^2}{(1-\gamma)^2} = \frac{1/16}{9/16} = \frac{1}{9}$ and $\frac{\gamma(1-2\gamma)}{1-\gamma^2} = \frac{1/8}{15/16} = \frac{2}{15}$, so $R'_{t'} \equiv_{\mathrm{ord}} R \iff t' \in (\frac{1}{9}, \frac{2}{15})$ (and $\frac{1}{8} = \frac{45}{360} \in (\frac{40}{360}, \frac{48}{360})$).
- The two facets collide when $\frac{\gamma^2}{(1-\gamma)^2} = \frac{\gamma(1-2\gamma)}{(1-\gamma)(1+\gamma)} \iff \gamma(1+\gamma) = (1-2\gamma)(1-\gamma) \iff \gamma^2 - 4\gamma + 1 = 0$, giving the exact root $\gamma_* = 2 - \sqrt{3} \approx 0.26795$ in $(0, 1)$.

**4.** On Instance D ($\gamma = \frac{1}{3}$, $L = 2$):
- The maximum return from $s_0$ is $M = \frac{1}{1 - 1/3} = \frac{3}{2}$, and $\frac{\gamma}{1-\gamma} = \frac{1}{2}$, while $1 - \frac{\gamma^2}{1-\gamma} = 1 - \frac{1/9}{2/3} = \frac{5}{6}$.
- For any $w \in (\frac{1}{2}, \frac{5}{6})$, the three branch images of $[0, \frac{3}{2}]$ from $s_0$ are $[0, \frac{1}{2}]$, $[w, w + \frac{1}{6}]$, and $[1, \frac{3}{2}]$. Since $\frac{1}{2} < w$ and $w + \frac{1}{6} < 1$, they are strictly pairwise disjoint; at $w = \frac{2}{3}$, they are $[0, \frac{1}{2}]$, $[\frac{2}{3}, \frac{5}{6}]$, and $[1, \frac{3}{2}]$.
- Restricting to the two self-loops $e_0, e_1$ at $s_0$, the subset $\{\sum_{k=0}^\infty (\frac{1}{3})^k b_k : b_k \in \{0, 1\}\} \subseteq K_{s_0}^C(R_w)$ has difference set $\{\sum_{k=0}^\infty (\frac{1}{3})^k d_k : d_k \in \{-1, 0, 1\}\} = [-\frac{3}{2}, \frac{3}{2}]$ by the signed-digit lemma ($\gamma = \frac{1}{3}$).
- If $R_{w'} \in \mathbb{R}_{>0} R_w + V_0$, then $G_{R_{w'}}(\xi) = c G_{R_w}(\xi) - \Phi(s_0)$ on $\Xi(s_0)$. Evaluating on $e_0^\omega$ gives $0 = -\Phi(s_0)$; evaluating on $e_1^\omega$ gives $\frac{3}{2} = c \cdot \frac{3}{2}$ ($c = 1$); and evaluating on the length-$2$ cycle $((s_0, 2, s_1)(s_1, 0, s_0))^\omega$ gives $\frac{w'}{1 - 1/9} = \frac{w}{1 - 1/9}$, hence $w' = w$.

**5.** On Instance E ($\gamma = \frac{2}{3}$, $L = 2$, $\beta = \frac{4}{9}$):
- The Cantor set $C_{4/9} = \{\sum_{k=0}^\infty w_k (\frac{4}{9})^k : w_k \in \{0, 1\}\}$ lies in $[0, \frac{9}{5}]$. Points with $w_0 = 0$ lie in $[0, \frac{4/9}{1 - 4/9}] = [0, \frac{4}{5}]$, and points with $w_0 = 1$ lie in $[1, \frac{9}{5}]$, so the central open gap is $(\frac{4}{5}, 1)$ (disjoint from $C_{4/9}$).
- At $t = \frac{9}{10} \in (\frac{4}{5}, 1)$, every $t' \in (\frac{4}{5}, 1)$ satisfies $[\min(t, t'), \max(t, t')] \cap C_{4/9} = \emptyset$, so $R_{t'} \equiv_{\mathrm{ord}} R_{9/10}$ by Theorem 5(1), while $t' \neq \frac{9}{10}$ gives $R_{t'} \notin \mathbb{R}_{>0} R_{9/10} + V_0$ (not cardinally rigid).
- At $t = \frac{4}{9} \in C_{4/9}$ (corresponding to $w = (0, 1, 0, 0, \dots)$), the stopping trajectory $\xi_{\mathrm{stop}} = (s_0, 1, s_\bot)(s_\bot, 0, s_\bot)^\omega$ has return $G_{R_{4/9}}(\xi_{\mathrm{stop}}) = \frac{2}{3} \cdot \frac{4}{9} = \frac{8}{27}$, tying the cycle trajectory $\xi_{\mathrm{cyc}} = (s_0, 0, c_0)(c_0, 0, c_1)(c_1, 0, c_0)(c_0, 1, c_1)(c_1, 0, c_0)((c_0, 0, c_1)(c_1, 0, c_0))^\omega$ which receives reward $1$ only at step $t = 3$ (return $(\frac{2}{3})^3 = \frac{8}{27}$). Any $R' \equiv_{\mathrm{ord}} R_{4/9}$ normalizes modulo $\mathbb{R}_{>0} \cdot + V_0$ to a unique $R_{t'}$, and preserving the tie $\xi_{\mathrm{stop}} \sim \xi_{\mathrm{cyc}}$ forces $\frac{2}{3} t' = \frac{8}{27} \implies t' = \frac{4}{9}$, proving $R_{4/9}$ is cardinally rigid.
