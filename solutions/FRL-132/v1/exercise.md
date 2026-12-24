# Worked Examples: Perturbed Block Weights, Forced Carathéodory Mixing, and Perfect-Recall Behavioral Realization

To see every mechanism of Lemmas 1–5, Theorem 1, Corollary 1, and Proposition 7 in exact hand-verifiable arithmetic, we walk through four small instances.

### Instance A: The Sorin–Venel–Vigeral Section 5.3 Subgame $\tilde{\Gamma}_{2n}$

Fix an integer $n \ge 2$ and consider the $2n$-stage subgame $\tilde{\Gamma}_{2n}$ from Sorin, Venel, and Vigeral (2010, Section 5.3) with states $\{s_1, \dots, s_n, s_{n+1}, a_1, \dots, a_n\}$ and action sets $\{C, A\}$ for both players:
- State $s_{n+1}$ is absorbing with stage payoff $-1$.
- For each $m \in \{1, \dots, n\}$, state $a_m$ is absorbing with stage payoff
  $$x_m := -\frac{m - 1}{2n - (m - 1)} \in (-1, 0] \qquad (\text{note } x_1 = 0).$$
- At non-absorbing state $s_m$ ($1 \le m \le n$): playing $(C, C)$ yields stage payoff $+1$ and transitions to $s_{m+1}$; playing any other action pair $(C, A)$, $(A, C)$, or $(A, A)$ yields stage payoff $x_m$ and absorbs immediately at $a_m$.

Because either player can unilaterally choose $A$ at $s_m$ to secure stage payoff $x_m$ forever, $v_N(s_m) = x_m$ for **every** horizon $N \ge 1$ (and $v_N(s_{n+1}) = -1$, $v_N(a_m) = x_m$). Thus $v_N \equiv v$ identically (regular with $\delta = 0$ for $N_\delta = 1$). Yet in $G_{2n}(s_1)$ (where $v(s_1) = 0$), both `always A` and `always C` are exact $0$-optimal strategies, and the optimal pair $(\text{always } C, \text{always } C)$ earns $+1$ on stages $1, \dots, n$ and $-1$ on stages $n + 1, \dots, 2n$, suffering prefix deviation $\frac{1}{2}$ at $t = \frac{1}{2}$.

### Instance B: Two-Block Forced Mixing in $\mathbb{R}^2$

Consider a $2$-block setting ($K = 2$) with limit value $v(s_0) = 0$ where, against an optimal strategy $\tau_n$ of Player 2, Player 1's pure strategies must commit at stage $1$ to either branch $H_+$ (earning block-average vector $\vec{e}_1 = (+1, -1)$) or branch $H_-$ (earning block-average vector $\vec{e}_2 = (-1, +1)$), so the attainable unmixed block-payoff set is
$$E = \bigl\{(+1, -1),\; (-1, +1)\bigr\} \subset [-1, 1]^2.$$
Both branches are exact $0$-optimal in $G_{2n}(s_0)$ (their full-horizon averages are $\frac{1}{2}(1 - 1) = 0$), yet **every** unmixed choice in $E$ has prefix deviation $\frac{1}{2}$ at $t = \frac{1}{2}$.

### Instance C: Exact Perturbed Block Weights and Tail Horizons ($K = 3, L = 12$)

Take $K = 3$, $h = \frac{1}{2K} = \frac{1}{6}$, block length $L = 12$, and $\ell_1$-unit direction
$$\vec{u} = \left(\frac{1}{2},\; -\frac{1}{3},\; \frac{1}{6}\right).$$

### Instance D: Two-Stage Imperfect-Observation Mixture Realization (Proposition 7)

Let $d = 2$, $\lambda = (\frac{1}{3}, \frac{2}{3})$, and action space $I = \{0, 1\}$. Suppose Player 1's two behavioral strategies have stage-$1$ kernels $\mu^{(1)}_1 = (0, 1)$ (zero probability on action $0$) and $\mu^{(2)}_1 = (\frac{1}{2}, \frac{1}{2})$, and at stage $2$ (after observing any private signal $o_1$) have kernels $\mu^{(1)}_2(\cdot \mid a_1, o_1) = (1, 0)$ and $\mu^{(2)}_2(\cdot \mid a_1, o_1) = (\frac{1}{4}, \frac{3}{4})$.

---

## Common Mistakes

1. **Assuming a single unmixed directional strategy $\sigma_{\vec{u}}$ suffices:** In Instance A (SVV Section 5.3), a single perturbed direction $\vec{u} = (-\frac{1}{2}, \frac{1}{2})$ happens to break indifference and produce steady payoff $0$ directly. In general, however (as Instance B demonstrates), every individual directional strategy $\sigma_{\vec{u}}$ can still exhibit a large prefix swing—for example $+1$ early and $-1$ late when $u_1 > u_2$, and $-1$ early and $+1$ late when $u_1 < u_2$. The convex combination produced by Lemma 3 and Carathéodory's theorem (Lemma 2) is **genuinely necessary** to cancel opposing early/late payoff profiles in expectation.
2. **Applying the Theorem 1 argument against a best-replying opponent rather than a $\delta$-optimal opponent $\tau_n$:** Step 3b critically subtracts Player 2's $\delta$-optimality inequality $\gamma_n^s(\sigma_{\vec{u}}, \tau_n) \le v_n(s) + \delta$ to convert Player 1's weighted lower bound into a directional lower bound on $\vec{u} \cdot (\vec{A}^s(\sigma_{\vec{u}}, \tau_n) - v(s)\mathbf{1})$. Without near-optimality of $\tau_n$, a non-optimal opponent can deliberately induce curved payoff trajectories (as in Catoni, Oliu-Barton, and Ziliotto's Section 5.2 Big Match example where Player 2 plays `always L` and yields trajectory $t^2 / 2$).
3. **Confusing uniform convergence ($v_n \to v$ uniformly over $S$) with pointwise convergence:** Both Lemma 4 (comparing $\Psi^{M_r}(0) = M_r v_{M_r}$ with $\frac{S_{r+1}}{c_r} v$ in $\|\cdot\|_\infty$) and Lemma 5 (replacing $v_{M_r}(s_{rL+1})$ by $v(s_{rL+1})$ across random boundary states) require a single horizon threshold $N_\delta$ valid at **every** state $x \in S$. Under merely pointwise convergence (as in Lehrer and Sorin's delay chain), trajectories can visit states whose convergence lag exceeds $M_r$ and $L$, breaking both lemmas.
4. **Ignoring perfect recall when replacing a mixed strategy by a behavioral strategy:** Under perfect recall (Proposition 7), Player 1 remembers $(h^1_m, a_m)$ at stage $m + 1$ and can update the posterior $p_{m+1}(i \mid h^1_{m+1})$ by Bayes' rule so that $\tilde{\sigma}$ reproduces the exact joint distribution of $(a_1, a_2, \dots)$ of the stage-$0$ mixture $\sum_i \lambda_i \sigma^{(i)}$. If Player 1 forgets $a_1$, then $\tilde{\sigma}_2$ cannot condition on $a_1$, so the stage-$1$ and stage-$2$ actions become conditionally independent and fail to match the correlated mixture distribution.

---

## Questions

1. **Breaking the SVV Section 5.3 oscillation via both Method B and Method A:** On Instance A ($\tilde{\Gamma}_{2n}$ with $n \ge 2$) against the adversarial optimal strategy $\tau_n = \text{always } C$, take $K = 2$, $L = n$, $h = \frac{1}{4}$, and $\vec{u} = (-\frac{1}{2}, \frac{1}{2})$ (so $w_1 = \frac{3}{8}$, $w_2 = \frac{5}{8}$).
   - (a) *(Method B / Lemma 4):* Compute the weighted payoff $\sum_{j=1}^2 w_j A_j^{s_1}(\sigma, \tau_n)$ when Player 1 plays `always C`, when Player 1 stops at stage $1$ (`A` at $s_1$), and when Player 1 stops at an intermediate stage $m \in \{2, \dots, n\}$. Deduce the unique exact optimal strategy $\sigma_{\vec{u}}$ in $G_{2n}^\theta(s_1)$ and its prefix deviation.
   - (b) *(Method A / Lemma 5):* Compute the integer tail horizon $M_1 = \lfloor L S_2 / w_1 \rfloor$ and verify that in the standard unweighted $(L + M_1)$-stage game $G_{L + M_1}(s_1)$, stopping immediately at stage $1$ is strictly better than continuing to any stage $m \ge 2$ against $\tau_n = \text{always } C$.
2. **Verifying Lemma 3 and Carathéodory on Instance B:** For $E = \{(+1, -1), (-1, +1)\} \subset [-1, 1]^2$ and $\vec{v} = (0, 0)$:
   - (a) Prove that for every $\vec{u} = (u_1, u_2) \in \mathbb{R}^2$ with $\|\vec{u}\|_1 = 1$, $\max_{\vec{e} \in E} \vec{u} \cdot (\vec{e} - \vec{v}) = |u_1 - u_2| \ge 0$, so the hypothesis of Lemma 3 holds for every $\eta > 0$.
   - (b) Compute $\min_{\vec{e} \in E} \|\vec{e} - \vec{v}\|_\infty$ (unmixed) versus $\min_{\vec{a} \in \operatorname{conv}(E)} \|\vec{a} - \vec{v}\|_\infty$ (mixed), and identify the Carathéodory weights $(\lambda_1, \lambda_2)$ and support size $d$.
3. **Checking every weight, tail sum, and floor inequality on Instance C:** For $K = 3$, $L = 12$, $\vec{u} = (\frac{1}{2}, -\frac{1}{3}, \frac{1}{6})$:
   - (a) Check $\|\vec{u}\|_1 = 1$, compute $w_1, w_2, w_3$ and $S_1, S_2, S_3$, and verify $\frac{1}{2K} \le w_j \le \frac{3}{2K}$ and $S_r \le \frac{5}{4}$.
   - (b) Compute $c_r = w_r / L$ and $M_r = \lfloor L S_{r+1} / w_r \rfloor$ for $r = 1, 2$, and verify explicitly that $0 \le S_{r+1} - c_r M_r < c_r$ and $0 \le S_r - c_r(L + M_r) < c_r$.
4. **Checking Theorem 1's parameter budget explicitly:** Suppose $C = 1$ and $\varepsilon = \frac{1}{2}$. Compute the exact values of $K$, $h$, $\eta$, $\delta$, and verify Step 1's inequalities $2Ch \le \frac{\varepsilon}{4}$, $(5K + 2)\delta = \frac{\varepsilon}{16K}$, and $2Ch + \frac{\varepsilon}{8K} \le \frac{5}{16}\varepsilon < \varepsilon$.
5. **Computing the Proposition 7 Bayes posterior and testing the zero-probability edge case on Instance D:**
   - (a) Compute $\tilde{\sigma}_1$, the stage-$2$ posteriors $p_2(\cdot \mid a_1 = 0)$ and $p_2(\cdot \mid a_1 = 1)$, and the stage-$2$ behavioral kernels $\tilde{\sigma}_2(\cdot \mid a_1, o_1)$.
   - (b) Verify the full-play invariant (7) for both $i \in \{1, 2\}$ on the events $\{a_1 = 0\}$ and $\{a_1 = 1\}$, and confirm that $\mathbb{P}_{\tilde{\sigma}}(a_1 = 1, a_2 = 0)$ equals the stage-$0$ mixture probability $\frac{1}{3}\mathbb{P}_{\sigma^{(1)}}(a_1 = 1, a_2 = 0) + \frac{2}{3}\mathbb{P}_{\sigma^{(2)}}(a_1 = 1, a_2 = 0)$.
   - (c) Show what happens to $\mathbb{P}(a_1 = 1, a_2 = 0)$ if Player 1 forgets $a_1$ and plays the marginal stage-$2$ mixture $\frac{1}{3}\mu^{(1)}_2 + \frac{2}{3}\mu^{(2)}_2$ instead.

---

## Worked answers

**1.** With $K = 2$, $L = n$, $h = \frac{1}{4}$, and $\vec{u} = (-\frac{1}{2}, \frac{1}{2})$, we have $w_1 = \frac{1}{2} - \frac{1}{8} = \frac{3}{8}$, $w_2 = \frac{1}{2} + \frac{1}{8} = \frac{5}{8}$, and $S_1 = w_1 + w_2 = 1$.
- **(a) Method B:** Against $\tau_n = \text{always } C$:
  - Playing `always C` yields block averages $A_1 = +1$, $A_2 = -1$, so $w_1 A_1 + w_2 A_2 = \frac{3}{8}(1) + \frac{5}{8}(-1) = -\frac{1}{4} < 0$.
  - Stopping at stage $1$ (`A` at $s_1$) absorbs immediately at $a_1$ with payoff $x_1 = 0$, giving $A_1 = 0$, $A_2 = 0$, and $w_1 A_1 + w_2 A_2 = 0 = S_1 v(s_1)$.
  - Stopping at any intermediate stage $m \in \{2, \dots, n\}$ earns $+1$ on stages $1, \dots, m - 1$ and $x_m = -\frac{m - 1}{2n - (m - 1)} < 0$ on stages $m, \dots, 2n$. Thus $A_1 = \frac{(m - 1) + (n - m + 1)x_m}{n}$ and $A_2 = x_m$, so using $(m - 1) + (2n - m + 1)x_m = 0$:
    $$w_1 A_1 + w_2 A_2 = \frac{w_1}{n}\bigl((m - 1) + (2n - m + 1)x_m\bigr) + (w_2 - w_1)x_m = \frac{1}{4} x_m < 0.$$
  Hence the unique exact optimal strategy $\sigma_{\vec{u}}$ in $G_{2n}^\theta(s_1)$ plays $A$ at stage $1$, giving exact payoff $0$ at every stage and prefix deviation $0$.
- **(b) Method A:** We compute
  $$M_1 = \left\lfloor \frac{L S_2}{w_1} \right\rfloor = \left\lfloor \frac{n \cdot (5/8)}{3/8} \right\rfloor = \left\lfloor \frac{5n}{3} \right\rfloor.$$
  For every $n \ge 2$, $\lfloor \frac{5n}{3} \rfloor \ge n + 1$, so $L + M_1 \ge 2n + 1 > 2n$. Against $\tau_n = \text{always } C$ in the unweighted game $G_{L + M_1}(s_1)$:
  - stopping at stage $1$ yields average $0$;
  - playing `always C` gives $n$ stages of $+1$ and $M_1 \ge n + 1$ stages of $-1$, with sum $n - M_1 \le -1 < 0$;
  - stopping at stage $m \in \{2, \dots, n\}$ gives sum $(m - 1) + (L + M_1 - (m - 1)) x_m = (L + M_1 - 2n) x_m < 0$ because $x_m < 0$ and $L + M_1 > 2n$.
  Thus stopping at stage $1$ is strictly optimal in $G_{L + M_1}(s_1)$, and Method A plays $A$ at stage $1$, again eliminating the prefix swing completely.

**2.**
- **(a)** For any $\vec{u} = (u_1, u_2)$ with $|u_1| + |u_2| = 1$,
  $$\vec{u} \cdot \vec{e}_1 = u_1 - u_2, \qquad \vec{u} \cdot \vec{e}_2 = u_2 - u_1 = -(u_1 - u_2),$$
  so $\max\{\vec{u} \cdot \vec{e}_1, \vec{u} \cdot \vec{e}_2\} = |u_1 - u_2| \ge 0 \ge -\eta$ for every $\eta > 0$.
- **(b)** Every unmixed point $\vec{e} \in E$ satisfies $\|\vec{e} - \vec{0}\|_\infty = 1$. Inside $\operatorname{conv}(E) = \{(2\lambda_1 - 1, 1 - 2\lambda_1) : \lambda_1 \in [0, 1]\}$, choosing $\lambda_1 = \lambda_2 = \frac{1}{2}$ yields $\vec{a} = \frac{1}{2}\vec{e}_1 + \frac{1}{2}\vec{e}_2 = (0, 0)$ with $\|\vec{a} - \vec{0}\|_\infty = 0$ and support size $d = 2 \le K + 1 = 3$.

**3.**
- **(a)** $\|\vec{u}\|_1 = \frac{1}{2} + \frac{1}{3} + \frac{1}{6} = 1$. With $\frac{1}{K} = \frac{1}{3}$ and $h = \frac{1}{6}$:
  $$w_1 = \frac{1}{3} + \frac{1}{12} = \frac{15}{36} = \frac{5}{12}, \qquad w_2 = \frac{1}{3} - \frac{1}{18} = \frac{10}{36} = \frac{5}{18}, \qquad w_3 = \frac{1}{3} + \frac{1}{36} = \frac{13}{36}.$$
  All three satisfy $\frac{1}{2K} = \frac{6}{36} \le w_j \le \frac{18}{36} = \frac{3}{2K}$. The tail sums are
  $$S_3 = \frac{13}{36}, \qquad S_2 = \frac{10 + 13}{36} = \frac{23}{36}, \qquad S_1 = \frac{15 + 10 + 13}{36} = \frac{38}{36} = \frac{19}{18} \le \frac{5}{4}.$$
- **(b)** With $L = 12$, $c_1 = \frac{w_1}{12} = \frac{5}{144}$ and $c_2 = \frac{w_2}{12} = \frac{5}{216}$. Thus:
  - $M_1 = \lfloor 12 \cdot \frac{23/36}{15/36} \rfloor = \lfloor \frac{92}{5} \rfloor = 18$, and $S_2 - c_1 M_1 = \frac{23}{36} - \frac{90}{144} = \frac{2}{144} = \frac{1}{72} \in [0, \frac{5}{144}) = [0, c_1)$, with $S_1 - c_1(12 + 18) = S_1 - w_1 - c_1 M_1 = S_2 - c_1 M_1 = \frac{1}{72} < c_1$.
  - $M_2 = \lfloor 12 \cdot \frac{13/36}{10/36} \rfloor = \lfloor \frac{78}{5} \rfloor = 15$, and $S_3 - c_2 M_2 = \frac{13}{36} - \frac{75}{216} = \frac{3}{216} = \frac{1}{72} \in [0, \frac{5}{216}) = [0, c_2)$, with $S_2 - c_2(12 + 15) = S_3 - c_2 M_2 = \frac{1}{72} < c_2$.

**4.** For $C = 1$ and $\varepsilon = \frac{1}{2}$:
- $K = \max(2, \lceil 4 / (1/2) \rceil) = \max(2, 8) = 8$,
- $h = \frac{1}{2K} = \frac{1}{16}$,
- $\eta = \frac{\varepsilon}{4} = \frac{1}{8}$,
- $\delta = \frac{\varepsilon}{16 K (5K + 2)} = \frac{1/2}{16 \cdot 8 \cdot 42} = \frac{1}{10752}$.
Checking the inequalities: $2Ch = 2 \cdot 1 \cdot \frac{1}{16} = \frac{1}{8} = \frac{\varepsilon}{4}$; $(5K + 2)\delta = 42 \cdot \frac{1}{10752} = \frac{1}{256} = \frac{1/2}{16 \cdot 8} = \frac{\varepsilon}{16K}$; and $2Ch + \frac{\varepsilon}{8K} = \frac{1}{8} + \frac{1}{128} = \frac{17}{128} < \frac{5}{32} = \frac{5}{16}\varepsilon < \frac{1}{2} = \varepsilon$.

**5.**
- **(a)** At stage $1$, $\tilde{\sigma}_1 = \frac{1}{3}(0, 1) + \frac{2}{3}(\frac{1}{2}, \frac{1}{2}) = (\frac{1}{3}, \frac{2}{3})$. Using Bayes' rule:
  - When $a_1 = 0$: $p_2(1 \mid a_1 = 0) = \frac{\frac{1}{3} \cdot 0}{1/3} = 0$ and $p_2(2 \mid a_1 = 0) = \frac{\frac{2}{3} \cdot \frac{1}{2}}{1/3} = 1$, giving $\tilde{\sigma}_2(\cdot \mid a_1 = 0, o_1) = \mu^{(2)}_2 = (\frac{1}{4}, \frac{3}{4})$.
  - When $a_1 = 1$: $p_2(1 \mid a_1 = 1) = \frac{\frac{1}{3} \cdot 1}{2/3} = \frac{1}{2}$ and $p_2(2 \mid a_1 = 1) = \frac{\frac{2}{3} \cdot \frac{1}{2}}{2/3} = \frac{1}{2}$, giving $\tilde{\sigma}_2(\cdot \mid a_1 = 1, o_1) = \frac{1}{2}(1, 0) + \frac{1}{2}(\frac{1}{4}, \frac{3}{4}) = (\frac{5}{8}, \frac{3}{8})$.
- **(b)** Full-play invariant (7) at stage $1$:
  - On $\{a_1 = 0\}$: $\lambda_1 \mu^{(1)}_1(0) = 0 = p_2(1 \mid 0)\tilde{\sigma}_1(0)$ and $\lambda_2 \mu^{(2)}_1(0) = \frac{1}{3} = 1 \cdot \frac{1}{3} = p_2(2 \mid 0)\tilde{\sigma}_1(0)$.
  - On $\{a_1 = 1\}$: $\lambda_1 \mu^{(1)}_1(1) = \frac{1}{3} = \frac{1}{2} \cdot \frac{2}{3} = p_2(1 \mid 1)\tilde{\sigma}_1(1)$ and $\lambda_2 \mu^{(2)}_1(1) = \frac{1}{3} = \frac{1}{2} \cdot \frac{2}{3} = p_2(2 \mid 1)\tilde{\sigma}_1(1)$.
  For the two-stage event $\{a_1 = 1, a_2 = 0\}$:
  $$\mathbb{P}_{\tilde{\sigma}}(a_1 = 1, a_2 = 0) = \tilde{\sigma}_1(1)\,\tilde{\sigma}_2(0 \mid 1) = \frac{2}{3} \cdot \frac{5}{8} = \frac{5}{12},$$
  matching the mixture probability $\frac{1}{3}(1 \cdot 1) + \frac{2}{3}(\frac{1}{2} \cdot \frac{1}{4}) = \frac{1}{3} + \frac{1}{12} = \frac{5}{12}$ identically.
- **(c)** If Player 1 forgets $a_1$ and plays the marginal stage-$2$ mixture $\frac{1}{3}(1, 0) + \frac{2}{3}(\frac{1}{4}, \frac{3}{4}) = (\frac{1}{2}, \frac{1}{2})$, then $\mathbb{P}(a_1 = 1, a_2 = 0) = \frac{2}{3} \cdot \frac{1}{2} = \frac{1}{3} = \frac{4}{12} \neq \frac{5}{12}$, illustrating why perfect recall is essential in Proposition 7.
