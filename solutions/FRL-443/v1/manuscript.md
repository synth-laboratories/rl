# Multi-Step KL-Regularized Policy Iteration Breaks Signed Error Cancellation

**No.** For every fixed finite integer $m \ge 2$, there is no constant $C_m \in \mathbb{R}$ making the signed-error inequality of [FRL-443 (Revision 1)](statement.md) hold across all finite discounted MDPs, positive regularization weights $\lambda$, horizons $k \ge 1$, and admissible trajectories. In fact, a **single** explicit four-state, two-action deterministic MDP with exact reward ceiling $R = \|r\|_\infty = 1$, $r \ge 0$, discount $\gamma = 9/10$, KL weight $\lambda = 1$, initial value $q_0 \equiv 0$, and an $m$-independent period-2 zero-mean error sequence $(\varepsilon_j)_{j \ge 1}$ refutes the bound for every $m \ge 2$ and every $C_m \in \mathbb{R}$ once $k = 2n$ is taken sufficiently large.

Sections 1–5 are formalized end-to-end in [Lean 4](Solution.lean) with zero prose bridge; see [review/scope.md](review/scope.md) for the line-by-line correspondence audit. Section 6 supplies written structural context—including the exact $m = 1$ positive baseline on the same MDP, the critical discount threshold, why a single-state bandit cannot produce this failure, and why ordinary unregularized Bellman evaluation escapes it. [review/literature.md](review/literature.md) surveys prior work through December 23, 2026.

---

## Main Theorem (Disproof for all $m \ge 2$)

Recall the KL-regularized modified policy iteration scheme of FRL-443 v1: on a finite discounted MDP $(S, A, P, r, \gamma)$ with $|r(s,a)| \le R$, $\gamma \in (0, 1)$, $\lambda > 0$, and $m \ge 2$, start from uniform $\pi_0(a \mid s) = 1/|A|$ and iterate
$$\pi_{j+1}(a \mid s) = \frac{\pi_j(a \mid s)\exp\bigl(q_j(s,a)/\lambda\bigr)}{\sum_{a' \in A} \pi_j(a' \mid s)\exp\bigl(q_j(s,a')/\lambda\bigr)}, \qquad q_{j+1} = \bigl(T^\lambda_{\pi_{j+1} \mid \pi_j}\bigr)^m q_j + \varepsilon_{j+1},$$
where $(T^\lambda_{\pi \mid \mu} q)(s,a) = r(s,a) + \gamma \sum_{s' \in S} P(s' \mid s,a)\bigl((E_\pi q)(s') - \lambda\,\mathrm{KL}(\pi(\cdot \mid s') \| \mu(\cdot \mid s'))\bigr)$. Let $B_\lambda = (R + \lambda\log|A|)/(1-\gamma)$, and let $q^\pi, q^*$ denote the unique unregularized action-value fixed points.

**Theorem 1.** *Fix any integer $m \ge 2$ and any real constant $C_m \in \mathbb{R}$. There exist a four-state, two-action deterministic discounted MDP $(S, A, P, r, \gamma)$ with $\|r\|_\infty = R = 1$, $\gamma = 9/10$, regularization weight $\lambda = 1$, initial iterate $q_0 \equiv 0$, an even integer $k = 2n \ge 38$, and an error sequence $\varepsilon_1, \dots, \varepsilon_k \in \{-1, 0, 1\}^{S \times A}$ such that:*
1. *(Strict admissibility)* $\|q_j\|_\infty < 10 = R/(1-\gamma)$ for all $0 \le j \le k$;
2. *(Exact signed cancellation)* $\sum_{j=1}^k \varepsilon_j \equiv 0$, hence $\bigl\|\frac{1}{k}\sum_{j=1}^k \varepsilon_j\bigr\|_\infty = 0$;
3. *(Strict refutation)*
   $$\|q^* - q^{\pi_k}\|_\infty > \frac{9}{20} > \frac{C_m}{1 - \gamma}\left(\left\|\frac{1}{k}\sum_{j=1}^k \varepsilon_j\right\|_\infty + \frac{B_1}{k}\right).$$

*Consequently, for every integer $m \ge 2$, no constant $C_m \in \mathbb{R}$ makes the FRL-443 v1 signed-error inequality hold over all admissible finite discounted MDPs.*

---

## 1. The Counterexample Instance and Exact Unregularized Values

Construct the MDP $(S, A, P, r, \gamma)$ and parameters as follows:

- **States and actions:** $S = \{s_{\mathrm{pre}}, s_0, s_1, s_2\}$ and $A = \{a_0, a_1\}$ ($|S| = 4$, $|A| = 2$).
- **Deterministic transition kernel $P$:**
  - From $s_{\mathrm{pre}}$: $P(s_0 \mid s_{\mathrm{pre}}, a_0) = P(s_0 \mid s_{\mathrm{pre}}, a_1) = 1$.
  - From $s_0$: $P(s_1 \mid s_0, a_0) = 1$ and $P(s_2 \mid s_0, a_1) = 1$.
  - From $s_1$: absorbing, $P(s_1 \mid s_1, a_0) = P(s_1 \mid s_1, a_1) = 1$.
  - From $s_2$: absorbing, $P(s_2 \mid s_2, a_0) = P(s_2 \mid s_2, a_1) = 1$.
- **Rewards and bound:** $r(s_0, a_0) = 1$ and $r(s, a) = 0$ for all $(s, a) \neq (s_0, a_0)$, with $R = 1 = \|r\|_\infty$.
- **Discount and regularization:** $\gamma = \frac{9}{10} \in (0, 1)$ and $\lambda = 1 > 0$. Hence $R/(1-\gamma) = 10$ and $B_1 = 10(1 + \log 2)$.
- **Initialization:** $\pi_0(a \mid s) = \frac{1}{2}$ and $q_0(s,a) = 0$ for all $(s,a) \in S \times A$.
- **Additive errors:** For every integer $j \ge 1$,
  $$\varepsilon_j(s_1, a_0) = (-1)^{j-1}, \qquad \varepsilon_j(s_1, a_1) = -(-1)^{j-1}, \qquad \varepsilon_j(s, a) = 0 \quad (s \neq s_1,\ a \in A).$$

Pairing consecutive odd and even rounds $j = 2i - 1$ and $j = 2i$ yields, for every integer $n \ge 1$,
$$\sum_{j=1}^{2n} \varepsilon_j(s, a) = 0 \quad \forall (s, a) \in S \times A \quad \Longrightarrow \quad \left\|\frac{1}{2n}\sum_{j=1}^{2n} \varepsilon_j\right\|_\infty = 0. \tag{1}$$

### Lemma 1 (Exact unregularized values)

*For every strictly positive policy $\pi$ on this MDP,*
$$q^\pi(s_2, a) = q^\pi(s_1, a) = 0, \quad q^\pi(s_0, a_0) = 1, \quad q^\pi(s_0, a_1) = 0, \quad q^\pi(s_{\mathrm{pre}}, a) = \frac{9}{10}\,\pi(a_0 \mid s_0)$$
*for all $a \in A$. Moreover, $q^*(s_2, a) = q^*(s_1, a) = q^*(s_0, a_1) = 0$, $q^*(s_0, a_0) = 1$, $q^*(s_{\mathrm{pre}}, a) = \frac{9}{10}$, and*
$$\|q^* - q^\pi\|_\infty = \frac{9}{10}\bigl(1 - \pi(a_0 \mid s_0)\bigr). \tag{2}$$

*Proof.* The unregularized Bellman evaluation operator $q \mapsto r + \gamma P E_\pi q$ and optimality operator $q \mapsto r + \gamma P \max_{a'} q(\cdot, a')$ are $\gamma$-contractions on $\mathbb{R}^{S \times A}$ under the sup metric, so each admits a unique fixed point by Banach's fixed-point theorem. Direct substitution verifies that the displayed vectors $q^\pi$ and $q^*$ satisfy their respective Bellman equations:
- at $(s_2, a)$ and $(s_1, a)$: $0 + \gamma \cdot 0 = 0$;
- at $(s_0, a_0)$: $1 + \gamma \cdot 0 = 1$; at $(s_0, a_1)$: $0 + \gamma \cdot 0 = 0$;
- at $(s_{\mathrm{pre}}, a)$: $0 + \gamma(\pi(a_0 \mid s_0) \cdot 1 + \pi(a_1 \mid s_0) \cdot 0) = \frac{9}{10}\pi(a_0 \mid s_0)$, while $\max_{a'} q^*(s_0, a') = 1$ gives $q^*(s_{\mathrm{pre}}, a) = \frac{9}{10}$.

Subtracting entrywise, $q^* - q^\pi$ vanishes on $\{s_0, s_1, s_2\} \times A$ and equals $\frac{9}{10}(1 - \pi(a_0 \mid s_0)) > 0$ on $\{s_{\mathrm{pre}}\} \times A$, establishing (2). $\square$

---

## 2. Elementary Constants and Rational Bounds

Define the two distributions on $A = \{a_0, a_1\}$,
$$u := \left(\frac{1}{2}, \frac{1}{2}\right), \qquad p := (p_0, p_1) := \left(\frac{e}{e + e^{-1}}, \frac{e^{-1}}{e + e^{-1}}\right),$$
together with
$$\cosh(1) := \frac{e + e^{-1}}{2}, \qquad \tanh(1) := \frac{e - e^{-1}}{e + e^{-1}}, \qquad L := \log\cosh(1),$$
$$d_{\mathrm{odd}} := \mathrm{KL}(p \| u), \qquad d_{\mathrm{even}} := \mathrm{KL}(u \| p).$$

### Lemma 2 (Closed-form divergences and rational brackets)

1. $d_{\mathrm{odd}} = \tanh(1) - L$, $d_{\mathrm{even}} = L$, and $d_{\mathrm{odd}} + d_{\mathrm{even}} = \tanh(1)$.
2. The following strict rational bounds hold:
   $$\frac{27}{10} < e < \frac{11}{4}, \qquad \log 2 < 1, \qquad \frac{3}{4} < \tanh(1) < \frac{4}{5}, \qquad \frac{2}{5} < L < \frac{1}{2},$$
   $$\frac{1}{4} < d_{\mathrm{odd}} < \frac{2}{5} < d_{\mathrm{even}} = L < \frac{1}{2}.$$

*Proof.* For (1), note $p_0 + p_1 = 1$, $p_0 - p_1 = \tanh(1)$, $2 p_0 = e / \cosh(1)$, and $2 p_1 = e^{-1} / \cosh(1)$. Thus
$$d_{\mathrm{odd}} = p_0(1 - L) + p_1(-1 - L) = (p_0 - p_1) - (p_0 + p_1) L = \tanh(1) - L,$$
$$d_{\mathrm{even}} = \frac{1}{2}(L - 1) + \frac{1}{2}(L + 1) = L,$$
whence $d_{\mathrm{odd}} + d_{\mathrm{even}} = \tanh(1)$.

For (2), truncating the exponential Taylor series at $5$ terms gives
$$\frac{27}{10} < \frac{65}{24} = \sum_{i=0}^{4} \frac{1}{i!} \le e \le \sum_{i=0}^{4} \frac{1}{i!} + \frac{6}{5 \cdot 5!} = \frac{65}{24} + \frac{1}{100} = \frac{1631}{600} < \frac{11}{4}.$$
From $\frac{27}{10} < e < \frac{11}{4}$, we deduce each bracket algebraically:
- **$\log 2 < 1$:** $2 < \frac{27}{10} < e$, so $\log 2 < \log e = 1$.
- **$\frac{3}{4} < \tanh(1) < \frac{4}{5}$:** Rewrite $\tanh(1) = (e^2 - 1)/(e^2 + 1)$. Since $e^2 > 729/100 > 7$, we have $4(e^2 - 1) - 3(e^2 + 1) = e^2 - 7 > 0$. Since $e^2 < 121/16 < 9$, we have $4(e^2 + 1) - 5(e^2 - 1) = 9 - e^2 > 0$.
- **$L > \frac{2}{5}$:** Since $e > 27/10$, $e^2 - 3e + 1 = (e - \tfrac{27}{10})(e - \tfrac{3}{10}) + \tfrac{19}{100} > 0$, so $\cosh(1) = (e^2 + 1)/(2e) > 3/2$. Moreover, $(e^{2/5})^5 = e^2 < 121/16 = 242/32 < 243/32 = (3/2)^5$, so $e^{2/5} < 3/2 < \cosh(1)$, yielding $L = \log\cosh(1) > 2/5$.
- **$L < \frac{1}{2}$:** Put $u_0 := e^{1/2} > 0$, so $u_0^2 = e \in (1, 11/4) \subset (1, 49/16)$, giving $1 < u_0 < 7/4$. By exact polynomial factorization,
  $$u_0^3 - u_0^2 - u_0 - 1 = \left(u_0 - \frac{7}{4}\right)\left(u_0^2 + \frac{3}{4}u_0 + \frac{5}{16}\right) - \frac{29}{64} < 0.$$
  Multiplying by $u_0 - 1 > 0$ yields $u_0^4 - 2u_0^3 + 1 < 0$, so $\cosh(1) = (u_0^4 + 1)/(2u_0^2) < u_0 = e^{1/2}$, hence $L = \log\cosh(1) < 1/2$.
- **Divergence bounds:** Combining $\frac{3}{4} < \tanh(1) < \frac{4}{5}$ with $\frac{2}{5} < L < \frac{1}{2}$ gives $\frac{1}{4} < \tanh(1) - L = d_{\mathrm{odd}} < \frac{2}{5} < L = d_{\mathrm{even}} < \frac{1}{2}$. $\square$

---

## 3. Auxiliary Bounds and the Exact Scalar Recurrence

For every integer $t \ge 1$, define
$$\alpha_t := \frac{\gamma(1 - \gamma^{t-1})}{1 - \gamma} = \sum_{i=1}^{t-1} \gamma^i \ge 0,$$
so that $\alpha_1 = 0$, $\gamma\alpha_t + \gamma = \alpha_{t+1}$, and $\alpha_t + \gamma^t = \gamma(1 - \gamma^t)/(1 - \gamma)$. For every integer $j \ge 1$, set
$$d_j := \begin{cases} d_{\mathrm{odd}} & \text{if } j \text{ is odd,} \\ d_{\mathrm{even}} & \text{if } j \text{ is even,} \end{cases}$$
and define the scalar sequence $(v_j)_{j \ge 1}$ recursively by
$$v_1 := 0, \qquad v_{j+1} := \gamma^m v_j - \alpha_m d_j + (-1)^{j-1} \gamma^m L \qquad (j \ge 1). \tag{3}$$

### Lemma 3 (Per-step forcing bound and KL oscillation bound)

1. *For every integer $t \ge 1$ and $j \ge 1$,*
   $$\bigl|-\alpha_t d_j + (-1)^{j-1} \gamma^t L\bigr| \le \frac{\gamma(1 - \gamma^t)}{1 - \gamma}\,L. \tag{4}$$
2. *For any strictly positive policy $\pi$ on two actions $A = \{a_0, a_1\}$, any $q : S \times A \to \mathbb{R}$, and $\pi'(a \mid s) \propto \pi(a \mid s)\exp(q(s,a))$ (i.e., $\lambda = 1$),*
   $$0 \le \mathrm{KL}\bigl(\pi'(\cdot \mid s) \| \pi(\cdot \mid s)\bigr) \le |q(s, a_0) - q(s, a_1)|. \tag{5}$$

*Proof.* For (1): If $j$ is even, $d_j = d_{\mathrm{even}} = L$ and $(-1)^{j-1} = -1$, so $-\alpha_t d_j + (-1)^{j-1}\gamma^t L = -(\alpha_t + \gamma^t) L = -\frac{\gamma(1-\gamma^t)}{1-\gamma} L$, giving equality in (4). If $j$ is odd, $0 < d_j = d_{\mathrm{odd}} < L$ (Lemma 2), $\alpha_t \ge 0$, and $\gamma^t > 0$, whence
$$-(\alpha_t + \gamma^t) L \le -\alpha_t d_{\mathrm{odd}} + \gamma^t L \le \gamma^t L \le (\alpha_t + \gamma^t) L.$$

For (2): Nonnegativity follows from $\log z \le z - 1$ for $z > 0$:
$$\mathrm{KL}(\pi'(\cdot \mid s) \| \pi(\cdot \mid s)) = -\sum_{a \in A} \pi'(a \mid s)\log\frac{\pi(a \mid s)}{\pi'(a \mid s)} \ge -\sum_{a \in A} \pi'(a \mid s)\left(\frac{\pi(a \mid s)}{\pi'(a \mid s)} - 1\right) = 0.$$
For the upper bound, write $Z := \sum_{a \in A} \pi(a \mid s) e^{q(s,a)} > 0$. Then
$$\mathrm{KL}(\pi'(\cdot \mid s) \| \pi(\cdot \mid s)) = \sum_{a \in A} \pi'(a \mid s) q(s,a) - \log Z.$$
Set $\mathrm{hi} := \max(q(s,a_0), q(s,a_1))$ and $\mathrm{lo} := \min(q(s,a_0), q(s,a_1))$. Then $\sum_a \pi'(a \mid s) q(s,a) \le \mathrm{hi}$ and $Z \ge \sum_a \pi(a \mid s) e^{\mathrm{lo}} = e^{\mathrm{lo}}$, so $\log Z \ge \mathrm{lo}$. Subtracting yields $\mathrm{KL}(\pi'(\cdot \mid s) \| \pi(\cdot \mid s)) \le \mathrm{hi} - \mathrm{lo} = |q(s, a_0) - q(s, a_1)|$. $\square$

---

## 4. Exact Trajectory Invariant and Uniform Admissibility

### Lemma 4 (Inductive trajectory characterization)

*Fix any integer $m \ge 2$. For every integer $j \ge 1$, the iterates $(\pi_j, q_j)$ of the counterexample satisfy:*
- *(a) $q_j(s_2, a_0) = q_j(s_2, a_1) = 0$ and $\pi_j(\cdot \mid s_2) = u$;*
- *(b) $\pi_j(\cdot \mid s_1) = u$ if $j$ is odd, and $\pi_j(\cdot \mid s_1) = p$ if $j$ is even;*
- *(c) $q_j(s_1, a_0) = v_j + (-1)^{j-1}$ and $q_j(s_1, a_1) = v_j - (-1)^{j-1}$;*
- *(d) $|v_j| \le \frac{\gamma}{1-\gamma} L = 9L$;*
- *(e) $q_j(s_0, a_0) = 1 + v_j$ and $q_j(s_0, a_1) = 0$;*
- *(f) $q_j(s_{\mathrm{pre}}, a_0) = q_j(s_{\mathrm{pre}}, a_1)$ and $|q_j(s_{\mathrm{pre}}, a_0)| \le \frac{9}{5}(1 + 9L)$;*
- *(g) $\log\frac{\pi_j(a_0 \mid s_0)}{\pi_j(a_1 \mid s_0)} = \sum_{i=1}^{j-1}(1 + v_i)$ (empty sum $= 0$ when $j = 1$).*

*Proof.* By induction on $j \ge 1$.

**Base case $j = 1$.** From $\pi_0 \equiv u$ and $q_0 \equiv 0$, the softmax step yields $\pi_1 \equiv u$, so $\mathrm{KL}(\pi_1(\cdot \mid s) \| \pi_0(\cdot \mid s)) = 0$ at every $s \in S$. Write $q_0^{(t)} := (T^1_{\pi_1 \mid \pi_0})^t q_0$. At $t = 1$, $q_0^{(1)}(s_0, a_0) = 1$ and $q_0^{(1)} = 0$ on all other state-action pairs. For every $t \ge 2$, an immediate induction shows $q_0^{(t)}(s_2, \cdot) = 0$, $q_0^{(t)}(s_1, \cdot) = 0$, $q_0^{(t)}(s_0, a_0) = 1$, $q_0^{(t)}(s_0, a_1) = 0$, and $q_0^{(t)}(s_{\mathrm{pre}}, a) = \gamma(\frac{1}{2}\cdot 1 + \frac{1}{2}\cdot 0) = \frac{9}{20}$. Since $m \ge 2$, adding $\varepsilon_1$ (which equals $(+1, -1)$ at $s_1$ and $0$ elsewhere) gives (a)–(g) for $j = 1$, with $v_1 = 0$ and $\frac{9}{20} \le \frac{9}{5}(1 + 9L)$.

**Inductive step $j \to j + 1$ ($j \ge 1$).** Assume (a)–(g) hold at $j$.

*Step 1 (Policy update $\pi_{j+1}$).*
- At $s_2$: $q_j(s_2, \cdot) = (0, 0)$ leaves $\pi_{j+1}(\cdot \mid s_2) = u$, giving $\mathrm{KL}(\pi_{j+1}(\cdot \mid s_2) \| \pi_j(\cdot \mid s_2)) = 0$.
- At $s_1$:
  - If $j$ is odd, $\pi_j(\cdot \mid s_1) = u$ and $q_j(s_1, \cdot) = (v_j + 1, v_j - 1)$. Factoring out $\frac{1}{2}e^{v_j}$ gives $\pi_{j+1}(\cdot \mid s_1) = p$, matching $j + 1$ even.
  - If $j$ is even, $\pi_j(\cdot \mid s_1) = p$ and $q_j(s_1, \cdot) = (v_j - 1, v_j + 1)$. Since $p_0 e^{-1} = p_1 e = (e + e^{-1})^{-1}$, factoring out $e^{v_j}/(e + e^{-1})$ gives $\pi_{j+1}(\cdot \mid s_1) = u$, matching $j + 1$ odd.
- At $s_0$: by (e) and (g) at $j$,
  $$\log\frac{\pi_{j+1}(a_0 \mid s_0)}{\pi_{j+1}(a_1 \mid s_0)} = \log\frac{\pi_j(a_0 \mid s_0)}{\pi_j(a_1 \mid s_0)} + q_j(s_0, a_0) - q_j(s_0, a_1) = \sum_{i=1}^{j-1}(1 + v_i) + (1 + v_j) = \sum_{i=1}^{j}(1 + v_i).$$

*Step 2 (KL divergence and first regularized backup at $s_1$).* By (b) at $j$ and $j + 1$, $\mathrm{KL}(\pi_{j+1}(\cdot \mid s_1) \| \pi_j(\cdot \mid s_1)) = d_j$. Using Lemma 2(1):
- If $j$ is odd: $(E_{\pi_{j+1}} q_j)(s_1) - d_j = p_0(v_j + 1) + p_1(v_j - 1) - (\tanh(1) - L) = v_j + L$.
- If $j$ is even: $(E_{\pi_{j+1}} q_j)(s_1) - d_j = \frac{1}{2}(v_j - 1) + \frac{1}{2}(v_j + 1) - L = v_j - L$.

In both parities, $(E_{\pi_{j+1}} q_j)(s_1) - d_j = v_j + (-1)^{j-1} L$.

*Step 3 (Inner induction on $t \ge 1$).* Write $q_j^{(t)} := (T^1_{\pi_{j+1} \mid \pi_j})^t q_j$. We claim that for every $t \ge 1$ and $a \in A$,
$$q_j^{(t)}(s_2, a) = 0, \qquad q_j^{(t)}(s_1, a) = \gamma^t v_j - \alpha_t d_j + (-1)^{j-1}\gamma^t L,$$
$$q_j^{(t)}(s_0, a_1) = 0, \qquad q_j^{(t)}(s_0, a_0) = 1 + q_j^{(t)}(s_1, a_0).$$
For $t = 1$, $s_2$ and $(s_0, a_1)$ transition to $s_2$ with reward $0$, $q_j(s_2,\cdot) = 0$, and zero KL penalty, giving $0$; $s_1$ is absorbing with reward $0$, giving $q_j^{(1)}(s_1, a) = \gamma(v_j + (-1)^{j-1} L)$ (matching $\alpha_1 = 0$); and $(s_0, a_0)$ earns reward $1$ and enters $s_1$, giving $1 + q_j^{(1)}(s_1, a_0)$. For $t \to t + 1$, $q_j^{(t)}(s_1, \cdot)$ is constant across actions, so $(E_{\pi_{j+1}} q_j^{(t)})(s_1) = q_j^{(t)}(s_1, a_0)$ and
$$q_j^{(t+1)}(s_1, a) = \gamma\bigl(q_j^{(t)}(s_1, a_0) - d_j\bigr) = \gamma^{t+1} v_j - (\gamma\alpha_t + \gamma) d_j + (-1)^{j-1}\gamma^{t+1} L = \gamma^{t+1} v_j - \alpha_{t+1} d_j + (-1)^{j-1}\gamma^{t+1} L,$$
with $q_j^{(t+1)}(s_0, a_0) = 1 + q_j^{(t+1)}(s_1, a_0)$ and $q_j^{(t+1)}(s_2, a) = q_j^{(t+1)}(s_0, a_1) = 0$.

Furthermore, by (d) at $j$ and Lemma 3(1), for **every** $t \ge 1$,
$$\bigl|q_j^{(t)}(s_1, a_0)\bigr| \le \gamma^t |v_j| + \bigl|-\alpha_t d_j + (-1)^{j-1}\gamma^t L\bigr| \le \gamma^t \cdot 9L + \frac{\gamma(1 - \gamma^t)}{1 - \gamma}\,L = 9L. \tag{6}$$

*Step 4 (Evaluating $q_{j+1} = q_j^{(m)} + \varepsilon_{j+1}$).*
- At $s_2$: $q_{j+1}(s_2, a) = 0$, completing (a).
- At $s_1$: $q_j^{(m)}(s_1, a) = v_{j+1}$ by (3), so adding $\varepsilon_{j+1}(s_1, a_0) = (-1)^j$ and $\varepsilon_{j+1}(s_1, a_1) = -(-1)^j$ proves (c). Setting $t = m$ in (6) proves $|v_{j+1}| \le 9L$, establishing (d).
- At $s_0$: $\varepsilon_{j+1}(s_0, \cdot) = 0$, giving $q_{j+1}(s_0, a_0) = 1 + v_{j+1}$ and $q_{j+1}(s_0, a_1) = 0$, establishing (e).
- At $s_{\mathrm{pre}}$: since $m \ge 2$, we have $m - 1 \ge 1$. Applying $T^1_{\pi_{j+1} \mid \pi_j}$ once to $q_j^{(m-1)}$ at $(s_{\mathrm{pre}}, a)$ (where $r = 0$, $P(s_0 \mid s_{\mathrm{pre}}, a) = 1$, $q_j^{(m-1)}(s_0, a_1) = 0$, and $\varepsilon_{j+1} = 0$) gives, identically for both $a \in A$,
  $$q_{j+1}(s_{\mathrm{pre}}, a) = \gamma\Bigl(\pi_{j+1}(a_0 \mid s_0)\,q_j^{(m-1)}(s_0, a_0) - \mathrm{KL}\bigl(\pi_{j+1}(\cdot \mid s_0) \| \pi_j(\cdot \mid s_0)\bigr)\Bigr).$$
  By (6) at $t = m - 1 \ge 1$, $|q_j^{(m-1)}(s_0, a_0)| = |1 + q_j^{(m-1)}(s_1, a_0)| \le 1 + 9L$. By Lemma 3(2) and (e), (d) at $j$,
  $$0 \le \mathrm{KL}\bigl(\pi_{j+1}(\cdot \mid s_0) \| \pi_j(\cdot \mid s_0)\bigr) \le |q_j(s_0, a_0) - q_j(s_0, a_1)| = |1 + v_j| \le 1 + 9L.$$
  Since $0 < \pi_{j+1}(a_0 \mid s_0) < 1$, the triangle inequality gives
  $$|q_{j+1}(s_{\mathrm{pre}}, a)| \le \gamma\bigl((1 + 9L) + (1 + 9L)\bigr) = 2\gamma(1 + 9L) = \frac{9}{5}(1 + 9L),$$
  proving (f) and completing the induction. $\square$

### Corollary 5 (Uniform strict admissibility)

*For every $m \ge 2$ and every integer $j \ge 0$, $\|q_j\|_\infty < 10 = R/(1-\gamma)$.*

*Proof.* At $j = 0$, $\|q_0\|_\infty = 0 < 10$. For $j \ge 1$, Lemma 2 gives $L < \frac{1}{2}$, so Lemma 4 yields $|q_j(s_2, a)| = 0 < 10$, $|q_j(s_0, a_1)| = 0 < 10$, $|q_j(s_0, a_0)| \le 1 + 9L < \frac{11}{2} < 10$, $|q_j(s_1, a)| \le |v_j| + 1 \le 9L + 1 < \frac{11}{2} < 10$, and $|q_j(s_{\mathrm{pre}}, a)| \le \frac{9}{5}(1 + 9L) < \frac{9}{5}\cdot\frac{11}{2} = \frac{99}{10} < 10$. $\square$

---

## 5. Telescoping Negative Drift and Proof of Theorem 1

### Lemma 6 (Persistent negative log-odds drift at $s_0$)

*For every integer $m \ge 2$ and every integer $n \ge 1$,*
$$\log\frac{\pi_{2n}(a_0 \mid s_0)}{\pi_{2n}(a_1 \mid s_0)} < -\frac{3}{2}n + 28.$$
*In particular, for every $n \ge 19$, $\pi_{2n}(a_0 \mid s_0) < \frac{1}{2}$ and $\|q^* - q^{\pi_{2n}}\|_\infty > \frac{9}{20}$.*

*Proof.* Summing the recurrence $v_{j+1} - \gamma^m v_j = -\alpha_m d_j + (-1)^{j-1}\gamma^m L$ from $j = 1$ to $2n$ gives
$$\sum_{j=1}^{2n}(v_{j+1} - \gamma^m v_j) = -\alpha_m \sum_{j=1}^{2n} d_j + \gamma^m L \sum_{j=1}^{2n}(-1)^{j-1}.$$
Because $v_1 = 0$, the left-hand side telescopes to $(1 - \gamma^m)\sum_{j=1}^{2n} v_j + v_{2n+1}$. On the right-hand side, $\sum_{j=1}^{2n}(-1)^{j-1} = 0$, and pairing odd and even terms with Lemma 2(1) gives $\sum_{j=1}^{2n} d_j = n(d_{\mathrm{odd}} + d_{\mathrm{even}}) = n\tanh(1)$. Hence
$$\sum_{j=1}^{2n} v_j = -\frac{n\alpha_m\tanh(1) + v_{2n+1}}{1 - \gamma^m}. \tag{7}$$

For every $m \ge 2$, $(1 - \gamma^{m-1})(1 + \gamma) - (1 - \gamma^m) = \gamma(1 - \gamma^{m-2}) \ge 0$, whence
$$\frac{\alpha_m}{1 - \gamma^m} = \frac{\gamma(1 - \gamma^{m-1})}{(1 - \gamma)(1 - \gamma^m)} \ge \frac{\gamma}{1 - \gamma^2} = \frac{9/10}{19/100} = \frac{90}{19}.$$
Combining this with $\tanh(1) > \frac{3}{4}$ (Lemma 2) gives
$$\frac{\alpha_m\tanh(1)}{1 - \gamma^m} > \frac{90}{19}\cdot\frac{3}{4} = \frac{135}{38} > \frac{7}{2},$$
so $2 - \frac{\alpha_m\tanh(1)}{1 - \gamma^m} < -\frac{3}{2}$. Substituting (7) into Lemma 4(g) at $j = 2n$ yields
$$\log\frac{\pi_{2n}(a_0 \mid s_0)}{\pi_{2n}(a_1 \mid s_0)} = \sum_{i=1}^{2n-1}(1 + v_i) = \left(2 - \frac{\alpha_m\tanh(1)}{1 - \gamma^m}\right)n - \frac{v_{2n+1}}{1 - \gamma^m} - 1 - v_{2n}.$$
Since $|v_i| \le 9L < \frac{9}{2}$ for all $i \ge 1$ and $1 - \gamma^m \ge 1 - \gamma^2 = \frac{19}{100}$ for $m \ge 2$,
$$-\frac{v_{2n+1}}{1 - \gamma^m} - 1 - v_{2n} < \frac{9/2}{19/100} - 1 + \frac{9}{2} = \frac{450}{19} + \frac{7}{2} = \frac{1033}{38} < 28.$$
Therefore $\log\frac{\pi_{2n}(a_0 \mid s_0)}{\pi_{2n}(a_1 \mid s_0)} < -\frac{3}{2}n + 28$. Whenever $n \ge 19$, $-\frac{3}{2}n + 28 \le -\frac{1}{2} < 0$, so $\pi_{2n}(a_0 \mid s_0) < \pi_{2n}(a_1 \mid s_0) = 1 - \pi_{2n}(a_0 \mid s_0)$, giving $\pi_{2n}(a_0 \mid s_0) < \frac{1}{2}$. By Lemma 1, $\|q^* - q^{\pi_{2n}}\|_\infty = \frac{9}{10}(1 - \pi_{2n}(a_0 \mid s_0)) > \frac{9}{20}$. $\square$

### Completion of the proof of Theorem 1

Fix $m \ge 2$ and $C_m \in \mathbb{R}$. Since $\log 2 < 1$ (Lemma 2), $0 < B_1 = 10(1 + \log 2) < 20$. For any integer $n \ge 19$, setting $k = 2n$ yields an admissible trajectory (Corollary 5) with zero signed average error (1), so the right-hand side of $(\star)$ simplifies to
$$\mathrm{RHS}(2n) = \frac{C_m}{1 - 9/10}\left(0 + \frac{B_1}{2n}\right) = \frac{5 C_m B_1}{n}.$$
- If $C_m \le 0$, take $n = 19$ ($k = 38$): then $\mathrm{RHS}(38) \le 0 < \frac{9}{20} < \|q^* - q^{\pi_{38}}\|_\infty$.
- If $C_m > 0$, take $n := \max\bigl(19, \lfloor 250 C_m \rfloor + 1\bigr)$ and $k = 2n$: then $n \ge 19$ and $n > 250 C_m$, so
  $$\mathrm{RHS}(2n) = \frac{5 C_m B_1}{n} < \frac{100 C_m}{n} < \frac{100}{250} = \frac{2}{5} < \frac{9}{20} < \|q^* - q^{\pi_{2n}}\|_\infty.$$

In both cases $(\star)$ is strictly violated. $\blacksquare$

---

## 6. Structural Context (Written Analysis Beyond the Lean Certificate)

The remarks in this section illuminate why the counterexample works and where the boundary of the phenomenon lies; they are explanatory commentary and are not needed for (nor included in) the Lean certificate of Theorem 1.

1. **Exact $m = 1$ positive baseline on the identical MDP.** Setting $m = 1$ gives $\alpha_1 = 0$, so recurrence (3) reduces to $v_{j+1} = \gamma v_j + (-1)^{j-1}\gamma L$, whose closed-form solution is $v_{j+1} = (-1)^{j-1}\gamma L \frac{1 - (-\gamma)^j}{1 + \gamma}$. Summing $v_{j+1} - \gamma v_j = (-1)^{j-1}\gamma L$ over $j = 1, \dots, 2n$ gives $\sum_{j=1}^{2n} v_j = -v_{2n+1}/(1 - \gamma) = O(1)$, so
   $$\log\frac{\pi_{2n}(a_0 \mid s_0)}{\pi_{2n}(a_1 \mid s_0)} = (2n - 1) + \frac{\gamma L - v_{2n}}{1 - \gamma} = 2n - 1 + \frac{\gamma^2 L}{1 - \gamma^2} + O(\gamma^{2n}) \longrightarrow +\infty.$$
   Thus $\pi_{2n}(a_0 \mid s_0) \to 1$ and $\|q^* - q^{\pi_{2n}}\|_\infty \to 0$ exponentially fast, cleanly matching Vieillard et al. Theorem 1. The transition from convergence ($m = 1$) to exponential collapse onto the wrong action ($m \ge 2$) is driven purely by $\alpha_1 = 0$ versus $\alpha_m > 0$.

2. **Exact discount threshold for fixed $(\lambda = 1, R = 1, \varepsilon = \pm 1)$.** From (7), the asymptotic two-round log-odds drift at $s_0$ is $2 - \frac{\alpha_m(\gamma)}{1 - \gamma^m}\tanh(1)$. For $m = 2$, this becomes $2 - \frac{\gamma}{1 - \gamma^2}\tanh(1)$, which turns strictly negative precisely when
   $$\gamma > \gamma_*(2) = \frac{-\tanh(1) + \sqrt{\tanh(1)^2 + 16}}{4} \approx 0.8276.$$
   As $m$ increases, $\alpha_m(\gamma)/(1 - \gamma^m)$ rises monotonically toward $\gamma/(1 - \gamma)$, lowering the critical discount to $\gamma_*(\infty) = \frac{2}{2 + \tanh(1)} \approx 0.7242$. Below $\gamma_*(m)$ on this fixed unit-reward chain, the $+1$ reward outpaces the negative KL bias; above $\gamma_*(m)$, the negative KL bias wins. (Of course, shrinking the reward gap $r(s_0, a_0)$ to a small $\delta > 0$ drives the threshold to any $\gamma \in (0, 1)$.)

3. **Why $|S| \ge 2$ is necessary.** In a one-state bandit ($|S| = 1$), $(T^\lambda_{\pi_{j+1} \mid \pi_j})^m q_j(a) = r(a) + c_j$ where the scalar $c_j$ is independent of $a$. Because softmax normalization is shift-invariant, $c_j$ cancels completely from $\pi_{j+2}$, so signed error cancellation holds for every $m \ge 1$ in bandits. At least two states are required so that two actions from a decision state ($s_0$) can lead to successor states ($s_1$ vs. $s_2$) carrying unequal multi-step KL penalties.

4. **Irreducible/ergodic chains and two-state variants.** The four-state DAG was chosen purely to decouple $s_0$ from $s_1$ and produce a scalar linear recurrence. Numerical tests confirm that adding a small uniform teleportation probability $\eta = 10^{-4}$ to every transition makes the Markov chain irreducible and aperiodic under every policy while preserving the exact same failure for all $m \ge 2$ (and exact convergence at $m = 1$). Likewise, replacing $s_{\mathrm{pre}}$ and $s_2$ with a self-loop $(s_0, a_1) \to s_0$ produces a two-state counterexample, at the cost of a coupled nonlinear recurrence.

5. **Why ordinary unregularized Bellman evaluation escapes this counterexample.** If $q_{j+1} = (T_{\pi_{j+1}})^m q_j + \varepsilon_{j+1}$ omits the $-\lambda\,\mathrm{KL}(\pi_{j+1} \| \pi_j)$ term inside the evaluation operator (as in standard Policy Mirror Descent with TD evaluation), the unpaired negative KL debt $-\alpha_m d_j$ never enters $q_j$. The failure demonstrated here is specifically a consequence of iterating the KL-penalized operator $T^\lambda_{\pi_{j+1} \mid \pi_j}$ more than once per policy update.
