# Dyadic Resisting Oracles for Unrestricted Bellman Queries

**No.** No deterministic black-box algorithm making at most $k$ adaptive exact Bellman-operator queries can achieve worst-case residual $o(1/k)$ at discount $\gamma_k = 1 - \frac{1}{k+1}$ over all finite discounted MDPs with rewards in $[0, 1]$ and $\|V_{\gamma_k}^*\|_\infty \le 1$, resolving [FRL-456](statement.md) in the negative.

In fact, for **every** budget $k \ge 1$, every action count $A \ge 1$, every state count $S \ge 3 \cdot 2^k - 2$, every discount $\gamma \in (0, 1)$, and every deterministic adaptive $k$-query algorithm $\mathcal{A}$ (with no span restriction, arbitrary real query vectors, optional early stopping, and arbitrary unqueried outputs), there exist two valid finite discounted MDPs $M^{(A)}$ and $M^{(B)}$ on $(S, A)$ with rewards in $\{0, 1 - \gamma\} \subset [0, 1]$ and $\|V_\gamma^{*,(A)}\|_\infty = \|V_\gamma^{*,(B)}\|_\infty = 1$ on which $\mathcal{A}$ receives identical oracle transcripts and outputs the same vector $u_k$, yet
$$
\max\Bigl(\|T_\gamma^{(A)} u_k - u_k\|_\infty,\; \|T_\gamma^{(B)} u_k - u_k\|_\infty\Bigr) \ge \frac{1 - \gamma}{2}\gamma^k.
$$
At $\gamma_k = 1 - \frac{1}{k+1}$, multiplying by $k$ gives, for every $k \ge 1$,
$$
k \sup_{M:\,\|V_{\gamma_k}^*\|_\infty \le 1} \|T_{\gamma_k} u_k - u_k\|_\infty
\ge \frac{1}{2}\left(1 - \frac{1}{k + 1}\right)^{k+1}
\ge \frac{1}{8},
\qquad
\liminf_{k \to \infty} k \sup_{M:\,\|V_{\gamma_k}^*\|_\infty \le 1} \|T_{\gamma_k} u_k - u_k\|_\infty \ge \frac{1}{2e} \approx 0.18394 > 0.
$$

Sections 1–5 are completely formalized and machine-checked in Lean 4.24.0 + Mathlib in [`Solution.lean`](Solution.lean) with only standard axioms (`propext`, `Classical.choice`, `Quot.sound`); see [the correspondence audit](review/scope.md). Section 6 discusses tightness, dimension scaling, and boundary sensitivity.

---

## 1. Formal Model, Contraction, and Deterministic Adaptive Algorithms

For a positive integer $n \ge 1$, write $[n] := \{0, 1, \dots, n - 1\}$. For a finite nonempty state space $\mathcal{S} = [S]$ and $v \in \mathbb{R}^{\mathcal{S}}$, denote the supremum norm by $\|v\|_\infty := \max_{s \in \mathcal{S}} |v(s)|$, and for $\mu, v \in \mathbb{R}^{\mathcal{S}}$ write $\langle \mu, v \rangle := \sum_{s \in \mathcal{S}} \mu(s) v(s)$. Let
$$
\Delta(\mathcal{S}) := \left\{\mu \in \mathbb{R}^{\mathcal{S}} : \mu(s) \ge 0 \; (\forall s \in \mathcal{S}), \; \sum_{s \in \mathcal{S}} \mu(s) = 1\right\}
$$
be the probability simplex on $\mathcal{S}$. A distribution $\mu \in \Delta(\mathcal{S})$ is **supported on** $B \subseteq \mathcal{S}$ if $\mu(s) = 0$ for every $s \notin B$; whenever $\mu \in \Delta(\mathcal{S})$ is supported on $B$, the set $B$ is necessarily nonempty (otherwise $\sum_{s \in \mathcal{S}} \mu(s) = 0 \ne 1$). For $s \in \mathcal{S}$, write $\delta_s \in \Delta(\mathcal{S})$ for the point mass at $s$.

### Definition 1.1 (Finite Discounted MDP and Bellman Optimality Operator)

Let $S, A \ge 1$ be positive integers and $\gamma \in (0, 1)$. A **finite discounted MDP** $M = (S, A, r, P)$ with rewards in $[0, 1]$ consists of a reward table $r : [S] \times [A] \to [0, 1]$ and a stochastic transition kernel $P : [S] \times [A] \to \Delta([S])$. Its **exact Bellman optimality operator** $T_\gamma^M : \mathbb{R}^{[S]} \to \mathbb{R}^{[S]}$ is
$$
(T_\gamma^M v)(s) := \max_{a \in [A]} \bigl(r(s, a) + \gamma \langle P_{s,a}, v \rangle\bigr) \qquad (s \in [S], \; v \in \mathbb{R}^{[S]}).
$$

### Proposition 1.2 (Contraction, Unique Fixed Point, and Residual-to-Error Bound)

For any finite discounted MDP $M = (S, A, r, P)$ and any $\gamma \in [0, 1)$:
1. $T_\gamma^M$ is a $\gamma$-contraction in $\|\cdot\|_\infty$: $\|T_\gamma^M u - T_\gamma^M v\|_\infty \le \gamma \|u - v\|_\infty$ for all $u, v \in \mathbb{R}^{[S]}$.
2. $T_\gamma^M$ has a unique fixed point $V_\gamma^{*, M} \in \mathbb{R}^{[S]}$ satisfying $T_\gamma^M V_\gamma^{*, M} = V_\gamma^{*, M}$.
3. For every $u \in \mathbb{R}^{[S]}$, $(1 - \gamma)\|u - V_\gamma^{*, M}\|_\infty \le \|T_\gamma^M u - u\|_\infty$.

*Proof.*
For any $u, v \in \mathbb{R}^{[S]}$ and $s \in [S]$, pick $a^* \in [A]$ maximizing $r(s, a) + \gamma \langle P_{s,a}, u \rangle$. Then
$$
(T_\gamma^M u)(s) - (T_\gamma^M v)(s)
\le \gamma \sum_{s' \in [S]} P_{s,a^*}(s')\bigl(u(s') - v(s')\bigr)
\le \gamma \|u - v\|_\infty.
$$
Exchanging $u$ and $v$ yields (1). Because $(\mathbb{R}^{[S]}, \|\cdot\|_\infty)$ is a complete metric space and $\gamma \in [0, 1)$, Banach's fixed-point theorem yields the unique fixed point $V_\gamma^{*, M}$, proving (2). For (3), the triangle inequality and (1)–(2) give
$$
\|u - V_\gamma^{*, M}\|_\infty
\le \|u - T_\gamma^M u\|_\infty + \|T_\gamma^M u - T_\gamma^M V_\gamma^{*, M}\|_\infty
\le \|T_\gamma^M u - u\|_\infty + \gamma \|u - V_\gamma^{*, M}\|_\infty,
$$
and subtracting $\gamma \|u - V_\gamma^{*, M}\|_\infty$ gives $(1 - \gamma)\|u - V_\gamma^{*, M}\|_\infty \le \|T_\gamma^M u - u\|_\infty$. $\square$

### Definition 1.3 (Deterministic Adaptive Black-Box Algorithms)

Fix $k, S \ge 1$. A **deterministic adaptive $k$-query algorithm** $\mathcal{A}$ on $[S]$ consists of:
- for each step $t \in \{0, \dots, k - 1\}$, a decision map
  $$
  D_t : (\mathbb{R}^{[S]})^t \to \bigl(\{\mathsf{Stop}\} \times \mathbb{R}^{[S]}\bigr) \sqcup \bigl(\{\mathsf{Query}\} \times \mathbb{R}^{[S]}\bigr),
  $$
- a terminal output map $D_k : (\mathbb{R}^{[S]})^k \to \mathbb{R}^{[S]}$.

Conditioning $D_t$ on prior oracle responses $(y^{(0)}, \dots, y^{(t-1)})$ alone is without loss of generality because in any deterministic method every earlier query $v^{(0)}, \dots, v^{(t-1)}$ is a deterministic function of earlier responses. Given an operator $T : \mathbb{R}^{[S]} \to \mathbb{R}^{[S]}$, execution $\mathrm{Run}(\mathcal{A}; T)$ begins with empty history $h_0 = ()$. At step $t \in \{0, \dots, k - 1\}$, if $D_t(h_t) = (\mathsf{Stop}, u)$ it halts at step $q = t$ and returns $u$; if $D_t(h_t) = (\mathsf{Query}, v^{(t)})$ it appends $y^{(t)} := T(v^{(t)})$ to form $h_{t+1}$ and continues. If it does not stop early, it halts at $q = k$ and returns $D_k(h_k)$.

A **uniform deterministic algorithm** across all budgets and dimensions is any family $\mathcal{A} = \{\mathcal{A}_{k, S, A}\}_{k, S, A \ge 1}$ of deterministic adaptive $k$-query algorithms (so the method knows $k$, $S$, and $A$, and may choose arbitrary real queries without any span restriction).

Similarly, executing $\mathcal{A}$ interactively against a stateful **resisting oracle** $\mathcal{O}$—which maintains state $\sigma_t$ and at step $t \in \{0, \dots, k - 1\}$ maps $(\sigma_t, v)$ to $(\sigma_{t+1}, y)$—produces a stopping step $q \in \{0, \dots, k\}$, a transcript $(v^{(0)}, y^{(0)}, \dots, v^{(k-1)}, y^{(k-1)})$ (stepping $\mathcal{O}$ with dummy vector $0$ for steps $t \ge q$ after early stopping), and an output vector $u \in \mathbb{R}^{[S]}$.

### Lemma 1.4 (Indistinguishability Lemma)

Let $\mathcal{A}$ be a deterministic adaptive $k$-query algorithm on $[S]$, and let interactive execution of $\mathcal{A}$ against a resisting oracle $\mathcal{O}$ halt at step $q \in \{0, \dots, k\}$ with transcript $(v^{(0)}, y^{(0)}, \dots, v^{(k-1)}, y^{(k-1)})$ and output $u \in \mathbb{R}^{[S]}$. If $T : \mathbb{R}^{[S]} \to \mathbb{R}^{[S]}$ satisfies
$$
T(v^{(\tau)}) = y^{(\tau)} \qquad \text{for all } \tau \in \{0, \dots, q - 1\},
$$
then $\mathrm{Run}(\mathcal{A}; T) = u$.

*Proof.*
Induction on $t \in \{0, \dots, k\}$ shows that the execution state (`halted u` or `active h_t`) of $\mathcal{A}$ against $T$ equals the execution state of $\mathcal{A}$ against $\mathcal{O}$ at every step $t \le k$: the base case $t = 0$ is identical (`active ()`); once halted, both remain `halted u`; while active at step $t < q$, both take the identical branch $D_t(h_t)$, and when querying $v^{(t)}$ they receive identical responses $T(v^{(t)}) = y^{(t)}$ by hypothesis. Evaluating the terminal output map at $t = k$ yields $\mathrm{Run}(\mathcal{A}; T) = u$. $\square$

---

## 2. The One-Step Halving and Matching Lemma

The key mechanism allowing a resisting oracle to maintain genuine stochastic transition rows while matching arbitrary adaptive query vectors is the following elementary convex-pairing lemma.

### Lemma 2.1 (One-Step Halving and Matching)

Let $\mathcal{S} = [S]$ be a finite set, let $m \ge 1$ be an integer, let $G_0, \dots, G_{2m-1} \subseteq \mathcal{S}$ be pairwise disjoint subsets, and for each $i \in [2m]$ let $\nu_i \in \Delta(\mathcal{S})$ be a probability distribution supported on $G_i$. Let $v \in \mathbb{R}^{\mathcal{S}}$ be any real vector.

Then there exist a scalar $c \in \mathbb{R}$, pairwise disjoint subsets $\widetilde{G}_0, \dots, \widetilde{G}_{m-1} \subseteq \mathcal{S}$, and probability distributions $\widetilde{\nu}_0, \dots, \widetilde{\nu}_{m-1} \in \Delta(\mathcal{S})$ such that:
1. $\bigcup_{j=0}^{m-1} \widetilde{G}_j = \bigcup_{i=0}^{2m-1} G_i$;
2. for every $j \in [m]$, $\widetilde{\nu}_j$ is supported on $\widetilde{G}_j$;
3. for every $j \in [m]$, $\langle \widetilde{\nu}_j, v \rangle = c$;
4. for every $w \in \mathbb{R}^{\mathcal{S}}$ and $c' \in \mathbb{R}$, if $\langle \nu_i, w \rangle = c'$ for all $i \in [2m]$, then $\langle \widetilde{\nu}_j, w \rangle = c'$ for all $j \in [m]$.

*Proof.*
Define $h_i := \langle \nu_i, v \rangle \in \mathbb{R}$ for $i \in [2m]$, and choose a permutation $\pi$ of $[2m]$ sorting these scalars in nondecreasing order:
$$
h_{\pi(0)} \le h_{\pi(1)} \le \dots \le h_{\pi(2m-1)}.
$$
Set the target scalar to the lower median $c := h_{\pi(m-1)}$. For each $j \in [m]$, define the merged group
$$
\widetilde{G}_j := G_{\pi(j)} \cup G_{\pi(m+j)}.
$$
Because $\pi$ is a bijection on $[2m]$ and the $2m$ indices $0, \dots, m - 1, m, \dots, 2m - 1$ are distinct and exhaustive, pairwise disjointness of $\{G_i\}$ implies pairwise disjointness of $\{\widetilde{G}_j\}$ and $\bigcup_{j=0}^{m-1} \widetilde{G}_j = \bigcup_{i=0}^{2m-1} G_i$, proving (1).

For every $j \in [m]$, we have $0 \le j \le m - 1 < m + j \le 2m - 1$, hence
$$
h_{\pi(j)} \le h_{\pi(m-1)} = c \le h_{\pi(m+j)}.
$$
Define the mixing weight
$$
\lambda_j := \begin{cases}
0 & \text{if } h_{\pi(m+j)} = h_{\pi(j)}, \\[4pt]
\dfrac{c - h_{\pi(j)}}{h_{\pi(m+j)} - h_{\pi(j)}} & \text{if } h_{\pi(m+j)} > h_{\pi(j)},
\end{cases}
$$
and the convex combination
$$
\widetilde{\nu}_j := (1 - \lambda_j) \nu_{\pi(j)} + \lambda_j \nu_{\pi(m+j)}.
$$
Clearly $\lambda_j \in [0, 1]$ in both branches (in the second branch, $0 \le c - h_{\pi(j)} \le h_{\pi(m+j)} - h_{\pi(j)}$ with positive denominator). Hence $\widetilde{\nu}_j \in \Delta(\mathcal{S})$ is a convex combination of probability distributions supported on $G_{\pi(j)}$ and $G_{\pi(m+j)}$, so $\widetilde{\nu}_j$ is supported on $\widetilde{G}_j = G_{\pi(j)} \cup G_{\pi(m+j)}$, proving (2).

By linearity of the inner product,
$$
\langle \widetilde{\nu}_j, v \rangle = (1 - \lambda_j) h_{\pi(j)} + \lambda_j h_{\pi(m+j)}.
$$
If $h_{\pi(m+j)} = h_{\pi(j)}$, then $h_{\pi(j)} \le c \le h_{\pi(j)}$ forces $h_{\pi(j)} = c$ and $\langle \widetilde{\nu}_j, v \rangle = h_{\pi(j)} = c$; if $h_{\pi(m+j)} > h_{\pi(j)}$, substituting $\lambda_j$ yields $h_{\pi(j)} + (c - h_{\pi(j)}) = c$, proving (3). Finally, if $\langle \nu_i, w \rangle = c'$ for all $i \in [2m]$, then
$$
\langle \widetilde{\nu}_j, w \rangle = (1 - \lambda_j) c' + \lambda_j c' = c',
$$
proving (4). $\square$

---

## 3. The Two-Instance Chain-vs-Absorbing Residual Bound

### Lemma 3.1 (Chain-vs-Absorbing Residual Lower Bound and Exact Sharpness)

Let $k \ge 1$ and $A \ge 1$ be integers, let $\gamma \in [0, 1)$, and let $\mathcal{S} = [S]$ admit a pairwise disjoint partition
$$
\mathcal{S} = B_0 \sqcup B_1 \sqcup \dots \sqcup B_{k-1} \sqcup U_k \sqcup W,
$$
where $W \subseteq \mathcal{S}$ may be empty. Suppose $\mu_j \in \Delta(\mathcal{S})$ is supported on $B_j$ for each $j \in [k]$ and $\nu^* \in \Delta(\mathcal{S})$ is supported on $U_k$.

Define two finite discounted MDPs $M^{(A)} = (S, A, r, P^{(A)})$ and $M^{(B)} = (S, A, r, P^{(B)})$ with action-independent rewards and transitions: for every $a \in [A]$,
$$
r(s, a) := \begin{cases}
1 - \gamma & \text{if } s \in B_0, \\
0 & \text{if } s \in \mathcal{S} \setminus B_0,
\end{cases}
$$
$$
P^{(A)}_{s,a} := \begin{cases}
\mu_0 & \text{if } s \in B_0, \\
\mu_{j-1} & \text{if } s \in B_j \; (1 \le j \le k - 1), \\
\mu_{k-1} & \text{if } s \in U_k, \\
\delta_s & \text{if } s \in W,
\end{cases}
\qquad
P^{(B)}_{s,a} := \begin{cases}
\mu_0 & \text{if } s \in B_0, \\
\mu_{j-1} & \text{if } s \in B_j \; (1 \le j \le k - 1), \\
\nu^* & \text{if } s \in U_k, \\
\delta_s & \text{if } s \in W.
\end{cases}
$$
Write $T_\gamma^{(A)} := T_\gamma^{M^{(A)}}$ and $T_\gamma^{(B)} := T_\gamma^{M^{(B)}}$. Then:
1. Both $M^{(A)}$ and $M^{(B)}$ are valid finite discounted MDPs with rewards in $[0, 1]$.
2. Their unique optimal value functions are
   $$
   V_\gamma^{*,(A)}(s) = \begin{cases}
   \gamma^j & \text{if } s \in B_j \; (0 \le j \le k - 1), \\
   \gamma^k & \text{if } s \in U_k, \\
   0 & \text{if } s \in W,
   \end{cases}
   \qquad
   V_\gamma^{*,(B)}(s) = \begin{cases}
   \gamma^j & \text{if } s \in B_j \; (0 \le j \le k - 1), \\
   0 & \text{if } s \in U_k \cup W,
   \end{cases}
   $$
   and satisfy $\|V_\gamma^{*,(A)}\|_\infty = \|V_\gamma^{*,(B)}\|_\infty = 1$.
3. For **every** vector $u \in \mathbb{R}^{\mathcal{S}}$,
   $$
   \max\Bigl(\|T_\gamma^{(A)} u - u\|_\infty,\; \|T_\gamma^{(B)} u - u\|_\infty\Bigr) \ge \frac{1 - \gamma}{2}\gamma^k.
   $$
4. *(Sharpness)* Equality in (3) is attained on both instances simultaneously by $u^* \in \mathbb{R}^{\mathcal{S}}$ defined by $u^*(s) := \gamma^j - \frac{1}{2}\gamma^k$ for $s \in B_j$ ($0 \le j \le k - 1$), $u^*(s) := \frac{1}{2}\gamma^k$ for $s \in U_k$, and $u^*(s) := 0$ for $s \in W$.

*Proof.*
**(1)** Since $\gamma \in [0, 1)$, we have $1 - \gamma \in (0, 1] \subseteq [0, 1]$ and $0 \in [0, 1]$, and every row belongs to $\Delta(\mathcal{S})$. Since rewards and transitions do not depend on $a \in [A]$, $(T_\gamma^{(A)} v)(s) = r(s, 0) + \gamma \langle P_{s,0}^{(A)}, v \rangle$ and similarly for $M^{(B)}$.

**(2)** Direct state-by-state evaluation verifies $T_\gamma^{(A)} V^{(A)} = V^{(A)}$ and $T_\gamma^{(B)} V^{(B)} = V^{(B)}$:
- On $B_0$: $\mu_0$ is supported on $B_0$ where $V^{(A)} \equiv V^{(B)} \equiv 1$, so $(1 - \gamma) + \gamma \cdot 1 = 1 = \gamma^0$.
- On $B_j$ ($1 \le j \le k - 1$): $\mu_{j-1}$ is supported on $B_{j-1}$ where $V^{(A)} \equiv V^{(B)} \equiv \gamma^{j-1}$, giving $0 + \gamma \cdot \gamma^{j-1} = \gamma^j$.
- On $U_k$: in $M^{(A)}$, $\mu_{k-1}$ is supported on $B_{k-1}$ where $V^{(A)} \equiv \gamma^{k-1}$, giving $\gamma^k$; in $M^{(B)}$, $\nu^*$ is supported on $U_k$ where $V^{(B)} \equiv 0$, giving $0$.
- On $W$: self-loops with reward $0$ give $0$.

By Proposition 1.2(2), $V_\gamma^{*,(A)} = V^{(A)}$ and $V_\gamma^{*,(B)} = V^{(B)}$. Since $\mu_0 \in \Delta(\mathcal{S})$ is supported on $B_0$, there exists $s_0 \in B_0$ where $V_\gamma^{*,(A)}(s_0) = V_\gamma^{*,(B)}(s_0) = 1$, and all entries lie in $[0, 1]$, so $\|V_\gamma^{*,(A)}\|_\infty = \|V_\gamma^{*,(B)}\|_\infty = 1$.

**(3)** Since $\nu^* \in \Delta(\mathcal{S})$ is supported on $U_k$, the set $U_k$ is nonempty; fix any $s_U \in U_k$. Then $V_\gamma^{*,(A)}(s_U) = \gamma^k$ and $V_\gamma^{*,(B)}(s_U) = 0$. For any $u \in \mathbb{R}^{\mathcal{S}}$,
$$
\gamma^k = \bigl(\gamma^k - u(s_U)\bigr) + u(s_U)
\le \bigl|u(s_U) - V_\gamma^{*,(A)}(s_U)\bigr| + \bigl|u(s_U) - V_\gamma^{*,(B)}(s_U)\bigr|
\le \|u - V_\gamma^{*,(A)}\|_\infty + \|u - V_\gamma^{*,(B)}\|_\infty.
$$
Multiplying by $1 - \gamma > 0$ and applying Proposition 1.2(3) to both $M^{(A)}$ and $M^{(B)}$ yields
$$
(1 - \gamma)\gamma^k
\le (1 - \gamma)\|u - V_\gamma^{*,(A)}\|_\infty + (1 - \gamma)\|u - V_\gamma^{*,(B)}\|_\infty
\le \|T_\gamma^{(A)} u - u\|_\infty + \|T_\gamma^{(B)} u - u\|_\infty
\le 2 \max\Bigl(\|T_\gamma^{(A)} u - u\|_\infty,\; \|T_\gamma^{(B)} u - u\|_\infty\Bigr),
$$
giving (3). *(Equivalently, one may average the residual inequalities along $\mu_0, \dots, \mu_{k-1}, \nu^*$ directly: $\alpha_j := \langle \mu_j, u \rangle$ and $\beta := \langle \nu^*, u \rangle$ satisfy $\alpha_0 \ge 1 - \frac{\varepsilon}{1-\gamma}$, $\alpha_j \ge \gamma \alpha_{j-1} - \varepsilon$, $\beta \ge \gamma \alpha_{k-1} - \varepsilon \ge \gamma^k - \frac{\varepsilon}{1-\gamma}$ under $M^{(A)}$, and $\beta \le \frac{\varepsilon}{1-\gamma}$ under $M^{(B)}$, again forcing $\frac{2\varepsilon}{1-\gamma} \ge \gamma^k$. `Solution.lean` formalizes the concise contraction proof above.)*

**(4)** Direct substitution shows that $(T_\gamma^{(A)} u^* - u^*)(s) = \frac{1-\gamma}{2}\gamma^k$ for all $s \in B_0 \cup \dots \cup B_{k-1} \cup U_k$ and $0$ on $W$, while $(T_\gamma^{(B)} u^* - u^*)(s) = \frac{1-\gamma}{2}\gamma^k$ on $B_0 \cup \dots \cup B_{k-1}$, $-\frac{1-\gamma}{2}\gamma^k$ on $U_k$, and $0$ on $W$. Since $B_0$ is nonempty, both sup-norms equal $\frac{1-\gamma}{2}\gamma^k$. $\square$

---

## 4. The Dyadic Resisting Oracle and General-Discount Lower Bound

### Theorem 4.1 (Unrestricted Black-Box Lower Bound for General $\gamma \in (0, 1)$)

Let $k \ge 1$, $A \ge 1$, and $S \ge 3 \cdot 2^k - 2$ be integers, and let $\gamma \in (0, 1)$. For **every** deterministic adaptive $k$-query algorithm $\mathcal{A}$ on $[S]$, there exist two finite discounted MDPs $M^{(A)}$ and $M^{(B)}$ on $(S, A)$ with rewards in $[0, 1]$ and $\|V_\gamma^{*,(A)}\|_\infty = \|V_\gamma^{*,(B)}\|_\infty = 1$ such that:
1. $\mathrm{Run}(\mathcal{A}; T_\gamma^{(A)}) = \mathrm{Run}(\mathcal{A}; T_\gamma^{(B)}) =: u_k$;
2. $\max\bigl(\|T_\gamma^{(A)} u_k - u_k\|_\infty,\; \|T_\gamma^{(B)} u_k - u_k\|_\infty\bigr) \ge \dfrac{1 - \gamma}{2}\gamma^k$.

In particular, there exists a finite discounted MDP $M$ on $(S, A)$ with rewards in $[0, 1]$ and $\|V_\gamma^{*, M}\|_\infty = 1$ such that
$$
\bigl\|T_\gamma^M \mathrm{Run}(\mathcal{A}; T_\gamma^M) - \mathrm{Run}(\mathcal{A}; T_\gamma^M)\bigr\|_\infty \ge \frac{1 - \gamma}{2}\gamma^k.
$$

*Proof.*
Partition $\mathcal{S} = [S] = \mathcal{S}_{\mathrm{act}} \sqcup W$, where $\mathcal{S}_{\mathrm{act}} := \{s \in [S] : s < 3 \cdot 2^k - 2\}$ and $W := \{s \in [S] : s \ge 3 \cdot 2^k - 2\}$. For $t \in \{0, \dots, k\}$, define the group-count recurrence
$$
M_t := 3 \cdot 2^{k - t} - 2, \qquad m_t := 3 \cdot 2^{k - (t + 1)} - 1 \quad (0 \le t < k).
$$
Then $M_0 = 3 \cdot 2^k - 2 = |\mathcal{S}_{\mathrm{act}}|$, $M_k = 1$, and for every $t \in [k]$:
$$
M_t = 2 m_t, \qquad m_t \ge 2, \qquad M_{t+1} + 1 = m_t.
$$

#### Construction of the Dyadic Resisting Oracle $\mathcal{O}$

We construct a stateful resisting oracle $\mathcal{O}$ operating over $0$-indexed steps $t = 0, \dots, k - 1$ (if $\mathcal{A}$ halts early at step $q < k$, the interactive runner continues stepping $\mathcal{O}$ with dummy query vectors $v^{(t)} := 0$ for $t = q, \dots, k - 1$). After $t \in \{0, \dots, k\}$ steps, the oracle state maintains:
- revealed layers $B_0, \dots, B_{t-1} \subseteq \mathcal{S}_{\mathrm{act}}$ and distributions $\mu_0, \dots, \mu_{t-1} \in \Delta(\mathcal{S})$;
- $M_t$ active groups $G_0^{(t)}, \dots, G_{M_t - 1}^{(t)} \subseteq \mathcal{S}_{\mathrm{act}}$ and distributions $\nu_0^{(t)}, \dots, \nu_{M_t - 1}^{(t)} \in \Delta(\mathcal{S})$, with union $U_t := \bigcup_{i=0}^{M_t - 1} G_i^{(t)}$;
- the query, response, and target-scalar sequences $(v^{(\tau)}, y^{(\tau)}, c_\tau)_{\tau=0}^{t-1}$,

preserving the following **Invariants ($\mathcal{I}_t$)**:
- ($\mathcal{I}_t$.a) $B_0, \dots, B_{t-1}, G_0^{(t)}, \dots, G_{M_t - 1}^{(t)}$ are pairwise disjoint and partition $\mathcal{S}_{\mathrm{act}}$;
- ($\mathcal{I}_t$.b) for every $j \in [t]$, $\mu_j \in \Delta(\mathcal{S})$ is supported on $B_j$ and satisfies $\langle \mu_j, v^{(\tau)} \rangle = c_\tau$ for all $\tau \le j$;
- ($\mathcal{I}_t$.c) for every $i \in [M_t]$, $\nu_i^{(t)} \in \Delta(\mathcal{S})$ is supported on $G_i^{(t)}$ and satisfies $\langle \nu_i^{(t)}, v^{(\tau)} \rangle = c_\tau$ for all $\tau \in [t]$;
- ($\mathcal{I}_t$.d) for every $\tau \in [t]$, the recorded response $y^{(\tau)}$ satisfies:
  - $y^{(\tau)}(s) = (1 - \gamma) + \gamma \langle \mu_0, v^{(\tau)} \rangle$ for $s \in B_0$;
  - $y^{(\tau)}(s) = \gamma \langle \mu_{j-1}, v^{(\tau)} \rangle$ for $s \in B_j$ with $1 \le j \le \tau$;
  - $y^{(\tau)}(s) = \gamma c_\tau$ for $s \in B_j$ with $\tau < j < t$ and for $s \in U_t$;
  - $y^{(\tau)}(s) = \gamma v^{(\tau)}(s)$ for $s \in W$.

**Initialization ($t = 0$):** Set $G_i^{(0)} := \{i\}$ and $\nu_i^{(0)} := \delta_i$ for $i \in [M_0]$. All parts of ($\mathcal{I}_0$) hold trivially.

**Step $t \to t + 1$ ($0 \le t < k$):** Given query vector $v^{(t)} \in \mathbb{R}^{\mathcal{S}}$:
1. Since $M_t = 2 m_t$ with $m_t \ge 1$, invoke Lemma 2.1 on $(G_i^{(t)}, \nu_i^{(t)})_{i \in [2m_t]}$ and $v^{(t)}$ to obtain a scalar $c_t \in \mathbb{R}$, pairwise disjoint subsets $\widetilde{G}_0, \dots, \widetilde{G}_{m_t - 1}$ partitioning $U_t$, and distributions $\widetilde{\nu}_0, \dots, \widetilde{\nu}_{m_t - 1} \in \Delta(\mathcal{S})$ supported on $\widetilde{G}_r$ such that $\langle \widetilde{\nu}_r, v^{(t)} \rangle = c_t$ and (by ($\mathcal{I}_t$.c) and Lemma 2.1(4)) $\langle \widetilde{\nu}_r, v^{(\tau)} \rangle = c_\tau$ for all $\tau < t$.
2. Peel off index $0$ as the new layer $B_t := \widetilde{G}_0$, $\mu_t := \widetilde{\nu}_0$, and keep the remaining $m_t - 1 = M_{t+1}$ active groups $G_i^{(t+1)} := \widetilde{G}_{i+1}$, $\nu_i^{(t+1)} := \widetilde{\nu}_{i+1}$ for $i \in [M_{t+1}]$. Notice that $B_t \subseteq U_t$ and $U_{t+1} = U_t \setminus B_t \subseteq U_t$.
3. Define the response vector $y^{(t)} \in \mathbb{R}^{\mathcal{S}}$ on the partition $\mathcal{S} = B_0 \sqcup \dots \sqcup B_t \sqcup U_{t+1} \sqcup W$ by
   $$
   y^{(t)}(s) := \begin{cases}
   (1 - \gamma) + \gamma \langle \mu_0, v^{(t)} \rangle & \text{if } s \in B_0, \\
   \gamma \langle \mu_{j-1}, v^{(t)} \rangle & \text{if } s \in B_j \; (1 \le j \le t), \\
   \gamma c_t & \text{if } s \in U_{t+1}, \\
   \gamma v^{(t)}(s) & \text{if } s \in W.
   \end{cases}
   $$
   Notice that at $t = 0$, $\mu_0$ has just been created in step 2 and the $1 \le j \le t$ branch is empty; at $t \ge 1$, $\mu_0, \dots, \mu_{t-1}$ already exist. All four invariants ($\mathcal{I}_{t+1}$.a)–($\mathcal{I}_{t+1}$.d) follow immediately (in particular, for $\tau < t$, every state in $B_t$ or $U_{t+1}$ belonged to $U_t$, where $y^{(\tau)}$ already equaled $\gamma c_\tau$).

#### Constructing $M^{(A)}$ and $M^{(B)}$ and Verifying Exact Consistency

After step $k - 1$ finishes ($t = k$), we have $M_k = 1$, so $U_k := G_0^{(k)}$ carries the single distribution $\nu^* := \nu_0^{(k)} \in \Delta(\mathcal{S})$ supported on $U_k$, and $\mathcal{S} = B_0 \sqcup \dots \sqcup B_{k-1} \sqcup U_k \sqcup W$. Define $M^{(A)}$ and $M^{(B)}$ on $(S, A)$ by Lemma 3.1. Both are valid MDPs with $\|V_\gamma^{*,(A)}\|_\infty = \|V_\gamma^{*,(B)}\|_\infty = 1$.

We verify that $(T_\gamma^{(A)} v^{(\tau)})(s) = y^{(\tau)}(s) = (T_\gamma^{(B)} v^{(\tau)})(s)$ for every $\tau \in [k]$ and every $s \in \mathcal{S}$ across the five exhaustive cases:
1. **$s \in B_0$:** Both $M^{(A)}, M^{(B)}$ give $(1 - \gamma) + \gamma \langle \mu_0, v^{(\tau)} \rangle = y^{(\tau)}(s)$ by ($\mathcal{I}_k$.d).
2. **$s \in B_j$ with $1 \le j \le \tau$:** Both give $\gamma \langle \mu_{j-1}, v^{(\tau)} \rangle = y^{(\tau)}(s)$ by ($\mathcal{I}_k$.d).
3. **$s \in B_j$ with $\tau < j \le k - 1$:** Both give $\gamma \langle \mu_{j-1}, v^{(\tau)} \rangle$. Since $\tau \le j - 1$, invariant ($\mathcal{I}_k$.b) gives $\langle \mu_{j-1}, v^{(\tau)} \rangle = c_\tau$, matching $y^{(\tau)}(s) = \gamma c_\tau$ from ($\mathcal{I}_k$.d).
4. **$s \in U_k$:** By ($\mathcal{I}_k$.d), $y^{(\tau)}(s) = \gamma c_\tau$. In $M^{(A)}$, $P_{s,a}^{(A)} = \mu_{k-1}$, and since $\tau \le k - 1$, ($\mathcal{I}_k$.b) gives $\langle \mu_{k-1}, v^{(\tau)} \rangle = c_\tau$. In $M^{(B)}$, $P_{s,a}^{(B)} = \nu^* = \nu_0^{(k)}$, and ($\mathcal{I}_k$.c) gives $\langle \nu^*, v^{(\tau)} \rangle = c_\tau$. Both match $\gamma c_\tau$.
5. **$s \in W$:** Both give $\gamma v^{(\tau)}(s) = y^{(\tau)}(s)$ by ($\mathcal{I}_k$.d).

By Lemma 1.4, $\mathrm{Run}(\mathcal{A}; T_\gamma^{(A)}) = u_k = \mathrm{Run}(\mathcal{A}; T_\gamma^{(B)})$. Applying Lemma 3.1(3) to $u_k$ yields the pair lower bound, and choosing the instance attaining the maximum yields the single-instance lower bound. $\square$

---

## 5. Elementary Exponential Bounds and Resolution of FRL-456

### Lemma 5.1 (Monotonicity and Asymptotics of $(1 - 1/n)^n$)

For $n \ge 2$, define $a_n := \left(1 - \frac{1}{n}\right)^n$. Then:
1. $a_n < a_{n+1}$ for all $n \ge 2$; in particular, $a_n \ge a_2 = \frac{1}{4}$ for all $n \ge 2$.
2. For every $k \ge 1$, $\dfrac{k}{(k + 1)e} < a_{k+1} \le \dfrac{1}{e}$, and consequently $\lim_{k \to \infty} a_{k+1} = \dfrac{1}{e}$.

*Proof.*
**(1)** Let $n \ge 2$ and set $x := \frac{1}{n^2 - 1} > 0$. Since $\left(1 - \frac{1}{n}\right)(1 + x) = 1 - \frac{1}{n+1} = \frac{n}{n+1}$,
$$
a_{n+1} = a_n \cdot (1 + x)^n \frac{n}{n + 1}.
$$
By Bernoulli's inequality $(1 + x)^n \ge 1 + n x$ and $0 < n^2 - 1 < n^2$,
$$
(1 + x)^n \ge 1 + \frac{n}{n^2 - 1} > 1 + \frac{1}{n} = \frac{n + 1}{n}.
$$
Multiplying by $\frac{n}{n+1} > 0$ gives $(1 + x)^n \frac{n}{n+1} > 1$, so $a_{n+1} > a_n$. Induction from $a_2 = (1/2)^2 = 1/4$ yields $a_n \ge 1/4$.

**(2)** For $k \ge 1$, the strict inequality $1 + \frac{1}{k} < e^{1/k}$ raised to the $k$-th power gives $\left(1 + \frac{1}{k}\right)^k < e$. Since $a_{k+1} \left(1 + \frac{1}{k}\right)^k = \frac{k}{k+1}$, we obtain $a_{k+1} > \frac{k}{(k+1)e}$. Conversely, $1 - \frac{1}{k+1} \le e^{-1/(k+1)}$ raised to the $(k+1)$-st power gives $a_{k+1} \le e^{-1}$. Because $\frac{k}{(k+1)e} \to \frac{1}{e}$, the squeeze theorem gives $\lim_{k \to \infty} a_{k+1} = \frac{1}{e}$. $\square$

### Corollary 5.2 (Disproof of FRL-456)

Let $\gamma_k := 1 - \frac{1}{k+1} = \frac{k}{k+1}$ for $k \ge 1$, and let $\mathcal{M}_k$ be the class of all finite discounted MDPs $M = (S, A, r, P)$ ($S, A \ge 1$) with $r \in [0, 1]$ and $\|V_{\gamma_k}^{*, M}\|_\infty \le 1$. For **every** uniform deterministic algorithm $\mathcal{A} = \{\mathcal{A}_{k, S, A}\}_{k, S, A \ge 1}$, writing $u_k(M) := \mathrm{Run}(\mathcal{A}_{k, S, A}; T_{\gamma_k}^M)$ and defining the extended-real worst-case residual
$$
E_k(\mathcal{A}) := \sup_{M \in \mathcal{M}_k} \|T_{\gamma_k}^M u_k(M) - u_k(M)\|_\infty \in [0, +\infty]:
$$
1. For every $k \ge 1$, $A \ge 1$, and $S \ge 3 \cdot 2^k - 2$, there exists $M_k \in \mathcal{M}_k$ on $(S, A)$ with $\|V_{\gamma_k}^{*, M_k}\|_\infty = 1$ such that
   $$
   k \|T_{\gamma_k}^{M_k} u_k(M_k) - u_k(M_k)\|_\infty
   \ge \frac{1}{2} a_{k+1}
   \ge \frac{1}{8}.
   $$
2. For every $k \ge 1$, $k E_k(\mathcal{A}) \ge \frac{1}{2} a_{k+1} \ge \frac{1}{8}$, and $\liminf_{k \to \infty} k E_k(\mathcal{A}) \ge \frac{1}{2e} > 0$.
3. Consequently, $\lim_{k \to \infty} k E_k(\mathcal{A}) = 0$ is **false**; moreover, there exists no real sequence $\varepsilon : \mathbb{N} \to \mathbb{R}$ satisfying $k \varepsilon_k \to 0$ and $\|T_{\gamma_k}^M u_k(M) - u_k(M)\|_\infty \le \varepsilon_k$ uniformly over all $k \ge 1$ and $M \in \mathcal{M}_k$.

*Proof.*
Apply Theorem 4.1 at $\gamma = \gamma_k = \frac{k}{k+1} \in [1/2, 1)$: since $1 - \gamma_k = \frac{1}{k+1}$,
$$
k \cdot \frac{1 - \gamma_k}{2} \gamma_k^k = \frac{k}{2(k + 1)}\left(\frac{k}{k + 1}\right)^k = \frac{1}{2} a_{k+1}.
$$
Part (1) follows from Lemma 5.1(1) ($a_{k+1} \ge 1/4$). Taking the supremum over $M \in \mathcal{M}_k$ (instantiated at $S = 3 \cdot 2^k - 2, A = 1$) gives $k E_k(\mathcal{A}) \ge \frac{1}{2} a_{k+1} \ge \frac{1}{8}$, and taking $\liminf_{k \to \infty}$ via Lemma 5.1(2) yields $\liminf_{k \to \infty} k E_k(\mathcal{A}) \ge \frac{1}{2e} > 0$, refuting $k E_k(\mathcal{A}) \to 0$. Likewise, if any real sequence $\varepsilon_k$ uniformly upper-bounded all residuals on $\mathcal{M}_k$, then $k \varepsilon_k \ge 1/8$ for all $k \ge 1$, contradicting $k \varepsilon_k \to 0$. $\blacksquare$

---

## 6. Tightness, Geometric Contrast, and Boundary Sensitivity

### Matching the Inverse-Linear Rate
Anchored Value Iteration (Lee and Ryu, 2023) and Halpern followed by ordinary iteration (Zurek and Chen, 2025, Theorem 4.2) attain worst-case Bellman residual $O(1/k)$ at $\gamma_k = 1 - \frac{1}{k+1}$ using only iterates inside the span of prior residuals. Corollary 5.2 establishes that unrestricted deterministic queries achieve the same optimal order $\Theta(1/k)$ when state counts may grow with $k$, pinning down an explicit span-free asymptotic lower constant $\frac{1}{2e} \approx 0.18394$.

### Contrast with Hilbert-Space Resisting Oracles and Cube-Map Lower Bounds
- **Why $\ell_2$ techniques do not carry over directly:** Classical resisting-oracle lower bounds for linear operator equations in Hilbert spaces (Nemirovski, 1992) exploit orthogonal rotational invariance to conceal an adversarial direction from arbitrary queries. Orthogonal rotations fail for MDP Bellman operators because transition rows must remain nonnegative and sum to $1$. Lemma 2.1 supplies the $\ell_\infty$/simplex substitute: convex combinations of sorted pairs of disjointly supported probability distributions equalize inner products against arbitrary queries while strictly preserving simplex membership, disjoint supports, and all previous linear constraints.
- **Below the contraction gap with genuine Bellman structure:** Diakonikolas, Guzmán, and Martínez-Rubio (2026, Theorem 2 and Remark 2) establish query lower bounds for general $\ell_p$-nonexpansive maps $T : [0, 1]^d \to [0, 1]^d$, but their extension to contractions requires contraction gap $1 - \gamma < \varepsilon$ and their maps lack Bellman/MDP structure. Here both hard instances are genuine one-action discounted MDPs with $r \in \{0, 1 - \gamma\} \subset [0, 1]$ and stochastic transition rows, and the lower bound $\frac{1 - \gamma}{2}\gamma^k$ holds for every $\gamma \in (0, 1)$—including $\gamma_k = 1 - \frac{1}{k+1}$ where the residual bound $\frac{1 - \gamma_k}{2}\gamma_k^k$ lies strictly below the contraction gap $1 - \gamma_k$.

### Sensitivity to Boundary Conditions
Every boundary clause in FRL-456 is essential:
- **Unbounded state count $S$:** Our construction uses $S_k = 3 \cdot 2^k - 2$ states. If an upper bound $S \le S_0$ independent of $k$ is fixed in advance, Chen, Li, and Yannakakis (2025, Theorem 1) show that unrestricted evaluation queries achieve residual $\varepsilon$ in $O(S_0 \log(1/\varepsilon))$ queries—i.e., exponentially decaying residual $2^{-\Omega(k / S_0)} = o(1/k)$ as $k \to \infty$.
- **Black-box full-vector access:** Revealing the transition tables $P_{s,a}$ eliminates the oracle bottleneck completely.
- **Randomization (open direction beyond FRL-456):** Theorem 4.1 explicitly constructs an adaptive resisting oracle tailored to a deterministic algorithm $\mathcal{A}$'s queries; extending the $\Omega(1/k)$ Bellman-structured lower bound to *randomized* algorithms against an oblivious instance distribution remains an interesting direction beyond FRL-456's deterministic specification.
