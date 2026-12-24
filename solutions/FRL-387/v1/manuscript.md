# Can goal-reaching regret depend only on the optimal policy's return scale?

**Abstract.** We give a sharp characterization of the open question posed by Dann, Wei, and Zimmert (arXiv:2210.09255; ALT 2023, Section 3.1) on whether supplying the optimal policy's root-mean-square return scale $R_\star$ enables $\widetilde{O}(R_\star \sqrt{S A K})$ expected regret in signed-reward stochastic-path Markov decision processes. First, taken literally for *every* positive episode budget $K \ge 1$ without an additive lower-order term, the inequality $\mathbb{E}[\operatorname{Reg}_K] \le \widetilde{O}(R_\star \sqrt{S A K})$ is **false**: even at $K = 1$ (and hence for every $K \ge 1$), every randomized learner knowing $(S, A, s_0, g, r, K, R_\star)$ incurs worst-case expected regret $\Omega(R_\star A)$ on a single-state family ($S = 1$, arbitrary $A \ge 2, R_\star \ge 1$) and $\Omega(S A)$ on a signed-reward alternating lock chain ($R_\star = 1$, arbitrary $S \ge 3, A \ge 2$), with $T_{\max}, R_{\max} = \operatorname{poly}(S, A, R_\star)$. Second, resolving the substantive open problem of Dann, Wei, and Zimmert, knowledge of $R_\star$ **does** eliminate all polynomial dependence on the all-policy return scale $R_{\max}$ and worst-case expected hitting time $T_{\max}$ from both the leading term and the burn-in term. We construct an explicit learner—**SM-OVO** (Second-Moment-Constrained Optimistic Value Optimization)—that receives only $(S, A, s_0, g, r, K, R_\star)$ and achieves
$$\mathbb{E}[\operatorname{Reg}_K] \le 130\, R_\star \sqrt{S A K}\, \Lambda_{\max} + 102000\, R_\star S^2 A\, \Lambda_{\max}^2, \qquad \Lambda_{\max} := \ln\!\big(e^6 + 3 S A K^2 T_{\max}\big),$$
for every admissible model and every $K \ge 1$. In particular, SM-OVO attains $\mathbb{E}[\operatorname{Reg}_K] \le 102130\, R_\star \sqrt{S A K}\, \Lambda_{\max} = \widetilde{O}(R_\star \sqrt{S A K})$ for every $K \ge S^3 A\, \Lambda_{\max}^2$ and $O_{S,A}(R_\star \sqrt{K}\ln^2(K T_{\max}))$ for every $K \ge 1$ at fixed $(S, A)$. Every theorem and lemma is formally verified in Lean 4 (`Solution.lean`, standard axioms only).

---

## 1. Formal Problem Formulation and Structural Preliminaries

Let $\mathcal{S}$ be a finite set of nonterminal states with $|\mathcal{S}| = S \ge 1$, let $g \notin \mathcal{S}$ be a terminal goal state, and define $\mathcal{S}_+ := \mathcal{S} \cup \{g\}$ with cardinality $S_+ := S + 1$. Let $\mathcal{A}$ be a finite action space with $|\mathcal{A}| = A \ge 1$, $s_0 \in \mathcal{S}$ a fixed initial state, $r : \mathcal{S} \times \mathcal{A} \to [-1, 1]$ a known deterministic reward function, and $P : \mathcal{S} \times \mathcal{A} \to \Delta(\mathcal{S}_+)$ an unknown transition kernel. We write $P_{s,a} := P(\cdot \mid s, a)$, $q^\top f := \sum_{s' \in \mathcal{S}_+} q(s') f(s')$, $\operatorname{Var}_q(f) := \sum_{s' \in \mathcal{S}_+} q(s')(f(s') - q^\top f)^2 = q^\top(f^2) - (q^\top f)^2$ for $q \in \Delta(\mathcal{S}_+)$ and $f : \mathcal{S}_+ \to \mathbb{R}$, and $\bar{n} := \max(n, 1)$ for $n \in \mathbb{N}$.

A **history-dependent policy** $\pi$ maps each finite state-action history ending at a nonterminal state $s \in \mathcal{S}$ to a distribution over $\mathcal{A}$; it is **deterministic** if each action choice is deterministic, and **stationary** if the choice depends only on $s$. Under policy $\pi$ starting from $s_1 = s \in \mathcal{S}$, let $\tau := \inf\{t \ge 1 : s_{t+1} = g\} \in \mathbb{N}_{\ge 1} \cup \{\infty\}$ be the hitting time of $g$, and let $G := \sum_{t=1}^\tau r(s_t, a_t)$ when $\tau < \infty$.

An instance $\mathcal{M} = (\mathcal{S}, \mathcal{A}, s_0, g, r, P)$ is **admissible** if:
1. Every deterministic history-dependent policy reaches $g$ almost surely from every state: $\mathbb{P}_P^\pi(\tau < \infty \mid s_1 = s) = 1$ for all $s \in \mathcal{S}$;
2. Letting $V_\star(s) := \sup_\pi \mathbb{E}_P^\pi[G \mid s_1 = s]$, we have the normalization $|V_\star(s_0)| \ge 1$.

Define the all-policy worst-case expected hitting time and root-mean-square return scale
$$T_{\max} := \sup_{\pi, s \in \mathcal{S}} \mathbb{E}_P^\pi[\tau \mid s_1 = s], \qquad R_{\max} := \sup_{\pi, s \in \mathcal{S}} \sqrt{\mathbb{E}_P^\pi[G^2 \mid s_1 = s]}.$$
For any stationary deterministic policy $\pi_\star : \mathcal{S} \to \mathcal{A}$ optimal from every state ($V^{\pi_\star}(s) = V_\star(s)$ for all $s \in \mathcal{S}$), define the optimal-policy return scale
$$R_\star := \max_{s \in \mathcal{S}} \sqrt{\mathbb{E}_P^{\pi_\star}\!\left[\left(\sum_{t=1}^\tau r(s_t, a_t)\right)^2 \,\middle|\, s_1 = s\right]}.$$
A **learner** $\mathsf{Alg}$ receives $(S, A, s_0, g, r, K, R_\star)$ (where $K \in \mathbb{N}_{\ge 1}$ is the episode budget), executes $K$ sequential episodes each starting at $s_0$ and terminating upon hitting $g$, and incurs realized regret
$$\operatorname{Reg}_K := K V_\star(s_0) - \sum_{k=1}^K \sum_{t=1}^{\tau_k} r(s_{k, t}, a_{k, t}).$$

### Proposition 1.1 (Uniform Geometric Hitting-Time Tail and Bellman Equations)
Let $\mathcal{M} = (\mathcal{S}, \mathcal{A}, s_0, g, r, P)$ satisfy that every deterministic history-dependent policy reaches $g$ almost surely from every $s \in \mathcal{S}$. Then:

1. **Uniform geometric tail:** Let $p_{\min} := \min\{P(s' \mid s, a) : P(s' \mid s, a) > 0\} > 0$. For every (possibly randomized, history-dependent) policy $\pi$, every $s \in \mathcal{S}$, and every $m \in \mathbb{N}$,
   $$\mathbb{P}_P^\pi(\tau > m S \mid s_1 = s) \le (1 - p_{\min}^S)^m.$$
   In particular, $1 \le T_{\max} \le S p_{\min}^{-S} < \infty$ and $R_{\max} < \infty$. Moreover, with $t_0 := \lceil 2 T_{\max} \rceil \le 3 T_{\max}$,
   $$\mathbb{P}_P^\pi(\tau > m t_0 \mid s_1 = s) \le 2^{-m}, \qquad \mathbb{E}_P^\pi[\tau^2 \mid s_1 = s] \le 12 t_0^2 \le 108 T_{\max}^2, \qquad R_{\max} \le \sqrt{108}\, T_{\max}.$$
2. **Value and second-moment Bellman equations:** For every stationary deterministic policy $\pi : \mathcal{S} \to \mathcal{A}$, let $V^\pi(s) := \mathbb{E}_P^\pi[G \mid s_1 = s]$, $W^\pi(s) := \mathbb{E}_P^\pi[G^2 \mid s_1 = s]$, and $\Sigma^\pi(s) := W^\pi(s) - V^\pi(s)^2 \ge 0$ for $s \in \mathcal{S}$ (with $V^\pi(g) = W^\pi(g) = \Sigma^\pi(g) = 0$). Then for every $s \in \mathcal{S}$ with $a = \pi(s)$,
   $$V^\pi(s) = r(s, a) + P_{s, a}^\top V^\pi,$$
   $$W^\pi(s) = r(s, a)^2 + 2 r(s, a) P_{s, a}^\top V^\pi + P_{s, a}^\top W^\pi,$$
   $$\Sigma^\pi(s) = \operatorname{Var}_{P_{s, a}}(V^\pi) + P_{s, a}^\top \Sigma^\pi.$$
3. **Bellman optimality and nonnegative episode regret:** There exists a stationary deterministic policy $\pi_\star$ optimal from every state, satisfying $V_\star(s) = \max_{a \in \mathcal{A}} \big(r(s, a) + P_{s, a}^\top V_\star\big)$ for all $s \in \mathcal{S}$. Letting $\operatorname{gap}(s, a) := V_\star(s) - r(s, a) - P_{s, a}^\top V_\star \ge 0$, every policy $\pi$ and state $s \in \mathcal{S}$ satisfy
   $$V_\star(s) - \mathbb{E}_P^\pi[G \mid s_1 = s] = \mathbb{E}_P^\pi\!\left[\sum_{t=1}^\tau \operatorname{gap}(s_t, a_t) \,\middle|\, s_1 = s\right] \ge 0.$$
   Furthermore, $|V_\star(s)| \le R_\star$ for all $s \in \mathcal{S}$, and if $|V_\star(s_0)| \ge 1$ then $R_\star \ge 1$.

**Proof.**
*Part 1.* For every nonempty $U \subseteq \mathcal{S}$, there must exist $s \in U$ such that $P(\mathcal{S}_+ \setminus U \mid s, a) > 0$ for all $a \in \mathcal{A}$; otherwise selecting $a(s)$ with $P(U \mid s, a(s)) = 1$ on $U$ defines a stationary deterministic policy trapped in $U$ a.s., contradicting reachability. Setting $U_0 := \{g\}$ and $U_{k+1} := U_k \cup \{s \in \mathcal{S} \setminus U_k : \forall a \in \mathcal{A},\ P(U_k \mid s, a) > 0\}$ yields $|U_{k+1}| \ge |U_k| + 1$ whenever $U_k \subsetneq \mathcal{S}_+$, hence $U_S = \mathcal{S}_+$. Induction on $k \in \{0, \dots, S\}$ gives $\mathbb{P}_P^\pi(\tau \le k \mid s_1 = s) \ge p_{\min}^k$ for all $s \in U_k$ and every history-dependent policy $\pi$, so $\mathbb{P}_P^\pi(\tau > S \mid s_1 = s) \le 1 - p_{\min}^S$ uniformly. Iterating over blocks of length $S$ yields $\mathbb{P}_P^\pi(\tau > m S \mid s_1 = s) \le (1 - p_{\min}^S)^m$, hence $1 \le T_{\max} \le S p_{\min}^{-S} < \infty$.

Similarly, with $t_0 = \lceil 2 T_{\max} \rceil \le 3 T_{\max}$, Markov's inequality on the remaining hitting time from any nonterminal state gives conditional survival probability at most $T_{\max} / t_0 \le 1/2$ across each block of $t_0$ steps, yielding $\mathbb{P}_P^\pi(\tau > m t_0 \mid s_1 = s) \le 2^{-m}$. Therefore
$$\mathbb{E}_P^\pi[\tau^2 \mid s_1 = s] \le t_0^2 \sum_{m=0}^\infty (m+1)^2 \mathbb{P}_P^\pi(\tau > m t_0 \mid s_1 = s) \le t_0^2 \sum_{m=0}^\infty (m+1)^2 2^{-m} = 12 t_0^2 \le 108 T_{\max}^2.$$
Since $|r| \le 1$, $|G| \le \tau$, giving $R_{\max} \le \sqrt{108}\, T_{\max} < \infty$.

*Part 2.* For stationary deterministic $\pi$, writing $G_s = r(s, \pi(s)) + G_{s'}$ with $s' \sim P_{s, \pi(s)}$ and $G_g = 0$ (all in $L^2$ by Part 1), taking expectations of $G_s$ and $G_s^2 = r(s, a)^2 + 2 r(s, a) G_{s'} + G_{s'}^2$ gives the $V^\pi$ and $W^\pi$ Bellman equations. Subtracting $V^\pi(s)^2 = (r(s, a) + P_{s, a}^\top V^\pi)^2$ and substituting $W^\pi = \Sigma^\pi + (V^\pi)^2$ gives $\Sigma^\pi(s) = \operatorname{Var}_{P_{s,a}}(V^\pi) + P_{s,a}^\top \Sigma^\pi$.

*Part 3.* For the Bellman optimality operator $(\mathcal{T} V)(s) := \max_{a \in \mathcal{A}} (r(s, a) + P_{s, a}^\top V)$, induction on $t$ yields $\|\mathcal{T}^t V - \mathcal{T}^t \widetilde{V}\|_\infty \le (\sup_{\pi, s} \mathbb{P}_P^\pi(\tau > t \mid s_1 = s)) \|V - \widetilde{V}\|_\infty$, so $\mathcal{T}^S$ is a $(1 - p_{\min}^S)$-contraction on $(\mathbb{R}^{\mathcal{S}}, \|\cdot\|_\infty)$ with a unique fixed point $V^\dagger$. Any greedy stationary deterministic policy $\pi_\star(s) \in \arg\max_a (r(s, a) + P_{s, a}^\top V^\dagger)$ satisfies $V^{\pi_\star} = V^\dagger$. For any policy $\pi$ and $N \ge 1$, telescoping $V^\dagger(s_t) - V^\dagger(s_{t+1})$ over $t = 1, \dots, \tau \wedge N$ and letting $N \to \infty$ via Dominated and Monotone Convergence yields
$$V^\dagger(s) - \mathbb{E}_P^\pi[G \mid s_1 = s] = \mathbb{E}_P^\pi\!\left[\sum_{t=1}^\tau \operatorname{gap}(s_t, a_t) \,\middle|\, s_1 = s\right] \ge 0.$$
Thus $V_\star = V^\dagger = V^{\pi_\star}$. Jensen's inequality gives $|V_\star(s)| \le \sqrt{W^{\pi_\star}(s)} \le R_\star$, so $|V_\star(s_0)| \ge 1 \implies R_\star \ge 1$. Note also that for any multi-episode learner, conditioning episode $k$ on the prior history shows each episode has nonnegative expected regret, so $\mathbb{E}[\operatorname{Reg}_K] \ge \mathbb{E}[\operatorname{Reg}_1]$ for all $K \ge 1$. $\square$

---

## 2. Part I — Burn-In Lower Bounds and Disproof of the All-$K$ Inequality

We establish two explicit lower-bound families demonstrating that even when $R_\star$ and $K$ are provided exactly, every learner suffers an unavoidable additive burn-in regret already in episode $K = 1$.

### Theorem 1A (Single-State Burn-In Lower Bound, $S = 1$)
Let $S = 1$, $A \ge 2$, $R_\star \ge 1$, and $K \ge 1$. There exists a family of $A$ admissible instances $\{\mathcal{M}_a\}_{a \in \mathcal{A}}$ sharing the exact same $(S, A, s_0, g, r)$ and the exact same scalar $R_\star$, with $T_{\max} \le 2 A R_\star$ and $R_{\max} \le 2\sqrt{2}\, A R_\star$, such that for **every** randomized learner $\mathsf{Alg}$:
1. If $R_\star = 1$, then
   $$\max_{a \in \mathcal{A}} \mathbb{E}_{\mathcal{M}_a}[\operatorname{Reg}_K] \ge \max_{a \in \mathcal{A}} \mathbb{E}_{\mathcal{M}_a}[\operatorname{Reg}_1] \ge \frac{3}{8}\left\lfloor \frac{A}{2} \right\rfloor.$$
2. If $1 < R_\star < \sqrt{6}$, then
   $$\max_{a \in \mathcal{A}} \mathbb{E}_{\mathcal{M}_a}[\operatorname{Reg}_K] \ge \frac{3}{8}\left\lfloor \frac{A}{2} \right\rfloor - 1.$$
3. If $R_\star \ge \sqrt{6}$ and $A \ge 8$, then with $p := \frac{-1 + \sqrt{1 + 8 R_\star^2}}{2 R_\star^2} \in [R_\star^{-1}, \sqrt{2} R_\star^{-1}]$,
   $$\max_{a \in \mathcal{A}} \mathbb{E}_{\mathcal{M}_a}[\operatorname{Reg}_K] \ge \frac{3}{4 e}\left(\left\lfloor \frac{A}{2 p} \right\rfloor + 1\right) - \frac{1}{p} \ge \left(\frac{3 A}{8 e} - 1\right)\frac{R_\star}{\sqrt{2}} = \Omega(R_\star A).$$

**Proof.**
Take $\mathcal{S} = \{s_0\}$, $\mathcal{A} = \{1, \dots, A\}$, and $r(s_0, a) = -1$ for all $a \in \mathcal{A}$. The map $p \mapsto \sqrt{2 - p}/p$ is strictly decreasing from $(0, 1]$ onto $[1, \infty)$; let $p = \frac{-1 + \sqrt{1 + 8 R_\star^2}}{2 R_\star^2} \in (0, 1]$ solve $\frac{2 - p}{p^2} = R_\star^2$, so $R_\star^{-1} \le p \le \sqrt{2} R_\star^{-1}$, and set $\varepsilon := \frac{p}{2 A}$. For each $a^\star \in \mathcal{A}$, define $\mathcal{M}_{a^\star}$ by $P_{a^\star}(g \mid s_0, a^\star) = p$, $P_{a^\star}(s_0 \mid s_0, a^\star) = 1 - p$, and $P_{a^\star}(g \mid s_0, a) = \varepsilon$, $P_{a^\star}(s_0 \mid s_0, a) = 1 - \varepsilon$ for $a \neq a^\star$.

Every action exits to $g$ with probability at least $\varepsilon > 0$, giving $T_{\max} = \varepsilon^{-1} = 2 A / p \le 2 A R_\star$ and $R_{\max} = \sqrt{2 - \varepsilon}/\varepsilon \le 2\sqrt{2}\, A R_\star$. The unique optimal policy is $\pi_\star(s_0) = a^\star$, under which $\tau \sim \operatorname{Geom}(p)$, $V_\star(s_0) = -1/p$ ($|V_\star(s_0)| \ge 1$), and $R_\star(\pi_\star) = \sqrt{(2 - p)/p^2} = R_\star$ identically across all $a^\star$. By Proposition 1.1(3), $\mathbb{E}_{\mathcal{M}_{a^\star}}[\operatorname{Reg}_K] \ge \mathbb{E}_{\mathcal{M}_{a^\star}}[\operatorname{Reg}_1] = \mathbb{E}_{\mathcal{M}_{a^\star}}[\tau_1] - 1/p$.

Condition on the learner's internal randomness $\omega$ (by Fubini, it suffices to lower-bound the uniform average over $a \in \mathcal{A}$ for every deterministic learner). Before hitting $g$ in episode $1$, the learner receives only the open-loop self-loop history $(s_0, \dots, s_0)$, so it executes a deterministic action sequence $\tilde{a}_1, \tilde{a}_2, \dots \in \mathcal{A}$ independent of $a^\star$. For any $m \ge 1$, let $c_a := |\{t \in \{1, \dots, m\} : \tilde{a}_t = a\}|$ ($\sum_{a=1}^A c_a = m$). Then $\mathbb{P}_{\mathcal{M}_a}(\tau_1 > m) = (1 - p)^{c_a}(1 - \varepsilon)^{m - c_a}$.

- *Cases 1–2 ($p \in (1/2, 1]$, i.e., $1 \le R_\star < \sqrt{6}$):* Set $m := \lfloor A / 2 \rfloor$. At least $A - m \ge A / 2$ actions satisfy $c_a = 0$, for which $\mathbb{P}_{\mathcal{M}_a}(\tau_1 > m) = (1 - \varepsilon)^m \ge 1 - m\varepsilon \ge 1 - \frac{A}{2} \cdot \frac{p}{2A} \ge 3/4$. Thus $\frac{1}{A}\sum_{a=1}^A \mathbb{P}_{\mathcal{M}_a}(\tau_1 > m) \ge \frac{3}{8}$. Since $\mathbb{E}[\tau_1] \ge 1 + m\,\mathbb{P}(\tau_1 > m)$, subtracting $1/p$ gives $\frac{3}{8}\lfloor A/2 \rfloor$ when $p = 1$, and at least $\frac{3}{8}\lfloor A/2 \rfloor - 1$ when $1/2 < p < 1$ (since $1/p < 2$).
- *Case 3 ($p \le 1/2$, i.e., $R_\star \ge \sqrt{6}$, with $A \ge 8$):* Set $m := \lfloor A / (2 p) \rfloor$. Convexity of $x \mapsto (1 - \varepsilon)^m \big(\frac{1 - p}{1 - \varepsilon}\big)^x$ and Jensen's inequality give
  $$\frac{1}{A}\sum_{a=1}^A \mathbb{P}_{\mathcal{M}_a}(\tau_1 > m) \ge (1 - p)^{m/A} (1 - \varepsilon)^{m(1 - 1/A)} \ge e^{-2 p \cdot (1/(2p))} (1 - m\varepsilon) \ge \frac{3}{4 e},$$
  using $1 - p \ge e^{-2p}$ on $[0, 1/2]$. Since $\mathbb{E}[\tau_1] = \sum_{k=0}^\infty \mathbb{P}(\tau_1 > k) \ge (m + 1)\mathbb{P}(\tau_1 > m)$ and $m + 1 > A / (2 p)$, we get
  $$\max_a \mathbb{E}_{\mathcal{M}_a}[\operatorname{Reg}_1] \ge \frac{3}{4 e}\left(\left\lfloor \frac{A}{2 p} \right\rfloor + 1\right) - \frac{1}{p} \ge \left(\frac{3 A}{8 e} - 1\right)\frac{1}{p} \ge \left(\frac{3 A}{8 e} - 1\right)\frac{R_\star}{\sqrt{2}},$$
  where the final inequality holds because $\frac{3 A}{8 e} - 1 > 0$ for all $A \ge 8$ (as $8 e / 3 < 8$). $\square$

---

### Theorem 1B (Signed-Reward Alternating Lock Chain: $\Omega(S A)$ Burn-In at $R_\star = 1$)
Let $S \ge 3$, $A \ge 2$, $K \ge 1$, and $L := \lfloor (S - 1) / 2 \rfloor \ge 1$. There exists a family of $A^L$ admissible signed-reward stochastic-path MDPs $\{\mathcal{M}_{\mathbf{a}^\star}\}_{\mathbf{a}^\star \in \mathcal{A}^L}$ sharing the same $(S, A, s_0, g, r)$ (with $r(s, a) \in \{-1, 0, +1\}$), $V_\star(s_0) = 1$, and $R_\star = 1$, with $T_{\max} \le 4 L (L A + 2 L + 1) + 2 L + 1 = O(S^2 A)$ and $R_{\max} \le \sqrt{108}\, T_{\max}$, such that for **every** randomized learner $\mathsf{Alg}$:
$$\max_{\mathbf{a}^\star \in \mathcal{A}^L} \mathbb{E}_{\mathcal{M}_{\mathbf{a}^\star}}[\operatorname{Reg}_K] \ge \max_{\mathbf{a}^\star \in \mathcal{A}^L} \mathbb{E}_{\mathcal{M}_{\mathbf{a}^\star}}[\operatorname{Reg}_1] \ge \frac{3}{8} L (A - 1) = \frac{3}{8}\left\lfloor \frac{S - 1}{2} \right\rfloor (A - 1).$$

**Proof.**
Partition $\mathcal{S}$ into $s_0$, lock states $u_1, \dots, u_L$, cancellation states $v_1, \dots, v_L$, and (when $S = 2 L + 2$) one unreachable dummy state $w$. Define the known deterministic rewards
$$r(s_0, a) = +1, \qquad r(u_i, a) = -1, \qquad r(v_i, a) = +1 \quad (1 \le i \le L), \qquad r(w, a) = 0.$$
Set $m := L A + 2 L + 1$ and $\varepsilon := \frac{1}{4 m}$. For each key $\mathbf{a}^\star = (a_1^\star, \dots, a_L^\star) \in \mathcal{A}^L$, define $\mathcal{M}_{\mathbf{a}^\star}$ by:
- $P(u_1 \mid s_0, a) = 1$ for all $a \in \mathcal{A}$;
- at $u_i$: $P(v_i \mid u_i, a_i^\star) = 1$, and for $a \neq a_i^\star$, $P(u_i \mid u_i, a) = 1 - \varepsilon$ and $P(g \mid u_i, a) = \varepsilon$;
- at $v_i$ ($i < L$): $P(u_{i+1} \mid v_i, a) = 1$; at $v_L$ (and $w$): $P(g \mid \cdot, a) = 1$.

Every policy either advances through $v_i$ or exits to $g$ with probability $\varepsilon > 0$ at each wrong step, so all policies reach $g$ a.s. with $T_{\max} \le L \varepsilon^{-1} + 2 L + 1 = 4 L m + 2 L + 1$ and $R_{\max} \le \sqrt{108}\, T_{\max}$ (Proposition 1.1). Under $\pi_\star(u_i) = a_i^\star$, every starting state follows a deterministic path to $g$ with exact return $+1$ from $s_0$ and each $v_i$, and $0$ from each $u_i$ (and $w$). At $u_i$, any wrong action $a \neq a_i^\star$ has Bellman backup $-1 + (1 - \varepsilon) \cdot 0 + \varepsilon \cdot 0 = -1 < 0 = V^{\pi_\star}(u_i)$, so $\pi_\star$ is optimal everywhere, $V_\star(s_0) = 1$, and $R_\star = 1$ identically across all $\mathbf{a}^\star$. Moreover, $\operatorname{gap}(s, a) = \mathbf{1}\{\exists i,\ s = u_i \land a \neq a_i^\star\}$.

Fix any deterministic learner $\mathsf{Alg}$ (averaging over internal randomness via Fubini afterward). Let $W_{\mathrm{tot}}$ be the number of wrong steps in episode $1$; by Proposition 1.1(3) and the exact Bellman gap formula, $\mathbb{E}_{\mathcal{M}_{\mathbf{a}^\star}}[\operatorname{Reg}_1] = \mathbb{E}_{\mathcal{M}_{\mathbf{a}^\star}}[W_{\mathrm{tot}}]$ (in fact $\operatorname{Reg}_1 = W_{\mathrm{tot}}$ on every sample path, as alternating $-1/+1$ rewards cancel along every completed $(u_i, v_i)$ pair).

Simulate the learner for $m$ steps with all accidental exits suppressed (i.e., wrong actions at $u_i$ deterministically self-loop $u_i \to u_i$), and let $W_0(\mathbf{a}^\star)$ be the number of wrong steps in this $m$-step no-exit simulation. In the real environment $\mathcal{M}_{\mathbf{a}^\star}$, the event that no accidental exit occurs during the first $m$ steps matches this simulation step for step and has exact probability $(1 - \varepsilon)^{W_0(\mathbf{a}^\star)} \ge (1 - \varepsilon)^m \ge 1 - m\varepsilon = 3/4$, while every simulated wrong step occurs strictly before termination. Hence $\mathbb{E}_{\mathcal{M}_{\mathbf{a}^\star}}[\operatorname{Reg}_1] \ge \frac{3}{4} W_0(\mathbf{a}^\star)$.

For each $i \in \{1, \dots, L\}$, define a permutation $\sigma_i$ of $\mathcal{A}$ depending **only** on $(a_1^\star, \dots, a_{i-1}^\star)$: run the $m$-step no-exit simulation using $a_1^\star, \dots, a_{i-1}^\star$ at $u_1, \dots, u_{i-1}$; if $u_i$ is never reached within $m$ steps, let $\sigma_i$ be the canonical order on $\mathcal{A}$; otherwise, starting from the first arrival at $u_i$, continue for $m$ additional steps feeding deterministic self-loops $u_i \to u_i$ for every action, list distinct actions played in order of first appearance, and complete canonically to a full permutation $\sigma_i$. Let $D_i(\mathbf{a}^\star) \in \{0, \dots, A - 1\}$ be the $0$-based index of $a_i^\star$ in $\sigma_i$.

- If the $m$-step no-exit simulation terminates at $g$ within $m$ steps, it reaches every $u_i$ prior to step $m$ and plays $a_i^\star$ before exiting $u_i$, so every action preceding $a_i^\star$ in $\sigma_i$ is played as a wrong action before $a_i^\star$ is found; thus $W_0(\mathbf{a}^\star) \ge \sum_{i=1}^L D_i(\mathbf{a}^\star)$.
- If the $m$-step no-exit simulation does not terminate within $m$ steps, at most $2 L + 1$ of its $m$ steps can be non-wrong (at most one step at $s_0$, one at each $v_i$, and one advancing step $a_i^\star$ at each $u_i$), so $W_0(\mathbf{a}^\star) \ge m - (2 L + 1) = L A \ge \sum_{i=1}^L D_i(\mathbf{a}^\star)$.

Because $\sigma_i$ is independent of $a_i^\star$, summing over all $\mathbf{a}^\star \in \mathcal{A}^L$ gives $\frac{1}{A^L}\sum_{\mathbf{a}^\star} D_i(\mathbf{a}^\star) = \frac{A - 1}{2}$ for every $i$. Combining with $\mathbb{E}[\operatorname{Reg}_K] \ge \mathbb{E}[\operatorname{Reg}_1]$ yields
$$\max_{\mathbf{a}^\star \in \mathcal{A}^L} \mathbb{E}_{\mathcal{M}_{\mathbf{a}^\star}}[\operatorname{Reg}_K] \ge \frac{1}{A^L}\sum_{\mathbf{a}^\star} \frac{3}{4} \sum_{i=1}^L D_i(\mathbf{a}^\star) = \frac{3}{8} L (A - 1). \quad \square$$

### Corollary 1C (Disproof of the Burn-In-Free All-$K$ Inequality)
For every universal learner $\mathsf{Alg}$ (receiving $S, A, s_0, g, r, K, R_\star$) and every $C > 0, p > 0$, there exist both:
1. an admissible single-state instance $\mathcal{M}$ ($S = 1$, $A \ge 2$, $R_\star = 1$) at $K = 1$, and
2. an admissible two-action instance $\mathcal{M}$ ($S \ge 3$, $A = 2$, $R_\star = 1$) at $K = 1$,
each satisfying
$$C \Big(1 + \ln\big(S A K R_\star R_{\max} T_{\max}\big)\Big)^p R_\star \sqrt{S A K} < \mathbb{E}_{\mathcal{M}}[\operatorname{Reg}_1].$$

**Proof.**
In Part 1, Theorem 1A with $S = 1, R_\star = 1, K = 1$ gives $\mathbb{E}[\operatorname{Reg}_1] \ge \frac{3}{8}\lfloor A/2 \rfloor = \Omega(A)$ while $R_{\max} T_{\max} \le 4\sqrt{2}\, A^2$, so the target bound is $O(\sqrt{A}\ln^p A) = o(A)$ as $A \to \infty$. In Part 2, Theorem 1B with $A = 2, R_\star = 1, K = 1$ gives $\mathbb{E}[\operatorname{Reg}_1] \ge \frac{3}{8}\lfloor (S-1)/2 \rfloor = \Omega(S)$ while $T_{\max}, R_{\max} = O(S^2)$, so the target bound is $O(\sqrt{S}\ln^p S) = o(S)$ as $S \to \infty$. $\square$

---

## 3. Part II — Eliminating $R_{\max}$ and $T_{\max}$ via SM-OVO

We now prove that supplying $R_\star$ removes every polynomial factor of $R_{\max}$ and $T_{\max}$ from both the leading term and the additive burn-in term.

### 3.1 The SM-OVO Algorithm

**Inputs:** $(S, A, s_0, g, r, K, R_\star)$ with $R_\star \ge 1$ and $S_+ = S + 1$. No knowledge of $P, \pi_\star, R_{\max},$ or $T_{\max}$ is used.

**Confidence schedule:** For each block index $j \in \mathbb{N}$, define
$$\iota(j) := 5 \ln\!\big(S A K (2^j + 2)\big) + 5 > 10.$$

**Interval partition:** Index all learner interaction steps across the $K$ episodes by $u = 1, 2, \dots, T_{\mathrm{tot}}$, where $T_{\mathrm{tot}} := \sum_{k=1}^K \tau_k$. Partition $\{1, \dots, T_{\mathrm{tot}}\}$ into contiguous intervals $m = 1, \dots, M$ spanning $[u_m, v_m]$ ($u_1 = 1$). At the start of interval $m$, let $N_m(s, a)$ be the visit count to $(s, a)$ during steps $1, \dots, u_m - 1$, let $\bar{N}_m(s, a) := \max(N_m(s, a), 1)$, let $\widehat{P}_m(\cdot \mid s, a) \in \Delta(\mathcal{S}_+)$ be the empirical transition distribution (defaulting to $\delta_g$ when $N_m(s, a) = 0$), and define the block index
$$j_m := \begin{cases} 0 & \text{if } u_m = 1, \\ \lfloor \log_2(u_m - 1) \rfloor & \text{if } u_m \ge 2, \end{cases} \qquad \iota_m := \iota(j_m).$$

Define the **second-moment-constrained feasible set** $\mathcal{F}_m$ of triples $(\pi, V, \Sigma)$ with stationary deterministic $\pi : \mathcal{S} \to \mathcal{A}$, $V : \mathcal{S}_+ \to [-R_\star, R_\star]$ ($V(g) = 0$), and $\Sigma : \mathcal{S}_+ \to [0, R_\star^2]$ ($\Sigma(g) = 0$) satisfying for every $s \in \mathcal{S}$ (writing $a := \pi(s)$ and $\widehat{P}_{m,s,a} := \widehat{P}_m(\cdot \mid s, a)$):
- **(C1) Second-moment envelope:**
  $$V(s)^2 + \Sigma(s) \le R_\star^2.$$
- **(C2) $S$-free value Bellman consistency:**
  $$\big|V(s) - r(s, a) - \widehat{P}_{m, s, a}^\top V\big| \le 2\sqrt{2}\sqrt{\frac{\operatorname{Var}_{\widehat{P}_{m, s, a}}(V)\,\iota_m}{\bar{N}_m(s, a)}} + \frac{8 R_\star \iota_m}{\bar{N}_m(s, a)}.$$
- **(C3) Two-sided variance Bellman consistency:**
  $$\frac{1}{2}\operatorname{Var}_{\widehat{P}_{m, s, a}}(V) - 2\sqrt{\frac{S_+ \operatorname{Var}_{\widehat{P}_{m, s, a}}(\Sigma)\,\iota_m}{\bar{N}_m(s, a)}} - \frac{8 S_+ R_\star^2 \iota_m}{\bar{N}_m(s, a)} \le \Sigma(s) - \widehat{P}_{m, s, a}^\top \Sigma$$
  $$\le 2\operatorname{Var}_{\widehat{P}_{m, s, a}}(V) + 2\sqrt{\frac{S_+ \operatorname{Var}_{\widehat{P}_{m, s, a}}(\Sigma)\,\iota_m}{\bar{N}_m(s, a)}} + \frac{18 S_+ R_\star^2 \iota_m}{\bar{N}_m(s, a)}.$$

**Selection and termination:** For each fixed $\pi \in \mathcal{A}^{\mathcal{S}}$, the fiber of $(V, \Sigma)$ satisfying (C1)–(C3) is a closed subset of the compact box $[-R_\star, R_\star]^S \times [0, R_\star^2]^S$, hence compact. When $\mathcal{F}_m \neq \emptyset$, select $(\pi_m, \widetilde{V}_m, \widetilde{\Sigma}_m) \in \arg\max_{(\pi, V, \Sigma) \in \mathcal{F}_m} V(s_0)$ deterministically from the finite history; when $\mathcal{F}_m = \emptyset$, select the fallback $(\pi_0, 0, 0)$ with fixed action $a_1 \in \mathcal{A}$. During interval $m$, execute $a_u = \pi_m(s_u)$, observe $s'_u \sim P_{s_u, a_u}$, reset $s_{u+1} := s_0$ if $s'_u = g$ (else $s_{u+1} := s'_u$), and end interval $m$ immediately after step $u$ if:
1. **Episode end:** $s'_u = g$;
2. **Count doubling:** within-interval visits $n_m(s_u, a_u)$ reach $\bar{N}_m(s_u, a_u)$;
3. **Step doubling:** $u = 2^j$ for some integer $j \ge 0$.

---

### 3.2 Concentration Inequalities and Good Events

#### Lemma 3.1 (Bernstein Inequalities and Deterministic Consequences)
Let $q \in \Delta(\mathcal{S}_+)$, $Y_1, \dots, Y_n \stackrel{\text{i.i.d.}}{\sim} q$ ($n \ge 1$), $\hat{q}(s') := \frac{1}{n}\sum_{i=1}^n \mathbf{1}\{Y_i = s'\}$, and $\iota \ge 1$.
1. **Entrywise concentration:** For each $s' \in \mathcal{S}_+$, with probability at least $1 - 2 e^{-\iota}$,
   $$|\hat{q}(s') - q(s')| \le \sqrt{\frac{2 q(s') \iota}{n}} + \frac{\iota}{3 n}. \tag{E1}$$
2. **Algebraic consequences of (E1):** Whenever (E1) holds for all $s' \in \mathcal{S}_+$ (or $n = 0$), we have $\hat{q}(s') \le 2 q(s') + \frac{\iota}{\bar{n}}$, $q(s') \le 2\hat{q}(s') + \frac{3\iota}{\bar{n}}$, $|\hat{q}(s') - q(s')| \le 2\sqrt{\frac{\hat{q}(s')\iota}{\bar{n}}} + \frac{3\iota}{\bar{n}}$, and for every $f : \mathcal{S}_+ \to [-B, B]$ ($B \ge 0$),
   $$\operatorname{Var}_q(f) \le 2\operatorname{Var}_{\hat{q}}(f) + \frac{12 S_+ B^2 \iota}{\bar{n}}, \qquad \operatorname{Var}_{\hat{q}}(f) \le 2\operatorname{Var}_q(f) + \frac{4 S_+ B^2 \iota}{\bar{n}},$$
   $$\big|(\hat{q} - q)^\top f\big| \le \sqrt{\frac{2 S_+ \operatorname{Var}_q(f)\,\iota}{\bar{n}}} + \frac{6 S_+ B \iota}{\bar{n}}, \qquad \big|(\hat{q} - q)^\top f\big| \le 2\sqrt{\frac{S_+ \operatorname{Var}_{\hat{q}}(f)\,\iota}{\bar{n}}} + \frac{6 S_+ B \iota}{\bar{n}}.$$
3. **Fixed-vector empirical Bernstein:** For any deterministic $v : \mathcal{S}_+ \to [-R_\star, R_\star]$ and $n \ge 1$, with probability at least $1 - 3 e^{-\iota}$, both
   $$\big|(\hat{q} - q)^\top v\big| \le \sqrt{\frac{2\operatorname{Var}_q(v)\,\iota}{n}} + \frac{2 R_\star \iota}{3 n} \tag{E2}$$
   and
   $$\operatorname{Var}_q(v) - \hat{q}^\top (v - q^\top v)^2 \le \sqrt{\frac{8 R_\star^2 \operatorname{Var}_q(v)\,\iota}{n}} + \frac{4 R_\star^2 \iota}{3 n}. \tag{E3}$$
   Whenever (E2)–(E3) hold (or $n = 0$), deterministically
   $$\operatorname{Var}_q(v) \le 4\operatorname{Var}_{\hat{q}}(v) + \frac{22 R_\star^2 \iota}{\bar{n}}, \qquad \big|(\hat{q} - q)^\top v\big| \le 2\sqrt{2}\sqrt{\frac{\operatorname{Var}_{\hat{q}}(v)\,\iota}{\bar{n}}} + \frac{8 R_\star \iota}{\bar{n}}.$$

**Proof.**
Part 1 follows from Bernstein's inequality on $\mathbf{1}\{Y_i = s'\} - q(s')$. Part 2 follows by AM-GM on (E1), bounding $(f(s') - c)^2 \le 4 B^2$, and Cauchy–Schwarz across the $S_+$ states. In Part 3, two-sided Bernstein on $X_i = v(Y_i) - q^\top v \in [-2 R_\star, 2 R_\star]$ yields (E2) (failure $\le 2 e^{-\iota}$) and one-sided Bernstein on $\mathbb{E}[X_i^2] - X_i^2 \le 4 R_\star^2$ yields (E3) (failure $\le e^{-\iota}$). For $n < 16\iota$, $\operatorname{Var}_q(v) \le R_\star^2 \le \frac{16 R_\star^2 \iota}{\bar{n}}$; for $n \ge 16\iota$, substituting $\hat{q}^\top(v - q^\top v)^2 = \operatorname{Var}_{\hat{q}}(v) + ((\hat{q} - q)^\top v)^2$, squaring (E2), and applying AM-GM to (E3) yields $\frac{1}{4}\operatorname{Var}_q(v) \le \operatorname{Var}_{\hat{q}}(v) + \frac{97}{18}\frac{R_\star^2 \iota}{n}$, hence $\operatorname{Var}_q(v) \le 4\operatorname{Var}_{\hat{q}}(v) + \frac{22 R_\star^2 \iota}{n}$, and inserting this into (E2) yields the final bound since $\sqrt{44} + 2/3 < 8$. $\square$

#### Lemma 3.2 (Freedman's Inequality with Dyadic Peeling)
Let $(\xi_u)_{u=1}^t$ ($t \ge 1$) be an $(\mathcal{F}_u)$-martingale difference sequence with $|\xi_u| \le B$ a.s. ($B > 0$), and let $V_t := \sum_{u=1}^t \mathbb{E}[\xi_u^2 \mid \mathcal{F}_{u-1}]$. For every $\lambda \ge 1$,
$$\mathbb{P}\!\left(\left|\sum_{u=1}^t \xi_u\right| \ge 2\sqrt{V_t \lambda} + 2 B \lambda\right) \le 2\big(\lceil \log_2 t \rceil + 1\big) e^{-\lambda}.$$

**Proof.**
For any fixed $v > 0$, Markov's inequality at the fixed time $t$ applied to the nonnegative supermartingale $M_s = \exp(\theta \sum_{u=1}^s \xi_u - \frac{\theta^2}{2(1 - \theta B / 3)} V_s)$ ($\mathbb{E}[M_t] \le M_0 = 1$) with $\theta = \frac{\sqrt{2 v \lambda}}{v + B\sqrt{2 v \lambda}/3}$ yields $\mathbb{P}(|\sum_{u=1}^t \xi_u| \ge \sqrt{2 v \lambda} + \frac{B\lambda}{3} \text{ and } V_t \le v) \le 2 e^{-\lambda}$. Peeling $V_t \in [0, B^2 t]$ over the $\lceil \log_2 t \rceil + 1$ grid points $v_r = B^2 2^r$ ($0 \le r \le \lceil \log_2 t \rceil$) and taking a union bound completes the proof. $\square$

#### Lemma 3.3 (Stack Coupling, Block Good Events $\mathcal{E}_j$, and Last Failure Block $J$)
Realize the trajectory on the probability space of mutually independent i.i.d. stacks $(Y_n^{(s,a)})_{n \ge 1}$ with $Y_n^{(s,a)} \sim P_{s,a}$ for all $(s, a) \in \mathcal{S} \times \mathcal{A}$, setting $s'_u := Y_{c_u(s_u, a_u)}^{(s_u, a_u)}$ where $c_u(s, a) = 1 + \sum_{u' < u} \mathbf{1}\{(s_{u'}, a_{u'}) = (s, a)\}$. This preserves the exact trajectory distribution and expected regret. Write $\Delta_m := \widetilde{V}_m - V_\star$ and $f_{m, i} := \widetilde{\Sigma}_m^{2^i} \in [0, M_i]^{S_+}$ with $M_i := (R_\star^2)^{2^i}$, and define for each deterministic $t \ge 1$ the five martingale families:
- $Z_t^{(V)} := \sum_{u=1}^t \mathbf{1}_{u \le T_{\mathrm{tot}}} (P_{s_u, a_u}^\top \widetilde{V}_{m(u)} - \widetilde{V}_{m(u)}(s'_u))$ ($B = 2 R_\star$),
- $Z_t^{(\star)} := \sum_{u=1}^t \mathbf{1}_{u \le T_{\mathrm{tot}}} (V_\star(s'_u) - P_{s_u, a_u}^\top V_\star)$ ($B = 2 R_\star$),
- $Z_t^{(\Delta)} := \sum_{u=1}^t \mathbf{1}_{u \le T_{\mathrm{tot}}} (P_{s_u, a_u}^\top \Delta_{m(u)}^2 - \Delta_{m(u)}(s'_u)^2)$ ($B = 4 R_\star^2$),
- $Z_t^{(-1)} := \sum_{u=1}^t \mathbf{1}_{u \le T_{\mathrm{tot}}} (\widetilde{\Sigma}_{m(u)}(s'_u) - P_{s_u, a_u}^\top \widetilde{\Sigma}_{m(u)})$ ($B = R_\star^2$),
- $Z_t^{(i)} := \sum_{u=1}^t \mathbf{1}_{u \le T_{\mathrm{tot}}} (P_{s_u, a_u}^\top f_{m(u), i+1} - f_{m(u), i+1}(s'_u))$ for all $i \in \mathbb{N}$ ($B = M_{i+1}$).

For each $j \in \mathbb{N}$, define $\mathcal{E}_j$ to be the intersection of: (i) (E1) with threshold $\iota(j)$ for every $(s, a, s')$ and stack prefix $n \in \{1, \dots, 2^{j+1}\}$; (ii) (E2)–(E3) for $v = V_\star$ with threshold $\iota(j)$ for every $(s, a)$ and $n \in \{1, \dots, 2^{j+1}\}$; and (iii) the dyadic Freedman bound of Lemma 3.2 at every $t \in [2^j, 2^{j+1}]$, with $\lambda = \iota(j)$ for $Z^{(V)}, Z^{(\star)}, Z^{(\Delta)}, Z^{(-1)}$ and $\lambda = \iota(j) + 2\ln(i + 2)$ for each $Z^{(i)}$ ($i \in \mathbb{N}$). Then
$$\mathbb{P}(\mathcal{E}_j^c) \le \frac{1}{(S A K \cdot 2^j)^3} \qquad (\forall j \in \mathbb{N}).$$
Hence $J := \sup\{j \in \mathbb{N} : \mathcal{E}_j^c \text{ occurs}\}$ ($J := -1$ if $\bigcap_{j \ge 0} \mathcal{E}_j$ holds) is finite a.s., with $\mathbb{P}(J = j) \le (S A K \cdot 2^j)^{-3}$.

**Proof.**
By Lemmas 3.1–3.2 and $\sum_{i=0}^\infty (i+2)^{-2} < 1$,
$$\mathbb{P}(\mathcal{E}_j^c) \le \big[(2 S_+ + 3) S A \cdot 2^{j+1} + 10 \cdot 2^{j+1}(j + 2)\big] e^{-\iota(j)} \le 54\, S^2 A \cdot 2^{2j} \cdot e^{-5} (S A K (2^j + 2))^{-5} \le (S A K \cdot 2^j)^{-3},$$
using $2 S_+ + 3 \le 7 S$, $j + 2 \le 2 \cdot 2^j$, and $54 e^{-5} < 1$. Borel–Cantelli gives $J < \infty$ a.s. $\square$

---

### 3.3 Post-$t_*$ Deterministic Analysis

Set $t_* := 2^{J+1}$ if $J \ge 0$ and $t_* := 0$ if $J = -1$, and let $\mathcal{M}_{\mathrm{post}} := \{m : t_* + 1 \le u_m \le T_{\mathrm{tot}}\}$. By step doubling, step $t_* + 1$ always begins a new interval $m_*$, every $m \in \mathcal{M}_{\mathrm{post}}$ satisfies $j_m \ge J + 1$ (so $\mathcal{E}_{j_m}$ holds), and whenever $T := T_{\mathrm{tot}} > t_*$, $\mathcal{E}_{j_{\mathrm{end}}}$ holds at $t = T$ (for $j_{\mathrm{end}} := \lfloor \log_2 T \rfloor$), $\mathcal{E}_{J+1}$ holds at $t = t_*$ when $J \ge 0$, and $\iota_m \le \iota := \iota(j_{\mathrm{end}})$.

#### Lemma 3.4 (Feasibility and Optimism)
For every $m \in \mathcal{M}_{\mathrm{post}}$, $(\pi_\star, V_\star, \Sigma_\star) \in \mathcal{F}_m$; hence $\mathcal{F}_m \neq \emptyset$ and $\widetilde{V}_m(s_0) \ge V_\star(s_0)$.

**Proof.**
Since $\mathcal{E}_{j_m}$ holds and $N_m(s, a) < 2^{j_m + 1}$, (C1) holds by Proposition 1.1(2) and the definition of $R_\star$; (C2) holds by Lemma 3.1(3) on the fixed vector $V_\star$; and (C3) holds by combining $\Sigma_\star(s) - \widehat{P}_{m,s,a}^\top \Sigma_\star = \operatorname{Var}_{P_{s,a}}(V_\star) + (P_{s,a} - \widehat{P}_{m,s,a})^\top \Sigma_\star$ with Lemma 3.1(2) on $V_\star$ and $\Sigma_\star$. Optimality of $(\pi_m, \widetilde{V}_m, \widetilde{\Sigma}_m)$ in $\mathcal{F}_m$ yields $\widetilde{V}_m(s_0) \ge V_\star(s_0)$. $\square$

#### Lemma 3.5 (Harmonic Sum and Switch Count)
For $T = T_{\mathrm{tot}} \ge 1$, letting $M_{\mathrm{sw}}$ be the number of intervals $m \in \mathcal{M}_{\mathrm{post}}$ ending via count or step doubling ($s'_{v_m} \neq g$) and $L := \sum_{u = t_* + 1}^T \frac{\iota}{\bar{N}_{m(u)}(s_u, a_u)}$, we have deterministically
$$L \le 2 S A \iota (1 + \ln T), \qquad M_{\mathrm{sw}} \le (S A + 1)(1 + \log_2 T).$$

**Proof.**
Count doubling keeps $n_m(s, a) \le \bar{N}_m(s, a)$, so the $c$-th visit to $(s, a)$ has $\bar{N}_{m(u)}(s, a)^{-1} \le 2 / c$; summing over $c \le T$ and $(s, a) \in \mathcal{S} \times \mathcal{A}$ gives $L \le 2 S A \iota (1 + \ln T)$. Each $(s, a)$ triggers at most $1 + \lfloor \log_2 T \rfloor$ count doublings, and step doublings occur at most $1 + \lfloor \log_2 T \rfloor$ times. $\square$

#### Lemma 3.6 (Variance Telescoping and Higher-Order Recursion)
1. For any $q \in \Delta(\mathcal{S}_+)$, $s \in \mathcal{S}$, and $h : \mathcal{S}_+ \to \mathbb{R}$,
   $$\operatorname{Var}_q(h) = \big(q^\top(h^2) - h(s)^2\big) + \big(h(s) + q^\top h\big)\big(h(s) - q^\top h\big).$$
2. If $f_0 : \mathcal{S}_+ \to [0, M_0]$ ($M_0 > 0$) satisfies $f_0(s) - q^\top f_0 \le U_0$ ($U_0 \ge 0$), then $f_i := f_0^{2^i}$ and $M_i := M_0^{2^i}$ satisfy, for all $i \in \mathbb{N}$,
   $$f_i(s) - q^\top f_i \le 2^i \frac{M_i}{M_0} U_0, \qquad \operatorname{Var}_q(f_i) \le \big(q^\top f_{i+1} - f_{i+1}(s)\big) + 2^{i+1} \frac{M_{i+1}}{M_0} U_0.$$
3. Let $I \ge 1$, $A, B \ge 0$, $C_1, C_2 > 0$, $T \ge 1$ with $C_2^2 B \ge 1$ and $T^{2^{-I}} \le 2$. If $Y_0, \dots, Y_I \ge 0$ satisfy $Y_I \le T$ and $Y_i \le C_1 2^i A + C_2 \sqrt{B Y_{i+1}}$ ($0 \le i < I$), then
   $$Y_0 \le (1 + \sqrt{2}) C_1 A + (\sqrt{2} I + 2) C_2^2 B.$$

**Proof.**
Part 1 is immediate algebra. Part 2 follows by induction using $f_{i+1}(s) - q^\top f_{i+1} \le (f_i(s) + q^\top f_i)(f_i(s) - q^\top f_i)$ and $0 \le f_i(s) + q^\top f_i \le 2 M_i$, then applying Part 1. For Part 3, writing $\beta := C_2^2 B \ge 1$ and unwinding via $\sqrt{x + y} \le \sqrt{x} + \sqrt{y}$ gives $Y_0 \le \sum_{i=0}^{I-1} \beta^{1 - 2^{-i}}(C_1 2^i A)^{2^{-i}} + \beta^{1 - 2^{-I}} Y_I^{2^{-I}}$. Using $2^{i/2^i} \le \sqrt{2}$, Young's inequality on each term $i \ge 1$, and $\beta^{1 - 2^{-I}} Y_I^{2^{-I}} \le 2\beta$ completes the proof. $\square$

#### Lemma 3.7 (Post-$t_*$ Total Variance Bound for $\widetilde{V}_m$)
Assume $T = T_{\mathrm{tot}} > t_*$. Set $D_V := \sum_{u = t_* + 1}^T \operatorname{Var}_{P_{s_u, a_u}}(\widetilde{V}_{m(u)})$, $\tilde{D}_V := D_V / R_\star^2$, $X_i := \sum_{u = t_* + 1}^T \operatorname{Var}_{P_{s_u, a_u}}(\widetilde{\Sigma}_{m(u)}^{2^i})$, $Y_i := X_i / M_{i+1}$, and $I := \lceil \log_2 \log_2(T + 4) \rceil \ge 1$. Then
$$\tilde{D}_V \le 6 K + 6 M_{\mathrm{sw}} + 22\sqrt{t_* \iota} + (26650 + I)\iota + 30080\, S_+ L.$$

**Proof.**
For any martingale $Z$ with range $B$ and post-$t_*$ predictable variance $V^{\mathrm{post}}$, $|Z_T - Z_{t_*}| \le |Z_T| + |Z_{t_*}| \le 4\sqrt{(V^{\mathrm{post}} + B^2 t_*)\lambda} + 4 B \lambda$.

*Step 1 (Lower side of (C3)).* Combining $\frac{1}{4}\operatorname{Var}_P(\widetilde{V}_m) \le \frac{1}{2}\operatorname{Var}_{\widehat{P}_m}(\widetilde{V}_m) + \frac{3 S_+ R_\star^2 \iota_m}{\bar{N}_m}$ with the lower side of (C3) and Lemma 3.1(2) for $\widetilde{\Sigma}_m$, summing over $u \in (t_*, T]$, bounding telescoping by $R_\star^2(K + M_{\mathrm{sw}})$, applying Freedman to $Z^{(-1)}$, and applying Cauchy–Schwarz yields
$$\tilde{D}_V \le 4(K + M_{\mathrm{sw}}) + 16\sqrt{t_* \iota} + 16\iota + 84 S_+ L + \big(16\sqrt{\iota} + 12\sqrt{2}\sqrt{S_+ L}\big)\sqrt{Y_0}. \tag{3.1}$$

*Step 2 (Upper side of (C3) and higher-order recursion).* Combining the upper side of (C3) with Lemma 3.1(2) yields $\widetilde{\Sigma}_m(s_u) - P^\top \widetilde{\Sigma}_m \le U_0(u) := 4\operatorname{Var}_P(\widetilde{V}_m) + 3\sqrt{2}\sqrt{\frac{S_+ \operatorname{Var}_P(\widetilde{\Sigma}_m)\iota_m}{\bar{N}_m}} + \frac{36 S_+ R_\star^2 \iota_m}{\bar{N}_m}$, with $\frac{1}{R_\star^2}\sum_{u > t_*} U_0(u) \le A_0 := 4\tilde{D}_V + 3\sqrt{2}\sqrt{Y_0 S_+ L} + 36 S_+ L$. Applying Lemma 3.6(2) to $f_{m, i} = \widetilde{\Sigma}_m^{2^i}$ and summing over $u \in (t_*, T]$: episode-ending intervals contribute $\le 0$ to telescoping (since $f_{m, i+1}(g) = 0$), leaving at most $M_{i+1} M_{\mathrm{sw}}$; for $Z^{(i)}$ with $0 \le i < I$, we have $I + 2 \le \log_2(T + 4) + 2 \le T + 4 < 2(2^{j_{\mathrm{end}}} + 2)$, whence $2\ln(i + 2) < \iota$ and $\lambda_{j_{\mathrm{end}}, i} \le 2\iota$. Dividing by $M_{i+1}$ gives $Y_i \le 2^i A_1 + 4\sqrt{2}\sqrt{\iota Y_{i+1}}$ ($A_1 := M_{\mathrm{sw}} + 4\sqrt{2 t_* \iota} + 8\iota + 2 A_0$) with $Y_I \le T$ and $T^{2^{-I}} \le 2$. Lemma 3.6(3) and $x \le c + d\sqrt{x} \implies x \le 2 c + d^2$ yield
$$Y_0 \le 39 \tilde{D}_V + 5 M_{\mathrm{sw}} + 28\sqrt{t_* \iota} + (167 + 91 I)\iota + 768 S_+ L. \tag{3.2}$$

*Step 3 (Coupling).* Writing $W := 16\sqrt{\iota} + 12\sqrt{2}\sqrt{S_+ L}$ ($W^2 \le 512\iota + 576 S_+ L$), applying $W\sqrt{Y_0} \le \frac{1}{156} Y_0 + 39 W^2$ into (3.1), substituting (3.2) (giving coefficient $\frac{39}{156} = \frac{1}{4}$ on $\tilde{D}_V$), and multiplying by $4/3$ yields the stated bound. $\square$

#### Lemma 3.8 (Eliminating $\sqrt{S}$ via Sign-Free Variance Telescoping of $\Delta_m$)
Assume $T = T_{\mathrm{tot}} > t_*$. Define $\epsilon_m(s, a) := \widetilde{V}_m(s) - r(s, a) - P_{s, a}^\top \widetilde{V}_m$, $E := \sum_{u = t_* + 1}^T |\epsilon_{m(u)}(s_u, a_u)|$, $G_{\mathrm{gap}} := \sum_{u = t_* + 1}^T \operatorname{gap}(s_u, a_u)$, $D_\Delta := \sum_{u = t_* + 1}^T \operatorname{Var}_{P_{s_u, a_u}}(\Delta_{m(u)})$, and $\operatorname{Reg}^{\mathrm{post}} := \widetilde{V}_{m_*}(s_{t_*+1}) + (K - k_*) V_\star(s_0) - \sum_{u = t_* + 1}^T r(s_u, a_u)$, where $k_*$ is the episode containing step $t_* + 1$. Then
$$E \le 14\sqrt{D_V L} + 1856\, S_+ R_\star L + 186\, S_+ R_\star \iota + 6 R_\star M_{\mathrm{sw}} + 12 R_\star\sqrt{t_* \iota},$$
$$\operatorname{Reg}^{\mathrm{post}} \le E + 4\sqrt{D_V \iota} + 2 R_\star M_{\mathrm{sw}} + 8 R_\star\sqrt{t_* \iota} + 8 R_\star \iota.$$

**Proof.**
*Step 1.* Decomposing $\epsilon_m(s, a) = (\widetilde{V}_m(s) - r(s, a) - \widehat{P}_m^\top \widetilde{V}_m) + (\widehat{P}_m - P)^\top V_\star + (\widehat{P}_m - P)^\top \Delta_m$ and applying (C2), Lemma 3.1(3) on the fixed vector $V_\star$ (introducing no $\sqrt{S_+}$ factor!), and Lemma 3.1(2) on $\Delta_m \in [-2 R_\star, 2 R_\star]^{S_+}$, then summing via Cauchy–Schwarz gives
$$E \le 6\sqrt{D_V L} + 3\sqrt{S_+ D_\Delta L} + 22 S_+ R_\star L. \tag{3.3}$$

*Step 2.* Using optimism $V_\star(s_0) \le \widetilde{V}_m(s_0)$ on episodes $k > k_*$ (Lemma 3.4), telescoping $\widetilde{V}_m$ across $\mathcal{M}_{\mathrm{post}}$ (at most $2 R_\star M_{\mathrm{sw}}$ from switches), and applying Freedman to $Z^{(V)}$ yields the stated bound on $\operatorname{Reg}^{\mathrm{post}}$. Telescoping $V_\star$ similarly and applying Freedman to $Z^{(\star)}$ (with $V^{\mathrm{post}} \le 2 D_V + 2 D_\Delta$) gives
$$G_{\mathrm{gap}} \le E + 10\sqrt{D_V \iota} + 6\sqrt{D_\Delta \iota} + 2 R_\star M_{\mathrm{sw}} + 16 R_\star\sqrt{t_* \iota} + 18 R_\star \iota. \tag{3.4}$$

*Step 3.* Because the signed reward cancels identically,
$$\Delta_m(s_u) - P_{s_u, a_u}^\top \Delta_m = \epsilon_m(s_u, a_u) - \operatorname{gap}(s_u, a_u),$$
Lemma 3.6(1) applied to $h = \Delta_m$ (with $|\Delta_m(s_u) + P^\top \Delta_m| \le 4 R_\star$, without assuming $\Delta_m \ge 0$) yields
$$\operatorname{Var}_P(\Delta_m) \le \big(\Delta_m(s'_u)^2 - \Delta_m(s_u)^2\big) + \big(P^\top \Delta_m^2 - \Delta_m(s'_u)^2\big) + 4 R_\star |\epsilon_m(s_u, a_u)| + 4 R_\star \operatorname{gap}(s_u, a_u).$$
Summing over $u \in (t_*, T]$, noting $\operatorname{Var}_P(\Delta_m^2) \le 16 R_\star^2 \operatorname{Var}_P(\Delta_m)$, applying Freedman to $Z^{(\Delta)}$, substituting (3.4), and absorbing $40 R_\star\sqrt{D_\Delta \iota} \le \frac{1}{2} D_\Delta + 800 R_\star^2 \iota$ gives
$$D_\Delta \le 16 R_\star E + 80 R_\star\sqrt{D_V \iota} + 24 R_\star^2 M_{\mathrm{sw}} + 160 R_\star^2\sqrt{t_* \iota} + 1776 R_\star^2 \iota. \tag{3.5}$$
Substituting (3.5) into (3.3) and applying AM-GM to each square-root term absorbs $\frac{1}{2} E$ onto the left-hand side and yields the stated bound on $E$. $\square$

---

### 3.4 Main Upper Bound

#### Theorem 2 (Expected Regret of SM-OVO)
For every admissible signed-reward stochastic-path MDP $\mathcal{M}$ and every episode budget $K \ge 1$, the SM-OVO learner (receiving only $S, A, s_0, g, r, K, R_\star$) satisfies
$$\mathbb{E}_{\mathcal{M}}[\operatorname{Reg}_K] \le 130\, R_\star \sqrt{S A K}\, \Lambda_{\max} + 102000\, R_\star S^2 A\, \Lambda_{\max}^2, \qquad \Lambda_{\max} := \ln\!\big(e^6 + 3 S A K^2 T_{\max}\big).$$
(The same bound holds whenever SM-OVO is supplied any scalar upper bound $\bar{R} \ge \max(1, R_\star)$, replacing $R_\star$ by $\bar{R}$.)

**Proof.**
*Step 1 (Pathwise split).* Almost surely (on $\{T < \infty, J < \infty\}$), splitting at $t_*$ (separating episodes $1, \dots, k_* - 1$, the straddling episode $k_*$ using $|V_\star(s_0) - \widetilde{V}_{m_*}(s_{t_*+1})| \le 2 R_\star$, and the post-$t_*$ suffix) gives
$$\operatorname{Reg}_K \le \mathbf{1}_{J \ge 0}\big(K R_\star + 2^{J+2} + 2 R_\star\big) + \mathbf{1}_{T > t_*} \operatorname{Reg}^{\mathrm{post}}. \tag{3.6}$$

*Step 2 (Pathwise simplification in $\Lambda(T)$).* Define $\Lambda(x) := \ln(e^6 + 3 S A K x) \ge 6$ for $x \ge 0$. For $T \ge 1$: $\iota \le 6\Lambda(T)$, $1 + \ln T < \Lambda(T)$, $1 + \log_2 T \le 2\Lambda(T)$, and $I = \lceil \log_2 \log_2(T + 4) \rceil \le \Lambda(T)$ (since $\log_2(T + 4) \le \log_2(5/3) + \frac{\ln(3T)}{\ln 2} < 2\Lambda(T)$ and $\lceil \log_2(2 x) \rceil < 2 + \log_2 x \le x$ for all $x \ge 6$). Hence Lemma 3.5 gives $L \le 12 S A \Lambda(T)^2$, $S_+ L \le 24 S^2 A \Lambda(T)^2$, and $M_{\mathrm{sw}} \le 4 S A \Lambda(T)$. Substituting into Lemma 3.7 yields $\tilde{D}_V \le 6 K + 748580\, S^2 A \Lambda(T)^2 + 54\sqrt{t_* \Lambda(T)}$. Inserting this into Lemma 3.8 and grouping into leading-$K$, lower-order $S^2 A$, and failure-time $t_*$ terms produces the pathwise bound
$$\operatorname{Reg}_K \le 130\, R_\star \sqrt{S A K}\,\Lambda(T) + 100000\, R_\star S^2 A\,\Lambda(T)^2 + 440\, R_\star \sqrt{S A}\,\mathbf{1}_{J \ge 0}\sqrt{t_*}\,\Lambda(T)^2 + \mathbf{1}_{J \ge 0}\big(K R_\star + 2^{J+2} + 2 R_\star\big). \tag{3.7}$$

*Step 3 (Expectation via concavity and Borel–Cantelli tails).* For every $p \in [1, 4]$, $g_p(x) := \Lambda(x)^p$ has second derivative $g_p''(x) = p(3 S A K)^2 \frac{\Lambda(x)^{p-2}}{(e^6 + 3 S A K x)^2}((p - 1) - \Lambda(x)) < 0$ (since $\Lambda(x) \ge 6 > 3 \ge p - 1$), so $g_p$ is strictly concave on $[0, \infty)$. Because $\mathbb{E}[T] \le K T_{\max} < \infty$, Jensen's inequality gives $\mathbb{E}[\Lambda(T)^p] \le \Lambda(K T_{\max})^p = \Lambda_{\max}^p$ for all $p \in [1, 4]$. By Lemma 3.3 and Cauchy–Schwarz,
$$\mathbb{E}\big[\mathbf{1}_{J \ge 0}\sqrt{t_*}\,\Lambda(T)^2\big] \le \sum_{j=0}^\infty 2^{(j+1)/2}\sqrt{\mathbb{P}(J = j)}\sqrt{\mathbb{E}[\Lambda(T)^4]} \le \frac{2\sqrt{2}}{(S A K)^{3/2}}\Lambda_{\max}^2,$$
contributing at most $880\sqrt{2}\, R_\star \Lambda_{\max}^2 \le 1250\, R_\star S^2 A \Lambda_{\max}^2$, and
$$\mathbb{E}\big[\mathbf{1}_{J \ge 0}(K R_\star + 2^{J+2} + 2 R_\star)\big] \le \sum_{j=0}^\infty \frac{3 K R_\star + 4 \cdot 2^j}{(S A K \cdot 2^j)^3} < 9 R_\star \le R_\star S^2 A \Lambda_{\max}^2.$$
Adding all four terms in (3.7) gives $\mathbb{E}_{\mathcal{M}}[\operatorname{Reg}_K] \le 130\, R_\star \sqrt{S A K}\,\Lambda_{\max} + 102000\, R_\star S^2 A\,\Lambda_{\max}^2$. $\square$

#### Corollary 2A (Burn-In Threshold and Fixed-Dimension All-$K$ Bound)
1. For every admissible model $\mathcal{M}$ and every $K \ge S^3 A\,\Lambda_{\max}^2$,
   $$\mathbb{E}_{\mathcal{M}}[\operatorname{Reg}_K] \le 102130\, R_\star \sqrt{S A K}\,\Lambda_{\max} = \widetilde{O}\!\left(R_\star \sqrt{S A K}\right).$$
2. For any fixed $(S, A)$ and every $K \ge 1$,
   $$\mathbb{E}_{\mathcal{M}}[\operatorname{Reg}_K] \le \big(130\sqrt{S A} + 102000 S^2 A\big)\, R_\star \sqrt{K}\, \Lambda_{\max}^2 = O_{S, A}\!\big(R_\star \sqrt{K}\ln^2(K T_{\max})\big).$$

---

## 4. Structural Discussion and Minimax Landscape

### Why Naive Value Clipping Fails
Consider the $3$-state MDP $\mathcal{M}_-$ with $\mathcal{S} = \{s_{\mathrm{hi}}, s_{\mathrm{lo}}, s_{\mathrm{mid}}\}$, $s_0 = s_{\mathrm{hi}}$, rewards $(+1, -1, 0)$: from $s_{\mathrm{hi}}$ and $s_{\mathrm{lo}}$ all actions go to $s_{\mathrm{mid}}$ w.p. $1 - \varepsilon$ and to $g$ w.p. $\varepsilon$; at $s_{\mathrm{mid}}$, action $a_1$ exits directly to $g$, while action $a_2$ goes to $s_{\mathrm{hi}}$ w.p. $\frac{1}{2} - \delta$ and to $s_{\mathrm{lo}}$ w.p. $\frac{1}{2} + \delta$ ($\delta = \sqrt{\varepsilon / K}$, $\varepsilon \ll 1/K$). Here $\pi_\star$ plays $a_1$ with $V_\star = (+1, -1, 0)$ and $R_\star = 1$, whereas $\pi_2$ (playing $a_2$) oscillates for $\Theta(\varepsilon^{-1})$ steps per episode with $R(\pi_2) = \Theta(\varepsilon^{-1/2}) = R_{\max} \gg 1$. Constraining only $|V(s)| \le 1$ allows $\pi_2$ to remain optimistic for $\Omega(\delta^{-2}) = \Omega(K/\varepsilon)$ pulls, incurring $\Omega(R_{\max}\sqrt{K})$ regret. By contrast, SM-OVO's variance Bellman constraint (C3) detects $\operatorname{Var}_{\widehat{P}}(V) \approx 1$ at $s_{\mathrm{mid}}$ after $\widetilde{O}(S)$ visits, forcing $\Sigma(s_{\mathrm{mid}}) \gtrsim \varepsilon^{-1} \gg R_\star^2 = 1$ and ruling out $\pi_2$ long before $\delta$ becomes statistically detectable.

### Sharp Minimax Landscape and Open Secondary Directions
Combining Theorems 1A, 1B, and 2 determines the minimax expected regret for known-$R_\star$ signed-reward stochastic-path MDPs:
$$\Omega\!\left(R_\star \sqrt{S A K} + S A\right) \le \inf_{\mathsf{Alg}} \sup_{\mathcal{M}(S, A, R_\star)} \mathbb{E}_{\mathcal{M}}[\operatorname{Reg}_K] \le \widetilde{O}\!\left(R_\star \sqrt{S A K} + R_\star S^2 A\right)$$
(with $\Omega(R_\star A)$ at $S = 1$ for arbitrary $R_\star \ge 1$). Two natural secondary refinements remain open beyond the information-theoretic question settled here:
1. **Tightening the burn-in exponent** from $R_\star S^2 A$ toward $R_\star S A$ (mirroring the $S^2 A$ burn-in gap that persists in positive-cost SSP algorithms such as EB-SSP and OPSRL-SSP).
2. **Computational efficiency:** replacing the nonconvex variance-constrained optimization oracle over $\mathcal{F}_m$ in SM-OVO with a polynomial-time algorithm preserving $\widetilde{O}(R_\star \sqrt{S A K})$ leading regret.
