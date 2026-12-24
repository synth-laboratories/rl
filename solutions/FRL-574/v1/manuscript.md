# Polynomial-Time Tabular Reinforcement Learning with Pre-Scheduled Doubly Logarithmic Deterministic Policy Switches

**Yes.** There exists an explicit deterministic-policy algorithm—**B-LAE-GOpt** (*Block-Scheduled Local Action Elimination with G-Optimal Exploration*)—that chooses a deterministic set $U \subseteq \{2, \dots, K\}$ of allowable policy-change boundaries before play using only $(K, H, S, A)$, executes a single deterministic Markov policy table throughout each interval between consecutive boundaries of $U$ with at most $N_{\mathrm{switch}} \le |U| \le 66\, H S A (1 + \ln\ln T)$ switches on every run, attains the high-probability regret bound
$$R_K \le \widetilde{O}\!\left(\sqrt{H^5 S^2 A K} + S^3 A^2 H^5 K^{1/4}\right)$$
with probability at least $1 - \delta$ for every admissible tabular MDP and every $\delta \in (0, 1)$, and runs in deterministic total work $\mathrm{poly}(K, H, S, A, \log(1/\delta))$ counting all elementary arithmetic operations $\{+, -, \times, /\}$ and order comparisons $\{\le, <\}$ at unit cost (with zero black-box LP, SVD, or transcendental oracles).

This affirmatively resolves the computational-efficiency open question posed by Dan Qiao, Ming Yin, Ming Min, and Yu-Xiang Wang in *Sample-Efficient Reinforcement Learning with $\log\log(T)$ Switching Cost* (ICML 2022, PMLR Vol. 162, Section 4, Computational efficiency, p. 7, and Theorem 4.1, p. 6; first located explicit formulation in `arXiv:2202.06385v2`, Section 4, p. 12). Every lemma, subroutine, concentration inequality, operation counter, and all three parts of Theorem 1 below are formally verified end-to-end in standalone Lean 4.24.0 + Mathlib (`Solution.lean`, 7 certified targets, standard axioms only); see [the correspondence audit](review/scope.md).

---

## 1. Exact Problem Statement and Main Theorem

### 1.1. Model and Formulation

We follow the frozen specification of FRL-574 (Revision 1, Edition 2026.23). Consider an episodic tabular Markov Decision Process (MDP) characterized by:
- number of episodes $K \ge 2$ and horizon (episode length) $H \ge 2$, with total steps $T := K H$;
- finite state space $\mathcal{S}$ of cardinality $S := |\mathcal{S}| \ge 2$ and fixed initial state $s_1 \in \mathcal{S}$;
- finite action space $\mathcal{A}$ of cardinality $A := |\mathcal{A}| \ge 2$;
- unknown, fixed, stage-dependent transition kernels $P = (P_1, \dots, P_{H-1})$ with $P_h(\cdot \mid s, a) \in \Delta(\mathcal{S})$ (if a terminal kernel $P_H$ is supplied, it never affects rewards or values);
- known deterministic stage-dependent reward table $r_h(s, a) \in [0, 1]$ for all $(h, s, a) \in [H] \times \mathcal{S} \times \mathcal{A}$; and
- confidence parameter $\delta \in (0, 1)$.

Before play begins, the learner selects a **deterministic** set $U \subseteq \{2, \dots, K\}$ of allowable policy-change boundaries using only $(K, H, S, A, s_1, r, \delta)$. In each episode $k \in \{1, \dots, K\}$, the learner deploys a single **deterministic Markov policy** $\pi_k : [H] \times \mathcal{S} \to \mathcal{A}$ whose action depends only on the current stage and state, obeying $\pi_k = \pi_{k-1}$ whenever $k \notin U$. At boundaries $k \in U$, the learner may use all past trajectories (and learner randomness; `B-LAE-GOpt` is in fact deterministic given past trajectories) to select $\pi_k$, and observes the full trajectory $(s_{k, 1}, a_{k, 1}, \dots, s_{k, H}, a_{k, H})$ of each episode.

Let $V^\pi := \mathbb{E}_{\pi, P}\!\left[\sum_{h=1}^H r_h(s_h, a_h) \,\middle|\, s_1\right]$ be the expected episode reward of policy $\pi$ from $s_1$, and $V^\star := \max_\pi V^\pi$. Define the cumulative regret and exact switching count (with the initial deployment free; even a single-entry change counts as a switch):
$$R_K := \sum_{k=1}^K \bigl(V^\star - V^{\pi_k}\bigr), \qquad N_{\mathrm{switch}} := \sum_{k=2}^K \mathbf{1}\{\pi_k \ne \pi_{k-1}\}.$$

The question asks whether a single algorithm with total unit-cost arithmetic and comparison work bounded by $\mathrm{poly}(K, H, S, A, \log(1/\delta))$ (including planning, estimation, and any oracle implementation) obeys $N_{\mathrm{switch}} \le |U| \le O(H S A (1 + \log\log T))$ on **every run** and satisfies $R_K \le \widetilde{O}\!\left(\sqrt{H^5 S^2 A K} + S^3 A^2 H^5 K^{1/4}\right)$ with probability at least $1 - \delta$ for every admissible MDP and every $\delta \in (0, 1)$, where $\widetilde{O}$ hides only logarithmic factors in $K, H, S, A$, and $1/\delta$.

---

### 1.2. Main Result

**Theorem 1 (Main Result).** *There exists an explicit deterministic-policy causal algorithm **B-LAE-GOpt** (Algorithm 4) satisfying the following three guarantees simultaneously for all integers $K, H, S, A \ge 2$, every admissible tabular MDP $(P, r, s_1)$, and every $\delta \in (0, 1)$:*

1. *(Pre-scheduled deterministic policy switches, on every run)* The boundary set $U \subseteq \{2, \dots, K\}$ computed before play depends only on $(K, H, S, A)$. On every trajectory, $\pi_k \ne \pi_{k-1} \implies k \in U$, and
   $$N_{\mathrm{switch}} \le |U| \le 66\, H S A \bigl(1 + \ln\ln T\bigr), \qquad T = K H.$$
2. *(High-probability regret bound)* Setting $\iota := \lceil \log_2(12 H S^2 A K^2 / \delta) \rceil$, with probability at least $1 - \delta$ under the exact sequential episodic trajectory distribution,
   $$R_K \le \Bigl(1 + \bigl(\lceil \log_2\log_2 K \rceil + 9\bigr)\bigl(3 \times 10^4 \sqrt{\iota} + 6 \times 10^7 \iota\bigr)\Bigr)\left(\sqrt{H^5 S^2 A K} + S^3 A^2 H^5 K^{1/4}\right).$$
   In particular, $R_K \le \widetilde{O}\!\left(\sqrt{H^5 S^2 A K} + S^3 A^2 H^5 K^{1/4}\right)$, where $\widetilde{O}$ hides only logarithmic factors in $K, H, S, A$, and $1/\delta$.
3. *(Deterministic polynomial-time unit-cost work, on every run)* Counting all field operations $\{+, -, \times, /\}$ and order comparisons $\{\le, <\}$ at unit cost (including schedule construction, planning, empirical estimation, trajectory recording, and every subroutine, with zero black-box LP, SVD, or transcendental oracles), total work on every trajectory satisfies
   $$W \le 120000 \Bigl(K H + \bigl(\lceil \log_2\log_2 K \rceil + 10\bigr)\Bigl(H^4 S^4 A^4 \bigl(\lfloor \log_2(K + 2) \rfloor + 2\bigr) + H S^2 A \bigl(\lfloor \log_2(3 H S K \iota + 2) \rfloor + 12\bigr)\Bigr) + \iota + 100\Bigr),$$
   which is $O\!\left(K H + (1 + \log\log K)\bigl(H^4 S^4 A^4 \log K + H S^2 A \log(H S K \log(H S A K / \delta))\bigr) + \log(1/\delta)\right) = \mathrm{poly}(K, H, S, A, \log(1/\delta))$.

---

## 2. Proof Architecture and Technical Innovations

Four structural mechanisms resolve the tension between computational efficiency, deterministic pre-scheduled switching, and the exact two-term regret bound of Qiao et al. (ICML 2022):

1. **Rectangular Local Action Elimination:** Global policy elimination (APEVE) imposes value inequalities evaluated on an earlier empirical model, creating a constrained multi-model optimization problem over surviving policies that resists polynomial-time linear maximization. Maintaining **rectangular** surviving action sets $\mathcal{A}_{m+1}(h, s) \subseteq \mathcal{A}_m(h, s)$ with $\Pi_{m+1} := \prod_{h, s} \mathcal{A}_{m+1}(h, s)$ reduces linear maximization over $\Pi_m$ to standard unconstrained finite-horizon backward induction in $O(H S^2 A)$ operations.
2. **Two-Phase (Stage-Wise + Joint) G-Optimal Exploration with Deterministic Block Rounding:** Within each exploration epoch $m$ of length $K_m$, **Phase A** ($H - 1$ stages, $\approx K_m / 2$ episodes) constructs an empirical absorbing MDP $\widehat{M}^{\mathrm{A}}_m$ stage-by-stage via state-mode covers in $\mathbb{R}^S$ forked across surviving actions, controlling the absorbing escape probability without exponential horizon blowup via a two-sided Bernstein **Transition Transfer Lemma** (Lemma 7). **Phase B** ($\approx K_m / 2$ episodes, statistically disjoint from Phase A) then computes a single **joint G-optimal cover** over all $(H - 1) S A$ known state-action triples on $\widehat{M}^{\mathrm{A}}_m$, avoiding a factor-$H$ division of $K_m$ in the leading variance potential. Every cover is computed by **scale-invariant Frank–Wolfe** (with an $O(T_{\mathrm{FW}})$ backward weight pass), compressed to $\le D + 1$ deterministic policies by **exact RREF Gaussian-elimination Carathéodory reduction**, and mapped deterministically onto $2(D + 1)$ pre-scheduled equal-length blocks, preserving $\ge \frac{1}{4}$ coverage ($\ge \frac{1}{4A}$ after forking) while fixing every switch point in $U$ before play.
3. **Empirical-Bernstein Elimination with Regularized Newton Bonuses and Law of Total Variance:** Because rectangular local elimination incurs a factor of $H$ in the stopped Performance Difference Lemma, Hoeffding bonuses would degrade the leading term to $\sqrt{H^6 S^2 A K}$. Elementwise empirical-Bernstein bonuses—evaluated without any `sqrt` oracle via **fixed-iteration regularized Newton** (`SqrtUpper`, Lemma 9a)—combined with a coupled one-step Bellman recursion for $W_h := (\overline{V}_h - \underline{V}_h) + (\overline{V}_h - V^{\overline{\pi}}_h)$ and the **Law of Total Variance** (Lemma 11) along switched policies $\sigma^{(h_0, 0)}, \sigma^{(h_0, 1)} \in \Pi_m$ recover the exact leading rate $\sqrt{H^5 S^2 A / K_m}$ and lower-order rate $H^6 S^3 A^2 / K_m$.
4. **Shifted Two-Regime Integer-Root Pre-Scheduled Grid $U$:** With per-epoch regret scaling as $D_1 \sqrt{\iota / K_m} + D_2 \iota / K_m$ ($D_1 = H^{5/2} S A^{1/2}$, $D_2 = H^6 S^3 A^2$) and target regret $R_0 := D_1 K^{1/2} + H^5 S^3 A^2 K^{1/4}$, growing epoch lengths via exact integer roots `isqrt`/`i4rt` according to $K_{m+1} \approx \min\!\left(\frac{R_0}{D_1}\sqrt{K_m},\, \frac{R_0}{D_2} K_m\right)$ crosses the threshold $K^\star := (D_2 / D_1)^2 = H^7 S^4 A^3$ in **at most $6$ constant initial epochs** before entering the super-exponential $\log\log K$ regime. The extra factor of $H$ in $D_2$ is therefore absorbed entirely into $O(1)$ extra epochs rather than into the regret exponent.

---

## 3. Preliminaries and Absorbing MDP Notation

For any integer $n \ge 1$, write $[n] := \{1, \dots, n\}$. Extend the state space by an absorbing state $s_\dagger \notin \mathcal{S}$ and let $\mathcal{S}^+ := \mathcal{S} \cup \{s_\dagger\}$. Given a family of known subsets $\mathcal{K} = (\mathcal{K}_1, \dots, \mathcal{K}_{H-1})$ with $\mathcal{K}_h \subseteq \mathcal{S} \times \mathcal{A}$ and transition kernels $Q = (Q_1, \dots, Q_{H-1})$ with $Q_h(\cdot \mid s, a) \in \Delta(\mathcal{S})$ defined for $(s, a) \in \mathcal{K}_h$, the **absorbing MDP** $M(Q, \mathcal{K})$ has state space $\mathcal{S}^+$ and transition kernel $Q^{\mathrm{abs}}_h(\cdot \mid s, a) \in \Delta(\mathcal{S}^+)$ given by
$$Q^{\mathrm{abs}}_h(s' \mid s, a) := \begin{cases} Q_h(s' \mid s, a) & \text{if } s \in \mathcal{S},\ (s, a) \in \mathcal{K}_h,\ s' \in \mathcal{S}, \\ 0 & \text{if } s \in \mathcal{S},\ (s, a) \in \mathcal{K}_h,\ s' = s_\dagger, \\ \mathbf{1}\{s' = s_\dagger\} & \text{if } s = s_\dagger \text{ or } (s, a) \notin \mathcal{K}_h. \end{cases}$$
If $\mathcal{K}_t$ and $Q_t$ are specified only for $t \in [h - 1]$, the stage-$h$ occupancy distribution $d^\pi_h(\cdot; M(Q, \mathcal{K}))$ is already uniquely determined.

For any deterministic Markov policy $\pi : [H] \times \mathcal{S} \to \mathcal{A}$ (extended arbitrarily to $s_\dagger$, where all actions self-loop identically) and any model $M$ (either the true MDP $P$ or an absorbing MDP $M(Q, \mathcal{K})$):
- $d^\pi_h(s; M) := \Pr_{\pi, M}(s_h = s \mid s_1)$ and $d^\pi_h(s, a; M) := d^\pi_h(s; M)\,\mathbf{1}\{\pi_h(s) = a\}$ for $s \in \mathcal{S}$, $a \in \mathcal{A}$, $h \in [H]$.
- For any stage-dependent function $g : [H] \times \mathcal{S}^+ \times \mathcal{A} \to \mathbb{R}$, define $V^\pi_h(M, g)(s) := \mathbb{E}_{\pi, M}\!\left[\sum_{t=h}^H g_t(s_t, \pi_t(s_t)) \,\middle|\, s_h = s\right]$ (with $V^\pi_{H+1} \equiv 0$).
- When $M = P$ and $g = r$, abbreviate $V^\pi_h(s) := V^\pi_h(P, r)(s)$, $Q^\pi_h(s, a) := r_h(s, a) + \langle P_h(\cdot \mid s, a), V^\pi_{h+1} \rangle$ (with $Q^\pi_H(s, a) = r_H(s, a)$), and $V^\pi := V^\pi_1(s_1)$. By standard finite-horizon dynamic programming, there exists a deterministic Markov optimal policy $\pi^\star$ satisfying $V^{\pi^\star}_h(s) = V^\star_h(s) := \max_\pi V^\pi_h(s)$ for all $(h, s)$ (which also attains the optimum over all history-dependent randomized policies).
- For any $q \in \Delta(\mathcal{S})$ and $v \in \mathbb{R}^{\mathcal{S}}$, write $\langle q, v \rangle := \sum_{s' \in \mathcal{S}} q(s') v(s')$ and $\mathrm{Var}_q(v) := \sum_{s' \in \mathcal{S}} q(s')(v(s') - \langle q, v \rangle)^2$.
- For any convex policy mixture $\mu = \sum_{j=1}^m w_j \pi^{(j)}$ ($w_j \ge 0$, $\sum_j w_j = 1$), write $d^\mu_h(s; M) := \sum_{j=1}^m w_j d^{\pi^{(j)}}_h(s; M)$ and $d^\mu_h(s, a; M) := \sum_{j=1}^m w_j d^{\pi^{(j)}}_h(s, a; M)$.

**Absorbing monotonicity:** Whenever $\mathcal{K}'_h \subseteq \mathcal{K}_h$ for all $h \in [H - 1]$, trajectories on $M(P, \mathcal{K}')$, $M(P, \mathcal{K})$, and $P$ couple identically until exiting $\mathcal{K}'$ (resp. $\mathcal{K}$), yielding
$$d^\pi_h(s, a; M(P, \mathcal{K}')) \le d^\pi_h(s, a; M(P, \mathcal{K})) \le d^\pi_h(s, a; P) \qquad \forall \pi,\ \forall (h, s, a) \in [H] \times \mathcal{S} \times \mathcal{A}.$$

---

## 4. Pre-Scheduled Boundary Set $U$ and Exact Integer-Root Schedule

For any integer $n \ge 0$, let $\mathrm{isqrt}(n) := \lfloor n^{1/2} \rfloor$ and $\mathrm{i4rt}(n) := \mathrm{isqrt}(\mathrm{isqrt}(n)) = \lfloor n^{1/4} \rfloor$ denote the exact integer square and fourth roots (using $m^4 \le n < (m+1)^4 \iff m^2 \le \lfloor n^{1/2} \rfloor < (m+1)^2$). Both $\mathrm{isqrt}(n)$ and integer floor division $\lfloor a / b \rfloor$ for positive integers $a, b$ are computed in $O(\log(n + 2))$ (resp. $O(\log(a/b + 2))$) elementary operations from $\{+, -, \times, /, \le\}$ via exponential search followed by binary search, requiring zero irrational arithmetic.

For the analysis, define the real reference scales
$$D_1 := H^{5/2} S A^{1/2}, \qquad D_2 := H^6 S^3 A^2, \qquad R_0 := D_1 K^{1/2} + H^5 S^3 A^2 K^{1/4}.$$
Inside the algorithm, define the exact integer quantity (depending only on $K, H, S, A \ge 2$):
$$\underline{R}_0 := \mathrm{isqrt}\!\left(H^5 S^2 A K\right) + \mathrm{i4rt}\!\left(H^{20} S^{12} A^8 K\right) \in (R_0 - 2,\ R_0].$$
Define the per-epoch block counts:
$$B_{\mathrm{A, stage}} := 2(S + 1) A, \qquad B_{\mathrm{A}} := (H - 1) B_{\mathrm{A, stage}}, \qquad B_{\mathrm{B}} := 2\bigl((H - 1) S A + 1\bigr), \qquad B_{\mathrm{ep}} := B_{\mathrm{A}} + B_{\mathrm{B}}.$$

### Algorithm 1: Pre-Scheduled Epoch & Block Partition `BuildSchedule(K, H, S, A)`
1. **Trivial regime:** If $H K \le \underline{R}_0 + 2$, set $M := 1$, $K_1 := K$, mark epoch $1$ as a single exploitation block, and output $U := \emptyset$.
2. **Nontrivial regime ($H K > \underline{R}_0 + 2$):**
   - Set $K_1 := \lfloor \underline{R}_0 / H \rfloor$, $R_{\mathrm{rem}} := K - K_1$, $m := 1$, and mark epoch $1$ as an exploration epoch.
   - While $R_{\mathrm{rem}} > 0$:
     - Compute the two exact integer candidates
       $$t_1 := \mathrm{isqrt}(K K_m) + \mathrm{i4rt}\!\left(H^{10} S^8 A^6 K K_m^2\right), \qquad t_2 := \left\lfloor \frac{\underline{R}_0 K_m}{D_2} \right\rfloor,$$
       and set $K_{\mathrm{next}} := \min(t_1, t_2)$.
     - If $R_{\mathrm{rem}} \le K_{\mathrm{next}}$, set $K_{m+1} := R_{\mathrm{rem}}$, mark epoch $m + 1$ as the final exploitation epoch (1 block), set $M := m + 1$, and terminate.
     - Otherwise, set $K_{m+1} := K_{\mathrm{next}}$, mark epoch $m + 1$ as an exploration epoch, update $R_{\mathrm{rem}} \leftarrow R_{\mathrm{rem}} - K_{m+1}$ and $m \leftarrow m + 1$.
3. **Sub-block partition inside each exploration epoch $m \in [M - 1]$:**
   - Split the $K_m$ episodes into Phase A (length $K^{\mathrm{A}}_m := (H - 1) L^{\mathrm{A}}_m$, where $L^{\mathrm{A}}_m := \lfloor K_m / (2(H - 1)) \rfloor$) followed by Phase B (length $L^{\mathrm{B}}_m := K_m - K^{\mathrm{A}}_m$).
   - Split each stage $h \in [H - 1]$ of Phase A (length $L^{\mathrm{A}}_m$) into $B_{\mathrm{A, stage}}$ consecutive sub-blocks: the first has length $\ell^{\mathrm{A}}_m + (L^{\mathrm{A}}_m \bmod B_{\mathrm{A, stage}})$ and the remaining $B_{\mathrm{A, stage}} - 1$ each have length $\ell^{\mathrm{A}}_m := \lfloor L^{\mathrm{A}}_m / B_{\mathrm{A, stage}} \rfloor$.
   - Split Phase B (length $L^{\mathrm{B}}_m$) into $B_{\mathrm{B}}$ consecutive sub-blocks: the first has length $\ell^{\mathrm{B}}_m + (L^{\mathrm{B}}_m \bmod B_{\mathrm{B}})$ and the remaining $B_{\mathrm{B}} - 1$ each have length $\ell^{\mathrm{B}}_m := \lfloor L^{\mathrm{B}}_m / B_{\mathrm{B}} \rfloor$.
4. Output $U \subseteq \{2, \dots, K\}$, the set of 1-indexed starting episode numbers of all blocks except the initial block beginning at episode $1$.

---

**Lemma 1 (Schedule Guarantees).** *For all integers $K, H, S, A \ge 2$, `BuildSchedule` terminates and satisfies:*
1. $\sum_{m=1}^M K_m = K$, and $U \subseteq \{2, \dots, K\}$ is deterministic and depends solely on $(K, H, S, A)$.
2. *In the trivial regime ($H K \le \underline{R}_0 + 2$), we have $H K \le R_0 + 2 \le 2 R_0$ and $|U| = 0$. In the nontrivial regime ($H K > \underline{R}_0 + 2$):*
   - (a) $H K > R_0$, $K > H^{16/3} S^4 A^{8/3} \ge 4096$, $K_1 \ge \frac{1}{2} H^{16/3} S^4 A^{8/3} \ge 2048$, and $K_1 > K^{1/2}$.
   - (b) $H K_1 \le R_0$, and for every $m \in \{2, \dots, M\}$,
     $$\frac{K_m}{\sqrt{K_{m-1}}} \le \frac{R_0}{D_1} \qquad \text{and} \qquad \frac{K_m}{K_{m-1}} \le \frac{R_0}{D_2}.$$
   - (c) Every exploration epoch $m \in [M - 1]$ satisfies $K_m \ge K_1$, $L^{\mathrm{A}}_m \ge \frac{K_m}{4 H}$, $L^{\mathrm{B}}_m \ge \frac{K_m}{2}$, $\ell^{\mathrm{A}}_m \ge 41$, and $\ell^{\mathrm{B}}_m \ge 42$.
   - (d) The total epoch count satisfies $M \le \lceil \log_2 \log_2 K \rceil + 10$.
3. *In both regimes,*
   $$|U| \le \bigl(\lceil \log_2 \log_2 K \rceil + 9\bigr) \cdot 6 H S A \le 66\, H S A \bigl(1 + \ln\ln T\bigr).$$

*Proof.*
For all $K, H, S, A \ge 2$, $R_0 \ge H^5 S^3 A^2 K^{1/4} \ge 1024 \cdot 2^{1/4} > 1217$, hence $\underline{R}_0 > R_0 - 2 > 0.998 R_0$. In the trivial regime, $M = 1$, $K_1 = K$, $|U| = 0$, and $H K \le \underline{R}_0 + 2 \le R_0 + 2 < 2 R_0$. Assume henceforth $H K > \underline{R}_0 + 2$.

**(a)** Since $\underline{R}_0 + 2 > R_0$, we have $H K > R_0$. From $H K > H^5 S^3 A^2 K^{1/4}$ we deduce $K^{3/4} > H^4 S^3 A^2$, so $K^{1/4} > H^{4/3} S A^{2/3}$ and $K > H^{16/3} S^4 A^{8/3} \ge 2^{12} = 4096$. Likewise $H K > H^{5/2} S A^{1/2} K^{1/2}$ gives $K^{1/2} > H^{3/2} S A^{1/2}$. Thus
$$\frac{R_0}{H} > H^4 S^3 A^2 K^{1/4} > H^{16/3} S^4 A^{8/3} \ge 4096,$$
and since $H \ge 2$, $K_1 = \lfloor \underline{R}_0 / H \rfloor > \frac{R_0 - 2}{H} - 1 \ge \frac{R_0}{H} - 2 \ge \frac{1}{2}\frac{R_0}{H} \ge \frac{1}{2} H^{16/3} S^4 A^{8/3} \ge 2048$. Moreover $K_1 \le \underline{R}_0 / H < K$ and $K_1 \ge \frac{1}{2}\frac{R_0}{H} \ge \frac{1}{2} H^{3/2} S A^{1/2} K^{1/2} \ge 4 K^{1/2} > K^{1/2}$.

**(b)** Immediately $H K_1 \le \underline{R}_0 \le R_0$. For any $K_m \ge 1$, the exact algebraic identity
$$\frac{R_0}{D_1}\sqrt{K_m} = \frac{D_1 K^{1/2} + H^5 S^3 A^2 K^{1/4}}{H^{5/2} S A^{1/2}}\sqrt{K_m} = (K K_m)^{1/2} + \bigl(H^{10} S^8 A^6 K K_m^2\bigr)^{1/4}$$
implies
$$\frac{R_0}{D_1}\sqrt{K_m} - 2 < t_1 \le \frac{R_0}{D_1}\sqrt{K_m}, \qquad \frac{0.998 R_0 K_m}{D_2} - 1 < t_2 \le \frac{R_0}{D_2} K_m. \tag{S1}$$
Since $K_m \le K_{\mathrm{next}} = \min(t_1, t_2)$ for every $m \ge 2$, both bounds in (b) follow immediately.

**(c)** Set $K^\star := (D_2 / D_1)^2 = H^7 S^4 A^3$ and $\rho := R_0 / D_2$. Since $R_0 \ge H^5 S^3 A^2 K^{1/4}$ and $K^{1/4} > H^{4/3} S A^{2/3}$,
$$\rho \ge \frac{K^{1/4}}{H} > H^{1/3} S A^{2/3} \ge 2^{1/3} \cdot 2 \cdot 2^{2/3} = 4.$$
We verify by induction on $m \in [M - 1]$ that $K_m \ge K_1$ and (when $m < M - 1$) $K_{m+1} > K_m$. Base $m = 1$ is immediate. Suppose $K_m \ge K_1 \ge 2048$ and $m < M - 1$, so $R_{\mathrm{rem}} > K_{\mathrm{next}}$ and $K_{m+1} = K_{\mathrm{next}}$.
- *Case $K_m < K^\star$:* Then $\frac{R_0}{D_1}\sqrt{K_m} > \frac{R_0}{D_2} K_m = \rho K_m \ge 4 K_1 \ge 8192$. By (S1), both $t_1 > \rho K_m - 2 > \frac{1}{2}\rho K_m$ and $t_2 > 0.998\rho K_m - 1 > \frac{1}{2}\rho K_m$, so $K_{m+1} = \min(t_1, t_2) \ge \frac{1}{2}\rho K_m \ge 2 K_m > K_m \ge K_1$.
- *Case $K_m \ge K^\star$:* Then $\frac{R_0}{D_2} K_m \ge \frac{R_0}{D_1}\sqrt{K_m} > \sqrt{K K_m} > K_1 \ge 2048$. By (S1), $t_1 > \sqrt{K K_m} - 2 \ge \frac{3}{4}\sqrt{K K_m}$ and $t_2 > 0.998\sqrt{K K_m} - 1 \ge \frac{3}{4}\sqrt{K K_m}$, hence $K_{\mathrm{next}} \ge \frac{3}{4}\sqrt{K K_m}$. We must have $K_m < K / 2$: otherwise $R_{\mathrm{rem}} \le K - K_m \le K / 2 < \frac{3}{4\sqrt{2}} K \le \frac{3}{4}\sqrt{K K_m} \le K_{\mathrm{next}}$, contradicting $R_{\mathrm{rem}} > K_{\mathrm{next}}$. Thus $K_m < K / 2$, giving $K_{m+1} = K_{\mathrm{next}} \ge \frac{3}{4}\sqrt{K K_m} > \frac{3\sqrt{2}}{4} K_m > K_m \ge K_1$.

Hence $K_1 < K_2 < \dots < K_{M-1}$ (and once $K_{m_0} \ge K^\star$, all later exploration epochs remain $\ge K^\star$). For every exploration epoch $m \in [M - 1]$, since $B_{\mathrm{A, stage}} = 2(S + 1) A \le 3 S A$ and $H^{13/3} S^3 A^{5/3} \ge 512$,
$$\frac{K_m}{2(H - 1)} \ge \frac{K_m}{2 H} \ge \frac{1}{4} H^{13/3} S^4 A^{8/3} \ge 128 S A \ge 42 B_{\mathrm{A, stage}},$$
yielding $L^{\mathrm{A}}_m \ge \frac{K_m}{2 H} - 1 \ge \frac{K_m}{4 H}$ and $\ell^{\mathrm{A}}_m = \lfloor L^{\mathrm{A}}_m / B_{\mathrm{A, stage}} \rfloor \ge 41$. For Phase B, $K^{\mathrm{A}}_m \le K_m / 2$ implies $L^{\mathrm{B}}_m \ge K_m / 2$, and since $B_{\mathrm{B}} = 2((H-1) S A + 1) \le 3 H S A$,
$$\frac{L^{\mathrm{B}}_m}{B_{\mathrm{B}}} \ge \frac{\frac{1}{4} H^{16/3} S^4 A^{8/3}}{3 H S A} = \frac{1}{12} H^{13/3} S^3 A^{5/3} \ge \frac{512}{12} > 42,$$
giving $\ell^{\mathrm{B}}_m = \lfloor L^{\mathrm{B}}_m / B_{\mathrm{B}} \rfloor \ge 42$.

**(d)** While $K_m < K^\star$, each exploration step multiplies $K_m$ by at least $\frac{1}{2}\rho > \frac{1}{2} H^{1/3} S A^{2/3} \ge H^{1/3} A^{2/3}$. After $6$ steps (if not already terminated),
$$K_7 \ge K_1 \bigl(H^{1/3} A^{2/3}\bigr)^6 > \frac{1}{2} H^{16/3} S^4 A^{8/3} \cdot H^2 A^4 = K^\star \cdot \left(\frac{1}{2} H^{1/3} A^{11/3}\right) \ge 8 K^\star > K^\star.$$
Thus at most $6$ exploration epochs have $K_m < K^\star$, so the first index $m_0$ with $K_{m_0} \ge K^\star$ (if reached) satisfies $m_0 \le 7$.

For $m \ge m_0$, write $a_r := K_{m_0 + r} / K \in (0, 1)$. Then $a_0 \ge K_1 / K > K^{-1/2}$ and $a_{r+1} \ge \frac{3}{4}\sqrt{a_r}$ whenever $m_0 + r < M - 1$. Taking $\log_2$ and unrolling yields
$$\log_2 a_r \ge 2^{-r} \log_2 a_0 + 2(1 - 2^{-r}) \log_2(3/4) > -2^{-(r+1)} \log_2 K + 2\log_2(3/4).$$
At $r^\star := \lceil \log_2 \log_2 K \rceil$, $2^{-r^\star}\log_2 K \le 1$, so $a_{r^\star} > 2^{-1/2}(3/4)^2 = \frac{9}{16\sqrt{2}} > \frac{1}{3}$. Moreover $a_r > \frac{1}{3} \implies a_{r+1} \ge \frac{3}{4}\sqrt{1/3} > \frac{1}{3}$. Since $\sum_{m=1}^M K_m = K$, at most $2$ exploration epochs can exceed $K / 3$, plus $1$ final exploitation epoch, yielding
$$M \le (m_0 - 1) + r^\star + 3 \le \lceil \log_2 \log_2 K \rceil + 9 < \lceil \log_2 \log_2 K \rceil + 10.$$

**Part 3.** There are $M - 1$ exploration epochs of $B_{\mathrm{ep}}$ blocks each and $1$ final exploitation block. For $H, S, A \ge 2$ ($S A \ge 4$),
$$B_{\mathrm{ep}} = 2(H - 1)(S + 1) A + 2\bigl((H - 1) S A + 1\bigr) \le 3 H S A + 2 H S A = 5 H S A \le 6 H S A.$$
Hence $|U| = (M - 1) B_{\mathrm{ep}} \le (\lceil \log_2 \log_2 K \rceil + 9) \cdot 6 H S A$. Since $T = K H \ge 4$, we have $\ln\ln T \ge \ln\ln 4 > 0.326 > 0$, and
$$\lceil \log_2 \log_2 K \rceil + 9 \le \log_2 \log_2 T + 10 = \frac{\ln\ln T - \ln\ln 2}{\ln 2} + 10 < 1.45 \ln\ln T + 10.6 < 11(1 + \ln\ln T),$$
giving $|U| \le 66\, H S A (1 + \ln\ln T)$. $\square$

---

## 5. Polynomial-Time Exploration Primitives

Fix a rectangular surviving action set $\mathcal{A}_{\mathrm{surv}}(h, s) \subseteq \mathcal{A}$ (nonempty for every $(h, s)$), defining $\Pi_{\mathrm{surv}} := \prod_{h, s} \mathcal{A}_{\mathrm{surv}}(h, s)$, an absorbing transition model $\widehat{M}$ on $\mathcal{S}^+$, a floor $\eta > 0$, and a dimension $D \ge 1$ with occupancy feature map $\pi \mapsto x(\pi) \in [0, 1]^D$ in either of two modes:
- **State mode (stage $h \in [H - 1]$):** $D = S$ and $x(\pi)_s := d^\pi_h(s; \widehat{M})$ for $s \in \mathcal{S}$.
- **Joint mode (given $\mathcal{K}^{\mathrm{A}} = (\mathcal{K}^{\mathrm{A}}_1, \dots, \mathcal{K}^{\mathrm{A}}_{H-1})$):** $D = (H - 1) S A$ and $x(\pi)_{(t, s, a)} := d^\pi_t(s, a; \widehat{M}) \cdot \mathbf{1}\{(s, a) \in \mathcal{K}^{\mathrm{A}}_t\}$.

For any nonnegative weight vector $g \in \mathbb{R}_{\ge 0}^D$, $\langle g, x(\pi) \rangle = V^\pi_1(\widehat{M}, \widetilde{r})(s_1)$ for an explicit stage-dependent reward $\widetilde{r}$ ($\widetilde{r}_t(s, a) = g_s \mathbf{1}\{t = h, s \in \mathcal{S}\}$ in state mode; $\widetilde{r}_t(s, a) = g_{(t, s, a)}\mathbf{1}\{(s, a) \in \mathcal{K}^{\mathrm{A}}_t\}$ in joint mode; $0$ on $s_\dagger$). Consequently:
- an exact maximizer $\pi \in \arg\max_{\pi \in \Pi_{\mathrm{surv}}} \langle g, x(\pi) \rangle$ is computed by backward dynamic programming over $\mathcal{A}_{\mathrm{surv}}(t, s)$ in $O(H S^2 A)$ operations; and
- its exact vector $x(\pi) \in [0, 1]^D$ is computed by forward propagation in $O(H S^2 + D) \le O(H S^2 A)$ operations.

### Algorithm 2: Scale-Invariant Frank–Wolfe `FWDesign(M_hat, A_surv, mode, eta)`
1. Choose an arbitrary deterministic policy $\pi^{(0)} \in \Pi_{\mathrm{surv}}$. Compute $x^{(0)} := x(\pi^{(0)})$, initialize $\pi_{\mathrm{hist}}[0] := \pi^{(0)}$, $y_{\mathrm{hist}}[0] := x^{(0)}$, and set $t := 0$.
2. Loop:
   - Compute $g^{(t)}_i := 1 / (x^{(t)}_i + \eta)$ for $i \in [D]$.
   - Compute $\pi_{\mathrm{new}} \in \arg\max_{\pi \in \Pi_{\mathrm{surv}}} \langle g^{(t)}, x(\pi) \rangle$ by backward induction and $y^{(t)} := x(\pi_{\mathrm{new}})$ by forward propagation.
   - Compute $G_t := \sum_{i=1}^D g^{(t)}_i y^{(t)}_i = \sum_{i=1}^D \frac{y^{(t)}_i}{x^{(t)}_i + \eta}$.
   - **If $G_t \le 2 D$:** set $T := t$ and break.
   - **Else:** set $\alpha_t := \frac{1}{10 G_t}$, update $x^{(t+1)} := (1 - \alpha_t) x^{(t)} + \alpha_t y^{(t)}$, append $\pi_{\mathrm{hist}}[t+1] := \pi_{\mathrm{new}}$, $y_{\mathrm{hist}}[t+1] := y^{(t)}$, $\alpha_{\mathrm{hist}}[t] := \alpha_t$ (in $O(1)$ weight work), and increment $t \leftarrow t + 1$.
3. **Single $O(T)$ backward pass for exact mixture weights:**
   - Initialize $p := 1$. For $j = T, T - 1, \dots, 1$: set $w_j := p \cdot \alpha_{\mathrm{hist}}[j - 1]$ and $p \leftarrow p \cdot (1 - \alpha_{\mathrm{hist}}[j - 1])$. Set $w_0 := p$.
   - Return $\mathcal{L} := [(\pi_{\mathrm{hist}}[j],\, y_{\mathrm{hist}}[j],\, w_j)]_{j=0}^T$ and $x^{(T)}$.

---

**Lemma 2 (Convergence and Complexity of Scale-Invariant Frank–Wolfe).** *For every $D \ge 1$, every $\eta > 0$, and every absorbing model $\widehat{M}$:*
1. `FWDesign` *terminates in at most $T_{\mathrm{FW}} \le \left\lfloor 40 D \ln\!\left(1 + \frac{1}{\eta}\right) \right\rfloor$ iterations.*
2. *The output $\mathcal{L} = \{(\pi^{(j)}, x(\pi^{(j)}), w_j)\}_{j=1}^N$ satisfies $N \le T_{\mathrm{FW}} + 1$, $w_j > 0$, $\sum_{j=1}^N w_j = 1$, $x^{\mathrm{FW}} := \sum_{j=1}^N w_j x(\pi^{(j)})$, and*
   $$\forall \pi \in \Pi_{\mathrm{surv}}: \qquad \sum_{i=1}^D \frac{x(\pi)_i}{x^{\mathrm{FW}}_i + \eta} \le 2 D.$$
3. *Using strictly $\{+, -, \times, /, \le\}$ (zero logarithms or square roots), it performs at most $(T_{\mathrm{FW}} + 1) \cdot O(H S^2 A) = O\!\left(H S^2 A\bigl(1 + D \ln(1 + 1/\eta)\bigr)\right)$ operations.*

*Proof.*
Define $\Phi_\eta(x) := \sum_{i=1}^D \ln(x_i + \eta)$ on $[0, 1]^D$, so $\Phi_\eta(x) - \Phi_\eta(x^{(0)}) \le D \ln(1 + 1/\eta)$. At any non-stopping step $t$ ($G_t > 2 D \ge 2$), put $r_i := \frac{y^{(t)}_i + \eta}{x^{(t)}_i + \eta} > 0$ and $u_i := \alpha_t (r_i - 1)$ with $\alpha_t = \frac{1}{10 G_t} < \frac{1}{20}$, so $u_i > -\frac{1}{20} > -\frac{1}{2}$. Because $f(u) := \ln(1 + u) - u + u^2$ satisfies $f(0) = 0$ and $f'(u) = \frac{u(2u + 1)}{1 + u}$ (matching the sign of $u$ on $[-1/2, \infty)$), we have $\ln(1 + u) \ge u - u^2$ for all $u \ge -1/2$.

Moreover, $\sum_i r_i = G_t + \sum_i \frac{\eta}{x^{(t)}_i + \eta} \in [G_t,\, G_t + D]$, so $\sum_i (r_i - 1) \ge G_t - D > \frac{1}{2} G_t$ and $R_t := \sum_i r_i < \frac{3}{2} G_t$. Since $r_i > 0$, $(r_i - 1)^2 \le r_i^2 + 1$ and $\sum_i r_i^2 \le R_t^2 < \frac{9}{4} G_t^2$, yielding $\sum_i (r_i - 1)^2 < \frac{9}{4} G_t^2 + \frac{1}{2} G_t \le \frac{5}{2} G_t^2$. Applying $\ln(1 + u_i) \ge u_i - u_i^2$ coordinatewise to $(x^{(t+1)}_i + \eta)/(x^{(t)}_i + \eta) = 1 + u_i$ gives
$$\Phi_\eta(x^{(t+1)}) - \Phi_\eta(x^{(t)}) \ge \alpha_t \sum_{i=1}^D (r_i - 1) - \alpha_t^2 \sum_{i=1}^D (r_i - 1)^2 > \frac{1}{20} - \frac{1}{40} = \frac{1}{40}.$$
Telescoping yields $T \le \lfloor 40 D \ln(1 + 1/\eta) \rfloor$. Backward induction on Step 3 yields $w_j = \alpha_{j-1}\prod_{r=j}^{T-1}(1 - \alpha_r) > 0$ ($j \in [T]$) and $w_0 = \prod_{r=0}^{T-1}(1 - \alpha_r) > 0$, while forward induction on $x^{(t+1)} = (1 - \alpha_t) x^{(t)} + \alpha_t y^{(t)}$ confirms $\sum_{j=0}^T w_j = 1$ and $\sum_{j=0}^T w_j y_{\mathrm{hist}}[j] = x^{(T)}$. Stopping gives $G_T \le 2 D$. Each iteration costs $O(H S^2 A + D) = O(H S^2 A)$ operations and Step 3 costs $O(T)$ operations. $\square$

---

### Algorithm 3: Exact RREF Carathéodory Reduction `CaratheodoryReduce(L, D)`
Given $\mathcal{L} = \{(\pi^{(j)}, v^{(j)}, w_j)\}_{j=1}^N$ with $v^{(j)} \in \mathbb{R}^D$, $w_j > 0$, $\sum_{j=1}^N w_j = 1$:
1. Initialize active list $\mathcal{S}_{\mathrm{act}} := []$.
2. For each $(\pi^{(j)}, v^{(j)}, w_j)$ in $\mathcal{L}$:
   - Append $(\pi^{(j)}, v^{(j)}, w_j)$ to $\mathcal{S}_{\mathrm{act}}$.
   - While $|\mathcal{S}_{\mathrm{act}}| > D + 1$ (say $|\mathcal{S}_{\mathrm{act}}| = q = D + 2$):
     - Form the $(D + 1) \times q$ matrix $M$ whose $r$-th column is $(v^{(r)}, 1)^\top \in \mathbb{R}^{D+1}$ and reduce $M$ to Reduced Row Echelon Form (RREF) by Gaussian elimination with partial pivoting (using strictly $\{+, -, \times, /, \le\}$).
     - Since $M$ has $D + 1$ rows and $q = D + 2$ columns, there are $k \le D + 1 < q$ pivot columns, so a free column $c^\star \in [q]$ exists. Set $\lambda_{c^\star} := 1$, $\lambda_c := 0$ for all other free columns $c \ne c^\star$, and $\lambda_{c_i} := -M^{\mathrm{RREF}}_{i, c^\star}$ for each pivot row $i \in [k]$ with pivot column $c_i$. Then $M \lambda = 0$ identically and $\{r : \lambda_r > 0\}$ is nonempty (containing $c^\star$).
     - Set $\theta := \min_{r : \lambda_r > 0} (w_r / \lambda_r) > 0$, update $w_r \leftarrow w_r - \theta \lambda_r \ge 0$, and delete all entries with $w_r = 0$ (at least one entry is deleted).
3. Return $\mathcal{S}_{\mathrm{act}}$.

---

**Lemma 3 (Exact Carathéodory Compression and Deterministic Block Rounding).** *Let $\mathcal{L}$ be the output of `FWDesign` with $N \le T_{\mathrm{FW}} + 1$ entries and convex combination $x^{\mathrm{FW}} = \sum_{j=1}^N w_j x(\pi^{(j)})$.*
1. `CaratheodoryReduce(L, D)` *outputs $m \le D + 1$ entries $\{(\widetilde{\pi}^{(j)}, x(\widetilde{\pi}^{(j)}), \widetilde{w}_j)\}_{j=1}^m$ with $\widetilde{w}_j > 0$, $\sum_{j=1}^m \widetilde{w}_j = 1$, and $\sum_{j=1}^m \widetilde{w}_j x(\widetilde{\pi}^{(j)}) = x^{\mathrm{FW}}$ exactly, using at most $O(N D^3)$ arithmetic operations and comparisons.*
2. *(Uniform-Slot Weight Rounding)* *Set $M_{\mathrm{slots}} := 2(D + 1)$ and $k_j := \lceil (D + 1)\widetilde{w}_j \rceil \in \mathbb{Z}_{\ge 1}$ for $j \in [m]$. Then $\sum_{j=1}^m k_j \le M_{\mathrm{slots}}$. Adding the nonnegative slack $M_{\mathrm{slots}} - \sum_{j=1}^m k_j$ to $k_1$ gives positive integers summing to $M_{\mathrm{slots}}$ with $\frac{k_j}{M_{\mathrm{slots}}} \ge \frac{1}{2}\widetilde{w}_j$ for all $j \in [m]$.*
3. *(Block Deployment Guarantee)* *Suppose $L \ge 2 M_{\mathrm{slots}}$ episodes are partitioned into $M_{\mathrm{slots}}$ pre-scheduled blocks of length $\ell = \lfloor L / M_{\mathrm{slots}} \rfloor$ (with the $L \bmod M_{\mathrm{slots}}$ remainder episodes attached to block $1$), and $\widetilde{\pi}^{(j)}$ is deployed on $k_j$ consecutive blocks ($j = 1, \dots, m$). Then policy switches occur at most $m - 1 \le D$ times, solely at pre-scheduled boundaries, and the empirical episode-weighted mixture $\mu_{\mathrm{dep}}$ satisfies, for every transition model $M$ and every coordinate,*
   $$d^{\mu_{\mathrm{dep}}}(M) \ge \frac{1}{4} \sum_{j=1}^m \widetilde{w}_j d^{\widetilde{\pi}^{(j)}}(M).$$

*Proof.*
**1.** Processing input entries sequentially maintains the streaming prefix-sum invariant that $|\mathcal{S}_{\mathrm{act}}| \le D + 1$, every active weight is strictly positive, and $\sum_{r \in \mathcal{S}_{\mathrm{act}}} w_r = \sum_{j=1}^J w^{\mathrm{init}}_j$, $\sum_{r \in \mathcal{S}_{\mathrm{act}}} w_r v^{(r)} = \sum_{j=1}^J w^{\mathrm{init}}_j v^{\mathrm{init}, (j)}$ after $J$ insertions. Because $M \lambda = 0$ enforces $\sum_r \lambda_r = 0$ and $\sum_r \lambda_r v^{(r)} = 0$, updating $w_r \leftarrow w_r - \theta \lambda_r$ preserves both sums identically while keeping $w_r \ge 0$ and zeroing out at least one active entry. At most $N$ RREF calls occur, each taking $O(D^3)$ operations.

**2.** Since $\lceil y \rceil < y + 1$ and $m \le D + 1$, $\sum_{j=1}^m k_j < (D + 1)\sum_j \widetilde{w}_j + m \le 2(D + 1) = M_{\mathrm{slots}}$, so the integer sum is at most $M_{\mathrm{slots}} - 1$. Adding the nonnegative slack to $k_1$ preserves $k_j \ge (D + 1)\widetilde{w}_j$, giving $k_j / M_{\mathrm{slots}} \ge \frac{1}{2}\widetilde{w}_j$.

**3.** Since $L \ge 2 M_{\mathrm{slots}}$, $\ell = \lfloor L / M_{\mathrm{slots}} \rfloor \ge \frac{L}{M_{\mathrm{slots}}} - 1 \ge \frac{L}{2 M_{\mathrm{slots}}}$. Thus $\widetilde{\pi}^{(j)}$ runs for at least $k_j \ell \ge \frac{L}{4}\widetilde{w}_j$ episodes, establishing $d^{\mu_{\mathrm{dep}}}(M) \ge \frac{1}{4}\sum_{j=1}^m \widetilde{w}_j d^{\widetilde{\pi}^{(j)}}(M)$ coordinatewise. $\square$

---

**Corollary 4 (Stage-Forked Deployment in Phase A).** *In stage $h \in [H - 1]$ of Phase A (length $L^{\mathrm{A}}_m \ge 2 B_{\mathrm{A, stage}} = 4(S + 1) A$), let $\{(\widetilde{\pi}^{(j)}, x(\widetilde{\pi}^{(j)}), \widetilde{w}_j)\}_{j=1}^m$ ($m \le S + 1$) and integer counts $k_1, \dots, k_m$ ($\sum_{j=1}^m k_j = 2(S + 1)$) come from `FWDesign` (state mode, $D = S$) and `CaratheodoryReduce` + rounding, and let $\nu_h := \sum_{j=1}^m \widetilde{w}_j \widetilde{\pi}^{(j)}$. Enumerate each nonempty surviving set $\mathcal{A}_m(h, s) = \{a_1(s), \dots, a_{|\mathcal{A}_m(h, s)|}(s)\}$ and for $j \in [m]$, $r \in [A]$ define $\widetilde{\pi}^{(j, r)} \in \Pi_m$ by*
$$\widetilde{\pi}^{(j, r)}_t(s) := \begin{cases} \widetilde{\pi}^{(j)}_t(s) & \text{if } t \ne h, \\ a_{\min(r,\, |\mathcal{A}_m(h, s)|)}(s) & \text{if } t = h. \end{cases}$$
*Deploying each $\widetilde{\pi}^{(j, r)}$ on $k_j$ consecutive blocks of the $B_{\mathrm{A, stage}}$ pre-scheduled blocks (length at least $\ell^{\mathrm{A}}_m$, with remainder attached to block $1$) uses $\sum_{j=1}^m \sum_{r=1}^A k_j = B_{\mathrm{A, stage}}$ blocks, switches only at pre-scheduled boundaries, and produces an episode-weighted mixture $\mu^{\mathrm{A}}_h$ satisfying, for every absorbing MDP $\widetilde{M} = M(P, \mathcal{K})$, every $s \in \mathcal{S}$, and every $a \in \mathcal{A}_m(h, s)$,*
$$d^{\mu^{\mathrm{A}}_h}_h(s, a; P) \ge d^{\mu^{\mathrm{A}}_h}_h(s, a; \widetilde{M}) \ge \frac{1}{4 A} d^{\nu_h}_h(s; \widetilde{M}).$$

*Proof.* Each $\widetilde{\pi}^{(j, r)}$ agrees with $\widetilde{\pi}^{(j)}$ on stages $1, \dots, h - 1$, so $d^{\widetilde{\pi}^{(j, r)}}_h(s; \widetilde{M}) = d^{\widetilde{\pi}^{(j)}}_h(s; \widetilde{M})$, and every $a \in \mathcal{A}_m(h, s)$ is selected for at least one $r \in [A]$. Since $\ell^{\mathrm{A}}_m \ge \frac{L^{\mathrm{A}}_m}{2 B_{\mathrm{A, stage}}} = \frac{L^{\mathrm{A}}_m}{4(S+1)A}$, each $\widetilde{\pi}^{(j, r)}$ runs for at least $k_j \ell^{\mathrm{A}}_m \ge \frac{L^{\mathrm{A}}_m}{4 A} \widetilde{w}_j$ episodes. Summing over $j$ and applying absorbing monotonicity yields the claim. $\square$

---

## 6. Complete Algorithm: `B-LAE-GOpt`

### Algorithm 4: `B-LAE-GOpt(K, H, S, A, s_1, r, delta)`
**Pre-play setup:**
1. Compute $\iota := \lceil \log_2(12 H S^2 A K^2 / \delta) \rceil$ and $T_{\mathrm{N}} := \lceil \log_2(3 H S K \iota) \rceil + 10$ via repeated doubling (note $\iota \ge \ln(12 H S^2 A K^2 / \delta) > 6.64 > 1$).
2. Run `BuildSchedule(K, H, S, A)` to obtain the deterministic epoch partition $(K_1, \dots, K_M)$ and pre-scheduled boundary set $U \subseteq \{2, \dots, K\}$.
3. **Trivial regime ($H K \le \underline{R}_0 + 2$):** Deploy a single fixed deterministic Markov policy $\pi_1$ for all $K$ episodes and halt.
4. Initialize surviving sets $\mathcal{A}_1(h, s) := \mathcal{A}$ for all $(h, s) \in [H] \times \mathcal{S}$, and set the exact integer thresholds
   $$N^{\mathrm{A}}_{\mathrm{min}} := 178 H^2 S^2 \iota, \qquad N^{\mathrm{B}}_{\mathrm{min}} := H^3 S \iota$$
   (noting $24 e^2 \approx 177.337 < 178 < 184.726 \approx 25 e^2$, so $24 e^2 H^2 S^2 \iota \le N^{\mathrm{A}}_{\mathrm{min}} \le 25 e^2 H^2 S^2 \iota$).

**Exploration Epochs $m = 1, 2, \dots, M - 1$:**
5. **Phase A (Stage-wise absorbing model construction, $(H - 1) L^{\mathrm{A}}_m$ episodes):**
   Set $\eta^{\mathrm{A}}_m := \frac{32 A \iota}{L^{\mathrm{A}}_m}$. For $h = 1, \dots, H - 1$:
   - Let $\widehat{M}^{\mathrm{A}}_{m, < h}$ be the empirical absorbing MDP defined on stages $1, \dots, h - 1$ by $(\widehat{P}^{\mathrm{A}, (m)}_t, \mathcal{K}^{\mathrm{A}, (m)}_t)_{t < h}$.
   - Run `FWDesign`($\widehat{M}^{\mathrm{A}}_{m, < h}$, $\mathcal{A}_m$, state mode at stage $h$, $\eta^{\mathrm{A}}_m$), `CaratheodoryReduce` ($D = S$), uniform-slot rounding to $2(S + 1)$ slots, and Corollary 4 forking into $B_{\mathrm{A, stage}} = 2(S + 1) A$ blocks.
   - Execute this deterministic block schedule over the $L^{\mathrm{A}}_m$ episodes of stage $h$.
   - Using **only** trajectories from stage $h$ of Phase A of epoch $m$, compute counts $N^{\mathrm{A}, (m)}_h(s, a)$ and transition counts $N^{\mathrm{A}, (m)}_h(s, a, s')$, set $\mathcal{K}^{\mathrm{A}, (m)}_h := \{(s, a) \in \mathcal{S} \times \mathcal{A} : N^{\mathrm{A}, (m)}_h(s, a) \ge N^{\mathrm{A}}_{\mathrm{min}}\}$, and set $\widehat{P}^{\mathrm{A}, (m)}_h(s' \mid s, a) := N^{\mathrm{A}, (m)}_h(s, a, s') / N^{\mathrm{A}, (m)}_h(s, a)$ on $\mathcal{K}^{\mathrm{A}, (m)}_h$.
   Let $\widehat{M}^{\mathrm{A}}_m := M(\widehat{P}^{\mathrm{A}, (m)}, \mathcal{K}^{\mathrm{A}, (m)})$.

6. **Phase B (Joint G-optimal exploration on $\widehat{M}^{\mathrm{A}}_m$, $L^{\mathrm{B}}_m$ episodes):**
   Set $\eta^{\mathrm{B}}_m := \frac{32 \iota}{L^{\mathrm{B}}_m}$.
   - Run `FWDesign`($\widehat{M}^{\mathrm{A}}_m$, $\mathcal{A}_m$, joint mode on $\mathcal{K}^{\mathrm{A}, (m)}$, $\eta^{\mathrm{B}}_m$), `CaratheodoryReduce` ($D = (H - 1) S A$), and uniform-slot rounding onto $B_{\mathrm{B}} = 2((H - 1) S A + 1)$ blocks per Lemma 3.
   - Execute this deterministic block schedule over the $L^{\mathrm{B}}_m$ episodes of Phase B.
   - Using **only** trajectories from Phase B of epoch $m$, compute counts $N^{\mathrm{B}, (m)}_h(s, a)$ and $N^{\mathrm{B}, (m)}_h(s, a, s')$ for all $h \in [H - 1]$, set $\mathcal{K}^{(m)}_h := \{(s, a) \in \mathcal{K}^{\mathrm{A}, (m)}_h : N^{\mathrm{B}, (m)}_h(s, a) \ge N^{\mathrm{B}}_{\mathrm{min}}\}$, and set $\widehat{P}^{\mathrm{B}, (m)}_h(s' \mid s, a) := N^{\mathrm{B}, (m)}_h(s, a, s') / N^{\mathrm{B}, (m)}_h(s, a)$ on $\mathcal{K}^{(m)}_h$.

7. **Empirical-Bernstein Backward Induction & Local Action Elimination:**
   - At $h = H$: set $\underline{Q}^{(m)}_H(s, a) := \overline{Q}^{(m)}_H(s, a) := r_H(s, a)$ and $\underline{V}^{(m)}_H(s) := \overline{V}^{(m)}_H(s) := \max_{a \in \mathcal{A}_m(H, s)} r_H(s, a)$.
   - For $h = H - 1, \dots, 1$ and each $(s, a) \in \mathcal{S} \times \mathcal{A}$:
     - If $(s, a) \in \mathcal{K}^{(m)}_h$, with $n := N^{\mathrm{B}, (m)}_h(s, a) \in [N^{\mathrm{B}}_{\mathrm{min}}, K]$ and $\widehat{p} := \widehat{P}^{\mathrm{B}, (m)}_h(\cdot \mid s, a)$:
       - Compute $X := \frac{4 S \iota \cdot \mathrm{Var}_{\widehat{p}}(\underline{V}^{(m)}_{h+1})}{n}$, $\varepsilon := \frac{H S \iota}{n}$, and $\widetilde{X} := X + \varepsilon^2$.
       - Run **fixed-iteration regularized Newton** `SqrtUpper`$(X, \varepsilon, T_{\mathrm{N}})$: initialize $y_0 := \max(1, \widetilde{X})$, perform exactly $T_{\mathrm{N}}$ updates $y_{t+1} := \frac{1}{2}(y_t + \widetilde{X} / y_t)$ for $t = 0, \dots, T_{\mathrm{N}} - 1$ (zero stopping test, $y_t \ge \varepsilon > 0$ strictly), and set $\widehat{\sigma}^{(m)}_h(s, a) := y_{T_{\mathrm{N}}}$.
       - Set
         $$b^{(m)}_h(s, a) := \widehat{\sigma}^{(m)}_h(s, a) + \frac{1}{4 H}\left\langle \widehat{p},\, \overline{V}^{(m)}_{h+1} - \underline{V}^{(m)}_{h+1} \right\rangle + \frac{8 H^2 S \iota}{n},$$
         $$\underline{Q}^{(m)}_h(s, a) := \max\!\left(0,\, r_h(s, a) + \langle \widehat{p}, \underline{V}^{(m)}_{h+1} \rangle - b^{(m)}_h(s, a)\right),$$
         $$\overline{Q}^{(m)}_h(s, a) := \min\!\left(H,\, r_h(s, a) + \langle \widehat{p}, \overline{V}^{(m)}_{h+1} \rangle + b^{(m)}_h(s, a)\right).$$
     - If $(s, a) \notin \mathcal{K}^{(m)}_h$, set $\underline{Q}^{(m)}_h(s, a) := 0$ and $\overline{Q}^{(m)}_h(s, a) := H$.
     - Set $\underline{V}^{(m)}_h(s) := \max_{a \in \mathcal{A}_m(h, s)} \underline{Q}^{(m)}_h(s, a)$ and $\overline{V}^{(m)}_h(s) := \max_{a \in \mathcal{A}_m(h, s)} \overline{Q}^{(m)}_h(s, a)$.
   - For every $(h, s) \in [H] \times \mathcal{S}$, set $\mathcal{A}^{\mathrm{raw}}_{m+1}(h, s) := \{a \in \mathcal{A}_m(h, s) : \overline{Q}^{(m)}_h(s, a) \ge \underline{V}^{(m)}_h(s)\}$, and apply the defensive guard: $\mathcal{A}_{m+1}(h, s) := \mathcal{A}^{\mathrm{raw}}_{m+1}(h, s)$ if nonempty, else $\mathcal{A}_m(h, s)$.

**Final Exploitation Epoch $M$ ($K_M$ episodes):**
8. Select any single deterministic Markov policy $\pi_{\mathrm{final}} \in \Pi_M := \prod_{h, s} \mathcal{A}_M(h, s)$ and deploy $\pi_{\mathrm{final}}$ for all $K_M$ episodes of epoch $M$.

---

## 7. Independent-Tape Probability Space and Concentration

We couple the sequential episodic trajectory measure identically to the finite product space of **independent transition tapes**: for each epoch $m \in [M - 1]$, each phase $\mathrm{ph} \in \{\mathrm{A}, \mathrm{B}\}$, and each $(h, s, a) \in [H - 1] \times \mathcal{S} \times \mathcal{A}$, let $(Y^{(m, \mathrm{ph})}_{h, s, a, i})_{i=1}^K$ be independent draws from $P_h(\cdot \mid s, a)$, where the $i$-th visit to $(h, s, a)$ during phase $\mathrm{ph}$ (specifically stage $h$ for $\mathrm{ph} = \mathrm{A}$) of epoch $m$ transitions to $Y^{(m, \mathrm{ph})}_{h, s, a, i}$. (In `Solution.lean`, `tapeProb_event_eq_trajProb` formally proves the exact pushforward identity between this finite product measure and the sequential trajectory distribution `trajProb`.) For $n \in [K]$ and $s' \in \mathcal{S}$, define the prefix empirical probability
$$\widehat{p}^{(m, \mathrm{ph})}_{h, s, a, n}(s') := \frac{1}{n} \sum_{i=1}^n \mathbf{1}\!\left\{Y^{(m, \mathrm{ph})}_{h, s, a, i} = s'\right\}.$$

Conditioned on the history strictly before stage $h$ of Phase A (resp. before Phase B) of epoch $m$, the deployed policy schedule across the $L^{\mathrm{A}}_m$ (resp. $L^{\mathrm{B}}_m$) episodes is deterministic, so the visit indicators $\mathbf{1}\{(s_{k, h}, a_{k, h}) = (s, a)\}$ are conditionally independent Bernoullis with sum $N^{(\mathrm{ph}, m)}_h(s, a)$ and conditional mean $\mu^{(\mathrm{ph}, m)}_h(s, a) := L^{(\mathrm{ph})}_m d^{\mu^{(\mathrm{ph})}}_h(s, a; P)$.

Define the **good event** $\mathcal{E} := \mathcal{E}_{\mathrm{count}} \cap \mathcal{E}_{\mathrm{trans}}$, where:
- $\mathcal{E}_{\mathrm{count}}$: For all $m \in [M - 1]$, $\mathrm{ph} \in \{\mathrm{A}, \mathrm{B}\}$, and $(h, s, a) \in [H - 1] \times \mathcal{S} \times \mathcal{A}$,
  $$\mu^{(\mathrm{ph}, m)}_h(s, a) \ge 8 \iota \implies N^{(\mathrm{ph}, m)}_h(s, a) \ge \frac{1}{2}\mu^{(\mathrm{ph}, m)}_h(s, a).$$
- $\mathcal{E}_{\mathrm{trans}}$: For all $m \in [M - 1]$, $\mathrm{ph} \in \{\mathrm{A}, \mathrm{B}\}$, $(h, s, a, s') \in [H - 1] \times \mathcal{S} \times \mathcal{A} \times \mathcal{S}$, and $n \in [K]$,
  $$\left|\widehat{p}^{(m, \mathrm{ph})}_{h, s, a, n}(s') - P_h(s' \mid s, a)\right| \le \sqrt{\frac{2 P_h(s' \mid s, a) \iota}{n}} + \frac{\iota}{n}.$$

---

**Lemma 5 (Probability of the Good Event).** *In the nontrivial regime ($H K > \underline{R}_0 + 2$), with $\iota = \lceil \log_2(12 H S^2 A K^2 / \delta) \rceil$, we have $\Pr(\mathcal{E}) \ge 1 - \delta$.*

*Proof.*
By the multiplicative Chernoff bound for independent Bernoullis, $\Pr(X < \frac{1}{2}\mu \mid \mathcal{F}) \le e^{-\mu / 8} \le e^{-\iota}$ whenever $\mu \ge 8 \iota$ (and $0$ when $\mu < 8\iota$). Taking expectations and union bounding over $2 (M - 1)(H - 1) S A$ tuples gives $\Pr(\mathcal{E}_{\mathrm{count}}^c) \le 2 (M - 1)(H - 1) S A e^{-\iota}$.

For each fixed $(m, \mathrm{ph}, h, s, a, s', n)$, let $Z_i := \mathbf{1}\{Y^{(m, \mathrm{ph})}_{h, s, a, i} = s'\} - p \in [-1, 1]$ with $p := P_h(s' \mid s, a)$ and $\mathrm{Var}(Z_i) = p(1 - p)$. For $t := \sqrt{2 n p(1 - p)\iota} + \iota$, Bernstein's inequality yields $\Pr\!\left(\left|\sum_{i=1}^n Z_i\right| > t\right) \le 2 e^{-\iota}$ since
$$\frac{t^2}{2(n p(1-p) + t / 3)} = \frac{2 n p(1-p)\iota + 2\iota\sqrt{2 n p(1-p)\iota} + \iota^2}{2 n p(1-p) + \frac{2}{3}\sqrt{2 n p(1-p)\iota} + \frac{2}{3}\iota} \ge \iota.$$
Using $\sqrt{2 n p(1 - p)\iota} \le \sqrt{2 n p \iota}$ and union bounding over $2 (M - 1)(H - 1) S^2 A K$ tuples gives $\Pr(\mathcal{E}_{\mathrm{trans}}^c) \le 4 (M - 1)(H - 1) S^2 A K e^{-\iota}$. In the nontrivial regime $K > 4096$, so $M - 1 \le \lceil \log_2\log_2 K \rceil + 9 \le K$, and thus
$$\Pr(\mathcal{E}^c) \le \bigl(2 (M - 1) H S A + 4 (M - 1) H S^2 A K\bigr) e^{-\iota} \le 6 (M - 1) H S^2 A K e^{-\iota} \le 12 H S^2 A K^2 e^{-\iota} \le \delta,$$
using $\iota \ge \log_2(12 H S^2 A K^2 / \delta) > \ln(12 H S^2 A K^2 / \delta)$. $\square$

---

**Lemma 6 (Consequences of $\mathcal{E}$).** *On $\mathcal{E}$, for every $m \in [M - 1]$, $\mathrm{ph} \in \{\mathrm{A}, \mathrm{B}\}$, and $(h, s, a) \in [H - 1] \times \mathcal{S} \times \mathcal{A}$:*
1. *(Two-sided count bounds)* $N^{(\mathrm{ph}, m)}_h(s, a) \ge \frac{1}{2}\mu^{(\mathrm{ph}, m)}_h(s, a) - 4 \iota$ *and* $\mu^{(\mathrm{ph}, m)}_h(s, a) \le 2 N^{(\mathrm{ph}, m)}_h(s, a) + 8 \iota$.
2. *(Pointwise transition bounds)* *Whenever $n := N^{(\mathrm{ph}, m)}_h(s, a) \ge 1$, writing $p := P_h(\cdot \mid s, a)$ and $\widehat{p} := \widehat{P}^{(\mathrm{ph}, m)}_h(\cdot \mid s, a)$, for every $s' \in \mathcal{S}$:*
   - (a) $|\widehat{p}(s') - p(s')| \le \sqrt{\frac{2 p(s') \iota}{n}} + \frac{\iota}{n}$ *and* $|\widehat{p}(s') - p(s')| \le \sqrt{\frac{4 \widehat{p}(s') \iota}{n}} + \frac{4 \iota}{n}$;
   - (b) $\widehat{p}(s') \le 2 p(s') + \frac{2 \iota}{n}$;
   - (c) $\widehat{p}(s') \le \left(1 + \frac{1}{4 H}\right) p(s') + \frac{3 H \iota}{n}$ *and* $\widehat{p}(s') \le \left(1 + \frac{1}{H}\right) p(s') + \frac{3 H \iota}{n}$;
   - (d) $p(s') \le \left(1 + \frac{1}{H}\right) \widehat{p}(s') + \frac{3 H \iota}{n}$.
3. *(Variance-weighted inner-product bounds)* *For every $V \in [0, H]^{\mathcal{S}}$,*
   $$\left|\langle \widehat{p} - p, V \rangle\right| \le \sqrt{\frac{4 S \iota \cdot \mathrm{Var}_{\widehat{p}}(V)}{n}} + \frac{4 H S \iota}{n}, \qquad \left|\langle \widehat{p} - p, V \rangle\right| \le \sqrt{\frac{2 S \iota \cdot \mathrm{Var}_{p}(V)}{n}} + \frac{H S \iota}{n}.$$

*Proof.*
**1.** Follows directly by splitting on $\mu \ge 8\iota$ vs. $\mu < 8\iota$. **2.** Since $n \in [K]$, $\widehat{p} = \widehat{p}^{(m, \mathrm{ph})}_{h, s, a, n}$, so the first bound of (a) is $\mathcal{E}_{\mathrm{trans}}$. By AM–GM:
- $\sqrt{2 p \iota / n} \le \frac{1}{2} p + \iota / n \implies p \le 2 \widehat{p} + 4 \iota / n$; substituting back and using $\sqrt{x + y} \le \sqrt{x} + \sqrt{y}$ gives $|\widehat{p} - p| \le \sqrt{4 \widehat{p} \iota / n} + (\sqrt{8} + 1)\iota/n \le \sqrt{4 \widehat{p} \iota / n} + 4\iota/n$, proving (a).
- $\sqrt{2 p \iota / n} \le p + \iota / (2 n) \implies \widehat{p} \le 2 p + \frac{3}{2}\iota/n \le 2 p + 2\iota/n$, proving (b).
- $\sqrt{2 p \iota / n} \le \frac{1}{4 H} p + \frac{2 H \iota}{n}$; adding $\iota / n \le H \iota / n$ (as $H \ge 2$) proves (c).
- $\sqrt{2 p \iota / n} \le \frac{1}{2 H} p + \frac{H \iota}{n} \implies (1 - \frac{1}{2 H}) p \le \widehat{p} + \frac{2 H \iota}{n}$; dividing by $1 - \frac{1}{2 H}$ (using $\frac{1}{1 - 1/(2H)} \le 1 + \frac{1}{H}$ and $\frac{2}{1 - 1/(2H)} \le \frac{8}{3} < 3$ for $H \ge 2$) proves (d).

**3.** Centering $V$ at $\widehat{\mu} := \langle \widehat{p}, V \rangle \in [0, H]$ (so $|V(s') - \widehat{\mu}| \le H$) and applying (a) plus Cauchy–Schwarz over $s' \in \mathcal{S}$ gives the first bound; centering at $\mu := \langle p, V \rangle$ yields the second identically. $\square$

---

## 8. Absorbing-MDP Transfer Lemma and Phase A Analysis

Fix an exploration epoch $m \in [M - 1]$ on $\mathcal{E}$ and drop superscript $(m)$ in Sections 8–9: $\mathcal{K}^{\mathrm{A}}_t := \mathcal{K}^{\mathrm{A}, (m)}_t$, $N^{\mathrm{A}}_t := N^{\mathrm{A}, (m)}_t$, $\widehat{P}^{\mathrm{A}}_t := \widehat{P}^{\mathrm{A}, (m)}_t$, $\widehat{M}^{\mathrm{A}} := M(\widehat{P}^{\mathrm{A}}, \mathcal{K}^{\mathrm{A}})$, and $\widetilde{M}^{\mathrm{A}} := M(P, \mathcal{K}^{\mathrm{A}})$. Define the inverse-count potentials
$$\widehat{\Psi}^{\mathrm{A}}_h(\pi) := \sum_{t=1}^h \sum_{(s, a) \in \mathcal{K}^{\mathrm{A}}_t} \frac{d^\pi_t(s, a; \widehat{M}^{\mathrm{A}})}{N^{\mathrm{A}}_t(s, a)}, \qquad \Psi^{\mathrm{A}}_h(\pi) := \sum_{t=1}^h \sum_{(s, a) \in \mathcal{K}^{\mathrm{A}}_t} \frac{d^\pi_t(s, a; \widetilde{M}^{\mathrm{A}})}{N^{\mathrm{A}}_t(s, a)},$$
with $\widehat{\Psi}^{\mathrm{A}}_0 = \Psi^{\mathrm{A}}_0 := 0$, and let $\overline{\widehat{\Psi}}^{\mathrm{A}}_h := \max_{\pi \in \Pi_m} \widehat{\Psi}^{\mathrm{A}}_h(\pi)$.

---

**Lemma 7 (Two-Sided Absorbing-MDP Transition Transfer Lemma).** *On $\mathcal{E}$, fix $h \in [H - 1]$ and any $g : [h] \times \mathcal{S}^+ \times \mathcal{A} \to \mathbb{R}_{\ge 0}$ with $g_t(s_\dagger, a) = 0$. For every deterministic policy $\pi$:*
1. *If $V^\pi_t(\widetilde{M}^{\mathrm{A}}, g)(s) \le G_{\max}$ for all $t \in [h]$ and $s \in \mathcal{S}$, then*
   $$\sum_{t=1}^h \sum_{s \in \mathcal{S}, a} d^\pi_t(s, a; \widetilde{M}^{\mathrm{A}}) g_t(s, a) \le e \sum_{t=1}^h \sum_{s \in \mathcal{S}, a} d^\pi_t(s, a; \widehat{M}^{\mathrm{A}}) g_t(s, a) + 3 e H S G_{\max} \iota \cdot \widehat{\Psi}^{\mathrm{A}}_{h-1}(\pi).$$
2. *Symmetrically, if $V^\pi_t(\widehat{M}^{\mathrm{A}}, g)(s) \le G_{\max}$ for all $t \in [h]$ and $s \in \mathcal{S}$, then*
   $$\sum_{t=1}^h \sum_{s \in \mathcal{S}, a} d^\pi_t(s, a; \widehat{M}^{\mathrm{A}}) g_t(s, a) \le e \sum_{t=1}^h \sum_{s \in \mathcal{S}, a} d^\pi_t(s, a; \widetilde{M}^{\mathrm{A}}) g_t(s, a) + 3 e H S G_{\max} \iota \cdot \Psi^{\mathrm{A}}_{h-1}(\pi).$$
3. *Both bounds extend by linearity to any mixture $\nu = \sum_j w_j \pi^{(j)}$ when $G_{\max}$ bounds $V^{\pi^{(j)}}_t(\cdot, g)$ uniformly over $j$.*
4. *(Two-sided potential equivalence)* *Since $N^{\mathrm{A}}_{\mathrm{min}} \ge 24 e^2 H^2 S^2 \iota \ge 3 H^2 S \iota$, for every policy or mixture $\pi$ and every $h \in \{0, \dots, H - 1\}$,*
   $$\Psi^{\mathrm{A}}_h(\pi) \le 2 e\, \widehat{\Psi}^{\mathrm{A}}_h(\pi) \qquad \text{and} \qquad \widehat{\Psi}^{\mathrm{A}}_h(\pi) \le 2 e\, \Psi^{\mathrm{A}}_h(\pi).$$

*Proof.*
**1.** Put $V_t(s) := V^\pi_t(\widetilde{M}^{\mathrm{A}}, g)(s) \in [0, G_{\max}]$ ($V_t(s_\dagger) = 0$). For $t \in [h - 1]$, $s \in \mathcal{S}$, $a := \pi_t(s)$: if $(s, a) \notin \mathcal{K}^{\mathrm{A}}_t$, both models transition to $s_\dagger$ where $V_{t+1}(s_\dagger) = 0$; if $(s, a) \in \mathcal{K}^{\mathrm{A}}_t$, Lemma 6.2(d) yields
$$V_t(s) \le g_t(s, a) + \left(1 + \frac{1}{H}\right)\langle \widehat{P}^{\mathrm{A, abs}}_t(\cdot \mid s, a), V_{t+1} \rangle + \frac{3 H S G_{\max} \iota}{N^{\mathrm{A}}_t(s, a)}.$$
Setting $W_t := (1 + 1/H)^{t-1}\mathbb{E}_{\pi, \widehat{M}^{\mathrm{A}}}[V_t(s_t)]$, telescoping $W_t - W_{t+1}$ over $t = 1, \dots, h - 1$, adding $W_h$, and noting $(1 + 1/H)^{H-1} < e$ proves part 1. **2.** Symmetrically via Lemma 6.2(c). **3.** By linearity. **4.** Apply part 1 (resp. part 2) to $g_t(s, a) := \frac{1}{N^{\mathrm{A}}_t(s, a)}\mathbf{1}\{(s, a) \in \mathcal{K}^{\mathrm{A}}_t\}$ with $G_{\max} \le H / N^{\mathrm{A}}_{\mathrm{min}}$, obtaining $\Psi^{\mathrm{A}}_h(\pi) \le e\,\widehat{\Psi}^{\mathrm{A}}_h(\pi) + \frac{3 e H^2 S \iota}{N^{\mathrm{A}}_{\mathrm{min}}}\widehat{\Psi}^{\mathrm{A}}_{h-1}(\pi) \le 2 e\,\widehat{\Psi}^{\mathrm{A}}_h(\pi)$ and symmetrically. $\square$

---

**Lemma 8 (Phase A Coverage and Escape Bounds).** *On $\mathcal{E}$, for every exploration epoch $m \in [M - 1]$:*
1. *For every $h \in \{0, \dots, H - 1\}$,*
   $$\overline{\widehat{\Psi}}^{\mathrm{A}}_h \le \frac{65 e^2 h S A}{L^{\mathrm{A}}_m}, \qquad \text{and hence} \qquad \overline{\widehat{\Psi}}^{\mathrm{A}}_{H-1} \le \frac{65 e^2 H S A}{L^{\mathrm{A}}_m} \le \frac{260 e^2 H^2 S A}{K_m}.$$
2. *For every policy $\pi \in \Pi_m$,*
   $$p^{\mathrm{A}}_{\mathrm{abs}}(\pi) := \sum_{h=1}^{H-1} \sum_{(s, a) \notin \mathcal{K}^{\mathrm{A}}_h} d^\pi_h(s, a; \widetilde{M}^{\mathrm{A}}) \le \frac{6.2 \times 10^5\, H^4 S^3 A \iota}{K_m}.$$

*Proof.*
**Part 1.** We show $\overline{\widehat{\Psi}}^{\mathrm{A}}_h \le (1 + \frac{1}{H})\overline{\widehat{\Psi}}^{\mathrm{A}}_{h-1} + \frac{65 e S A}{L^{\mathrm{A}}_m}$ for each $h \in [H - 1]$, which unrolls from $\overline{\widehat{\Psi}}^{\mathrm{A}}_0 = 0$ to $\frac{65 e^2 h S A}{L^{\mathrm{A}}_m}$. Fix $h \in [H - 1]$ and let $\nu_h$ be the Carathéodory-compressed state-cover mixture of Corollary 4, satisfying $\sum_{s \in \mathcal{S}} \frac{d^\pi_h(s; \widehat{M}^{\mathrm{A}})}{d^{\nu_h}_h(s; \widehat{M}^{\mathrm{A}}) + \eta^{\mathrm{A}}_m} \le 2 S$ for all $\pi \in \Pi_m$, where $\eta^{\mathrm{A}}_m = \frac{32 A \iota}{L^{\mathrm{A}}_m}$. Applying Lemma 7.2–7.4 to $g = \mathbf{1}\{t = h, s' = s\}$ ($G_{\max} = 1$) gives
$$d^{\nu_h}_h(s; \widehat{M}^{\mathrm{A}}) \le e\, d^{\nu_h}_h(s; \widetilde{M}^{\mathrm{A}}) + 6 e^2 H S \iota\,\overline{\widehat{\Psi}}^{\mathrm{A}}_{h-1}. \tag{A1}$$
Partition $\mathcal{S}$ into $\mathcal{S}_{\mathrm{I}} := \{s \in \mathcal{S} : d^{\nu_h}_h(s; \widetilde{M}^{\mathrm{A}}) \ge 6 e H S \iota\,\overline{\widehat{\Psi}}^{\mathrm{A}}_{h-1} + \frac{32 A \iota}{L^{\mathrm{A}}_m}\ \text{and}\ d^{\nu_h}_h(s; \widehat{M}^{\mathrm{A}}) \ge \eta^{\mathrm{A}}_m\}$ and $\mathcal{S}_{\mathrm{II}} := \mathcal{S} \setminus \mathcal{S}_{\mathrm{I}}$. Fix $\pi \in \Pi_m$ and put $a_s := \pi_h(s) \in \mathcal{A}_m(h, s)$.
- On $\mathcal{S}_{\mathrm{I}}$: (A1) gives $d^{\nu_h}_h(s; \widehat{M}^{\mathrm{A}}) \le 2 e\, d^{\nu_h}_h(s; \widetilde{M}^{\mathrm{A}})$, Corollary 4 gives $\mu^{\mathrm{A}}_h(s, a_s) \ge \frac{L^{\mathrm{A}}_m}{4 A} d^{\nu_h}_h(s; \widetilde{M}^{\mathrm{A}}) \ge 8 \iota$, so on $\mathcal{E}_{\mathrm{count}}$, $N^{\mathrm{A}}_h(s, a_s) \ge \frac{L^{\mathrm{A}}_m}{32 e A}(d^{\nu_h}_h(s; \widehat{M}^{\mathrm{A}}) + \eta^{\mathrm{A}}_m)$, yielding a sum at most $\frac{32 e A}{L^{\mathrm{A}}_m} \cdot 2 S = \frac{64 e S A}{L^{\mathrm{A}}_m}$.
- On $\mathcal{S}_{\mathrm{II}}$: every $s \in \mathcal{S}_{\mathrm{II}}$ satisfies $d^{\nu_h}_h(s; \widehat{M}^{\mathrm{A}}) + \eta^{\mathrm{A}}_m \le 12 e^2 H S \iota\,\overline{\widehat{\Psi}}^{\mathrm{A}}_{h-1} + \frac{(32 e + 64) A \iota}{L^{\mathrm{A}}_m}$. Using $N^{\mathrm{A}}_h(s, a_s) \ge N^{\mathrm{A}}_{\mathrm{min}} \ge 24 e^2 H^2 S^2 \iota$ on $\mathcal{K}^{\mathrm{A}}_h$ and the G-optimal bound $\le 2 S$, the $\mathcal{S}_{\mathrm{II}}$ sum is at most $\frac{1}{H}\overline{\widehat{\Psi}}^{\mathrm{A}}_{h-1} + \frac{32 e + 64}{12 e^2}\frac{A}{H^2 S L^{\mathrm{A}}_m} \le \frac{1}{H}\overline{\widehat{\Psi}}^{\mathrm{A}}_{h-1} + \frac{e S A}{L^{\mathrm{A}}_m}$.

Adding $\widehat{\Psi}^{\mathrm{A}}_{h-1}(\pi)$ and taking the maximum over $\pi \in \Pi_m$ completes Part 1 (using $L^{\mathrm{A}}_m \ge K_m / (4 H)$ from Lemma 1.2(c)).

**Part 2.** Whenever $(s, a) \notin \mathcal{K}^{\mathrm{A}}_h$ and $a \in \mathcal{A}_m(h, s)$, $N^{\mathrm{A}}_h(s, a) < N^{\mathrm{A}}_{\mathrm{min}}$, so Corollary 4 and Lemma 6.1 give $\frac{L^{\mathrm{A}}_m}{4 A} d^{\nu_h}_h(s; \widetilde{M}^{\mathrm{A}}) \le 2 N^{\mathrm{A}}_{\mathrm{min}} + 8\iota \le 3 N^{\mathrm{A}}_{\mathrm{min}} \le 75 e^2 H^2 S^2 \iota$, hence $d^{\nu_h}_h(s; \widetilde{M}^{\mathrm{A}}) \le \frac{300 e^2 H^2 S^2 A \iota}{L^{\mathrm{A}}_m}$. Substituting this and Part 1 into (A1) gives $d^{\nu_h}_h(s; \widehat{M}^{\mathrm{A}}) + \eta^{\mathrm{A}}_m \le \frac{C_0 H^2 S^2 A \iota}{L^{\mathrm{A}}_m}$ where $C_0 := 300 e^3 + 390 e^4 + 32 < 27351$. Summing over $(s, a) \notin \mathcal{K}^{\mathrm{A}}_h$ yields $B_h(\pi) := \sum_{(s, a) \notin \mathcal{K}^{\mathrm{A}}_h} d^\pi_h(s, a; \widehat{M}^{\mathrm{A}}) \le \frac{2 C_0 H^2 S^3 A \iota}{L^{\mathrm{A}}_m}$. Applying Lemma 7.1 ($G_{\max} = 1$) and summing over $h \in [H - 1]$ with $1 / L^{\mathrm{A}}_m \le 4 H / K_m$ gives $p^{\mathrm{A}}_{\mathrm{abs}}(\pi) \le \frac{4(2 e C_0 + 195 e^3) H^4 S^3 A \iota}{K_m} \le \frac{6.2 \times 10^5 H^4 S^3 A \iota}{K_m}$. $\square$

---

## 9. Phase B Analysis and Empirical-Bernstein Action Elimination

Continue fixing an exploration epoch $m \in [M - 1]$ on $\mathcal{E}$, assuming inductively $\pi^\star \in \Pi_m$ (true at $m = 1$). Write $\mathcal{K}_h := \mathcal{K}^{(m)}_h$, $N^{\mathrm{B}}_h := N^{\mathrm{B}, (m)}_h$, $\widehat{P}_h := \widehat{P}^{\mathrm{B}, (m)}_h$, $\widetilde{M} := M(P, \mathcal{K})$, and let $\overline{\pi} \in \Pi_m$ be the deterministic greedy optimistic policy $\overline{\pi}_h(s) \in \arg\max_{a \in \mathcal{A}_m(h, s)} \overline{Q}_h(s, a)$. Set
$$D_h(s) := \overline{V}_h(s) - \underline{V}_h(s), \qquad G_h(s) := \overline{V}_h(s) - V^{\overline{\pi}}_h(s), \qquad W_h(s) := D_h(s) + G_h(s),$$
extended by $D_h(s_\dagger) = G_h(s_\dagger) = W_h(s_\dagger) := 0$.

---

**Lemma 9a (Fixed-Iteration Regularized Newton Bound).** *For every $h \in [H - 1]$ and $(s, a) \in \mathcal{K}_h$ (with $n = N^{\mathrm{B}}_h(s, a) \in [N^{\mathrm{B}}_{\mathrm{min}}, K]$, $\underline{V}_{h+1} \in [0, H]^{\mathcal{S}}$, $X = \frac{4 S \iota \cdot \mathrm{Var}_{\widehat{p}}(\underline{V}_{h+1})}{n}$, $\varepsilon = \frac{H S \iota}{n}$, and $T_{\mathrm{N}} = \lceil \log_2(3 H S K \iota) \rceil + 10$), `SqrtUpper`$(X, \varepsilon, T_{\mathrm{N}})$ keeps $y_t \ge \varepsilon > 0$ at every step, executes exactly $3 T_{\mathrm{N}} + 4 = O(\log(H S K \iota))$ field operations, and satisfies (with $\gamma := 1 + 2^{-10} = \frac{1025}{1024}$)*
$$\sqrt{X} \le \widehat{\sigma}_h(s, a) \le \gamma \sqrt{X} + \gamma \frac{H S \iota}{n}.$$

*Proof.*
Clearly $0 \le X \le 4 H^2 S \iota$ and $\frac{H S \iota}{K} \le \varepsilon \le H S \iota$, so $\varepsilon^2 \le \widetilde{X} := X + \varepsilon^2 \le 5 H^2 S^2 \iota^2$. Initializing $y_0 = \max(1, \widetilde{X}) \ge \sqrt{\widetilde{X}} \ge \varepsilon > 0$, AM–GM preserves $y_{t+1} = \frac{1}{2}(y_t + \widetilde{X}/y_t) \ge \sqrt{\widetilde{X}} \ge \max(\sqrt{X}, \varepsilon) > 0$. Setting $e_t := y_t - \sqrt{\widetilde{X}} \ge 0$, we have
$$e_{t+1} = \frac{e_t^2}{2 y_t} = \frac{e_t}{2}\cdot\frac{y_t - \sqrt{\widetilde{X}}}{y_t} \le \frac{1}{2} e_t \implies e_{T_{\mathrm{N}}} \le 2^{-T_{\mathrm{N}}} e_0 < 2^{-T_{\mathrm{N}}} y_0.$$
If $\widetilde{X} \le 1$, then $y_0 / \sqrt{\widetilde{X}} \le 1 / \varepsilon \le K < 3 H S K \iota$; if $\widetilde{X} > 1$, then $y_0 / \sqrt{\widetilde{X}} = \sqrt{\widetilde{X}} \le \sqrt{5} H S \iota < 3 H S K \iota$. Since $2^{T_{\mathrm{N}}} \ge 1024 \cdot 3 H S K \iota$, $e_{T_{\mathrm{N}}} \le 2^{-10}\sqrt{\widetilde{X}}$, and therefore $\sqrt{X} \le y_{T_{\mathrm{N}}} \le \gamma \sqrt{\widetilde{X}} \le \gamma \sqrt{X} + \gamma \varepsilon$. $\square$

---

**Lemma 9 (Optimism, Pessimism, and Survival of $\pi^\star$).** *On $\mathcal{E}$, assuming $\pi^\star \in \Pi_m$, for every $(h, s, a) \in [H] \times \mathcal{S} \times \mathcal{A}$:*
1. $0 \le \underline{Q}_h(s, a) \le Q^{\pi^\star}_h(s, a) \le \overline{Q}_h(s, a) \le H$ *and* $0 \le \underline{V}_h(s) \le V^{\pi^\star}_h(s) \le \overline{V}_h(s) \le H$.
2. $D_h(s), G_h(s) \in [0, H]$ *and* $W_h(s) \in [0, 2 H]$, *with* $D_H = G_H = W_H \equiv 0$.
3. $\pi^\star_h(s) \in \mathcal{A}^{\mathrm{raw}}_{m+1}(h, s) = \mathcal{A}_{m+1}(h, s)$ *(so the guard never triggers on $\mathcal{E}$ and $\pi^\star \in \Pi_{m+1}$), and $\mathcal{A}_{m+1}(H, s) = \{a \in \mathcal{A}_m(H, s) : r_H(s, a) = V^{\pi^\star}_H(s)\}$.*

*Proof.*
Backward induction on $h = H, \dots, 1$. Base $h = H$ is immediate since $\pi^\star_H(s) \in \mathcal{A}_m(H, s)$. For $h < H$, if $(s, a) \notin \mathcal{K}_h$ the $[0, H]$ fallback is trivial. If $(s, a) \in \mathcal{K}_h$, Lemma 6.3, Minkowski's triangle inequality on $0 \le V^{\pi^\star}_{h+1} - \underline{V}_{h+1} \le D_{h+1} \le H$, AM–GM, and Lemma 9a give
$$\left|\langle \widehat{p} - P_h(\cdot \mid s, a), V^{\pi^\star}_{h+1} \rangle\right| \le \sqrt{\frac{4 S \iota \cdot \mathrm{Var}_{\widehat{p}}(\underline{V}_{h+1})}{n}} + \sqrt{\frac{4 S \iota \cdot H \langle \widehat{p}, D_{h+1} \rangle}{n}} + \frac{4 H S \iota}{n} \le \widehat{\sigma}_h(s, a) + \frac{1}{4 H}\langle \widehat{p}, D_{h+1} \rangle + \frac{8 H^2 S \iota}{n} = b_h(s, a),$$
yielding $\underline{Q}_h \le Q^{\pi^\star}_h \le \overline{Q}_h$ and taking $\max_{a \in \mathcal{A}_m(h, s)}$ proves part 1. Parts 2 and 3 follow immediately since $\overline{Q}_h(s, \pi^\star_h(s)) \ge Q^{\pi^\star}_h(s, \pi^\star_h(s)) = V^{\pi^\star}_h(s) \ge \underline{V}_h(s)$. $\square$

---

**Lemma 10 (Coupled One-Step Bellman Recursion for $W_h$).** *On $\mathcal{E}$, with $\gamma = 1 + 2^{-10}$, for every $h \in [H - 1]$ and $(s, a) \in \mathcal{K}_h$ (writing $n = N^{\mathrm{B}}_h(s, a)$ and $p = P_h(\cdot \mid s, a)$):*
1. $\overline{Q}_h(s, a) - \underline{Q}_h(s, a) \le \left(1 + \frac{1}{H}\right)\langle p, D_{h+1} \rangle + \frac{9}{32 H}\langle p, W_{h+1} \rangle + 4 \gamma \sqrt{\frac{2 S \iota \cdot \mathrm{Var}_p(V^{\overline{\pi}}_{h+1})}{n}} + \frac{59 H^2 S \iota}{n}$.
2. $\overline{Q}_h(s, a) - Q^{\overline{\pi}}_h(s, a) \le \langle p, G_{h+1} \rangle + \frac{5}{8 H}\langle p, W_{h+1} \rangle + (1 + 2\gamma)\sqrt{\frac{2 S \iota \cdot \mathrm{Var}_p(V^{\overline{\pi}}_{h+1})}{n}} + \frac{33 H^2 S \iota}{n}$.
3. *Consequently, both $W_h(s)$ (at $a = \overline{\pi}_h(s)$ when $(s, \overline{\pi}_h(s)) \in \mathcal{K}_h$) and $\overline{Q}_h(s, a) - \underline{Q}_h(s, a)$ (for any $(s, a) \in \mathcal{K}_h$) are bounded by*
   $$\left(1 + \frac{2}{H}\right)\langle p, W_{h+1} \rangle + \min\!\left(2 H,\, 7.01\sqrt{\frac{2 S \iota \cdot \mathrm{Var}_p(V^{\overline{\pi}}_{h+1})}{n}} + \frac{92 H^2 S \iota}{n}\right).$$

*Proof.*
By Lemma 6.2(b), $\mathrm{Var}_{\widehat{p}}(\underline{V}_{h+1}) \le 2\,\mathrm{Var}_p(\underline{V}_{h+1}) + \frac{2 H^2 S \iota}{n}$. Since $|\underline{V}_{h+1} - V^{\overline{\pi}}_{h+1}| \le \min(H, W_{h+1})$, Minkowski's inequality, AM–GM, and Lemma 9a (with $\gamma / 8 = 1025 / 8192 < 9 / 64$) yield
$$\widehat{\sigma}_h(s, a) \le \gamma \sqrt{\frac{8 S \iota \cdot \mathrm{Var}_p(V^{\overline{\pi}}_{h+1})}{n}} + \frac{9}{64 H}\langle p, W_{h+1} \rangle + \gamma \frac{(16 H^2 + (2\sqrt{2} + 1) H) S \iota}{n}.$$
Combining with $\langle \widehat{p}, D_{h+1} \rangle \le (1 + \frac{1}{4 H})\langle p, D_{h+1} \rangle + \frac{3 H^2 S \iota}{n}$ (Lemma 6.2(c)) and $\gamma(16 + \frac{2\sqrt{2}+1}{2}) + \frac{3}{8} + 8 < 26.31 < 28$ (for $H \ge 2$) yields
$$b_h(s, a) \le \gamma \sqrt{\frac{8 S \iota \cdot \mathrm{Var}_p(V^{\overline{\pi}}_{h+1})}{n}} + \frac{9}{64 H}\langle p, W_{h+1} \rangle + \frac{1}{4 H}\left(1 + \frac{1}{4 H}\right)\langle p, D_{h+1} \rangle + \frac{28 H^2 S \iota}{n}. \tag{B3}$$
Substituting (B3) into $\overline{Q}_h - \underline{Q}_h \le \langle \widehat{p}, D_{h+1} \rangle + 2 b_h$ proves Part 1 (using $(1 + \frac{1}{2H})(1 + \frac{1}{4H}) \le 1 + \frac{1}{H}$). Substituting (B3) and Lemma 6.3 + Minkowski + AM–GM on $\langle \widehat{p} - p, \overline{V}_{h+1} \rangle$ into $\overline{Q}_h - Q^{\overline{\pi}}_h \le \langle p, G_{h+1} \rangle + \langle \widehat{p} - p, \overline{V}_{h+1} \rangle + b_h$ proves Part 2 (using $\frac{3}{8} + \frac{9}{64} = \frac{33}{64} < \frac{5}{8}$). Adding Parts 1 and 2 at $a = \overline{\pi}_h(s)$ (noting $1 + \frac{9}{32} + \frac{5}{8} = \frac{61}{32} < 2$ and $1 + 6\gamma < 7.01$) and capping by $2 H$ proves Part 3 for both $W_h(s)$ and $\overline{Q}_h(s, a) - \underline{Q}_h(s, a)$. $\square$

---

**Lemma 11 (Law of Total Variance).** *For any deterministic Markov policy $\sigma$ and any $h_0 \in [H - 1]$,*
$$\sum_{t=h_0}^{H-1} \sum_{s \in \mathcal{S}} d^\sigma_t(s; P)\,\mathrm{Var}_{P_t(\cdot \mid s, \sigma_t(s))}\bigl(V^\sigma_{t+1}\bigr) \le H^2.$$

*Proof.* Set $S_t := \sum_{j=t}^H r_j(s_j, \sigma_j(s_j)) \in [0, H]$. By the Markov property, $S_t - V^\sigma_t(s_t) = (S_{t+1} - V^\sigma_{t+1}(s_{t+1})) + (V^\sigma_{t+1}(s_{t+1}) - \mathbb{E}[V^\sigma_{t+1}(s_{t+1}) \mid s_t])$ has orthogonal summands. Squaring, taking expectations, and telescoping from $t = h_0$ to $H - 1$ (with $S_H = V^\sigma_H(s_H)$) yields $\sum_{t=h_0}^{H-1}\sum_s d^\sigma_t(s; P)\,\mathrm{Var}_{P_t}(V^\sigma_{t+1}) = \mathbb{E}_{\sigma, P}[(S_{h_0} - V^\sigma_{h_0}(s_{h_0}))^2] \le H^2$. $\square$

---

**Lemma 12 (Master Unrolling and Phase B Error Bound).** *On $\mathcal{E}$, fix $h_0 \in [H - 1]$ and any $\sigma \in \Pi_m$ agreeing with $\overline{\pi}$ on stages $h_0 + 1, \dots, H$. Let $f^\sigma_{h_0} : \mathcal{S}^+ \to [0, 2 H]$ satisfy $f^\sigma_{h_0}(s_\dagger) = 0$ and either (i) $\sigma_{h_0} = \overline{\pi}_{h_0}$ and $f^\sigma_{h_0} = W_{h_0}$ on $\mathcal{S}$, or (ii) $f^\sigma_{h_0}(s) = \overline{Q}_{h_0}(s, \sigma_{h_0}(s)) - \underline{Q}_{h_0}(s, \sigma_{h_0}(s))$ on $\mathcal{S}$. Then*
$$\sum_{s \in \mathcal{S}} d^\sigma_{h_0}(s; \widetilde{M})\, f^\sigma_{h_0}(s) \le \mathcal{B}_m := 10^4 \sqrt{\frac{H^3 S^2 A \iota}{K_m}} + 2 \times 10^7 \frac{H^5 S^3 A^2 \iota}{K_m}.$$
*Moreover, for every $\pi \in \Pi_m$,*
$$H \sum_{t=1}^{H-1} \sum_{(s, a) \notin \mathcal{K}_t} d^\pi_t(s, a; \widetilde{M}) \le \mathcal{B}_m.$$

*Proof.*
Set $f^\sigma_t := W_t$ for $t \in \{h_0 + 1, \dots, H\}$ ($f^\sigma_H \equiv 0$). Since $V^\sigma_{t+1} = V^{\overline{\pi}}_{t+1}$ for $t \ge h_0$, defining $\phi^\sigma_t(s, a)$ as the $\min(2 H, \dots)$ term in Lemma 10.3 on $\mathcal{K}_t$ and $2 H$ off $\mathcal{K}_t$ (and $0$ at $s_\dagger$), unrolling Lemma 10.3 on $\widetilde{M}$ with $(1 + 2/H)^{H-1} < e^2$ gives
$$\sum_{s \in \mathcal{S}} d^\sigma_{h_0}(s; \widetilde{M}) f^\sigma_{h_0}(s) \le e^2 \sum_{t=h_0}^{H-1} \sum_{s \in \mathcal{S}, a} d^\sigma_t(s, a; \widetilde{M})\,\phi^\sigma_t(s, a). \tag{U1}$$

Let $\mu^{\mathrm{raw}}$ be Phase B's Carathéodory-compressed mixture (Lemma 3.1), so $\sum_{(t, s, a) \in \mathcal{K}^{\mathrm{A}}} \frac{d^\sigma_t(s, a; \widehat{M}^{\mathrm{A}})}{d^{\mu^{\mathrm{raw}}}_t(s, a; \widehat{M}^{\mathrm{A}}) + \eta^{\mathrm{B}}_m} \le 2 H S A$ where $\eta^{\mathrm{B}}_m = \frac{32 \iota}{L^{\mathrm{B}}_m}$, and by Lemma 3.3 the deployed mixture satisfies $d^{\mu^{\mathrm{B}}}(P) \ge d^{\mu^{\mathrm{B}}}(\widetilde{M}^{\mathrm{A}}) \ge \frac{1}{4} d^{\mu^{\mathrm{raw}}}(\widetilde{M}^{\mathrm{A}})$. By Lemma 7.2–7.4 ($G_{\max} = 1$),
$$d^{\mu^{\mathrm{raw}}}_t(s, a; \widehat{M}^{\mathrm{A}}) \le e\, d^{\mu^{\mathrm{raw}}}_t(s, a; \widetilde{M}^{\mathrm{A}}) + 6 e^2 H S \iota\,\overline{\widehat{\Psi}}^{\mathrm{A}}_{H-1}. \tag{B4}$$
Set $\tau^{\mathrm{B}}_m := 6 e H S \iota\,\overline{\widehat{\Psi}}^{\mathrm{A}}_{H-1} + \frac{8 N^{\mathrm{B}}_{\mathrm{min}} + 32 \iota}{L^{\mathrm{B}}_m} \le \frac{31343 H^3 S^2 A \iota}{K_m}$ (by Lemma 8.1, $L^{\mathrm{B}}_m \ge K_m / 2$, $N^{\mathrm{B}}_{\mathrm{min}} = H^3 S \iota$, $S A \ge 4$) and
$$\mathcal{G}^{\mathrm{B}} := \left\{(t, s, a) \in \mathcal{K}^{\mathrm{A}} : d^{\mu^{\mathrm{raw}}}_t(s, a; \widetilde{M}^{\mathrm{A}}) \ge \tau^{\mathrm{B}}_m\ \text{and}\ d^{\mu^{\mathrm{raw}}}_t(s, a; \widehat{M}^{\mathrm{A}}) \ge \eta^{\mathrm{B}}_m\right\}.$$

- **On $\mathcal{G}^{\mathrm{B}}$:** By (B4), $d^{\mu^{\mathrm{raw}}}(\widehat{M}^{\mathrm{A}}) \le 2 e\, d^{\mu^{\mathrm{raw}}}(\widetilde{M}^{\mathrm{A}})$; expected visits satisfy $\mu^{\mathrm{B}}_t(s, a) \ge \frac{L^{\mathrm{B}}_m}{4}\tau^{\mathrm{B}}_m \ge 2 N^{\mathrm{B}}_{\mathrm{min}} + 8\iota \ge 8\iota$, so on $\mathcal{E}_{\mathrm{count}}$, $N^{\mathrm{B}}_t(s, a) \ge N^{\mathrm{B}}_{\mathrm{min}}$ (proving $\mathcal{G}^{\mathrm{B}} \subseteq \mathcal{K}$) and $N^{\mathrm{B}}_t(s, a) \ge \frac{L^{\mathrm{B}}_m}{32 e}(d^{\mu^{\mathrm{raw}}}_t(s, a; \widehat{M}^{\mathrm{A}}) + \eta^{\mathrm{B}}_m)$. Hence $\sum_{\mathcal{G}^{\mathrm{B}}} \frac{d^\sigma_t(s, a; \widehat{M}^{\mathrm{A}})}{N^{\mathrm{B}}_t(s, a)} \le \frac{128 e H S A}{K_m}$. Applying Lemma 7.1 with $G_{\max} \le \frac{H}{N^{\mathrm{B}}_{\mathrm{min}}} = \frac{1}{H^2 S \iota}$ and Lemma 8.1 yields
  $$\sum_{(t, s, a) \in \mathcal{G}^{\mathrm{B}}} \frac{d^\sigma_t(s, a; \widetilde{M})}{N^{\mathrm{B}}_t(s, a)} \le \frac{C_{\Psi, \mathrm{B}}\, H S A}{K_m}, \qquad C_{\Psi, \mathrm{B}} := 128 e^2 + 780 e^3 < 16613.$$
  Cauchy–Schwarz plus Lemma 11 (Law of Total Variance) bounds the variance sum on $\mathcal{G}^{\mathrm{B}}$ by $7.01\sqrt{2 C_{\Psi, \mathrm{B}}}\sqrt{H^3 S^2 A \iota / K_m}$, and the $92 H^2 S \iota / N^{\mathrm{B}}$ sum by $92 C_{\Psi, \mathrm{B}} H^3 S^2 A \iota / K_m$.
- **Off $\mathcal{G}^{\mathrm{B}}$:** Outside $\mathcal{K}^{\mathrm{A}}$, Lemma 8.2 bounds $2 H \sum_{(t, s, a) \notin \mathcal{K}^{\mathrm{A}}} d^\sigma_t(s, a; \widetilde{M}) \le \frac{1.24 \times 10^6 H^5 S^3 A \iota}{K_m}$. On $\mathcal{K}^{\mathrm{A}} \setminus \mathcal{G}^{\mathrm{B}}$, (B4) gives $d^{\mu^{\mathrm{raw}}}(\widehat{M}^{\mathrm{A}}) + \eta^{\mathrm{B}}_m \le 2 e \tau^{\mathrm{B}}_m + 2 \eta^{\mathrm{B}}_m$, so the G-optimal bound gives $\sum_{\mathcal{K}^{\mathrm{A}} \setminus \mathcal{G}^{\mathrm{B}}} d^\sigma_t(s, a; \widehat{M}^{\mathrm{A}}) \le \frac{3.41 \times 10^5 H^4 S^3 A^2 \iota}{K_m}$. Transferring via Lemma 7.1 ($G_{\max} \le H$) and using $S A \ge 4$ yields $2 H \sum_{\mathcal{K}^{\mathrm{A}} \setminus \mathcal{G}^{\mathrm{B}}} d^\sigma_t(s, a; \widetilde{M}) \le \frac{1.87 \times 10^6 H^5 S^3 A^2 \iota}{K_m}$.

Multiplying by $e^2$ in (U1) and checking $e^2 \cdot 7.01\sqrt{2 C_{\Psi, \mathrm{B}}} < 9442 < 10^4$ and $e^2(\frac{92 C_{\Psi, \mathrm{B}}}{16} + \frac{1.24 \times 10^6}{2} + 1.87 \times 10^6) < 1.92 \times 10^7 < 2 \times 10^7$ proves the first inequality. Since $\mathcal{G}^{\mathrm{B}} \subseteq \mathcal{K}$, the complement bound immediately implies the second inequality for all $\pi \in \Pi_m$. $\square$

---

**Lemma 13 (Per-Epoch Regret Bound for $\Pi_{m+1}$).** *On $\mathcal{E}$, assuming $\pi^\star \in \Pi_m$, every deterministic Markov policy $\pi \in \Pi_{m+1}$ satisfies*
$$V^{\pi^\star} - V^\pi \le 3 H \mathcal{B}_m = 3 \times 10^4 \sqrt{\frac{H^5 S^2 A \iota}{K_m}} + 6 \times 10^7 \frac{H^6 S^3 A^2 \iota}{K_m}.$$

*Proof.*
For $\pi \in \Pi_{m+1} \subseteq \Pi_m$, unrolling $e_h(s) := V^{\pi^\star}_h(s) - V^\pi_h(s) \in [0, H]$ on $\widetilde{M}$ (with $e_H \equiv 0$ by Lemma 9.3) gives the stopped Performance Difference inequality
$$V^{\pi^\star} - V^\pi \le \sum_{h=1}^{H-1} \sum_{(s, a) \in \mathcal{K}_h} d^\pi_h(s, a; \widetilde{M})\bigl(V^{\pi^\star}_h(s) - Q^{\pi^\star}_h(s, a)\bigr) + H \sum_{h=1}^{H-1} \sum_{(s, a) \notin \mathcal{K}_h} d^\pi_h(s, a; \widetilde{M}).$$
Since $\overline{Q}_h(s, \pi_h(s)) \ge \underline{V}_h(s)$ on $\Pi_{m+1}$ (guard never triggers on $\mathcal{E}$) and $\underline{Q}_h \le Q^{\pi^\star}_h$, $V^{\pi^\star}_h \le \overline{V}_h$, we have $V^{\pi^\star}_h(s) - Q^{\pi^\star}_h(s, a) \le W_h(s) + (\overline{Q}_h(s, a) - \underline{Q}_h(s, a))$. For each $h_0 \in [H - 1]$, rectangularity of $\Pi_m$ guarantees that both switched policies
- $\sigma^{(h_0, 0)}$ ($\pi$ on stages $1, \dots, h_0 - 1$ and $\overline{\pi}$ on $h_0, \dots, H$) and
- $\sigma^{(h_0, 1)}$ ($\pi$ on stages $1, \dots, h_0$ and $\overline{\pi}$ on $h_0 + 1, \dots, H$)

belong to $\Pi_m$ and share $d^\pi_{h_0}(\cdot; \widetilde{M})$. Applying Lemma 12(i) to $\sigma^{(h_0, 0)}$, Lemma 12(ii) to $\sigma^{(h_0, 1)}$, and Lemma 12's escape bound yields $V^{\pi^\star} - V^\pi \le 2(H - 1)\mathcal{B}_m + \mathcal{B}_m \le 3 H \mathcal{B}_m$. $\square$

---

## 10. Proof of Theorem 1

**Part 1 (Pre-scheduled deterministic switches, every run).** `BuildSchedule(K, H, S, A)` fixes $U \subseteq \{2, \dots, K\}$ before play using only $(K, H, S, A)$. Because the defensive guard keeps $\mathcal{A}_m(h, s)$ nonempty on every trajectory, `B-LAE-GOpt` deploys a single deterministic Markov policy table across each block between consecutive boundaries of $U$, so every switch satisfies $k \in U$ and Lemma 1.3 gives $N_{\mathrm{switch}} \le |U| \le 66\, H S A (1 + \ln\ln T)$.

**Part 2 (High-probability regret bound).** In the trivial regime ($H K \le \underline{R}_0 + 2$), every trajectory satisfies $R_K \le H K \le 2 R_0$, strictly below the stated bound (whose prefactor exceeds $6 \times 10^7$), so the bound holds with probability $1 \ge 1 - \delta$. In the nontrivial regime, $\Pr(\mathcal{E}) \ge 1 - \delta$ by Lemma 5. On $\mathcal{E}$, induction via Lemma 9.3 yields $\pi^\star \in \Pi_m$ for all $m \in [M]$. Epoch $1$ incurs regret at most $H K_1 \le R_0$ (Lemma 1.2(b)). For every subsequent epoch $m \in \{2, \dots, M\}$, every deployed policy belongs to $\Pi_m$, so Lemmas 13 and 1.2(b) yield
$$\sum_{k \in \text{epoch } m} \bigl(V^\star - V^{\pi_k}\bigr) \le K_m \left(3 \times 10^4 \frac{D_1\sqrt{\iota}}{\sqrt{K_{m-1}}} + 6 \times 10^7 \frac{D_2 \iota}{K_{m-1}}\right) \le \bigl(3 \times 10^4\sqrt{\iota} + 6 \times 10^7 \iota\bigr) R_0.$$
Summing over $M \le \lceil \log_2\log_2 K \rceil + 10$ epochs (Lemma 1.2(d)) and pushing the event forward from `TapeSpace` to the exact sequential trajectory measure `trajProb` completes Part 2.

**Part 3 (Deterministic polynomial-time unit-cost work, every run).** Counting every operation in $\{+, -, \times, /, \le, <\}$ at unit cost:
- Repeated doubling computes $\iota$ and $T_{\mathrm{N}}$ in $O(\log(H S A K / \delta))$ operations.
- `BuildSchedule` performs $O(M \log(H S A K)) = O((1 + \log\log K)\log(H S A K))$ operations via exact binary-search `isqrt`, `i4rt`, and integer division.
- Trajectory recording and empirical transition estimation take $O(K H + M H S^2 A)$ operations.
- In each exploration epoch $m \in [M - 1]$:
  - *Phase A* ($H - 1$ stages, $D = S$, $\eta^{\mathrm{A}}_m \ge 32 / K$): `FWDesign` takes $O(H S^3 A \log K)$ operations per stage (Lemma 2), `CaratheodoryReduce` takes $O(S^4 \log K)$ (Lemma 3.1), binary-search slot rounding takes $O(S \log S)$, and materializing up to $(S + 1) A$ forked policy tables of size $H S$ takes $O(H S^2 A)$, totaling $O((H^2 S^3 A + H S^4)\log K)$ per epoch.
  - *Phase B* ($D = (H - 1) S A$, $\eta^{\mathrm{B}}_m \ge 32 / K$): `FWDesign` takes $O(H^2 S^3 A^2 \log K)$ operations, `CaratheodoryReduce` takes $O(H^4 S^4 A^4 \log K)$, and binary-search rounding takes $O(H S A \log(H S A))$.
  - *Empirical-Bernstein DP & elimination:* Evaluating $\langle \widehat{p}, \underline{V}_{h+1} \rangle$, $\mathrm{Var}_{\widehat{p}}(\underline{V}_{h+1})$, $\langle \widehat{p}, D_{h+1} \rangle$, and fixed-iteration `SqrtUpper` ($3 T_{\mathrm{N}} + 4$ field ops, Lemma 9a) over $(H - 1) S A$ tuples plus action elimination takes $O(H S^2 A + H S A \log(H S K \iota)) \le O(H S^2 A \log(H S K \iota))$ operations.

Summing over $M \le \lceil \log_2\log_2 K \rceil + 10$ epochs gives the explicit deterministic bound stated in Theorem 1.3 (and certified identically in `bLaeGOpt_totalWork_bound`). $\square$
