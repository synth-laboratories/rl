# Multi-Scale Slot Clogging in Capacity-Constrained Delayed Bandits

**No.** No randomized multi-armed bandit algorithm knowing only the arm count $K \ge 2$ and hard tracking capacity $C \ge 1$ can achieve the regret bound
$$R_T \le \widetilde O\!\left(\left(\frac{T(D + T)K}{C}\right)^{1/3} + \sqrt{(D + T)\log K}\right)$$
from [FRL-559](statement.md) across all deterministic horizons $T \ge 3$ and valid oblivious-adversary prefixes satisfying $0 \le d_t \le T$ and $C \le (D + T)/\sqrt{TK}$.

In fact, a far stronger impossibility holds: **for every fixed $K \ge 2$, every fixed $C \ge 1$, every $\varepsilon \in (0, 1)$, and every randomized learner $\mathcal{A}$**, there exist arbitrarily large horizons $T \ge 3$ and valid oblivious instances on which $\mathcal{A}$ suffers **linear expected regret**
$$R_T \ge (1 - \varepsilon)\left(1 - \frac{1}{K}\right) T,$$
while the target bound $B(T, D, K, C) := \big(T(D + T)K/C\big)^{1/3} + \sqrt{(D + T)\log K}$ is polynomially smaller than $T$. On geometric horizons $T_k = r^k$, $R_T / B(T, D, K, C) = \Omega_{K, C}(r^{1/3}) = \Omega_{K, C}(T^{1/(3M)})$, and on power-tower schedules with average delay $D / T \le T^\delta$ ($\delta \in (0, 1)$), $R_T / B(T, D, K, C) = \Omega_{K, C}(T^{(1-\delta)/3})$. Even when the constants and polylogarithmic exponent are allowed to depend arbitrarily on $(K, C, \mathcal{A})$, and even when all post-horizon arrivals are forbidden ($s + d_s \le T$), the target bound fails.

Sections 1–3 and the strict no-post-horizon strengthening in Section 4 (Remark 1) are fully formalized and machine-checked in [`Solution.lean`](Solution.lean) for both arbitrary probability-space randomized learners and causal behavioral Markov-kernel learners; see [the correspondence audit](review/scope.md). Section 4 (Remark 2) and Section 5 (tightness and boundary sensitivity) provide written extensions beyond the formal certificate.

---

## 1. Protocol and Learner Models

Fix $K \ge 2$ arms and a hard tracking capacity $C \ge 1$. An oblivious adversary fixes loss vectors $\ell_t \in [0, 1]^K$ and nonnegative integer delays $d_t \in \mathbb{Z}_{\ge 0}$ for rounds $t = 1, 2, \dots$. The learner knows only $(K, C)$, starts with an empty tracking set $O_1 = \emptyset$, and receives no horizon $T$, total delay $D = \sum_{t=1}^T d_t$, maximum delay $d_{\max}$, or peak backlog bound.

At each round $t \ge 1$:
1. Using only the observable history $H_{t-1}$ through the end of round $t - 1$, the learner selects an arm $I_t \in \{1, \dots, K\}$ and an admission decision $A_t \in \{0, 1\}$.
2. New admissions precede all same-round releases. Admitting index $t$ ($A_t = 1$) is allowed only when fewer than $C$ slots are occupied at the start of round $t$, i.e., $|O_t| < C$, where
   $$O_t := \{u \in \{1, \dots, t - 1\} : A_u = 1 \text{ and } u + d_u \ge t\}.$$
   Hence $|O_t| + A_t \le C$ holds pathwise on every run.
3. Every admitted index $u$ stays in the tracking set until the end of round $u + d_u$ (non-preemptive). At the end of round $t$, the learner receives the feedback set
   $$F_t := \{(u, \ell_u(I_u)) : 1 \le u \le t,\; A_u = 1,\; u + d_u = t\}$$
   and the slots of those released indices are freed. Untracked rounds ($A_u = 0$) emit no completion notices or signals of any kind. The history updates to $H_t = \big(H_{t-1}, (I_t, A_t, F_t)\big)$.

*(Indexing note: in `Solution.lean`, rounds are $0$-indexed, so $0$-indexed round $t \in \{0, \dots, T-1\}$ corresponds to $1$-indexed round $t + 1$. Both the release condition $u + d_u = t$ and the occupancy condition $u < t \wedge t \le u + d_u$ are shift-invariant.)*

For a deterministic horizon $T \ge 3$ and prefix $(\ell_{1:T}, d_{1:T})$, the total delay is $D := \sum_{t=1}^T d_t$ (including untracked rounds and reports arriving after $T$). A prefix is **valid** if $\ell_t \in [0, 1]^K$, $0 \le d_t \le T$ for all $1 \le t \le T$, and
$$C \le \frac{D + T}{\sqrt{T K}}.$$

We treat randomized learners under **both** standard mathematical representations:
1. **Probability-space randomized learners (`RandLearner`):** A probability space $(\Omega, \mathcal{F}, \mathbb{P})$ together with a family $\{\mathcal{A}_\omega\}_{\omega \in \Omega}$ of deterministic causal policies $\mathcal{A}_\omega = (\Phi_t(\omega, \cdot))_{t \ge 1}$ with $(I_t, A_t) = \Phi_t(\omega, H_{t-1})$, such that every $\mathcal{A}_\omega$ obeys the hard capacity cap $|O_t| = C \implies A_t = 0$ on every actual valid protocol run and $\omega \mapsto I_t(\omega)$ is measurable for every fixed valid oblivious environment $(\ell, d)$. This captures arbitrary discrete or continuous internal randomness, adaptive arm-dependent admission, and arbitrary persistent hidden state. Expected regret is
   $$R_T(\mathcal{A}; \ell_{1:T}, d_{1:T}) := \mathbb{E}\!\left[\sum_{t=1}^T \ell_t(I_t)\right] - \min_{a \in \{1, \dots, K\}} \sum_{t=1}^T \ell_t(a) = \mathbb{E}\!\left[\mathrm{Reg}_T(\mathcal{A}_\omega; \ell_{1:T}, d_{1:T})\right],$$
   where $\mathrm{Reg}_T(\mathcal{A}_\omega; \ell_{1:T}, d_{1:T}) := \sum_{t=1}^T \ell_t(I_t(\omega)) - \min_a \sum_{t=1}^T \ell_t(a)$ is bounded in $[0, T]$ and integrable.
2. **Causal behavioral Markov-kernel learners (`BehavLearner`):** A history-dependent transition kernel $\pi(\cdot \mid H_{t-1})$ over $\{1, \dots, K\} \times \{0, 1\}$ (allowing arbitrary joint dependence between $I_t$ and $A_t$) obeying $\pi(\{(a, 1)\} \mid H_{t-1}) = 0$ for every arm $a$ whenever $|O_t| \ge C$ on a positive-probability reachable prefix, inducing an exact finite-horizon trajectory distribution $\mathbb{P}_\pi^{(\ell, d)}$ on $(\{1, \dots, K\} \times \{0, 1\})^T$ and expected regret $R_T(\pi; \ell_{1:T}, d_{1:T})$.

---

## 2. Multi-Scale Slot-Clogging Lower Bound

**Theorem 1 (Multi-Scale Slot-Clogging Lower Bound).** *Fix $K \ge 2$, $C \ge 1$, an integer $M > C$, and any strictly increasing sequence of integers $0 = T_0 < T_1 < T_2 < \dots < T_M$ with $T_1 \ge \max(3, C^2 K)$. For each $k \in \{1, \dots, M\}$ and $j \in \{1, \dots, K\}$, define the deterministic oblivious instance $(\ell^{(j)}, d^{(k)})$ on horizon $T_k$ by*
$$\ell_t^{(j)}(a) := \mathbf{1}[a \ne j] \quad (1 \le t \le T_k,\; a \in \{1, \dots, K\}), \qquad d_t^{(k)} := \begin{cases} T_k & \text{if } 1 \le t \le T_{k-1}, \\ 0 & \text{if } T_{k-1} < t \le T_k. \end{cases}$$
*Then:*
1. *(Instance validity)* *For every $k \in \{1, \dots, M\}$ and $j \in \{1, \dots, K\}$, the prefix $(\ell_{1:T_k}^{(j)}, d_{1:T_k}^{(k)})$ satisfies $T_k \ge 3$, $\ell_t^{(j)} \in [0, 1]^K$, $0 \le d_t^{(k)} \le T_k$, total delay $D_k := \sum_{t=1}^{T_k} d_t^{(k)} = T_{k-1} T_k$, and $C \le (D_k + T_k)/\sqrt{T_k K}$.*
2. *(Pointwise deterministic averaging)* *For every deterministic policy $\mathcal{A}_\omega$ respecting the hard cap $C$ on valid runs,*
   $$\frac{1}{M K} \sum_{k=1}^M \sum_{j=1}^K \frac{\mathrm{Reg}_{T_k}(\mathcal{A}_\omega; \ell^{(j)}, d^{(k)})}{T_k} \ge \left(1 - \frac{C}{M}\right)\left(1 - \frac{1}{K}\right).$$
3. *(Minimax linear regret)* *For every probability-space randomized learner $\mathcal{A}$ and every causal behavioral learner $\pi$ respecting the hard cap $C$,*
   $$\max_{k \in \{1, \dots, M\}} \max_{j \in \{1, \dots, K\}} \frac{R_{T_k}(\mathcal{A}; \ell^{(j)}, d^{(k)})}{T_k} \ge \left(1 - \frac{C}{M}\right)\left(1 - \frac{1}{K}\right).$$

### Proof of Theorem 1

#### Step 1: Instance validity

Fix $k \in \{1, \dots, M\}$ and $j \in \{1, \dots, K\}$. By monotonicity, $T_k \ge T_1 \ge \max(3, C^2 K) \ge 3$. Clearly $\ell_t^{(j)}(a) \in \{0, 1\} \subset [0, 1]$ and $d_t^{(k)} \in \{0, T_k\} \subseteq [0, T_k]$. For $k = 1$, $T_0 = 0$, so $d_t^{(1)} = 0$ on $\{1, \dots, T_1\}$ and $D_1 = 0 = T_0 T_1$. For $k \ge 2$, exactly $T_{k-1}$ rounds carry delay $T_k$ and the rest carry delay $0$, so $D_k = T_{k-1} T_k$. Since $D_k \ge 0$ and $T_k \ge C^2 K$,
$$\frac{D_k + T_k}{\sqrt{T_k K}} \ge \frac{T_k}{\sqrt{T_k K}} = \sqrt{\frac{T_k}{K}} \ge \sqrt{\frac{C^2 K}{K}} = C.$$
Each prefix extends trivially to an infinite oblivious sequence by setting $\ell_t^{(j)}(a) = \mathbf{1}[a \ne j]$ and $d_t^{(k)} = 0$ for $t > T_k$.

#### Step 2: Silent execution and hard capacity budget

Fix any deterministic policy $\mathcal{A}_\omega$. Define its **silent execution** $\big((I_t^{\mathrm{sil}}, A_t^{\mathrm{sil}})\big)_{t=1}^{T_M}$ recursively by feeding empty feedback $F_s^{\mathrm{sil}} = \emptyset$ at every round:
$$H_0^{\mathrm{sil}} := \emptyset, \qquad (I_t^{\mathrm{sil}}, A_t^{\mathrm{sil}}) := \Phi_t(\omega, H_{t-1}^{\mathrm{sil}}), \qquad H_t^{\mathrm{sil}} := \big(H_{t-1}^{\mathrm{sil}}, (I_t^{\mathrm{sil}}, A_t^{\mathrm{sil}}, \emptyset)\big).$$

**Claim 1 (Silent Admission Budget).** $\displaystyle \sum_{t=1}^{T_M} A_t^{\mathrm{sil}} \le C$.

*Proof of Claim 1.* Consider the valid oblivious environment $(0, d^{\mathrm{all}})$ with constant zero losses $\ell_t \equiv 0$ and constant delays $d_t^{\mathrm{all}} := T_M$ for all $t$. (Notice that even on the prefix $1, \dots, T_M$, $(0, d^{\mathrm{all}})$ satisfies $T_M \ge 3$, $d_t^{\mathrm{all}} \le T_M$, and $(D^{\mathrm{all}} + T_M)/\sqrt{T_M K} \ge \sqrt{T_M/K} \ge C$.) For every $u, t \in \{1, \dots, T_M\}$, $u + d_u^{\mathrm{all}} = u + T_M > T_M \ge t$, so no admitted index is released during rounds $1, \dots, T_M$. By induction on $t \in \{1, \dots, T_M\}$, the execution of $\mathcal{A}_\omega$ on $(0, d^{\mathrm{all}})$ produces $F_t = \emptyset$ and $(I_t, A_t) = (I_t^{\mathrm{sil}}, A_t^{\mathrm{sil}})$ at every round $t \le T_M$. Moreover, at the start of round $T_M + 1$, every index $u \in \{1, \dots, T_M\}$ with $A_u^{\mathrm{sil}} = 1$ satisfies $u + T_M \ge T_M + 1$, so the set of silent admissions in $\{1, \dots, T_M\}$ equals $O_{T_M + 1}$ on $(0, d^{\mathrm{all}})$. By the pathwise capacity invariant $|O_t| \le C$ (proved by trivial induction from $|O_1| = 0$ and $|O_{t+1}| \le |O_t| + A_t \le C$), we obtain $\sum_{t=1}^{T_M} A_t^{\mathrm{sil}} = |O_{T_M + 1}| \le C$. $\square$

#### Step 3: Pigeonhole over $M$ disjoint blocks

Partition $\{1, \dots, T_M\}$ into the $M$ pairwise disjoint nonempty blocks $B_k := \{T_{k-1} + 1, \dots, T_k\}$ ($k = 1, \dots, M$), and define the set of **quiet blocks**
$$G(\omega) := \left\{k \in \{1, \dots, M\} : \sum_{u \in B_k} A_u^{\mathrm{sil}} = 0\right\}.$$
Every $k \notin G(\omega)$ contains at least one silent admission in $B_k$. Since the blocks $B_1, \dots, B_M$ are pairwise disjoint subsets of $\{1, \dots, T_M\}$, Claim 1 yields
$$M - |G(\omega)| \le \sum_{k \notin G(\omega)} \sum_{u \in B_k} A_u^{\mathrm{sil}} \le \sum_{t=1}^{T_M} A_t^{\mathrm{sil}} \le C,$$
and therefore $|G(\omega)| \ge M - C$.

#### Step 4: Zero-Feedback Coupling Lemma

**Claim 2 (Zero-Feedback Coupling Lemma).** *For every $k \in G(\omega)$ and every loss sequence $\ell \in ([0, 1]^K)^{T_k}$, the execution $(I_t, A_t, F_t)_{t=1}^{T_k}$ of $\mathcal{A}_\omega$ on $(\ell, d^{(k)})$ satisfies $(I_t, A_t, F_t) = (I_t^{\mathrm{sil}}, A_t^{\mathrm{sil}}, \emptyset)$ for all $t \in \{1, \dots, T_k\}$.*

*Proof of Claim 2.* We proceed by strong induction on $t \in \{1, \dots, T_k\}$. Suppose $(I_s, A_s, F_s) = (I_s^{\mathrm{sil}}, A_s^{\mathrm{sil}}, \emptyset)$ holds for all $1 \le s < t$ (vacuously true when $t = 1$). Then $H_{t-1} = H_{t-1}^{\mathrm{sil}}$, so
$$(I_t, A_t) = \Phi_t(\omega, H_{t-1}) = \Phi_t(\omega, H_{t-1}^{\mathrm{sil}}) = (I_t^{\mathrm{sil}}, A_t^{\mathrm{sil}}).$$
To prove $F_t = \emptyset$, suppose for contradiction that some $u \in \{1, \dots, t\}$ satisfies $A_u = 1$ and $u + d_u^{(k)} = t$. By the inductive hypothesis (for $u < t$) and $A_t = A_t^{\mathrm{sil}}$ (for $u = t$), we have $A_u^{\mathrm{sil}} = 1$.
- If $1 \le u \le T_{k-1}$, then $d_u^{(k)} = T_k$, so $u + d_u^{(k)} = u + T_k \ge 1 + T_k > T_k \ge t$, contradicting $u + d_u^{(k)} = t$.
- If $T_{k-1} < u \le t \le T_k$, then $u \in B_k$; because $k \in G(\omega)$, $A_u^{\mathrm{sil}} = 0$, contradicting $A_u^{\mathrm{sil}} = 1$.

Thus $F_t = \emptyset$, completing the induction. $\square$

#### Step 5: Averaging and minimax extraction

On instance $(\ell^{(j)}, d^{(k)})$, fixed arm $j$ suffers cumulative loss $0$ while every arm $a \ne j$ suffers loss $1$ per round, so $\min_a \sum_{t=1}^{T_k} \ell_t^{(j)}(a) = 0$ and $\mathrm{Reg}_{T_k}(\mathcal{A}_\omega; \ell^{(j)}, d^{(k)}) = \sum_{t=1}^{T_k} \mathbf{1}[I_t^{(j, k)} \ne j] \ge 0$. For every $k \in G(\omega)$, Claim 2 yields $I_t^{(j, k)} = I_t^{\mathrm{sil}}$ independently of $j$, so
$$\frac{1}{K} \sum_{j=1}^K \mathrm{Reg}_{T_k}(\mathcal{A}_\omega; \ell^{(j)}, d^{(k)}) = \frac{1}{K} \sum_{t=1}^{T_k} \sum_{j=1}^K \mathbf{1}[I_t^{\mathrm{sil}} \ne j] = \left(1 - \frac{1}{K}\right) T_k.$$
Dropping the nonnegative terms for $k \notin G(\omega)$, dividing by $T_k$, and averaging over $k \in \{1, \dots, M\}$ gives
$$\frac{1}{M K} \sum_{k=1}^M \sum_{j=1}^K \frac{\mathrm{Reg}_{T_k}(\mathcal{A}_\omega; \ell^{(j)}, d^{(k)})}{T_k} \ge \frac{|G(\omega)|}{M} \left(1 - \frac{1}{K}\right) \ge \left(1 - \frac{C}{M}\right)\left(1 - \frac{1}{K}\right),$$
proving part (2). Taking expectation over $\omega \sim \mathbb{P}$ via linearity over the finite sum of $MK$ integrable terms gives the same lower bound on the average expected normalized regret, and passing from the average to the maximum proves part (3) for every `RandLearner`.

*Direct proof for behavioral Markov-kernel learners (`BehavLearner`):* Let $\mathbb{P}^{\mathrm{sil}}$ be the trajectory law of $\pi$ on $(0, d^{\mathrm{all}})$ over $(\{1, \dots, K\} \times \{0, 1\})^{T_M}$. On every trajectory $\tau = ((i_1, a_1), \dots, (i_{T_M}, a_{T_M}))$ with $\mathbb{P}^{\mathrm{sil}}(\tau) > 0$, induction on $t$ using $\pi$'s hard cap gives $\sum_{t=1}^{T_M} a_t \le C$, so at least $M - C$ blocks $B_k$ have $\sum_{u \in B_k} a_u = 0$. Letting $E_k$ be the set of length-$T_k$ prefixes with zero admissions in $B_k$, the silent trajectory marginal satisfies $\sum_{k=1}^M \mathbb{P}^{\mathrm{sil}}_{1:T_k}(E_k) \ge M - C$. On every $\tau \in E_k$, no release occurs prior to round $T_k$'s decision under $(\ell^{(j)}, d^{(k)})$, so $\mathbb{P}_\pi^{(j, k)}(\tau) = \mathbb{P}^{\mathrm{sil}}_{1:T_k}(\tau)$ independently of $j$. Summing $\sum_{t=1}^{T_k} \mathbf{1}[i_t \ne j]$ over $j \in \{1, \dots, K\}$ and $\tau \in E_k$ yields $\frac{1}{K}\sum_{j=1}^K R_{T_k}(\pi; \ell^{(j)}, d^{(k)}) \ge \mathbb{P}^{\mathrm{sil}}_{1:T_k}(E_k)(1 - 1/K) T_k$, and averaging over $k \in \{1, \dots, M\}$ again yields part (3). $\blacksquare$

---

## 3. Disproof of FRL-559 via Geometric Horizons

**Corollary 1 (Disproof of FRL-559).** *Fix $K \ge 2$, $C \ge 1$, any integer $M > C$, and any integer $r \ge \max(3, C^2 K)$, and set $T_k := r^k$ for $k = 1, \dots, M$. Then for every randomized or behavioral learner $\mathcal{A}$ respecting capacity $C$, there exist $k^* \in \{1, \dots, M\}$ and $j^* \in \{1, \dots, K\}$ such that on the valid prefix $(\ell_{1:T}^{(j^*)}, d_{1:T}^{(k^*)})$ with $T = T_{k^*}$ and $D = D_{k^*}$:*
1. $R_T \ge \left(1 - \dfrac{C}{M}\right)\left(1 - \dfrac{1}{K}\right) T$;
2. $B(T, D, K, C) \le \dfrac{\beta(K, C)}{r^{1/3}} \cdot T$, *where* $\beta(K, C) := \left(\dfrac{2K}{C}\right)^{1/3} + \sqrt{2 \log K}$;
3. $\dfrac{R_T}{B(T, D, K, C)} \ge \dfrac{\left(1 - \frac{C}{M}\right)\left(1 - \frac{1}{K}\right)}{\beta(K, C)} \cdot r^{1/3} \ge \dfrac{\left(1 - \frac{C}{M}\right)\left(1 - \frac{1}{K}\right)}{\beta(K, C)} \cdot T^{\frac{1}{3M}}$.

*In particular, for any $A > 0$ and $p \ge 0$ (even allowed to depend arbitrarily on $K, C, \mathcal{A}$), setting $M := 2C$, $m := \lceil p \rceil$, $\Gamma := A \big(6(m + 1)(M + 2)\big)^m \beta(K, C)$, and*
$$r := \max\!\left(4,\; C^2 K + 1,\; \left\lfloor \left(\frac{2 K \Gamma}{K - 1}\right)^6 \right\rfloor + 1\right)$$
*produces a valid instance $(T, \ell, d)$ satisfying*
$$R_T(\mathcal{A}; \ell_{1:T}, d_{1:T}) > A \big(1 + \log(T K)\big)^p \cdot B(T, D, K, C).$$

### Proof of Corollary 1

First verify $D_k + T_k \le 2 T_k^2 / r$ for every $k \in \{1, \dots, M\}$:
- At $k = 1$, $D_1 = 0$ and $T_1 = r$, so $D_1 + T_1 = r = T_1^2 / r \le 2 T_1^2 / r$.
- For $2 \le k \le M$, $T_{k-1} = T_k / r$ and $D_k = T_{k-1} T_k = T_k^2 / r$, so $D_k + T_k = (T_k^2 / r)(1 + r^{-(k-1)}) \le 2 T_k^2 / r$.

Substituting this bound into $B(T_k, D_k, K, C)$ and using $r^{-1/2} \le r^{-1/3}$ ($r \ge 1$) yields
$$B(T_k, D_k, K, C) \le \left(\frac{2K}{Cr}\right)^{1/3} T_k + \sqrt{\frac{2 \log K}{r}} T_k \le \frac{\beta(K, C)}{r^{1/3}} T_k,$$
proving (2). Combining (2) with Theorem 1(3) and noting $T = r^{k^*} \le r^M \implies r \ge T^{1/M}$ proves (1) and (3).

For the explicit polylogarithmic refutation, take $M = 2C$, so $(1 - C/M)(1 - 1/K) = (K - 1)/(2K)$. Because $r \ge 4 > e$ and $r \ge C^2 K + 1 > K$, we have $\log r > 1$ and $\log K \le \log r$, hence for every $k \in \{1, \dots, M\}$,
$$1 \le 1 + \log(T_k K) = 1 + k \log r + \log K \le (M + 2)\log r.$$
Since $p \le m = \lceil p \rceil$, $\big(1 + \log(T_k K)\big)^p \le (M + 2)^m (\log r)^m$. Applying $u \le e^u$ to $u = \frac{\log r}{6(m+1)}$ gives $\log r \le 6(m + 1) r^{\frac{1}{6(m+1)}}$, and raising to the $m$-th power (noting $\frac{m}{6(m+1)} \le \frac{1}{6}$ and $r \ge 1$) gives
$$(\log r)^m \le \big(6(m + 1)\big)^m r^{1/6}.$$
Combining with (2) yields, for every $k \in \{1, \dots, M\}$,
$$A \big(1 + \log(T_k K)\big)^p B(T_k, D_k, K, C) \le A \big(6(m+1)(M+2)\big)^m \beta(K, C) \cdot r^{1/6 - 1/3} T_k = \frac{\Gamma}{r^{1/6}} T_k.$$
By definition of $r$, $r > \big(2K\Gamma/(K-1)\big)^6$, so $\Gamma / r^{1/6} < (K - 1)/(2K)$. Evaluating at $(k^*, j^*)$ from Theorem 1(3) gives $R_T \ge \frac{K - 1}{2K} T > A (1 + \log(TK))^p B(T, D, K, C)$. $\blacksquare$

*(Alternative $\widetilde O$ conventions: Because $T \ge 3$ and $K \ge 2$ imply $B(T, D, K, C) \ge \sqrt{3 \ln 2} > 1.44 > 1$, $\ln T > 1$, and $D \le T^2$, any additive polylogarithmic term $A_2(1 + \log(TK))^{p_2}$, base-2 logarithm, separated $(\log T)^a(\log K)^b$ factor, or polylogarithmic dependence on $D$ and $C$ is bounded by $A'(1 + \ln(TK))^{p'} B(T, D, K, C)$ and is therefore equally refuted.)*

---

## 4. Two Strengthenings

### Remark 1 (No Post-Horizon Arrivals: $s + d_s \le T$, Formally Certified)

Replacing $d_t^{(k)} = T_k$ on $1 \le t \le T_{k-1}$ with
$$\tilde d_t^{(k)} := \begin{cases} T_k - t & \text{if } 1 \le t \le T_{k-1}, \\ 0 & \text{if } T_{k-1} < t \le T_k \end{cases}$$
ensures that every round $s \in \{1, \dots, T_k\}$ finishes **on or before** round $T_k$ ($s + \tilde d_s^{(k)} \le T_k$, so no report arrives after the evaluated horizon), with smaller total delay $\tilde D_k = T_{k-1} T_k - \frac{1}{2} T_{k-1}(T_{k-1} + 1) \le T_{k-1} T_k$. For every $u \in \{1, \dots, T_{k-1}\}$, $u + \tilde d_u^{(k)} = T_k$, so no earlier admitted round releases during rounds $1, \dots, T_k - 1$. On every quiet block $k \in G(\omega)$, the history $H_{t-1}$ agrees with $H_{t-1}^{\mathrm{sil}}$ for **every** $t \in \{1, \dots, T_k\}$ (round $T_k$'s arm choice and admission precede end-of-round-$T_k$ releases). Thus Theorem 1 and Corollary 1 hold identically under the strict constraint $s + d_s \le T$. Both variants (`blockDelay` and `strictBlockDelay`) are formally certified in `Solution.lean`.

### Remark 2 (Arbitrarily Small Average Delay $D \le T^{1+\delta}$, Written Extension)

Fix any $\delta \in (0, 1)$, set $\alpha := \lceil 1/\delta \rceil \ge 2$, choose $b \ge \max(3, C^2 K)$, and define the power-tower horizons $T_k := b^{\alpha^{k-1}}$ for $k = 1, \dots, M$ ($T_0 = 0$). Then for every $k \ge 2$, $T_{k-1} = T_k^{1/\alpha} \le T_k^\delta$, so $D_k = T_{k-1} T_k \le T_k^{1+\delta}$ (average delay $D_k / T_k \le T_k^\delta$), while at $k = 1$, $D_1 = 0$. Theorem 1 still gives a valid instance with $R_{T_{k^*}} \ge (1 - C/M)(1 - 1/K) T_{k^*}$, whereas
$$B(T_k, D_k, K, C) = O_{K, C}\!\left(T_k^{(2+\delta)/3} + T_k^{(1+\delta)/2}\right) = O_{K, C}\!\left(T_k^{(2+\delta)/3}\right)$$
(since $\frac{1+\delta}{2} < \frac{2+\delta}{3}$ for $\delta < 1$). Hence even restricting to prefixes with average delay $O(T^\delta)$ yields no sublinear regret guarantee, and $R_T / B(T, D, K, C) = \Omega_{K, C}(T^{(1-\delta)/3})$.

---

## 5. Tightness and Boundary Sensitivity

### Asymptotic Tightness on the $MK$-Instance Family

Theorem 1(3) is **tight to the exact leading constant** $(1 - C/M)(1 - 1/K)$ on our hard family. Consider a learner tailored to the known grid $T_1, \dots, T_M$ that draws a uniformly random subset $S \subseteq \{1, \dots, M\}$ of size $C$ before round $1$. While silent, it plays uniformly random arms and admits at most one probe at round $T_{k-1} + 1$ for each $k \in S$. On instance $k$:
- If $k \in S$ (probability $C/M$), at most $C - 1$ earlier blocks in $S$ can have clogged slots before $B_k$, leaving at least one free slot at round $T_{k-1} + 1$. Because $d_t^{(k)} = 0$ on $B_k$, that single free slot recycles every round, letting the learner test each arm once and identify $j$ within at most $K - 1$ rounds of $B_k$, incurring regret at most $T_{k-1} + K = O(T_k / r)$.
- If $k \notin S$ (probability $1 - C/M$), the learner receives no feedback on $B_k$ and suffers expected regret $(1 - 1/K) T_k$.

Its worst-case normalized regret is therefore $(1 - C/M)(1 - 1/K) + O(1/r)$, matching Theorem 1(3).

### Why Known-$(T, D)$ and Related Adaptive Bounds Are Not Contradicted

Every boundary rule in FRL-559 is essential for the disproof:
- **Known $(T, D)$ (`delaycapacity`, Corollary H.2):** Tuning the Bernoulli admission probability to $q(T, D) = \big(C^2 T K / (D + T)^2\big)^{1/3}$ (valid precisely when $C \le (D + T)/\sqrt{TK}$) gives expected admissions during the clogging prefix $[1, T_{k-1}]$ of $q(T_k, D_k) \cdot T_{k-1} \approx (C^2 K / r)^{1/3} \to 0$ as $r \to \infty$ (while using a much higher $q$ when $k = 1, D_1 = 0$). Without knowing $(T, D)$, the learner cannot adapt $q$ to the ratio $D/T$.
- **Known $d_{\max}$ (`delaycapacity`, Corollary H.3):** Pays regret linear in $d_{\max}$, which is $\Omega(T)$ here since $d_{\max} = T_k$.
- **Unlimited tracking capacity (`zimmertseldindelay`):** With $C = \infty$, Claim 1 fails and the learner can track every round.
- **Preemptive eviction or clearing on restarts (`capacityconvex`, `capacityenergy`):** Evicting stuck probes breaks Claim 1 and lets an online learner probe exponentially spaced rounds without permanently losing its slots.
- **Semi-clairvoyant completion notices for untracked rounds (`capacityconvex`, `capacityenergy`):** Observing when untracked rounds expire reveals the drop from $d_t = T_k$ to $d_t = 0$ at the start of $B_k$ without spending a tracking slot, breaking Claim 2.
