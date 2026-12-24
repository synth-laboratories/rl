# Deterministic Collapse and Randomized Preservation in Expert Prediction

**No.** No single finite constant $C \in \mathbb{R}$ makes the inequality
$$M(n, k) \le \frac{1}{2} M_D(n, k) + C\sqrt{M_D(n, k)}$$
from [FRL-478](statement.md) hold uniformly over all integers $n \ge 2$ and $k \ge 0$.

In fact, the normalized excess $\big(M(n, k) - \frac{1}{2} M_D(n, k)\big)/\sqrt{M_D(n, k)}$ grows unboundedly as $n \to \infty$ (with $k$ chosen sufficiently large relative to $n$). Explicitly, for every $C \in \mathbb{R}$, setting
$$C_+ := \max(C, 0), \qquad A := \lceil 8 C_+ \rceil + 4, \qquad n := 1 + \left\lceil 3 \ln 2 \cdot \exp\big(2(A + 1)^2\big) \right\rceil,$$
$$m := \max\big(4(A + 1),\, 2^n\big), \qquad k := m^2,$$
produces integers $n \ge 2$ and $k \ge 1$ satisfying $M(n, k) > \frac{1}{2} M_D(n, k) + C\sqrt{M_D(n, k)}$. Moreover, for every integer $n \ge 2^{130}$, there exists $k \ge 0$ such that
$$\frac{M(n, k) - \frac{1}{2} M_D(n, k)}{\sqrt{M_D(n, k)}} \ge \frac{1}{64}\sqrt{\ln n}.$$

### Why the Inequality Fails: Two Opposing Fixed-$n$ Regimes

The Binomial Weights bound $D(n, k)$—the largest integer $m$ with $2^m \le n \sum_{j=0}^k \binom{m}{j}$—satisfies $M_D(n, k) \le D(n, k)$ and $M(n, k) \le \frac{1}{2} D(n, k) + O(\sqrt{D(n, k)})$ uniformly over all $n, k$ (Filmus, Hanneke, Mehalel, and Moran, Theorem 2.6). For fixed $n$ and $k \to \infty$, $D(n, k) = 2k + (2 + o_n(1))\sqrt{k \ln n}$. Replacing $D(n, k)$ by the **actual** deterministic optimum $M_D(n, k)$ fails because $M_D(n, k)$ and $M(n, k)$ separate in the fixed-$n$, large-$k$ regime:

1. **Deterministic collapse ($M_D(n, k) \le 2k + 2^{n-1} - 1$).** Against a deterministic learner, whenever the learner errs on advice vector $x_t \in \{0, 1\}^n$, the adversary must reveal $y_t = 1 - p_t$. Because there are only $2^{n-1}$ complement pairs $\{x, \mathbf{1} - x\}$ of advice vectors, a deterministic learner can maintain one alternation bit per non-unanimous pair and predict unanimously on $\{0^n, 1^n\}$. On every pair of consecutive learner mistakes within a complement class, every expert incurs one mistake simultaneously. This collapses $M_D(n, k)$ to $2k + O_n(1)$, eliminating the $\sqrt{k \ln n}$ term completely.
2. **Randomized preservation ($M(n, k) \ge k + \Omega(\sqrt{k \ln n})$).** Against any probability-valued learner, an oblivious adversary drawing i.i.d. uniform advice $x_t \in \{0, 1\}^n$ and i.i.d. uniform labels $y_t \in \{0, 1\}$ extracts expected loss **exact $1/2$ per round** regardless of $p_t \in [0, 1]$. Stopping at the first time $\tau$ when all $n$ experts have reached $k$ mistakes guarantees pathwise admissibility while forcing expected loss $\frac{1}{2}\mathbb{E}[\tau]$. Because $\tau$ is the maximum of $n$ independent negative-binomial hitting times of mean $2k$ and standard deviation $\sqrt{2k}$, $\frac{1}{2}\mathbb{E}[\tau] = k + \Theta(\sqrt{k \ln n})$.

Taking $n$ large enough for $\sqrt{\ln n}$ to beat $C$, and then taking $k = m^2 \ge 4^n$ large enough for the deterministic additive overhead $2^{n-1} - 1$ to be negligible compared to $\sqrt{k}$, refutes the inequality for every $C \in \mathbb{R}$.

Every theorem, lemma, and quantitative corollary in Sections 1–5 is completely elementary—requiring no Central Limit Theorem, Stirling's formula, Berry–Esseen bound, or infinite product measure—and is fully formalized and machine-checked in [`Solution.lean`](Solution.lean); see [the correspondence audit](review/scope.md). Section 6 records compatibility with prior progress and structural commentary.

---

## 1. Exact Game Model and Basic Properties

Fix integers $n \ge 1$ and $k \ge 0$, and write $[n] := \{1, \dots, n\}$. Identify binary bits with $\{0, 1\} \subset \mathbb{R}$ (with XOR denoted $\oplus$).

1. **Finite sequences and admissibility.** A length-$T$ interaction sequence ($T \in \mathbb{Z}_{\ge 0}$) is a tuple $\sigma = ((x_1, y_1), \dots, (x_T, y_T)) \in (\{0, 1\}^n \times \{0, 1\})^T$, where $x_t = (x_{t,1}, \dots, x_{t,n}) \in \{0, 1\}^n$ is the round-$t$ expert advice vector and $y_t \in \{0, 1\}$ is the true label. We call $\sigma$ **$(n, k)$-admissible** if there exists an expert $i \in [n]$ such that
   $$\sum_{t=1}^T \mathbf{1}[x_{t,i} \neq y_t] \le k.$$
   Let $\mathcal{S}_{n, k}$ denote the set of all $(n, k)$-admissible finite sequences across all $T \ge 0$. For $n \ge 1$ and $k \ge 0$, the empty sequence ($T = 0$) lies in $\mathcal{S}_{n, k}$, so $\mathcal{S}_{n, k} \neq \emptyset$.
2. **Prediction rules.** A **probability-valued prediction rule** is a family $\mathcal{A} = (\mathcal{A}_t)_{t \ge 1}$ with $\mathcal{A}_t : (\{0, 1\}^n \times \{0, 1\})^{t-1} \times \{0, 1\}^n \to [0, 1]$. It is a **deterministic prediction rule** if every $\mathcal{A}_t$ takes values in $\{0, 1\}$.
3. **Cumulative expected mistake loss and minimax optima.** For any rule $\mathcal{A}$ and sequence $\sigma = ((x_1, y_1), \dots, (x_T, y_T))$, set $p_t(\mathcal{A}, \sigma) := \mathcal{A}_t((x_1, y_1), \dots, (x_{t-1}, y_{t-1}), x_t) \in [0, 1]$ and
   $$L(\mathcal{A}, \sigma) := \sum_{t=1}^T \big|p_t(\mathcal{A}, \sigma) - y_t\big| \in [0, \infty), \qquad L^*_{n, k}(\mathcal{A}) := \sup_{\sigma \in \mathcal{S}_{n, k}} L(\mathcal{A}, \sigma) \in [0, \infty].$$
   Define
   $$M(n, k) := \inf_{\mathcal{A} \text{ prob-valued}} L^*_{n, k}(\mathcal{A}), \qquad M_D(n, k) := \inf_{\mathcal{A} \text{ deterministic}} L^*_{n, k}(\mathcal{A}).$$

*(Immediate bounds.)* Because $\{0, 1\} \subset [0, 1]$, we have $0 \le M(n, k) \le M_D(n, k)$ whenever $M_D(n, k) < \infty$. Lemma 1 below exhibits an explicit deterministic rule with $L^*_{n, k} \le 2k + 2^{n-1} - 1 < \infty$ for all $n \ge 1, k \ge 0$, proving finiteness of both minimax values. Moreover, for every $n \ge 2$ and $k \ge 0$,
$$M_D(n, k) \ge 1.$$
Indeed, for any deterministic rule $\mathcal{A}$, consider the single-round sequence $\sigma = ((x_1, y_1))$ with $x_1 = (0, 1, \dots, 1)$ and $y_1 = 1 - \mathcal{A}_1(x_1)$. The learner incurs loss $|p_1 - y_1| = 1$, while expert $1$ makes $0 \le k$ mistakes if $y_1 = 0$ and expert $2$ makes $0 \le k$ mistakes if $y_1 = 1$, so $\sigma \in \mathcal{S}_{n, k}$. Consequently $\sqrt{M_D(n, k)} \ge 1 > 0$ for all $n \ge 2, k \ge 0$.

---

## 2. Part I: Deterministic Upper Bound via Complement-Paired Advice Alternation

**Lemma 1 (Complement-Paired Advice-Alternation Learner).** *For all integers $n \ge 1$ and $k \ge 0$,*
$$M_D(n, k) \le 2k + 2^{n-1} - 1 \le 2k + 2^n.$$

*(For $n = 2$, $2^{2-1} - 1 = 1$, recovering the exact value $M_D(2, k) = 2k + 1$.)*

*Proof.* Define the **canonical representative** of an advice vector $x = (x_1, \dots, x_n) \in \{0, 1\}^n$ by
$$c(x) := \big(x_1 \oplus x_1,\, x_1 \oplus x_2,\, \dots,\, x_1 \oplus x_n\big) \in \{0, 1\}^n.$$
Note that $c(x)_1 = 0$ for every $x$, and $c(x) = c(\mathbf{1} - x)$, where $\mathbf{1} - x$ is the bitwise complement of $x$. Let $\mathcal{C}_n := \{c \in \{0, 1\}^n : c_1 = 0\}$, which has cardinality $|\mathcal{C}_n| = 2^{n-1}$, and write $\mathbf{0} := (0, \dots, 0) \in \mathcal{C}_n$ for the unanimous class representing $\{0^n, 1^n\}$.

Define the deterministic rule $\mathcal{L}_{\mathrm{pair}}$ recursively on any interaction sequence $\sigma = ((x_1, y_1), \dots, (x_T, y_T))$ by maintaining a bit vector $b^{(t)} : \mathcal{C}_n \to \{0, 1\}$ ($t = 0, 1, \dots, T$):
- Initialize $b^{(0)}(c) := 0$ for all $c \in \mathcal{C}_n$.
- At round $t \in \{1, \dots, T\}$, upon seeing $x_t \in \{0, 1\}^n$, set $c_t := c(x_t) \in \mathcal{C}_n$ and predict
  $$p_t := x_{t, 1} \oplus b^{(t-1)}(c_t) \in \{0, 1\}.$$
- After observing $y_t \in \{0, 1\}$, update for every $c \in \mathcal{C}_n$:
  $$b^{(t)}(c) := \begin{cases} 1 - b^{(t-1)}(c) & \text{if } c = c_t,\; c \neq \mathbf{0},\text{ and } y_t \neq p_t, \\ b^{(t-1)}(c) & \text{otherwise.} \end{cases}$$

Clearly $b^{(t-1)}$ depends only on $((x_1, y_1), \dots, (x_{t-1}, y_{t-1}))$ (and does not even require knowing $k$ or $T$), so $\mathcal{L}_{\mathrm{pair}}$ is a valid deterministic prediction rule. Moreover, $b^{(t)}(\mathbf{0}) = 0$ for all $t \ge 0$, so whenever $c(x_t) = \mathbf{0}$ (unanimous advice $0^n$ or $1^n$), the learner predicts $p_t = x_{t, 1}$ (the unanimous bit).

Fix $T \ge 0$ and any $\sigma \in \mathcal{S}_{n, k}$. For each $c \in \mathcal{C}_n$, $a \in \{0, 1\}$, and $t \in \{0, \dots, T\}$, define the relative-label mistake counts on class $c$:
$$m_{c, a}(t) := \sum_{s=1}^t \mathbf{1}\big[c(x_s) = c,\; p_s \neq y_s,\; x_{s, 1} \oplus y_s = a\big], \qquad m_c(t) := \sum_{s=1}^t \mathbf{1}\big[c(x_s) = c,\; p_s \neq y_s\big] = m_{c, 0}(t) + m_{c, 1}(t).$$

**Claim (Class Alternation Invariant).** *For every $t \in \{0, \dots, T\}$:*
1. *For the unanimous class $\mathbf{0}$, $m_{\mathbf{0}, 0}(t) = 0$.*
2. *For every non-unanimous class $c \in \mathcal{C}_n \setminus \{\mathbf{0}\}$, $m_{c, 1}(t) = m_{c, 0}(t) + b^{(t)}(c)$.*

*Proof of Claim.* For (1), whenever $c(x_s) = \mathbf{0}$, we have $p_s = x_{s, 1} \oplus b^{(s-1)}(\mathbf{0}) = x_{s, 1}$, so $p_s \neq y_s$ forces $x_{s, 1} \oplus y_s = 1$; thus no mistake round on class $\mathbf{0}$ has $x_{s, 1} \oplus y_s = 0$.

For (2), fix $c \in \mathcal{C}_n \setminus \{\mathbf{0}\}$ and induct on $t$. At $t = 0$, $m_{c, 1}(0) = m_{c, 0}(0) = b^{(0)}(c) = 0$. For the step $t - 1 \to t$:
- If $c(x_t) \neq c$ or $p_t = y_t$, none of $m_{c, 0}$, $m_{c, 1}$, or $b(c)$ changes.
- If $c(x_t) = c$ and $p_t \neq y_t$, then $y_t = 1 - p_t = 1 - (x_{t, 1} \oplus b^{(t-1)}(c))$, so $x_{t, 1} \oplus y_t = 1 - b^{(t-1)}(c) = b^{(t)}(c)$.
  - When $b^{(t-1)}(c) = 0$: $x_{t, 1} \oplus y_t = 1$ and $b^{(t)}(c) = 1$, so $m_{c, 1}(t) = m_{c, 1}(t - 1) + 1 = m_{c, 0}(t - 1) + 0 + 1 = m_{c, 0}(t) + b^{(t)}(c)$.
  - When $b^{(t-1)}(c) = 1$: $x_{t, 1} \oplus y_t = 0$ and $b^{(t)}(c) = 0$, so $m_{c, 0}(t) = m_{c, 0}(t - 1) + 1$ and $m_{c, 1}(t) = m_{c, 1}(t - 1) = m_{c, 0}(t - 1) + 1 = m_{c, 0}(t) + 0$.

This completes the induction. $\square$

Now fix an admissible expert $i^* \in [n]$ with $\sum_{s=1}^T \mathbf{1}[x_{s, i^*} \neq y_s] \le k$, and for each $c \in \mathcal{C}_n$ let
$$e_c := \sum_{s=1}^T \mathbf{1}\big[c(x_s) = c,\; x_{s, i^*} \neq y_s\big].$$
For any round $s$ with $c(x_s) = c$, we have $x_{s, 1} \oplus x_{s, i^*} = c_{i^*}$, so $x_{s, i^*} \neq y_s$ holds if and only if $x_{s, 1} \oplus y_s = 1 - c_{i^*}$. In particular, every learner-mistake round counted in $m_{c, 1 - c_{i^*}}(T)$ is also a mistake of expert $i^*$, giving $m_{c, 1 - c_{i^*}}(T) \le e_c$.
- On $c = \mathbf{0}$: $1 - \mathbf{0}_{i^*} = 1$ and $m_{\mathbf{0}, 0}(T) = 0$, so $m_{\mathbf{0}}(T) = m_{\mathbf{0}, 1}(T) \le e_{\mathbf{0}} \le 2 e_{\mathbf{0}}$.
- On $c \in \mathcal{C}_n \setminus \{\mathbf{0}\}$: since $b^{(T)}(c) \in \{0, 1\}$, Claim (2) gives $m_{c, 1}(T) \ge m_{c, 0}(T)$ and $m_c(T) = 2 m_{c, 0}(T) + b^{(T)}(c) \le 2 m_{c, a}(T) + 1$ for both $a = 0$ and $a = 1$. Setting $a = 1 - c_{i^*}$ yields $m_c(T) \le 2 e_c + 1$.

Summing over the partition $\{s : c(x_s) = c\}$ ($c \in \mathcal{C}_n$) and noting $|\mathcal{C}_n \setminus \{\mathbf{0}\}| = 2^{n-1} - 1$,
$$L(\mathcal{L}_{\mathrm{pair}}, \sigma) = \sum_{c \in \mathcal{C}_n} m_c(T) \le 2 \sum_{c \in \mathcal{C}_n} e_c + \big(2^{n-1} - 1\big) \le 2k + 2^{n-1} - 1.$$
Taking the supremum over $\sigma \in \mathcal{S}_{n, k}$ gives $M_D(n, k) \le 2k + 2^{n-1} - 1$, and $2^{n-1} - 1 \le 2^n$ gives $M_D(n, k) \le 2k + 2^n$. $\blacksquare$

---

## 3. Part II: Randomized Lower Bound via Stopped Uniform Experts

For integers $t \ge 0$ and $k \ge 0$, define the binomial tail probability
$$q(t, k) := 2^{-t} \sum_{j=0}^{k-1} \binom{t}{j},$$
with the standard conventions $\binom{t}{j} = 0$ when $j > t$ and empty sums equal to $0$. Clearly $0 \le q(t, k) \le 1$, and by binomial symmetry $\binom{2k}{j} = \binom{2k}{2k - j}$ together with $\binom{2k}{k} > 0$, we have $2 \sum_{j=0}^{k-1} \binom{2k}{j} = 2^{2k} - \binom{2k}{k} < 2^{2k}$, hence $q(2k, k) < \frac{1}{2}$.

**Lemma 2 (Finite-Horizon Randomized Lower Bound).** *For all integers $n \ge 2$, $k \ge 1$, $d \ge 1$, and $N \ge 2k + 2d + 1$,*
$$M(n, k) \ge \frac{1}{2} \sum_{t=0}^{N-1} q(t, k) + \frac{2d + 1}{4} \Big(1 - \big(1 - q(2k + 2d, k)\big)^{n-1}\Big).$$

*Proof.* Consider the finite probability space $\Omega_N := (\{0, 1\}^n \times \{0, 1\})^N$ under the uniform probability measure $\mathbb{P}(\{\omega\}) = |\Omega_N|^{-1} = 2^{-(n+1)N}$ and expectation $\mathbb{E}[f] := |\Omega_N|^{-1} \sum_{\omega \in \Omega_N} f(\omega)$. For $\omega = ((x_1, y_1), \dots, (x_N, y_N)) \in \Omega_N$, $i \in [n]$, and $0 \le t \le N$, set
$$E_{s, i}(\omega) := \mathbf{1}[x_{s, i} \neq y_s] \in \{0, 1\}, \qquad Z_i(t; \omega) := \sum_{s=1}^t E_{s, i}(\omega),$$
$$T_i^{(N)}(\omega) := \min\big(\{N\} \cup \{t \in \{0, \dots, N\} : Z_i(t; \omega) \ge k\}\big), \qquad \tau_N(\omega) := \max_{i \in [n]} T_i^{(N)}(\omega),$$
and let $S_N(\omega) := ((x_1, y_1), \dots, (x_{\tau_N(\omega)}, y_{\tau_N(\omega)}))$ be the prefix of $\omega$ of length $\tau_N(\omega)$.

**Step 1 (Stopping-time characterization and pathwise admissibility).** Since $t \mapsto Z_i(t; \omega)$ is nondecreasing, for every $t \in \{0, \dots, N\}$, $T_i^{(N)}(\omega) \le t \iff (t = N \text{ or } Z_i(t; \omega) \ge k)$. Negating for $t \in \{0, \dots, N - 1\}$ yields $T_i^{(N)}(\omega) > t \iff Z_i(t; \omega) < k$, and hence for every $t \in \{0, \dots, N - 1\}$:
$$\tau_N(\omega) > t \iff \exists i \in [n],\; Z_i(t; \omega) < k. \tag{1}$$
Because $k \ge 1$ and $N \ge 1$, $Z_1(0; \omega) = 0 < k$ forces $\tau_N(\omega) \ge 1$. Applying (1) at $t = \tau_N(\omega) - 1 \in \{0, \dots, N - 1\}$ produces an expert $i^* \in [n]$ with $Z_{i^*}(\tau_N(\omega) - 1; \omega) \le k - 1$, so $Z_{i^*}(\tau_N(\omega); \omega) \le (k - 1) + 1 = k$. Thus $S_N(\omega) \in \mathcal{S}_{n, k}$ for **every** $\omega \in \Omega_N$.

**Step 2 (Single-bit label-flip involution).** Fix any probability-valued rule $\mathcal{A}$ and abbreviate $p_t(\omega) := \mathcal{A}_t((x_1, y_1), \dots, (x_{t-1}, y_{t-1}), x_t) \in [0, 1]$ for $1 \le t \le N$. Then
$$L(\mathcal{A}, S_N(\omega)) = \sum_{t=1}^N \mathbf{1}[\tau_N(\omega) > t - 1] \, |p_t(\omega) - y_t(\omega)|.$$
For each fixed $t \in \{1, \dots, N\}$, let $\sigma_t : \Omega_N \to \Omega_N$ be the involution replacing $y_t$ by $1 - y_t$ while leaving $x_1, \dots, x_N$ and all $y_s$ ($s \neq t$) unchanged. By (1), $\mathbf{1}[\tau_N(\omega) > t - 1]$ depends only on $((x_1, y_1), \dots, (x_{t-1}, y_{t-1}))$, and $p_t(\omega)$ depends only on $((x_1, y_1), \dots, (x_{t-1}, y_{t-1}), x_t)$; hence both are invariant under $\sigma_t$. Since $|p - y| + |p - (1 - y)| = 1$ for every $p \in [0, 1]$ and $y \in \{0, 1\}$, pairing $\omega$ with $\sigma_t(\omega)$ gives
$$2 \sum_{\omega \in \Omega_N} \mathbf{1}[\tau_N(\omega) > t - 1]\, |p_t(\omega) - y_t(\omega)| = \sum_{\omega \in \Omega_N} \mathbf{1}[\tau_N(\omega) > t - 1].$$
Dividing by $2|\Omega_N|$ and summing over $t = 1, \dots, N$ yields $\mathbb{E}[L(\mathcal{A}, S_N)] = \frac{1}{2}\sum_{t=1}^N \mathbb{P}(\tau_N > t - 1) = \frac{1}{2}\mathbb{E}[\tau_N]$. By averaging over the nonempty finite space $\Omega_N$, there exists $\omega_0 \in \Omega_N$ with $S_N(\omega_0) \in \mathcal{S}_{n, k}$ and $L(\mathcal{A}, S_N(\omega_0)) \ge \frac{1}{2}\mathbb{E}[\tau_N]$. Taking the infimum over $\mathcal{A}$ gives
$$M(n, k) \ge \frac{1}{2}\mathbb{E}[\tau_N]. \tag{2}$$

**Step 3 (Bijection $\Phi$ and column independence).** The map $\Phi : \Omega_N \to \{0, 1\}^{n \times N} \times \{0, 1\}^N$ given by $\Phi(\omega) := ((x_{s, i} \oplus y_s)_{i, s},\; (y_s)_s)$ is a bijection with explicit inverse $x_{s, i} = E_{s, i} \oplus y_s$. Thus the $n$ mistake columns $E_{1, \cdot}, \dots, E_{n, \cdot} \in \{0, 1\}^N$ are mutually independent and each uniform on $\{0, 1\}^N$. In particular, for every $i \in [n]$ and $t \in \{0, \dots, N\}$,
$$\mathbb{P}(Z_i(t) < k) = 2^{-t} \sum_{j=0}^{k-1} \binom{t}{j} = q(t, k). \tag{3}$$

**Step 4 (Decomposition of $\mathbb{E}[\tau_N]$).** Since $\tau_N \ge T_1^{(N)}$ everywhere, write $\mathbb{E}[\tau_N] = \mathbb{E}[T_1^{(N)}] + \mathbb{E}[\tau_N - T_1^{(N)}]$. First,
$$\mathbb{E}[T_1^{(N)}] = \sum_{t=0}^{N-1} \mathbb{P}(T_1^{(N)} > t) = \sum_{t=0}^{N-1} \mathbb{P}(Z_1(t) < k) = \sum_{t=0}^{N-1} q(t, k).$$
Second, define $\mathcal{E}_1 := \{T_1^{(N)} \le 2k\}$ and $\mathcal{E}_2 := \{\exists i \in \{2, \dots, n\},\; T_i^{(N)} \ge 2k + 2d + 1\}$. Since $\tau_N - T_1^{(N)} \ge (2d + 1)\mathbf{1}_{\mathcal{E}_1 \cap \mathcal{E}_2}$ pointwise, $\mathbb{E}[\tau_N - T_1^{(N)}] \ge (2d + 1)\mathbb{P}(\mathcal{E}_1 \cap \mathcal{E}_2)$. Because $2k < 2k + 2d < 2k + 2d + 1 \le N$, Step 1 identifies $\mathcal{E}_1 = \{Z_1(2k) \ge k\}$ and $\mathcal{E}_2 = \{\exists i \in \{2, \dots, n\},\; Z_i(2k + 2d) < k\}$, which depend on disjoint column sets. By column independence and (3),
$$\mathbb{P}(\mathcal{E}_1 \cap \mathcal{E}_2) = \mathbb{P}(\mathcal{E}_1)\,\mathbb{P}(\mathcal{E}_2) = \big(1 - q(2k, k)\big)\Big(1 - \big(1 - q(2k + 2d, k)\big)^{n-1}\Big) \ge \frac{1}{2}\Big(1 - \big(1 - q(2k + 2d, k)\big)^{n-1}\Big),$$
using $q(2k, k) < \frac{1}{2}$. Substituting both estimates into (2) completes the proof. $\blacksquare$

---

**Lemma 3 (Partial-Sum Limit for Binomial Tails).** *For every integer $k \ge 0$,*
$$\lim_{N \to \infty} \sum_{t=0}^{N-1} q(t, k) = 2k.$$

*Proof.* For $j, M \ge 0$, set $S_j(M) := \sum_{t=0}^M \binom{t}{j} 2^{-t}$. Exchanging finite sums gives $\sum_{t=0}^{N} q(t, k) = \sum_{j=0}^{k-1} S_j(N)$, so it suffices to show $\lim_{M \to \infty} S_j(M) = 2$ for every $j \ge 0$.

For any $r \ge 0$, $\binom{M}{r} \le M^r$, so $0 \le \binom{M}{r} 2^{-M} \le M^r / 2^M \to 0$ as $M \to \infty$. We induct on $j$:
- **Base case ($j = 0$):** $S_0(M) = \sum_{t=0}^M 2^{-t} = 2 - 2^{-M} \to 2$.
- **Inductive step ($j \to j + 1$):** For every $M \ge 0$, using $\binom{0}{j+1} = 0$ and Pascal's identity $\binom{t+1}{j+1} = \binom{t}{j+1} + \binom{t}{j}$:
  $$S_{j+1}(M + 1) = \sum_{t=0}^M \binom{t + 1}{j + 1} 2^{-(t + 1)} = \frac{1}{2} S_{j+1}(M) + \frac{1}{2} S_j(M).$$
  Combining with $S_{j+1}(M + 1) = S_{j+1}(M) + \binom{M + 1}{j + 1} 2^{-(M + 1)}$ eliminates $S_{j+1}(M)$ and yields the exact finite recurrence
  $$S_{j+1}(M + 1) = S_j(M) - \binom{M + 1}{j + 1} 2^{-(M + 1)}.$$
  By the induction hypothesis and $\binom{M+1}{j+1} 2^{-(M+1)} \to 0$, $\lim_{M \to \infty} S_{j+1}(M + 1) = 2$. Summing over $j = 0, \dots, k - 1$ gives $\lim_{N \to \infty} \sum_{t=0}^{N-1} q(t, k) = 2k$. $\blacksquare$

---

**Proposition 4 (Explicit Randomized Lower Bound).** *For all integers $n \ge 2$, $k \ge 1$, and $d \ge 1$,*
$$M(n, k) \ge k + \frac{2d + 1}{4} \Big(1 - \big(1 - q(2k + 2d, k)\big)^{n-1}\Big).$$

*Proof.* Let $N \to \infty$ in Lemma 2 and apply Lemma 3. $\blacksquare$

---

## 4. Part III: Elementary Exponential and Binomial Tail Bounds

**Lemma 5 (Elementary Exponential Inequalities).**
1. *For all $x \in \mathbb{R}$, $1 - x \le e^{-x}$.*
2. *For all $x \in [0, 1/2]$, $e^{-2x} \le 1 - x$.*

*Proof.* (1) is the standard inequality $1 + u \le e^u$ at $u = -x$. For (2), if $0 \le x \le 1/2$ then $1 - x > 0$ and
$$(1 + 2x)(1 - x) = 1 + x(1 - 2x) \ge 1.$$
Since $1 + 2x \le e^{2x}$, we get $1 \le e^{2x}(1 - x)$; multiplying by $e^{-2x} > 0$ gives $e^{-2x} \le 1 - x$. $\blacksquare$

---

**Lemma 6 (Central Binomial Lower Bound).** *For every integer $r \ge 1$,*
$$2^{-2r} \binom{2r}{r} \ge \frac{1}{2\sqrt{r}}.$$

*Proof.* Induct on $r \ge 1$ to show $a_r := \big(2^{-2r}\binom{2r}{r}\big)^2 \ge \frac{1}{4r}$. At $r = 1$, $a_1 = (\frac{1}{2})^2 = \frac{1}{4}$. For $r \to r + 1$, the identity $\binom{2r+2}{r+1}(r + 1) = \binom{2r}{r} \cdot 2(2r + 1)$ gives $2^{-2(r+1)}\binom{2r+2}{r+1} = \frac{2r+1}{2(r+1)} \cdot 2^{-2r}\binom{2r}{r}$, so
$$a_{r+1} = \frac{(2r + 1)^2}{4(r + 1)^2} a_r \ge \frac{4r^2 + 4r + 1}{16 r (r + 1)^2} \ge \frac{4r(r + 1)}{16 r (r + 1)^2} = \frac{1}{4(r + 1)}.$$
Taking square roots completes the proof. $\blacksquare$

---

**Lemma 7 (Binomial Ratio Gaussian Lower Bound).** *For all integers $r \ge 1$ and $t \ge 0$ with $4t \le r$,*
$$\binom{2r}{r - t} \ge \binom{2r}{r} \exp\!\left(-\frac{2t^2}{r}\right).$$

*Proof.* We induct on $t$. At $t = 0$ both sides equal $\binom{2r}{r}$. Assume the inequality holds for $t$ and suppose $4(t + 1) \le r$. From $\binom{2r}{r - t}(r - t) = \binom{2r}{r - (t + 1)}(r + t + 1)$,
$$\binom{2r}{r - (t + 1)} = \binom{2r}{r - t}\left(1 - \frac{2t + 1}{r + t + 1}\right).$$
Since $4(t + 1) \le r$, we have $0 \le \frac{2t + 1}{r + t + 1} \le \frac{1}{2}$, so Lemma 5(2) and $r + t + 1 > r$ give
$$1 - \frac{2t + 1}{r + t + 1} \ge \exp\!\left(-\frac{2(2t + 1)}{r + t + 1}\right) \ge \exp\!\left(-\frac{2(2t + 1)}{r}\right).$$
Multiplying by the induction hypothesis and using $t^2 + (2t + 1) = (t + 1)^2$ yields the claim for $t + 1$. $\blacksquare$

---

**Lemma 8 (Uniform Tail Lower Bound).** *For all integers $A \ge 1$ and $m \ge 4(A + 1)$,*
$$q\big(2(m^2 + Am),\, m^2\big) \ge \frac{1}{3} \exp\big(-2(A + 1)^2\big).$$

*Proof.* Write $k := m^2$, $d := Am$, and $r := k + d = m^2 + Am$. Since $m \ge 8$, $k \ge m$. For each $u \in \{0, 1, \dots, m - 1\}$, set $t := d + 1 + u$ and $j := r - t = k - 1 - u \in \{k - m, \dots, k - 1\} \subseteq \{0, \dots, k - 1\}$. Then $t \le (A + 1)m$, so $4t \le 4(A + 1)m \le m^2 \le r$. By Lemmas 6 and 7 and $r \ge m^2$,
$$2^{-2r}\binom{2r}{r - t} \ge \frac{1}{2\sqrt{r}} \exp\!\left(-\frac{2t^2}{r}\right) \ge \frac{1}{2\sqrt{r}} \exp\big(-2(A + 1)^2\big).$$
Summing over the $m$ distinct indices $u \in \{0, \dots, m - 1\}$ yields
$$q(2r, k) \ge \frac{m}{2\sqrt{r}} \exp\big(-2(A + 1)^2\big).$$
Since $m \ge 4(A + 1) > A$, we have $4r = 4m^2 + 4Am \le 9m^2$, so $2\sqrt{r} \le 3m$ and $\frac{m}{2\sqrt{r}} \ge \frac{1}{3}$. $\blacksquare$

---

## 5. Part IV: Main Disproof and Quantitative $\Omega(\sqrt{\ln n})$ Divergence

We first isolate the square-budget randomized lower bound used in both the main disproof and the fixed-$n$ divergence theorem.

**Claim (Square-Budget Randomized Excess).** *Let $A \ge 1$, $n \ge 1 + \lceil 3 \ln 2 \cdot \exp(2(A + 1)^2) \rceil$, and $m \ge 4(A + 1)$ be integers. Then $n \ge 2$ and*
$$M(n, m^2) > m^2 + \frac{A}{4} m.$$

*Proof.* Set $q_0 := \frac{1}{3}\exp(-2(A + 1)^2) > 0$. Since $3\ln 2 \cdot \exp(2(A + 1)^2) > 0$, we have $n \ge 2$ and $(n - 1)q_0 \ge \ln 2$. By Lemma 8, $q_0 \le q(2(m^2 + Am), m^2) \le 1$, so Lemma 5(1) yields
$$\big(1 - q(2m^2 + 2Am, m^2)\big)^{n - 1} \le (1 - q_0)^{n - 1} \le \exp\big(-(n - 1)q_0\big) \le e^{-\ln 2} = \frac{1}{2}.$$
Substituting into Proposition 4 with $k = m^2 \ge 1$ and $d = Am \ge 1$ gives
$$M(n, m^2) \ge m^2 + \frac{2Am + 1}{4} \cdot \frac{1}{2} = m^2 + \frac{A}{4} m + \frac{1}{8} > m^2 + \frac{A}{4} m. \qquad \square$$

---

**Theorem 1 (Explicit Disproof of FRL-478).** *For every real number $C \in \mathbb{R}$, setting $C_+ := \max(C, 0)$, $A := \lceil 8 C_+ \rceil + 4$, $n := 1 + \lceil 3\ln 2 \cdot \exp(2(A + 1)^2) \rceil$, $m := \max(4(A + 1), 2^n)$, and $k := m^2$, we have $n \ge 2$, $k \ge 1$, and*
$$M(n, k) > \frac{1}{2} M_D(n, k) + C\sqrt{M_D(n, k)}.$$
*Consequently, $\neg \exists C \in \mathbb{R},\; \forall n \ge 2,\; \forall k \ge 0,\; M(n, k) \le \frac{1}{2} M_D(n, k) + C\sqrt{M_D(n, k)}$.*

*Proof.* Note that $A \ge 4$ satisfies $\frac{A}{4} \ge 2 C_+ + 1$, and $m \ge 4(A + 1)$, $m \ge 2^n \ge 4$. By the Claim, $n \ge 2$ and
$$M(n, k) > m^2 + \frac{A}{4} m \ge m^2 + (2 C_+ + 1) m.$$
By Lemma 1 and $2^n \le m \le m^2$, we have $0 \le M_D(n, k) \le 2m^2 + 2^n \le 3m^2 < 4m^2$, whence
$$\frac{1}{2} M_D(n, k) \le m^2 + \frac{m}{2} \qquad \text{and} \qquad \sqrt{M_D(n, k)} < 2m.$$
Using $C \le C_+$, $\sqrt{M_D(n, k)} \ge 0$, and $C_+ \ge 0$,
$$\frac{1}{2} M_D(n, k) + C\sqrt{M_D(n, k)} \le \left(m^2 + \frac{m}{2}\right) + C_+ (2m) = m^2 + \left(2 C_+ + \frac{1}{2}\right) m < M(n, k). \qquad \blacksquare$$

---

**Corollary 1 (Fixed-$n$ Divergence Rate).** *For every integer $A \ge 1$ and every integer $n \ge 1 + \lceil 3\ln 2 \cdot \exp(2(A + 1)^2) \rceil$,*
$$\limsup_{k \to \infty} \frac{M(n, k) - \frac{1}{2} M_D(n, k)}{\sqrt{M_D(n, k)}} \ge \frac{A}{4\sqrt{2}}.$$

*Proof.* For $k = m^2$ with $m \ge \max(4(A + 1), 2^{n+1} + 1)$, the Claim and Lemma 1 give $M(n, m^2) - \frac{1}{2}M_D(n, m^2) > \frac{A}{4} m - 2^{n-1} > 0$ and $1 \le M_D(n, m^2) \le 2m^2 + 2^n$, so
$$\frac{M(n, m^2) - \frac{1}{2} M_D(n, m^2)}{\sqrt{M_D(n, m^2)}} \ge \frac{\frac{A}{4} - 2^n / (2m)}{\sqrt{2 + 2^n / m^2}} \xrightarrow[m \to \infty]{} \frac{A}{4\sqrt{2}}. \qquad \blacksquare$$

---

**Corollary 2 (Quantitative $\Omega(\sqrt{\ln n})$ Scaling).** *For every integer $n \ge 2^{130}$, there exists $k \ge 0$ such that*
$$\frac{M(n, k) - \frac{1}{2} M_D(n, k)}{\sqrt{M_D(n, k)}} \ge \frac{1}{64}\sqrt{\ln n}.$$

*Proof.* Fix $n \ge 2^{130}$. From $1 - \frac{1}{2} \le e^{-1/2}$ and $2 \le e^1$ we have $\frac{1}{2} \le \ln 2 \le 1$, so $\ln n \ge 130 \ln 2 \ge 65$. Set $B := \sqrt{(\ln n)/4} = \frac{1}{2}\sqrt{\ln n} \ge 4$ and $A := \lfloor B \rfloor - 1 \ge 3$. Then $(A + 1)^2 \le B^2 = (\ln n)/4$, so $2(A + 1)^2 \le (\ln n)/2$. Since $n \ge 6$ and $3\ln 2 \le 3$, we have $\frac{n - 1}{3\ln 2} \ge \frac{n}{6}$ and $\ln 6 \le 3\ln 2 \le 3 \le (\ln n)/2$, whence
$$2(A + 1)^2 \le \frac{\ln n}{2} \le \ln n - \ln 6 = \ln\!\left(\frac{n}{6}\right) \le \ln\!\left(\frac{n - 1}{3\ln 2}\right).$$
Exponentiating yields $3\ln 2 \cdot \exp(2(A + 1)^2) \le n - 1$, hence $1 + \lceil 3\ln 2 \cdot \exp(2(A + 1)^2) \rceil \le n$. Meanwhile $A > B - 2 \ge B / 2 = \frac{1}{4}\sqrt{\ln n}$, and $\sqrt{2} < 2$, so
$$\frac{A}{4\sqrt{2}} > \frac{\sqrt{\ln n}}{16\sqrt{2}} > \frac{1}{64}\sqrt{\ln n}.$$
Applying Corollary 1 with $\varepsilon := \frac{A}{4\sqrt{2}} - \frac{1}{64}\sqrt{\ln n} > 0$ yields an integer $k$ meeting the claimed bound. $\blacksquare$

---

## 6. Compatibility with Prior Progress and Structural Commentary

*(This section provides interpretive context outside the Lean certificate.)*

- **Compatibility with `FRL-478-E1` ($M(n, k) \le \frac{1}{2} D(n, k) + O(\sqrt{D(n, k)})$):** Completely consistent. For fixed $n$ and $k \to \infty$, $D(n, k) = 2k + (2 + o_n(1))\sqrt{k \ln n}$, so $\frac{1}{2} D(n, k) = k + (1 + o_n(1))\sqrt{k \ln n}$, matching the true growth rate of $M(n, k)$. The disproof shows that replacing $D(n, k)$ by the actual deterministic optimum $M_D(n, k)$ is impossible uniformly because $D(n, k) - M_D(n, k) = \Theta(\sqrt{k \ln n})$ whenever $k \gg 4^n$.
- **Compatibility with `FRL-478-E2` ($M(n, k) = (\frac{1}{2} + o(1)) M_D(n, k)$ as $n + k \to \infty$):** Completely consistent. Along our counterexample $k = m^2 \ge 4^n$, $M(n, k)/M_D(n, k) = \frac{1}{2} + \Theta(\sqrt{(\ln n)/k}) \to \frac{1}{2}$ because the $\Theta(\sqrt{k \ln n})$ excess is $o(k)$ while being $\omega(\sqrt{k})$.
- **Compatibility with `FRL-478-E3` and `FRL-478-E4` (fixed $k$, $n \ge n_0(k)$):** Completely consistent. When $n$ is huge relative to $k$, $2^{n-1}$ dwarfs $k$ and the adversary has ample distinct advice vectors to match the Binomial Weights bound ($M_D(n, k) \ge D(n, k) - 1$, Theorem 5 of Cesa-Bianchi et al. 1996). Our counterexample lives in the complementary regime $k \gg 4^n$, where pigeonhole forces advice repetition and deterministic alternation collapses $M_D(n, k)$.
- **Exact small-$n$ behavior:** Exact dynamic programming over remaining mistake budgets confirms $M_D(2, k) = 2k + 1$, $M_D(3, k) = 2k + 1$ (already strictly below $D(3, k)$ for every $k \ge 2$, e.g., $M_D(3, 25) = 51$ vs. $D(3, 25) = 54$), and $M_D(4, k) = 2k + 2$ ($k \le 12$), illustrating that the deterministic collapse begins immediately at $n = 3$.
- **Internal randomization and proper Hedge boundary:** Because Lemma 2 averages over a finite oblivious distribution on $\mathcal{S}_{n, k}$ and Lemma 1 holds pathwise for every $\sigma \in \mathcal{S}_{n, k}$, the disproof remains valid even if randomized learners are granted arbitrary independent internal randomness and the adversary is adaptive. Conversely, requiring the learner to commit weights over experts before seeing $x_t$ (the proper Hedge game) is excluded by the problem specification.
