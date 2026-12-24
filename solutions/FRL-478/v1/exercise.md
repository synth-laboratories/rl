# Worked Example: Advice Alternation vs. Uniform Randomization for Small Expert Pools

Consider the unrestricted binary expert prediction game for small fixed expert counts $n = 2, 3, 4$ and growing mistake budgets $k$. Recall that:
- $D(n, k)$ is the largest integer $m$ satisfying $2^m \le n \sum_{j=0}^k \binom{m}{j}$ (the Binomial Weights bound).
- $M_D(n, k)$ is the actual minimax deterministic mistake bound.
- $M(n, k)$ is the actual minimax randomized expected mistake bound.

## Common Mistake

A tempting shortcut when analyzing `FRL-478` is to invoke Cesa-Bianchi, Freund, Helmbold, and Warmuth's Theorem 5 ($M_D(n, k) \ge D(n, k) - 1$) as if $M_D(n, k)$ and $D(n, k)$ always differed by at most $1$, and then combine that with Filmus, Hanneke, Mehalel, and Moran's Theorem 2.6 ($M(n, k) \le \frac{1}{2} D(n, k) + O(\sqrt{D(n, k)})$) to conclude "Yes." Why does this fail? Theorem 5 requires $n \ge n_0(k)$—the number of experts must be **enormous** relative to $k$. Once $n$ is fixed and $k$ grows past $2^{n-1}$, the adversary runs out of distinct advice patterns and must reuse advice vectors repeatedly. A deterministic learner exploits repeated advice patterns by alternating its predictions on learner-mistake rounds, collapsing $M_D(n, k)$ to $2k + O_n(1)$ while $D(n, k) = 2k + \Theta(\sqrt{k \ln n})$ and $M(n, k) = k + \Theta(\sqrt{k \ln n})$ keep growing at the $\sqrt{k \ln n}$ scale.

## Questions

1. **Complement-paired alternation on $n = 3$ experts.** List all $2^{3-1} = 4$ canonical advice classes $c(x) = (0, x_1 \oplus x_2, x_1 \oplus x_3)$ for $n = 3$. Trace the complement-paired learner $\mathcal{L}_{\mathrm{pair}}$ on the $5$-round sequence
   $$\sigma = \big(((0, 0, 1), 1),\; ((1, 1, 0), 1),\; ((0, 0, 1), 0),\; ((1, 1, 1), 0),\; ((1, 1, 0), 0)\big)$$
   and verify the class-alternation invariant $m_{c, 1}(t) = m_{c, 0}(t) + b^{(t)}(c)$ and the upper bound $L(\mathcal{L}_{\mathrm{pair}}, \sigma) \le 2k + 3$ (with the smallest $k$ making $\sigma$ admissible).
2. **Exact value of $M_D(3, k)$ vs. $D(3, k)$.** Show that **majority over surviving experts** (those with at most $k$ mistakes so far) achieves $M_D(3, k) = 2k + 1$ for every $k \ge 0$, and compare this with the Binomial Weights bound $D(3, 25) = 54$ and $D(3, 1000) = 2020$.
3. **Exact finite-uniform involution check on $(n, k, N) = (2, 1, 3)$.** Compute $q(t, 1)$ for $t = 0, 1, 2$, evaluate $\mathbb{E}[\tau_3]$ and the resulting lower bound $M(2, 1) \ge \frac{1}{2}\mathbb{E}[\tau_3]$ in exact rational arithmetic, and check why every stopped sequence $S_3(\omega)$ is $(2, 1)$-admissible even when $\tau_3(\omega) = 3$.
4. **Why advice alternation fails against a randomized adversary.** Suppose a deterministic or randomized learner tries to use $\mathcal{L}_{\mathrm{pair}}$ (or any rule that tracks past occurrences of each advice vector $x$) against the uniform adversary of Lemma 2 on $(n, k)$. Where does the alternation argument break down?
5. **Checking the explicit disproof parameters at $C = 0$.** Using Proposition 4 at $(n, k, d) = (2, 1, 1)$, evaluate the explicit lower bound on $M(2, 1)$ and verify whether it already exceeds $\frac{1}{2} M_D(2, 1) = \frac{3}{2}$ or why $n$ and $k$ must be larger to beat $\frac{1}{2} M_D(n, k) + C\sqrt{M_D(n, k)}$ for arbitrary $C$.

## Worked answers
**1.** The $4$ canonical classes in $\mathcal{C}_3 = \{c \in \{0, 1\}^3 : c_1 = 0\}$ are:
- $\mathbf{0} = (0, 0, 0)$ representing $\{000, 111\}$ (unanimous; $b(\mathbf{0}) \equiv 0$),
- $c^{(1)} = (0, 0, 1)$ representing $\{001, 110\}$,
- $c^{(2)} = (0, 1, 0)$ representing $\{010, 101\}$,
- $c^{(3)} = (0, 1, 1)$ representing $\{011, 100\}$.

Tracing $\mathcal{L}_{\mathrm{pair}}$ (starting from $b^{(0)} \equiv 0$) round by round:
- **Round 1:** $x_1 = 001$ ($c = c^{(1)}, x_{1,1} = 0$), $p_1 = 0 \oplus 0 = 0$, $y_1 = 1$. Learner errs; relative bit $x_{1,1} \oplus y_1 = 1$, so $m_{c^{(1)}, 1} = 1, m_{c^{(1)}, 0} = 0$, and $b^{(1)}(c^{(1)}) = 1$. (Expert mistakes: $e = (1, 1, 0)$.)
- **Round 2:** $x_2 = 110$ ($c = c^{(1)}, x_{2,1} = 1$), $p_2 = 1 \oplus 1 = 0$, $y_2 = 1$. Learner errs; relative bit $x_{2,1} \oplus y_2 = 0$, so $m_{c^{(1)}, 1} = 1, m_{c^{(1)}, 0} = 1$, and $b^{(2)}(c^{(1)}) = 0$. (Expert mistakes: $e = (1, 1, 1)$ — notice that across these two mistakes on $\{001, 110\}$, all three experts incurred one mistake!)
- **Round 3:** $x_3 = 001$ ($c = c^{(1)}, x_{3,1} = 0$), $p_3 = 0 \oplus 0 = 0$, $y_3 = 0$. Learner is correct; state unchanged. (Expert mistakes: $e = (1, 1, 2)$.)
- **Round 4:** $x_4 = 111$ ($c = \mathbf{0}, x_{4,1} = 1$), $p_4 = 1 \oplus 0 = 1$, $y_4 = 0$. Learner errs on unanimous class; $m_{\mathbf{0}, 1} = 1, m_{\mathbf{0}, 0} = 0$, $b(\mathbf{0})$ stays $0$. (Expert mistakes: $e = (2, 2, 3)$.)
- **Round 5:** $x_5 = 110$ ($c = c^{(1)}, x_{5,1} = 1$), $p_5 = 1 \oplus 0 = 1$, $y_5 = 0$. Learner errs; relative bit $x_{5,1} \oplus y_5 = 1$, so $m_{c^{(1)}, 1} = 2, m_{c^{(1)}, 0} = 1$, and $b^{(5)}(c^{(1)}) = 1$. (Expert mistakes: $e = (3, 3, 3)$.)

At $t = 5$, $m_{c^{(1)}, 1}(5) = 2 = 1 + 1 = m_{c^{(1)}, 0}(5) + b^{(5)}(c^{(1)})$, $m_{\mathbf{0}, 0}(5) = 0$, total learner mistakes $L = 4$, and the minimum expert mistake count is $k = 3$, satisfying $4 \le 2(3) + 3 = 9$.

**2.** For the lower bound $M_D(3, k) \ge 2k + 1$, simply fix $x_t = (0, 1, 1)$ on $2k + 1$ rounds and choose $y_t = 1 - p_t$ at every round; whichever bit occurs at most $k$ times among $y_1, \dots, y_{2k+1}$ leaves either expert $1$ or experts $2, 3$ with at most $k$ mistakes.

For the upper bound, predict the majority of the **surviving** experts (those with at most $k$ mistakes so far), breaking ties on $2$ surviving experts by following either surviving expert. Let $m_3$ be the number of learner mistakes up to and including the first round where at least one expert reaches $k + 1$ mistakes (if no expert ever reaches $k + 1$, at least $2$ experts err per learner mistake, so $2L \le 3k \implies L \le 2k$). Since reaching $k + 1$ mistakes takes at least $k + 1$ learner mistakes, $m_3 \ge k + 1$.
- For any remaining subset of surviving experts with remaining mistake budgets $r_i = k - a_i \ge 0$, consider the potential $\Phi = \sum_{i \text{ surviving}} (r_i + 1)$. Each subsequent learner mistake reduces $\Phi$ by at least $1$, and admissibility requires $\Phi \ge 1$ at the end; thus at most $\Phi - 1$ additional mistakes can occur.
- If **one** expert dies at mistake $m_3$ and two survive with mistakes $a, b \le k$, then $(k + 1) + a + b \ge 2m_3$, so $\Phi - 1 = (k - a) + (k - b) + 1 \le 3k + 2 - 2m_3$, giving total mistakes $\le m_3 + (3k + 2 - 2m_3) = 3k + 2 - m_3 \le 2k + 1$.
- If **two** experts die at mistake $m_3$ and one survives with $a \le k$, then $2(k + 1) + a \ge 2m_3$, so $\Phi - 1 = k - a \le 3k + 2 - 2m_3$, again giving total mistakes $\le 3k + 2 - m_3 \le 2k + 1$.
- If all three die simultaneously at $m_3$, that round is already inadmissible.

Hence $M_D(3, k) = 2k + 1$ for all $k \ge 0$, strictly below $D(3, 25) = 54$ (gap $3$) and $D(3, 1000) = 2020$ (gap $19$, growing as $\Theta(\sqrt{k})$).

**3.** For $k = 1$, $q(t, 1) = 2^{-t}\binom{t}{0} = 2^{-t}$, so $q(0, 1) = 1$, $q(1, 1) = \frac{1}{2}$, and $q(2, 1) = \frac{1}{4}$. Because $\tau_3 = \max(T_1^{(3)}, T_2^{(3)})$ and the two columns are independent,
$$\mathbb{P}(\tau_3 > t) = 1 - \big(1 - q(t, 1)\big)^2 \implies \mathbb{P}(\tau_3 > 0) = 1,\;\; \mathbb{P}(\tau_3 > 1) = \frac{3}{4},\;\; \mathbb{P}(\tau_3 > 2) = \frac{7}{16}.$$
Therefore
$$\mathbb{E}[\tau_3] = 1 + \frac{3}{4} + \frac{7}{16} = \frac{35}{16}, \qquad M(2, 1) \ge \frac{1}{2}\mathbb{E}[\tau_3] = \frac{35}{32} = 1.09375$$
(and letting $N \to \infty$ gives $\frac{1}{2}\mathbb{E}[\tau] = \frac{1}{2}\sum_{t=0}^\infty (2 \cdot 2^{-t} - 4^{-t}) = \frac{4}{3}$).

Pathwise admissibility at $\tau_3(\omega) = 3$: by the stopping-time equivalence (1), $\tau_3(\omega) > 2$ means some expert $i^* \in \{1, 2\}$ had $Z_{i^*}(2; \omega) < 1$, i.e., $0$ mistakes in the first two rounds. Round $3$ adds at most $1$ mistake to $i^*$, so $Z_{i^*}(3; \omega) \le 1$, ensuring $S_3(\omega) \in \mathcal{S}_{2, 1}$ even on the truncation boundary.

**4.** In the deterministic game, the adversary can only score a point ($1$) against the learner by setting $y_t = 1 - p_t$; if the adversary ever sets $y_t = p_t$, the learner scores $0$ loss while some experts still incur mistakes. Thus alternation forces the adversary's labels on repeated mistake rounds of class $c$ to alternate deterministically ($0, 1, 0, 1, \dots$). Against a **randomized** learner under uniform $x_t, y_t$, the adversary does **not** need $y_t = 1 - p_t$: regardless of what $p_t \in [0, 1]$ the learner outputs—even if the learner alternates $p_t$—an independent uniform $y_t$ produces expected loss $\frac{1}{2}|p_t - 0| + \frac{1}{2}|p_t - 1| = \frac{1}{2}$ on **every** round! Because $y_t$ is not forced to alternate on repeated $x$, the $n$ experts' mistake counts remain $n$ independent binomial walks whose hitting times exhibit the $\Theta(\sqrt{k \ln n})$ extreme-value fluctuation.

**5.** At $(n, k, d) = (2, 1, 1)$, $q(2k + 2d, k) = q(4, 1) = \frac{1}{16}$, so Proposition 4 gives
$$M(2, 1) \ge 1 + \frac{3}{4} \cdot \frac{1}{16} = \frac{67}{64} = 1.046875,$$
which is below $\frac{1}{2} M_D(2, 1) = \frac{3}{2} = 1.5$ (and even the exact $N \to \infty$ bound $\frac{4}{3} \approx 1.333$ is below $1.5$ at $k = 1$; indeed at $n = 2$, $\frac{1}{2}\mathbb{E}[\tau]$ overtakes $\frac{1}{2} M_D(2, k) = k + \frac{1}{2}$ starting at $k \ge 2$, where $\frac{1}{2}\mathbb{E}[\tau] \approx 2.519 > 2.5$, and stays within $O(\sqrt{k})$ for fixed $n = 2$). Beating $\frac{1}{2} M_D(n, k) + C\sqrt{M_D(n, k)}$ for arbitrary $C > 0$ requires **two** stages: first choosing $n$ large enough that the extreme-value multiplier $\Theta(\sqrt{\ln n})$ in $M(n, k) \ge k + \Omega(\sqrt{k \ln n})$ beats $C$, and second choosing $k = m^2 \ge 4^n$ large enough that the deterministic overhead $2^{n-1} - 1$ becomes negligible compared to $\sqrt{k}$.
