# Worked Example: Multiclass Mismatch Conservation, Single-Round Tradeoff, and Why Obliviousness Drops the Factor of $k$

To make the mechanism of Theorem 1 transparent, we trace explicit finite examples of the single-round conservation law (Lemma 3), the Bayesian information–mistake tradeoff (Lemma 4), and the matching lower bound (Lemma 7).

### Instance A: Low-Confidence Clean Round ($k = 4$, $p = (\frac{1}{4}, \frac{1}{4}, \frac{1}{4}, \frac{1}{4})$, $\epsilon = \frac{1}{64}$)

Suppose $k = 4$, the canonical valid expert's prediction $X$ is uniform over $\{1, 2, 3, 4\}$ ($p(y) = \frac{1}{4} < \frac{1}{2}$ for all $y$), and the adversary corrupts $X$ into $Y \ne X$ with total probability $\epsilon = \frac{1}{64}$ by flipping label $1 \to 2$ with probability $\frac{1}{64}$ (and leaving $Y = X$ otherwise).

### Instance B: High-Confidence Round Near the Boundary ($k = 4$, $p = (\frac{3}{4}, \frac{1}{12}, \frac{1}{12}, \frac{1}{12})$)

Compare two noise levels on $p(y_{\max}) = \frac{3}{4}$ ($q = 1 - p(1) = \frac{1}{4}$):
- **Regime B1 (clean):** $\epsilon = \frac{1}{64} < \frac{q}{8} = \frac{1}{32}$.
- **Regime B2 (noisy):** $\epsilon = \frac{1}{16} > \frac{q}{8}$.

### Instance C: Lower-Bound Secret-Digit Phase ($n = 9, k = 3, r = 2$)

Here $d = \lfloor \log_3 9 \rfloor = 2$, $k^d = 9 = n$, and $T = k d + r = 8$ rounds ($2$ phases of $3$ rounds plus $2$ uniform noise rounds).

## Common Mistakes

1. **Expecting an adaptive adversary to obey the same conservation law:** Under an adaptive weak-realizable adversary (Filmus et al., Theorem C.12), after seeing the learner's guess $\hat{Y}_t$, the adversary can force a mismatch specifically on the single queried label $\hat{Y}_t$, decoupling the learner's query distribution from the canonical expert $I^*$ and restoring the $\Omega(k r)$ mistake penalty. Obliviousness is essential to establish $\hat{Y}_t \perp (I^*, Y_t) \mid (H_{t-1}, X_t)$, which forces the adversary's error mass $\epsilon$ to distribute across labels *before* knowing $\hat{Y}_t$.
2. **Trying to prove Lemma 3 with $k$-label multi-label feedback instead of a single true label $Y \in [k]$:** If multiple labels could be simultaneously correct on a round, $\sum_{y=1}^k \delta_y$ could be as large as $k\epsilon$ instead of $2\epsilon$, destroying the $\sum_{y \notin G} p(y) \le 16\epsilon$ Markov bound. The factor $2$ (independent of $k$) uses the fact that $X$ and $Y$ each take a *single* value in $[k]$.
3. **Dropping the second lower bound $M(n, k, r) \ge r$ when $k = 2$:** Bound 1 alone gives $\frac{1}{2}\lfloor \log_2 n \rfloor + \frac{1}{2} r$, which is already $\Theta(\log_2 n + r)$, while Bound 2 sharpens the constant on $r$ to $1$ for all $k \ge 2$ (matching the exact full-information binary lower bound on $2r$ coin flips).

## Questions

1. **Exact conservation check on Instance A:** Compute $\delta_y = \mathbb{P}(\mathbf{1}[X = y] \ne \mathbf{1}[Y = y])$ for each $y \in \{1, 2, 3, 4\}$, verify $\sum_{y=1}^4 \delta_y = 2\epsilon = \frac{1}{32}$, identify the sets $G = \{y : \delta_y \le p(y)/8\}$ and $G' = \{y \in G : p(y) \ge \frac{1}{4k}\}$, and compute the lower bound on $J$ guaranteed by Lemma 3.
2. **Checking both subcases of Case 1 on Instance B:** For Regimes B1 and B2, verify which subcase of Lemma 3 applies ($q > 8\epsilon$ vs. $q \le 8\epsilon$), compute the exact mistake bound $M \le q + \epsilon$, and check the Lemma 3 inequality $M \le \frac{128}{7}\frac{k}{\ln k} J + 32\epsilon$.
3. **Why $\sum_{y=1}^k \delta_y = 2\epsilon$ holds identically:** Prove pointwise on every sample point $\omega \in \Omega$ that $\sum_{y=1}^k \mathbf{1}[\mathbf{1}[X(\omega) = y] \ne \mathbf{1}[Y(\omega) = y]] = 2\cdot \mathbf{1}[X(\omega) \ne Y(\omega)]$.
4. **Computing Lemma 7's lower bound on Instance C:** For $(n, k, r) = (9, 3, 2)$, compute Bound 1 and Bound 2 from Lemma 7, verify that every sequence in the support of $\mu_1$ lies in $\mathcal{S}_8^{\mathrm{exact}}$, and compute the exact expected mistakes of the deterministic learner that guesses $(1, 2, 3)$ in every phase and $1$ in the last two rounds.

## Worked answers

**1.** On Instance A ($p(y) = \frac{1}{4}$ and the only corruption is $X = 1, Y = 2$ with probability $\frac{1}{64}$):
- $\delta_1 = \mathbb{P}(X = 1, Y \ne 1) = \frac{1}{64}$;
- $\delta_2 = \mathbb{P}(X \ne 2, Y = 2) = \frac{1}{64}$;
- $\delta_3 = \delta_4 = 0$.
Thus $\sum_{y=1}^4 \delta_y = \frac{1}{64} + \frac{1}{64} + 0 + 0 = \frac{1}{32} = 2\epsilon$. Since $p(y)/8 = \frac{1}{32}$ and $\frac{1}{4k} = \frac{1}{16}$, every $y \in \{1, 2, 3, 4\}$ satisfies $\delta_y \le \frac{1}{64} < \frac{1}{32}$ and $p(y) = \frac{1}{4} \ge \frac{1}{16}$, so $G = G' = \{1, 2, 3, 4\}$ with $\sum_{y \in G'} p(y) = 1 > \frac{1}{4}$. Lemma 3 guarantees $I(\mathbf{1}[X = y]; \mathbf{1}[Y = y]) \ge \frac{7 \ln 4}{32 \cdot 4} = \frac{7 \ln 4}{128}$ for each $y$, hence $J \ge \frac{7 \ln 4}{128}$ and $\frac{128}{7}\frac{4}{\ln 4} J \ge 4 > 1 \ge M$.

**2.** On Instance B ($p(1) = \frac{3}{4} \ge \frac{1}{2}$, so $\tilde{p} = \delta_1$ and $q = \frac{1}{4}$):
- **Regime B1 ($\epsilon = \frac{1}{64}$):** Here $q = \frac{1}{4} > 8\epsilon = \frac{1}{8}$ (Subcase 1b). We have $M \le q + \epsilon = \frac{17}{64} < \frac{9}{32}$, while $J \ge h(\frac{1}{4}) - h(\frac{1}{32}) \ge \frac{1}{2} q = \frac{1}{8}$. Hence $\frac{128}{7}\frac{4}{\ln 4} J \ge \frac{64}{7 \ln 4} \approx 6.59 \gg \frac{17}{64} \ge M$.
- **Regime B2 ($\epsilon = \frac{1}{16}$):** Here $q = \frac{1}{4} \le 8\epsilon = \frac{1}{2}$ (Subcase 1a). Even if $J = 0$, $M \le q + \epsilon = \frac{5}{16} \le 9\epsilon = \frac{9}{16} < 32\epsilon = 2$, so $M \le \frac{128}{7}\frac{k}{\ln k} J + 32\epsilon$ holds with room to spare.

**3.** Fix any $\omega \in \Omega$.
- If $X(\omega) = Y(\omega)$, then $\mathbf{1}[X(\omega) = y] = \mathbf{1}[Y(\omega) = y]$ for every $y \in [k]$, so the sum is $0 = 2 \cdot 0$.
- If $X(\omega) \ne Y(\omega)$, then $\mathbf{1}[X(\omega) = y] \ne \mathbf{1}[Y(\omega) = y]$ holds for *exactly two* values of $y \in [k]$: namely $y = X(\omega)$ (where $1 \ne 0$) and $y = Y(\omega)$ (where $0 \ne 1$). Hence the sum is $2 = 2 \cdot 1$.
Taking expectations over $\omega$ gives $\sum_{y=1}^k \delta_y = 2\epsilon$.

**4.** On Instance C ($n = 9, k = 3, r = 2$, $d = 2$):
- Bound 1 gives $\frac{3 - 1}{2} \cdot 2 + \frac{3 - 1}{3} \cdot 2 = 2 + \frac{4}{3} = \frac{10}{3}$; Bound 2 gives $r = 2$; hence $\max(\frac{10}{3}, 2) = \frac{10}{3}$.
- Every sequence in the support of $\mu_1$ has length $8$: expert $s^* = (s_1^*, s_2^*)$ agrees with $y_t = s_1^*$ on rounds $1$–$3$ ($0$ mistakes), agrees with $y_t = s_2^*$ on rounds $4$–$6$ ($0$ mistakes), and makes at most $2$ mistakes on rounds $7$–$8$, so total mistakes $\le 2 = r$, placing every realization in $\mathcal{S}_8^{\mathrm{exact}}$.
- For the deterministic learner guessing $(1, 2, 3)$ in each phase: if $s_m^* = 1$, $0$ mistakes; if $s_m^* = 2$, $1$ mistake; if $s_m^* = 3$, $2$ mistakes; average per phase $= \frac{0 + 1 + 2}{3} = 1$. Across $2$ phases that is $2$ mistakes, plus $\frac{2}{3}$ expected mistakes on each of rounds $7$ and $8$, totaling $2 + \frac{4}{3} = \frac{10}{3}$—attaining Bound 1 identically.
