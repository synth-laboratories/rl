# Strong NP-Hardness of Committed Negative-Inspection Contracts Under Weak MLRP

**No (conditional on $\mathbf{P} \neq \mathbf{NP}$).** Deciding whether a committed negative-inspection contract achieves a given utility threshold
$$\max_{C \in \mathcal{C}} U(C) \ge \tau$$
from [FRL-582](statement.md) is **strongly NP-hard** via an explicit deterministic polynomial-time Karp reduction from **Exact Cover by 3-Sets (X3C)**. Strong NP-hardness holds even when restricted to binary refined outcomes ($r = 2$), strictly positive probability tables satisfying weak monotone likelihood ratios (MLRP), strictly increasing nonnegative action costs with $c_1 = 0$, uniform unit inspection costs ($\gamma_k = 1$), and nonnegative outcome-monotone customer rewards ($0 = R_{k, 0} \le R_{k, 1}$).

Moreover, the reduction creates an explicit inverse-quadratic utility gap between YES and NO instances:
- On every YES instance, an explicit deterministic rational contract $C^* \in \mathcal{C}$ (with $p_k \in \{0, 1\}$) attains $U(C^*) = \max_{C \in \mathcal{C}} U(C) = \tau$.
- On every NO instance, every real contract $C \in \mathcal{C}$ satisfies $U(C) < \tau - \frac{1}{6 m^2}$ (and $\sup_{C \in \mathcal{C}} U(C) < \tau - \frac{1}{6 m^2}$, with the sharper bound $\tau - \frac{1}{24 M^2}$ in the main regime $1 \le q \le M$).

Hence even approximating $\max_{C \in \mathcal{C}} U(C)$ within additive error $\frac{1}{12 m^2}$ is strongly NP-hard. Conversely, the decision problem lies in the existential theory of the reals $\exists \mathbb{R} \subseteq \mathbf{PSPACE}$, so strong NP-hardness is the sharpest complexity-theoretic negative resolution possible without separating $\mathbf{P}$ from $\mathbf{PSPACE}$.

All core algebraic lemmas, the full reduction $\mathcal{R}$, exact validity and linear-in-$M$ rational numerator/denominator bounds, exact YES attainment, universal NO separation, additive inapproximability equivalence, and the finite-disjunction real quadratic reformulation are formally verified in Lean 4.24.0 + Mathlib in [`Solution.lean`](Solution.lean); see [the correspondence audit](review/scope.md) for the exact scope boundary between the Lean certificate and standard complexity-theoretic theorems.

---

## 1. Model and Main Results

An instance $\mathcal{J} = (n, m, r, q^0, (q^k)_{k=1}^m, c, \gamma, R, \tau)$ of $\mathsf{CNI\text{-}UT}$ consists of positive integers $n, m, r \ge 1$ and binary-encoded rational data:
- Coarse signal table $q^0 \in \mathbb{Q}_{\ge 0}^{n \times m}$ and signal-dependent refined outcome tables $q^k \in \mathbb{Q}_{\ge 0}^{n \times r}$ ($k \in \{1, \dots, m\}$), each row-stochastic ($\sum_k q^0_{i, k} = 1$, $\sum_j q^k_{i, j} = 1$) and satisfying **weak MLRP**: for all $1 \le i < i' \le n$,
  $$q^0_{i, a} q^0_{i', b} \ge q^0_{i, b} q^0_{i', a} \quad (1 \le a < b \le m), \qquad q^k_{i, a} q^k_{i', b} \ge q^k_{i, b} q^k_{i', a} \quad (0 \le a < b \le r - 1).$$
- Weakly ordered nonnegative provider action costs $0 \le c_1 \le \dots \le c_n$ ($c \in \mathbb{Q}^n$), nonnegative inspection costs $\gamma \in \mathbb{Q}_{\ge 0}^m$, customer rewards $R \in \mathbb{Q}^{m \times r}$, and threshold $\tau \in \mathbb{Q}$.

The feasible set $\mathcal{C}$ of **committed negative-inspection contracts** consists of all real tuples $C = (p, s, t)$ with $p \in [0, 1]^m$, $s \in \mathbb{R}_{\ge 0}^m$, and $t \in \mathbb{R}^{m \times r}$ satisfying $0 \le t_{k, j} \le s_k$ for all $k, j$. For each $C \in \mathcal{C}$ and action $i \in \{1, \dots, n\}$:
$$R(i) := \sum_{k=1}^m \sum_{j=0}^{r-1} q^0_{i, k} q^k_{i, j} R_{k, j}, \qquad \mathrm{Pay}_i(C) := \sum_{k=1}^m q^0_{i, k} \left((1 - p_k) s_k + p_k \sum_{j=0}^{r-1} q^k_{i, j} t_{k, j}\right),$$
$$\mathrm{Insp}_i(C) := \sum_{k=1}^m q^0_{i, k} \gamma_k p_k, \qquad \mathrm{Cost}_i(C) := \mathrm{Pay}_i(C) + \mathrm{Insp}_i(C), \qquad U(C; i) := R(i) - \mathrm{Cost}_i(C).$$
The provider best-response set is $A^*(C) := \arg\max_{i \in \{1, \dots, n\}} (\mathrm{Pay}_i(C) - c_i)$ (nonempty since $n \ge 1$), and customer utility under customer-favoring tie-breaking is $U(C) := \max_{i \in A^*(C)} U(C; i)$.

*(Indexing note: in `Solution.lean`, actions and coarse signals are $0$-indexed in `Fin n` and `Fin m`; this manuscript uses $1$-indexed actions $1, \dots, n$ and coarse signals $1, \dots, m$, with $0$-indexed refined outcomes $j \in \{0, 1\}$, matching the notation of `question.json` and Saig et al., 2026.)*

**Theorem 1 (Strong NP-Hardness with Polynomial Promise Gap).**
*There is a deterministic polynomial-time algorithm $\mathcal{R}$ mapping any instance $\mathcal{I} = (U, \mathcal{S})$ of Exact Cover by 3-Sets (X3C) with $|U| = 3q$ ($q \in \mathbb{Z}_{\ge 0}$) and $|\mathcal{S}| = M \in \mathbb{Z}_{\ge 0}$ to a valid instance $\mathcal{J} = \mathcal{R}(\mathcal{I})$ of $\mathsf{CNI\text{-}UT}$ such that:*
1. *(Uniform structure and unary-bounded rationals)* *$r = 2$, $n \le 8M + 3$, $m \le 2M + 2$, every entry of $q^0$ and $q^k$ is strictly positive and satisfies weak MLRP, $\gamma_k = 1$ for all $k$, $0 \le R_{k, 0} \le R_{k, 1}$ for all $k$, and every rational entry of $q^0, q^k, c, \gamma, R, \tau$ has reduced numerator magnitude at most $\max(1, 3072 M)$ and reduced denominator at most $\max(2, 128 M)$. In the main regime $1 \le q \le M$, additionally $n = 2(M + 3q) + 3$, $m = 2M + 2$, and $0 = c_1 < c_2 < \dots < c_n$.*
2. *(Completeness and exact attainment)* *If $\mathcal{I}$ admits an exact cover, then there exists a deterministic rational contract $C^* \in \mathcal{C}$ (with $p_k \in \{0, 1\}$) achieving $U(C^*) = \max_{C \in \mathcal{C}} U(C) = \sup_{C \in \mathcal{C}} U(C) = \tau$.*
3. *(Soundness and quantitative gap)* *If $\mathcal{I}$ admits no exact cover, then every real contract $C \in \mathcal{C}$ satisfies*
   $$U(C) < \tau - \frac{1}{6 m^2} \qquad \text{and} \qquad \sup_{C \in \mathcal{C}} U(C) < \tau - \frac{1}{6 m^2},$$
   *with the sharper bound $U(C) < \tau - \frac{1}{24 M^2}$ whenever $1 \le q \le M$.*

**Corollary 1 (Negative Resolution of FRL-582).**
*$\mathsf{CNI\text{-}UT}$ is strongly NP-hard. Unless $\mathbf{P} = \mathbf{NP}$, no deterministic algorithm decides $\max_{C \in \mathcal{C}} U(C) \ge \tau$ in time polynomial in the input bit length.*

**Corollary 2 (Additive Inapproximability).**
*Unless $\mathbf{P} = \mathbf{NP}$, no deterministic polynomial-time algorithm computes an estimate $\widehat{U}$ satisfying $\big|\widehat{U} - \sup_{C \in \mathcal{C}} U(C)\big| \le \frac{1}{12 m^2}$ on every valid instance.*

**Proposition 1 (Complexity Upper Bound).**
*$\mathsf{CNI\text{-}UT}$ belongs to $\exists \mathbb{R} \subseteq \mathbf{PSPACE}$.*

---

## 2. Deduction Coordinates and Core Algebraic Lemmas

Under negative inspection ($0 \le t_{k, j} \le s_k$), define the **expected deduction variables** $x_{k, j} := p_k (s_k - t_{k, j}) \in [0, p_k s_k]$. Since $\sum_j q^k_{i, j} = 1$,
$$(1 - p_k) s_k + p_k \sum_j q^k_{i, j} t_{k, j} = s_k - \sum_j q^k_{i, j} x_{k, j}.$$
For $r = 2$, a uniform target distribution $q^k_{i^*, 0} = q^k_{i^*, 1} = \frac{1}{2}$, and $\gamma_k = 1$, each coarse signal $k$ enters IC differences via the single signed variable $y_k := x_{k, 0} - x_{k, 1} \in \mathbb{R}$, while its exact minimum cost in $\mathrm{Pay}_{i^*} + \mathrm{Insp}_{i^*}$ is given by
$$\Phi(y) := \begin{cases} 2\sqrt{|y|} - \dfrac{1}{2}|y| & \text{if } |y| \le 1, \\[6pt] 1 + \dfrac{1}{2}|y| & \text{if } |y| > 1. \end{cases}$$

**Lemma 1 (Single-Signal Cost Lower Bound).**
*Let $p \in [0, 1]$, $s \ge 0$, and $t_0, t_1 \in [0, s]$. With $x_0 := p(s - t_0)$, $x_1 := p(s - t_1)$, and $y := x_0 - x_1$,*
$$s - \frac{1}{2}(x_0 + x_1) + p \ge \Phi(y).$$

*Proof.* Set $\mu := \min(x_0, x_1) \ge 0$ and $s' := s - \mu$. Because $0 \le x_j \le p s \le s$, we have $s' \ge 0$, $|y| = \max(x_0, x_1) - \mu$, $x_0 + x_1 = \max(x_0, x_1) + \mu$, and therefore
$$s - \frac{1}{2}(x_0 + x_1) + p = s' + p - \frac{1}{2}|y|, \qquad p s' = p s - p\mu \ge \max(x_0, x_1) - \mu = |y|.$$
- **Case 1 ($|y| \le 1$):** From $(\sqrt{s'} - \sqrt{p})^2 \ge 0$ and $p s' \ge |y|$, $s' + p \ge 2\sqrt{p s'} \ge 2\sqrt{|y|}$, giving $s' + p - \frac{1}{2}|y| \ge 2\sqrt{|y|} - \frac{1}{2}|y| = \Phi(y)$.
- **Case 2 ($|y| > 1$):** Here $p s' \ge |y| > 1 > 0$ forces $p > 0$. By the exact algebraic identity
  $$p\big(s' + p - 1 - |y|\big) = (p s' - |y|) + (1 - p)(|y| - p) \ge 0,$$
  dividing by $p > 0$ yields $s' + p \ge 1 + |y|$, so $s' + p - \frac{1}{2}|y| \ge 1 + \frac{1}{2}|y| = \Phi(y)$. $\square$

**Lemma 2 (Elementary Bounds on $\Phi$).** *For every $z \in \mathbb{R}$:*
1. *(Linear coercivity)* $\Phi(z) \ge \dfrac{1}{2}|z| \ge 0$.
2. *(Anchor bound at $z = 32$)* $\Phi(z) \ge 17 - \dfrac{17}{32} \max(32 - z, 0)$.
3. *(Strict concavity margin on $[-1, 1]$)* If $|z| \le 1$, then $\Phi(z) \ge \dfrac{3}{2}|z| + \dfrac{1}{2}\min(|z|, 1 - |z|)$.
4. *(Super-unit tail)* If $|z| > 1$, then $\Phi(z) = \dfrac{3}{2} + \dfrac{1}{2}(|z| - 1) > \dfrac{3}{2}$.

*Proof.*
- *(1)* If $|z| \le 1$, then $|z| \le \sqrt{|z|}$, so $\Phi(z) \ge \frac{3}{2}|z| \ge \frac{1}{2}|z| \ge 0$; if $|z| > 1$, $\Phi(z) = 1 + \frac{1}{2}|z| > \frac{1}{2}|z|$.
- *(2)* Split into four exhaustive regimes: for $z \ge 32$, $\Phi(z) = 1 + \frac{1}{2}z \ge 17$; for $1 < z < 32$, $\Phi(z) - \frac{17}{32}z = 1 - \frac{z}{32} > 0$; for $0 \le z \le 1$, $\Phi(z) \ge \frac{3}{2}z \ge \frac{17}{32}z$; for $z < 0$, $\frac{17}{32}z < 0 \le \Phi(z)$.
- *(3)* Put $u := |z| \in [0, 1]$ and $t := \sqrt{u} \in [0, 1]$, so $\Phi(z) - \frac{3}{2} u = 2t(1 - t)$. If $u \le \frac{1}{2}$, then $u = t^2 \le t$ and $(1 - t)(1 + t) = 1 - u \ge \frac{1}{2}$ with $1 + t \le 2$ gives $1 - t \ge \frac{1}{4}$, so $2t(1 - t) \ge \frac{1}{2}u$. If $u > \frac{1}{2}$, then $t > \frac{1}{2}$ implies $2t > 1 \ge \frac{1}{2}(1 + t)$, so $2t(1 - t) \ge \frac{1}{2}(1 + t)(1 - t) = \frac{1}{2}(1 - u)$.
- *(4)* Direct from $1 + \frac{1}{2}|z| = \frac{3}{2} + \frac{1}{2}(|z| - 1)$. $\square$

**Lemma 3 (Quantitative Pair Excess and Binary Rounding Bound).**
*Let $a, b \in \mathbb{R}$ and $\eta \ge 0$ satisfy $a + b \ge 1 - \eta$. Define $\Delta := \Phi(a) + \Phi(b) - \big(\frac{3}{2} - \frac{3}{2}\eta\big)$. Then $\Delta \ge 0$ and*
$$\min(|a|, |a - 1|) \le 2\Delta + \eta.$$

*Proof.*
For $\Delta \ge 0$: if $|a| > 1$ or $|b| > 1$, Lemma 2(1,4) gives $\Phi(a) + \Phi(b) > \frac{3}{2} \ge \frac{3}{2} - \frac{3}{2}\eta$; if $|a|, |b| \le 1$, Lemma 2(3) gives $\Phi(a) + \Phi(b) \ge \frac{3}{2}(|a| + |b|) \ge \frac{3}{2}(a + b) \ge \frac{3}{2}(1 - \eta)$.

For $\min(|a|, |a - 1|) \le 2\Delta + \eta$:
- **Case 1 ($a < 0$):** Here $\min(|a|, |a - 1|) = |a| = -a$. If $|b| \ge 1$, then $\Phi(b) \ge \frac{3}{2}$ and $\Phi(a) \ge \frac{1}{2}|a|$, so $\Delta \ge \frac{1}{2}|a|$ and $|a| \le 2\Delta \le 2\Delta + \eta$. If $|b| < 1$, then $1 > b \ge 1 - \eta + |a|$, so $|a| < \eta \le 2\Delta + \eta$.
- **Case 2 ($a > 1$):** Here $\min(|a|, |a - 1|) = a - 1$. Lemma 2(1,4) yields $\Delta \ge \frac{1}{2}(a - 1)$, so $a - 1 \le 2\Delta \le 2\Delta + \eta$.
- **Case 3 ($0 \le a \le 1$):** Put $d := \min(a, 1 - a)$. By Lemma 2(3), $\Phi(a) \ge \frac{3}{2}a + \frac{1}{2}d$. If $|b| \le 1$, Lemma 2(3) gives $\Phi(b) \ge \frac{3}{2}b$, so $\Phi(a) + \Phi(b) \ge \frac{3}{2}(a + b) + \frac{1}{2}d \ge \frac{3}{2}(1 - \eta) + \frac{1}{2}d$, hence $d \le 2\Delta \le 2\Delta + \eta$. If $|b| > 1$, Lemma 2(4) gives $\Phi(b) > \frac{3}{2}$, so $\Delta > \Phi(a) \ge \frac{1}{2}d$, hence $d < 2\Delta \le 2\Delta + \eta$. $\square$

---

## 3. Explicit Polynomial-Time Reduction from X3C

An instance $\mathcal{I} = (U, \mathcal{S})$ of **Exact Cover by 3-Sets (X3C)** (Karp, 1972; Garey & Johnson, 1979, Problem [SP2]) consists of a universe $U = \{1, \dots, 3q\}$ ($q \in \mathbb{Z}_{\ge 0}$) and a list $\mathcal{S} = (S_1, \dots, S_M)$ ($M \in \mathbb{Z}_{\ge 0}$) of $3$-element subsets $S_v \subseteq U$ ($|S_v| = 3$). $\mathcal{I}$ is a YES instance iff there exists $S \subseteq \{1, \dots, M\}$ covering every $u \in U$ exactly once (equivalently, $z \in \{0, 1\}^M$ with $\sum_{v : u \in S_v} z_v = 1$ for all $u \in U$).

### 3.1 Degenerate and Main Cases

Define the constant-size uniform gadget $\mathcal{D}(\tau_0)$ with $n = 1, m = 1, r = 2$, $q^0 = [1]$, $q^1 = [\frac{1}{2}, \frac{1}{2}]$, $c_1 = 0$, $\gamma_1 = 1$, $R_{1, 0} = R_{1, 1} = 0$, and threshold $\tau_0 \in \{0, 1\}$. On $\mathcal{D}(\tau_0)$, every feasible contract has $U(C) \le 0$, and the zero contract $(p, s, t) = (0, 0, 0)$ attains $U(C) = 0$.

- If $q = 0$ (empty universe, trivially YES with $S = \emptyset$): set $\mathcal{R}(\mathcal{I}) := \mathcal{D}(0)$.
- If $q \ge 1$ and $M < q$: by double counting, any exact cover $S$ satisfies $3q = \sum_{u \in U} 1 = \sum_{v \in S} |S_v| = 3|S| \le 3M$, impossible; set $\mathcal{R}(\mathcal{I}) := \mathcal{D}(1)$.
- **Main case ($1 \le q \le M$):** Set
  $$L := M + 3q \le 4M, \qquad n := 2L + 3 \le 8M + 3, \qquad m := 2M + 2, \qquad r := 2.$$
  Coarse signal $k = 1$ is the **reward/slack** signal, $k = 2$ is the **anchor** signal, and $(k = 2v + 1,\; k = 2v + 2)$ are the **positive** and **complement** signals for set $S_v$ ($v \in \{1, \dots, M\}$). Action $i^* := L + 2$ is the **target action**.

1. **Incidence matrix $W^0 \in \{0, 1\}^{L \times 2M}$ (rows $h \in \{1, \dots, L\}$, columns $k \in \{3, \dots, 2M + 2\}$):**
   - For $h = v \in \{1, \dots, M\}$: $W^0_{v, k} := 1$ if $k \in \{2v + 1, 2v + 2\}$, else $0$.
   - For $h = M + u$ ($u \in \{1, \dots, 3q\}$): $W^0_{M + u, k} := 1$ if $k = 2v + 1$ with $u \in S_v$, else $0$.
   Every column $k = 2v + 2$ sums to $1$ and every column $k = 2v + 1$ sums to $1 + |S_v| = 4$.

2. **Cumulative suffix weights ($1 \le \ell \le L + 1$, $3 \le k \le 2M + 2$):**
   $$u_{\ell, k} := \frac{1}{16} \sum_{h = \ell}^{L} W^0_{h, k} \in \left[0, \frac{1}{4}\right], \qquad u_{L + 1, k} := 0, \qquad u_{\ell, k} - u_{\ell + 1, k} = \frac{1}{16} W^0_{\ell, k}.$$

3. **Parameters and probability tables:** Set $q_1 := \frac{1}{4M}$ and $\epsilon := \frac{1}{128 M}$. Every row $i \in \{1, \dots, n\}$ of $q^0$ is identical:
   $$q^0_{i, 1} := \frac{1}{4}, \qquad q^0_{i, 2} := \frac{1}{4}, \qquad q^0_{i, k} := \frac{1}{4M} \quad (3 \le k \le 2M + 2).$$
   The refined outcome tables $q^k \in \mathbb{Q}_{>0}^{n \times 2}$ are given by $q^k_{i, 1} := 1 - q^k_{i, 0}$ and
   $$q^1_{i, 0} := \begin{cases} \frac{1}{2} + \epsilon & (1 \le i \le L + 1), \\ \frac{1}{2} & (L + 2 \le i \le 2L + 3), \end{cases} \qquad q^2_{i, 0} := \begin{cases} \frac{7}{8} & (1 \le i \le L + 1), \\ \frac{1}{2} & (i = L + 2), \\ \frac{1}{8} & (L + 3 \le i \le 2L + 3), \end{cases}$$
   $$q^k_{i, 0} := \begin{cases} \frac{1}{2} + u_{i, k} & (1 \le i \le L + 1), \\ \frac{1}{2} & (i = L + 2), \\ \frac{1}{2} - u_{2L + 4 - i, k} & (L + 3 \le i \le 2L + 3) \end{cases} \qquad (3 \le k \le 2M + 2).$$

4. **Action costs, inspection costs, rewards, and threshold:** Define $B_\ell := 3 + \frac{L + 1 - \ell}{64 M}$ for $1 \le \ell \le L + 1$ (so $B_1 = 3 + \frac{L}{64 M}$, $B_{L + 1} = 3$, and $B_\ell - B_{\ell + 1} = \frac{1}{64 M}$). Set
   $$c_\ell := \frac{\ell - 1}{64 M} \;\; (1 \le \ell \le L + 1), \qquad c_{L + 2} := 3 + \frac{L}{64 M}, \qquad c_{2L + 4 - \ell} := 6 + \frac{2L + 1 - \ell}{64 M} \;\; (1 \le \ell \le L + 1),$$
   $$\gamma_k := 1 \;\; (\forall k), \qquad R_{1, 1} := 3072 M, \quad R_{k, j} := 0 \;\; ((k, j) \neq (1, 1)), \qquad \tau := 384 M - \frac{37}{8} = \frac{3072 M - 37}{8}.$$

### 3.2 Validity and Bit-Complexity

**Lemma 4 (Validity and Linear-in-$M$ Rational Bounds).**
*For every X3C instance $\mathcal{I}$, $\mathcal{J} = \mathcal{R}(\mathcal{I})$ is a valid instance of $\mathsf{CNI\text{-}UT}$ satisfying all structural properties in Theorem 1(1), and is computable deterministically in polynomial time $O(M^2 \log M)$ (or $O(1)$ when $q = 0$ or $M < q$).*

*Proof.* The degenerate cases $\mathcal{D}(0), \mathcal{D}(1)$ are valid by direct inspection, with $r = 2$, $n = m = 1$, $\gamma_1 = 1$, numerators $\le 1$, denominators $\le 2$. In the main case ($1 \le q \le M$):
1. **Stochasticity and strict positivity:** Each row of $q^0$ sums to $\frac{1}{4} + \frac{1}{4} + 2M\cdot\frac{1}{4M} = 1$. Since $0 < \epsilon \le \frac{1}{128}$ and $u_{\ell, k} \in [0, \frac{1}{4}]$, every $q^k_{i, 0}$ lies in $[\frac{1}{8}, \frac{7}{8}] \subset (0, 1)$, so $q^k_{i, 0}, q^k_{i, 1} > 0$ and sum to $1$.
2. **Weak MLRP:** All rows of $q^0$ are identical (equality holds in every $2 \times 2$ minor). For $r = 2$, $q^k_{i, 0} q^k_{i', 1} - q^k_{i, 1} q^k_{i', 0} = q^k_{i, 0} - q^k_{i', 0}$, so weak MLRP holds iff $q^k_{i, 0}$ is weakly decreasing in $i$. This is immediate for $k = 1, 2$; for $k \ge 3$, $u_{i, k}$ decreases weakly from $u_{1, k}$ to $u_{L+1, k} = 0$ on $1 \le i \le L + 1$, hits $\frac{1}{2}$ at $i = L + 2$, and as $i$ rises from $L + 3$ to $2L + 3$, $\ell = 2L + 4 - i$ drops from $L + 1$ to $1$, so $\frac{1}{2} - u_{\ell, k}$ decreases weakly from $\frac{1}{2}$ to $\frac{1}{2} - u_{1, k}$.
3. **Costs, rewards, and rational bounds:** Clearly $0 = c_1 < c_2 < \dots < c_{2L+3}$, $\gamma_k = 1$, and $0 = R_{k, 0} \le R_{k, 1}$. Because $L = M + 3q \le 4M$, every entry of $q^0, q^k, c, \gamma, R, \tau$ can be written as $a / b$ with $b \mid 128 M$ (so reduced denominator $\le 128 M$) and $|a| \le \max(3072 M, 384 M + 2L) = 3072 M$. All $O(M^2)$ table entries have binary bit length $O(\log M)$ and are computed by one backward suffix pass per column in $O(M^2 \log M)$ bit operations. $\square$

---

## 4. Exact Identities, Soundness, and Completeness

We work in the main case $1 \le q \le M$.

### 4.1 Exact Expected Rewards and Transfer Differences

Since $R_{1, 1} = 3072 M$ is the unique nonzero reward, $R(i) = \frac{1}{4}\cdot 3072 M \cdot q^1_{i, 1} = 768 M \cdot q^1_{i, 1}$, giving
$$R(i) = 384 M - 6 \quad (1 \le i \le L + 1), \qquad R(i) = 384 M \quad (L + 2 \le i \le 2L + 3).$$
For any contract $C \in \mathcal{C}$, let $x_{k, j} := p_k(s_k - t_{k, j})$ and $y_k := x_{k, 0} - x_{k, 1}$. Because all rows of $q^0$ are identical, the skip transfers $s_k$ cancel identically from $\mathrm{Pay}_{L+2}(C) - \mathrm{Pay}_i(C)$, and $q^k_{i, 1} - q^k_{L+2, 1} = -(q^k_{i, 0} - q^k_{L+2, 0})$ yields
$$\mathrm{Pay}_{L+2}(C) - \mathrm{Pay}_i(C) = \sum_{k=1}^{2M+2} q^0_{L+2, k} \big(q^k_{i, 0} - \tfrac{1}{2}\big) y_k.$$
Defining $S_\ell(y) := \frac{3}{32} y_2 + \frac{1}{4M}\sum_{k=3}^{2M+2} u_{\ell, k} y_k$ for $1 \le \ell \le L + 1$, direct substitution gives
$$\mathrm{Pay}_{L+2}(C) - \mathrm{Pay}_\ell(C) = \frac{1}{4}\epsilon y_1 + S_\ell(y), \qquad \mathrm{Pay}_{L+2}(C) - \mathrm{Pay}_{2L + 4 - \ell}(C) = -S_\ell(y).$$

### 4.2 Action Isolation, Universal Upper Bound, and Quantitative Soundness

**Lemma 5 (Action Isolation and Quantitative Soundness).**
*Let $1 \le q \le M$ and let $C \in \mathcal{C}$ be ANY real feasible contract on $\mathcal{J} = \mathcal{R}(\mathcal{I})$.*
1. *For every non-target best response $i \in A^*(C) \setminus \{L + 2\}$,*
   $$U(C; i) \le \tau - \frac{11}{8} < \tau - \frac{1}{24 M^2}.$$
2. *If $L + 2 \in A^*(C)$, then $U(C; L + 2) \le \tau$; moreover, if $U(C; L + 2) \ge \tau - \frac{1}{24 M^2}$, then $\mathcal{I}$ admits an exact cover.*
3. *Consequently, $U(C) \le \tau$ universally; and if $\mathcal{I}$ has no exact cover, then $U(C) < \tau - \frac{1}{24 M^2}$.*

*Proof.*
**Part 1:** Because all contract variables, inspection costs, and probabilities are nonnegative, $\mathrm{Pay}_i(C) \ge 0$ and $\mathrm{Insp}_i(C) \ge 0$.
- If $1 \le i \le L + 1$, $U(C; i) \le R(i) = 384 M - 6 = \tau - \frac{11}{8}$.
- If $L + 3 \le i \le 2L + 3$ and $i \in A^*(C)$, optimality over action $1$ ($c_1 = 0$) gives $\mathrm{Pay}_i(C) - c_i \ge \mathrm{Pay}_1(C) \ge 0$, so $\mathrm{Pay}_i(C) \ge c_i \ge c_{L+3} = 6 + \frac{L}{64 M} > 6$, whence $U(C; i) \le 384 M - c_i < 384 M - 6 = \tau - \frac{11}{8}$.
Since $M \ge 1$, $\frac{11}{8} > \frac{1}{24 M^2}$.

**Part 2:** Assume $L + 2 \in A^*(C)$. For every $\ell \in \{1, \dots, L + 1\}$, IC against action $\ell$ ($c_{L+2} - c_\ell = B_\ell$) and against action $2L + 4 - \ell$ ($c_{L+2} - c_{2L+4-\ell} = -B_\ell$) yields
$$B_\ell - \frac{1}{4}\epsilon y_1 \le S_\ell(y) \le B_\ell. \tag{1}$$
Evaluating (1) at $\ell = L + 1$ (where $S_{L+1}(y) = \frac{3}{32} y_2$ and $B_{L+1} = 3$) forces $\frac{1}{4}\epsilon y_1 \ge 0$, hence $y_1 \ge 0$, and
$$\max(32 - y_2, 0) \le \frac{8}{3}\epsilon y_1 = \frac{1}{48 M} y_1. \tag{2}$$
For each $\ell \in \{1, \dots, L\}$, subtracting (1) at $\ell + 1$ from (1) at $\ell$, using $B_\ell - B_{\ell+1} = \frac{1}{64 M}$ and $S_\ell(y) - S_{\ell+1}(y) = \frac{1}{64 M}\sum_{k=3}^{2M+2} W^0_{\ell, k} y_k$, and multiplying by $64 M$ gives, with $\eta := \frac{1}{8} y_1 \ge 0$,
$$\left|\sum_{k=3}^{2M+2} W^0_{\ell, k} y_k - 1\right| \le 64 M \cdot \frac{1}{4}\epsilon y_1 = \frac{1}{8} y_1 = \eta \qquad (\forall \ell \in \{1, \dots, L\}). \tag{3}$$
In particular, $y_{2v+1} + y_{2v+2} \ge 1 - \eta$ for all $v \in \{1, \dots, M\}$, and $|\sum_{v : u \in S_v} y_{2v+1} - 1| \le \eta$ for all $u \in U$.

Since $q^k_{L+2, 0} = q^k_{L+2, 1} = \frac{1}{2}$ and $\gamma_k = 1$ for every $k$, Lemma 1 yields
$$\mathrm{Cost}_{L+2}(C) \ge \frac{1}{4}\Phi(y_1) + \frac{1}{4}\Phi(y_2) + \frac{1}{4M}\sum_{v=1}^M \big(\Phi(y_{2v+1}) + \Phi(y_{2v+2})\big).$$
Applying Lemma 2(1) to $y_1 \ge 0$, Lemma 2(2) with (2) to $y_2$, and defining $\Delta_v := \Phi(y_{2v+1}) + \Phi(y_{2v+2}) - (\frac{3}{2} - \frac{3}{2}\eta) \ge 0$ (via Lemma 3):
$$\frac{1}{4}\Phi(y_1) \ge \frac{1}{8} y_1, \qquad \frac{1}{4}\Phi(y_2) \ge \frac{17}{4} - \frac{17}{6144 M} y_1, \qquad \frac{1}{4M}\sum_{v=1}^M (\Phi(y_{2v+1}) + \Phi(y_{2v+2})) = \frac{3}{8} - \frac{3}{64} y_1 + \frac{1}{4M}\sum_{v=1}^M \Delta_v.$$
Summing and noting $\frac{1}{8} - \frac{3}{64} - \frac{17}{6144 M} \ge \frac{463}{6144} > \frac{1}{16}$ (for $M \ge 1$) yields
$$\mathrm{Cost}_{L+2}(C) \ge \frac{37}{8} + \frac{1}{16} y_1 + \frac{1}{4M}\sum_{v=1}^M \Delta_v \ge \frac{37}{8}, \tag{4}$$
so $U(C; L + 2) = 384 M - \mathrm{Cost}_{L+2}(C) \le \tau$.

Now suppose $U(C; L + 2) \ge \tau - \delta$ where $\delta := \frac{1}{24 M^2}$. Then $\mathrm{Cost}_{L+2}(C) \le \frac{37}{8} + \delta$, so (4) forces $y_1 \le 16\delta$ (hence $\eta \le 2\delta$) and $\Delta_v \le 4 M \delta$ for all $v$. Define $S := \{v \in \{1, \dots, M\} : |y_{2v+1} - 1| \le |y_{2v+1}|\}$ with indicator $z_v := \mathbf{1}[v \in S]$. By Lemma 3,
$$|z_v - y_{2v+1}| = \min(|y_{2v+1}|, |y_{2v+1} - 1|) \le 2\Delta_v + \eta \le 8 M \delta + 2\delta \le 10 M \delta.$$
For every element $u \in U$, combining (3) with the triangle inequality gives
$$\left|\sum_{v : u \in S_v} z_v - 1\right| \le \eta + M \cdot 10 M \delta \le 12 M^2 \delta = \frac{1}{2} < 1.$$
Because $\sum_{v : u \in S_v} z_v \in \mathbb{Z}$, it must equal $1$ for every $u \in U$, so $S$ is an exact cover.

**Part 3:** Follows immediately from Parts 1 and 2 since $A^*(C)$ is finite and nonempty. $\square$

### 4.3 Completeness and Exact Attainment

**Lemma 6 (Completeness and Exact Attainment).**
*Suppose $1 \le q \le M$ and $\mathcal{I}$ has an exact cover $S \subseteq \{1, \dots, M\}$ (indicator $z_v = \mathbf{1}[v \in S]$). Then the deterministic rational contract $C^* \in \mathcal{C}$ given by*
$$(p^*_1, s^*_1, t^*_{1,0}, t^*_{1,1}) = (0, 0, 0, 0), \qquad (p^*_2, s^*_2, t^*_{2,0}, t^*_{2,1}) = (1, 32, 0, 32),$$
$$(p^*_{2v+1}, s^*_{2v+1}, t^*_{2v+1,0}, t^*_{2v+1,1}) = (z_v, z_v, 0, z_v), \qquad (p^*_{2v+2}, s^*_{2v+2}, t^*_{2v+2,0}, t^*_{2v+2,1}) = (1 - z_v, 1 - z_v, 0, 1 - z_v)$$
*satisfies $U(C^*) = \max_{C \in \mathcal{C}} U(C) = \tau$.*

*Proof.* Clearly $C^* \in \mathcal{C}$ with $p^*_k \in \{0, 1\}$, and $y^*_1 = 0$, $y^*_2 = 32$, $y^*_{2v+1} = z_v$, $y^*_{2v+2} = 1 - z_v$. Because $S$ is an exact cover, $\sum_{k=3}^{2M+2} W^0_{h, k} y^*_k = 1$ for every $h \in \{1, \dots, L\}$, so downward induction from $S_{L+1}(y^*) = \frac{3}{32}\cdot 32 = 3 = B_{L+1}$ gives $S_\ell(y^*) = B_\ell$ for all $\ell \in \{1, \dots, L + 1\}$. Since $y^*_1 = 0$, every action $i \in \{1, \dots, 2L + 3\}$ ties in provider payoff, so $L + 2 \in A^*(C^*)$. Direct evaluation gives $\mathrm{Cost}_{L+2}(C^*) = \frac{1}{4}\cdot 0 + \frac{1}{4}(16 + 1) + M\cdot\frac{1}{4M}\cdot\frac{3}{2} = \frac{37}{8}$, hence $U(C^*; L + 2) = 384 M - \frac{37}{8} = \tau$, so $U(C^*) \ge \tau$. By Lemma 5(3), $U(C) \le \tau$ for all $C \in \mathcal{C}$, yielding $U(C^*) = \max_{C \in \mathcal{C}} U(C) = \tau$. $\square$

---

## 5. Proofs of Theorem 1, Corollaries 1–2, and Proposition 1

*Proof of Theorem 1.* Part (1) is Lemma 4. On degenerate YES inputs ($q = 0$), $\mathcal{D}(0)$ achieves $U(0, 0, 0) = 0 = \max_{C \in \mathcal{C}} U(C) = \tau$. On degenerate NO inputs ($q \ge 1, M < q$), $\mathcal{D}(1)$ has $m = 1$, $\tau = 1$, and $U(C) \le 0 < \frac{5}{6} = \tau - \frac{1}{6 m^2}$ for all $C \in \mathcal{C}$ (so $\sup_{C \in \mathcal{C}} U(C) \le 0 < \tau - \frac{1}{6 m^2}$). In the main case ($1 \le q \le M$), completeness and attainment follow from Lemma 6 and soundness from Lemma 5(3), noting that $m = 2M + 2 > 2M$ gives $6 m^2 > 24 M^2$ and hence $\frac{1}{24 M^2} > \frac{1}{6 m^2}$, so $\sup_{C \in \mathcal{C}} U(C) \le \tau - \frac{1}{24 M^2} < \tau - \frac{1}{6 m^2}$. $\square$

*Proof of Corollaries 1 and 2.* Exact Cover by 3-Sets is strongly NP-complete (Karp, 1972; Garey & Johnson, 1979). By Theorem 1, $\mathcal{R}$ is a deterministic polynomial-time Karp reduction whose numerical entries are bounded linearly in $M$, establishing strong NP-hardness of $\mathsf{CNI\text{-}UT}$ and ruling out any polynomial-time decision algorithm unless $\mathbf{P} = \mathbf{NP}$. For Corollary 2, any estimate $\widehat{U}$ within $\frac{1}{12 m^2}$ of $\sup_{C \in \mathcal{C}} U(C)$ satisfies $\widehat{U} \ge \tau - \frac{1}{12 m^2}$ on YES instances and $\widehat{U} < \tau - \frac{1}{6 m^2} + \frac{1}{12 m^2} = \tau - \frac{1}{12 m^2}$ on NO instances, so thresholding $\widehat{U}$ at $\tau - \frac{1}{12 m^2}$ would decide X3C in polynomial time. $\square$

*Proof of Proposition 1.* For any valid instance $\mathcal{J}$ (where attainment of $\max_{C \in \mathcal{C}} U(C)$ holds by Theorem 5.3 of Saig et al., 2026), customer-favoring tie-breaking gives the exact equivalence
$$\max_{C \in \mathcal{C}} U(C) \ge \tau \iff \exists i^* \in \{1, \dots, n\},\; \exists C = (p, s, t) \in \mathcal{C} \text{ with } i^* \in A^*(C) \text{ and } U(C; i^*) \ge \tau.$$
For each fixed $i^* \in \{1, \dots, n\}$, the constraints $0 \le p_k \le 1$, $s_k \ge 0$, $0 \le t_{k, j} \le s_k$, $\mathrm{Pay}_{i^*}(C) - c_{i^*} \ge \mathrm{Pay}_i(C) - c_i$ ($1 \le i \le n$), and $R(i^*) - \mathrm{Pay}_{i^*}(C) - \mathrm{Insp}_{i^*}(C) \ge \tau$ form a system of $3m + 2mr + n + 1$ polynomial inequalities of degree at most $2$ with rational input coefficients in $m(r + 2)$ real variables (or $2m + 2mr + n + 1$ inequalities since $s_k \ge 0$ is implied by $0 \le t_{k, 0} \le s_k$ for $r \ge 1$). Checking the finite disjunction over $i^* \in \{1, \dots, n\}$ places $\mathsf{CNI\text{-}UT}$ in $\exists \mathbb{R}$, which lies inside $\mathbf{PSPACE}$ by Canny (1988). $\blacksquare$
