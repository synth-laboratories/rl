# Sharp Competitive Ratio for Monotone Generate–Rank–Verify Search

**$C^\star = 2$.** We determine the exact universal competitive ratio for finding one verified positive answer from an unknown monotone score–pass-probability law under arbitrary positive generation-and-scoring price $g > 0$ and verification price $v > 0$, resolving [FRL-564](statement.md) and tightening the upper bound of $154$ established by Dughmi, Haghifam, and Kalayci (*Adaptive Generate-Rank-Verify*, NeurIPS 2026, arXiv:2605.17609v3, §7) to its sharp value.

More precisely, for every fixed positive price pair $(g, v) \in (0, \infty)^2$, the exact price-dependent optimal competitive ratio is
$$C^\star(g, v) := \inf_{\pi} \sup_{D, h} \frac{\mathbb{E}_{D, h, \pi}[J(\pi)]}{J^\star(D, h; g, v)} = 1 + \frac{v}{g + v} = \frac{g + 2v}{g + v}.$$
The infimum is **attained** by a memoryless, non-adaptive two-point **Randomized Best-of-$M$** policy $\mathcal{A}^\star(g, v)$ with $\mathbb{E}[M] = 1 + v / g$ (which reduces to deterministic fixed Best-of-$(1 + v/g)$ whenever $v / g \in \mathbb{Z}_{\ge 1}$). Consequently,
$$C^\star = \inf_{A}\ \sup_{g, v > 0}\ \sup_{D, h}\ \frac{\mathbb{E}_{D, h, A}[J(A(g, v))]}{J^\star(D, h; g, v)} = \sup_{g, v > 0} \left(1 + \frac{v}{g + v}\right) = 2,$$
with the universal constant $C^\star = 2$ attained both by $\mathcal{A}^\star(g, v)$ and by the completely deterministic memoryless policy **Best-of-$\lceil v / g \rceil$**, which satisfies $\mathbb{E}[J(\mathrm{BoN}(\lceil v/g \rceil))] < 2\,J^\star(D, h; g, v)$ strictly on every feasible instance.

Every theorem and lemma in Sections 1–4—except the two short supplementary extensions explicitly marked in Section 5 ($\mathrm{BoN}(\lfloor v/g \rfloor + 1)$ and smooth atomless witnesses)—is fully formalized and machine-checked end-to-end in [`Solution.lean`](Solution.lean) using pinned Lean 4.24.0 + Mathlib with standard axioms only; see [the correspondence audit](review/scope.md).

---

## 1. Model and Benchmark

Fix strictly positive prices $g > 0$ (combined generation and scoring cost) and $v > 0$ (exact verification cost). An **environment** $(D, h)$ consists of an arbitrary Borel probability measure $D$ on $\mathbb{R}$ and a nondecreasing function $h : \mathbb{R} \to [0, 1]$ (hence Borel measurable) satisfying $\mathbb{E}_{R \sim D}[h(R)] > 0$. Candidate pairs $(R_i, V_i)_{i \ge 1}$ are independent draws from the joint law with $R_i \sim D$ and $V_i \mid R_i \sim \mathrm{Bernoulli}(h(R_i))$.

A **randomized policy** $\pi$ is defined on a probability space $(\Omega_\pi, \mathcal{F}_\pi, \mathbb{P}_\pi)$ of internal randomness independent of the candidate stream. Starting from an empty pool $\mathcal{P}_0 = \emptyset$, at each discrete decision step $t = 0, 1, 2, \dots$ the policy chooses an action $a_t \in \{\texttt{GEN}, \texttt{HALT}\} \cup \{\texttt{VER}(i) : i \in \mathbb{N}\}$ as a measurable function of $(\omega, H_t)$, where $H_t$ contains all past actions, indices and exact real scores $R_j$ of all generated candidates so far, and revealed verifier bits $V_i$ of previously checked candidates:
- `GEN`: generates the next candidate index $n + 1$, adds it to the pool $\mathcal{P}_{t+1} = \mathcal{P}_t \cup \{n + 1\}$, reveals $R_{n+1}$, and incurs cost $g$;
- `VER(i)` for $i \in \mathcal{P}_t$: removes $i$ from the pool ($\mathcal{P}_{t+1} = \mathcal{P}_t \setminus \{i\}$), reveals $V_i$, and incurs cost $v$; if $V_i = 1$, the search immediately succeeds and terminates (returning $i$);
- `HALT` (or attempting `VER(i)` for $i \notin \mathcal{P}_t$): stops without succeeding.

Total cost $J(\pi)$ equals $g N + v M$ (including the final passing check) if the search succeeds after $N$ generations and $M$ verifications, and $J(\pi) = \infty$ if it never returns a verified positive. The distribution-aware benchmark $J^\star(D, h; g, v) := \inf_\pi \mathbb{E}_{D, h, \pi}[J(\pi)]$ minimizes expected cost over all policies with the exact same access when $(D, h, g, v)$ are known.

*(Indexing note: `Solution.lean` uses $0$-indexed candidate indices $i \in \mathbb{N}$ and step counts $t \in \mathbb{N}$; all formulas are invariant under the $1$-based presentation here.)*

---

## 2. Informed Benchmark Characterization

**Proposition 1 (Informed Optimum).** *For any $g, v > 0$ and any feasible environment $(D, h)$, let $X := h(R) \in [0, 1]$.*
1. *There exists a unique $\tau^\star \in (0, 1)$ solving*
   $$v\,\mathbb{E}\big[(X - \tau^\star)_+\big] = g\,\tau^\star, \tag{1}$$
   *and necessarily $\Pr(X > \tau^\star) > 0$.*
2. *Every informed pool policy $\pi$ satisfies $\mathbb{E}_{D, h, \pi}[J(\pi)] \ge v / \tau^\star$, with equality attained by the memoryless threshold policy that verifies each newly generated candidate immediately iff $h(R) > \tau^\star$. Thus $J^\star(D, h; g, v) = v / \tau^\star \in (0, \infty)$.*

*Proof.*
**(1) Existence, uniqueness, and positive tail.** Define $\psi : [0, 1] \to \mathbb{R}$ by $\psi(\tau) := v\,\mathbb{E}[(X - \tau)_+] - g\tau$. Since $|(X - \tau')_+ - (X - \tau)_+| \le |\tau' - \tau|$, $\psi$ is $(v + g)$-Lipschitz continuous on $[0, 1]$. Because $\tau \mapsto (X - \tau)_+$ is nonincreasing and $g > 0$, $\psi$ is strictly decreasing. Moreover, $\psi(0) = v\,\mathbb{E}[X] > 0$ and $\psi(1) = -g < 0$. By the intermediate value theorem, there is a unique $\tau^\star \in (0, 1)$ with $\psi(\tau^\star) = 0$. If $\Pr(X > \tau^\star) = 0$, then $(X - \tau^\star)_+ = 0$ a.s., giving $0 = v\,\mathbb{E}[(X - \tau^\star)_+] = g\tau^\star > 0$, a contradiction. Thus $\Pr(X > \tau^\star) > 0$.

**(2) Submartingale lower bound.** Fix any policy $\pi$ with $\mathbb{E}[J(\pi)] < \infty$. Since $J(\pi) = \infty$ on failure, the stopping step $T := \inf\{t \ge 1 : \pi \text{ verifies a candidate with } V = 1\}$ satisfies $\Pr(T < \infty) = 1$. Let $\mathcal{F}_t$ be the $\sigma$-algebra generated by $\omega$ and the observable history after $t$ steps ($\mathcal{F}_0 = \sigma(\omega)$), let $C_t$ be the cumulative cost paid in the first $t$ steps, let $\mathcal{P}_t$ be the pool after $t$ steps, and let $S_t := \mathbf{1}_{T \le t}$. Consider the adapted potential
$$W_t := \tau^\star C_t - v S_t - v \sum_{i \in \mathcal{P}_t} (h(R_i) - \tau^\star)_+.$$
We have $W_0 = 0$ and $|W_t| \le t(g + 2v) + v$ deterministically, so $W_t \in L^1$ for every finite $t$. Conditioning on $\mathcal{F}_t$ (partitioning over the finitely many realizations of $(N_t, \mathcal{P}_t, a_t)$, where $N_t \le t$ is the number of generations so far):
- On $\{T \le t\}$ (or after `HALT`), $W_{t+1} - W_t = 0$.
- On $\{T > t, a_t = \texttt{GEN}\}$, the new draw $(R_{N_t + 1}, V_{N_t + 1})$ is independent of $\mathcal{F}_t$, $C_{t+1} - C_t = g$, and $S_{t+1} - S_t = 0$, so
  $$\mathbb{E}[W_{t+1} - W_t \mid \mathcal{F}_t] = g\tau^\star - v\,\mathbb{E}[(h(R_{N_t + 1}) - \tau^\star)_+] = 0$$
  by (1).
- On $\{T > t, a_t = \texttt{VER}(i)\}$ with $i \in \mathcal{P}_t$, candidate $i$ has not previously been verified (by unverified-bit invariance), so $\mathbb{E}[V_i \mid \mathcal{F}_t] = h(R_i)$, $C_{t+1} - C_t = v$, $S_{t+1} - S_t = V_i$, and $i$ leaves $\mathcal{P}_t$, giving
  $$\mathbb{E}[W_{t+1} - W_t \mid \mathcal{F}_t] = v\tau^\star - v h(R_i) + v(h(R_i) - \tau^\star)_+ = v(\tau^\star - h(R_i))_+ \ge 0.$$

By induction on $t \ge 0$, $\mathbb{E}[W_t] \ge \mathbb{E}[W_0] = 0$. Since $C_t \le J(\pi)$ and $\sum_{i \in \mathcal{P}_t} (h(R_i) - \tau^\star)_+ \ge 0$, we obtain $v\,\Pr(T \le t) \le \tau^\star \mathbb{E}[C_t] \le \tau^\star \mathbb{E}[J(\pi)]$ for every $t \ge 1$. Letting $t \to \infty$ gives $\Pr(T \le t) \to \Pr(T < \infty) = 1$, whence $\mathbb{E}[J(\pi)] \ge v / \tau^\star$.

**(3) Attainment.** Consider the memoryless threshold policy $\pi^\star$ that generates candidates sequentially and immediately verifies candidate $i$ iff $h(R_i) > \tau^\star$. Set $E := \{h(R) > \tau^\star\}$, $q := \Pr(E) > 0$, and $p := \mathbb{E}[h(R)\mathbf{1}_E] > \tau^\star q > 0$. Each draw succeeds with probability $p$ and incurs expected cost $g + v q$. Letting $K \sim \mathrm{Geom}(p)$ be the passing draw index and $C_i := g + v\mathbf{1}_{h(R_i) > \tau^\star}$, the event $\{K \ge i\}$ is independent of $C_i$. By Tonelli's theorem,
$$\mathbb{E}[J(\pi^\star)] = \sum_{i=1}^\infty \mathbb{E}[C_i]\Pr(K \ge i) = \frac{g + v q}{p}.$$
Since $(h(R) - \tau^\star)_+ = (h(R) - \tau^\star)\mathbf{1}_E$ pointwise (even if $h(R)$ has an atom at $\tau^\star$), (1) yields $g\tau^\star = v(p - \tau^\star q)$, i.e. $g + v q = (v / \tau^\star) p$, so $\mathbb{E}[J(\pi^\star)] = v / \tau^\star$. $\square$

---

## 3. Matching Upper Bounds

Given $g, v > 0$, define
$$\mu := 1 + \frac{v}{g} > 1, \qquad k := \lfloor \mu \rfloor \in \mathbb{Z}_{\ge 1}, \qquad \theta := \mu - k \in [0, 1).$$
Define the memoryless **Randomized Best-of-$M$** policy $\mathcal{A}^\star(g, v)$ in independent rounds $r = 1, 2, \dots$:
1. Draw $M_r \in \{k, k + 1\}$ independently with $\Pr(M_r = k) = 1 - \theta$ and $\Pr(M_r = k + 1) = \theta$ (so $\mathbb{E}[M_r] = \mu = 1 + v/g$).
2. Perform `GEN` $M_r$ times to obtain fresh candidates $(R_{r, 1}, V_{r, 1}), \dots, (R_{r, M_r}, V_{r, M_r})$.
3. Let $j^\star_r := \min\{j \in \{1, \dots, M_r\} : R_{r, j} = \max_{1 \le i \le M_r} R_{r, i}\}$.
4. Perform `VER` on $(r, j^\star_r)$. If $V_{r, j^\star_r} = 1$, stop and return it; otherwise proceed to round $r + 1$ without ever checking the remaining $M_r - 1$ candidates from round $r$.

When $v / g \in \mathbb{Z}_{\ge 1}$, $\theta = 0$ and $\mathcal{A}^\star(g, v)$ is deterministic fixed Best-of-$(1 + v/g)$. For any integer $m \ge 1$, let $\mathrm{BoN}(m)$ denote the deterministic policy taking $M_r \equiv m$.

Define the two-point polynomial $\Phi_{k, \theta} : [0, 1] \to [0, 1]$ by
$$\Phi_{k, \theta}(r) := (1 - \theta)\big(1 - (1 - r)^k\big) + \theta\big(1 - (1 - r)^{k+1}\big) = 1 - (1 - r)^k(1 - \theta r).$$
Notice immediately that $\Phi_{k, \theta}(0) = 0$, $\Phi_{k, \theta}$ is nondecreasing on $[0, 1]$, and
$$\frac{\Phi_{k, \theta}(r)}{r} = (1 - \theta)\sum_{j=0}^{k-1} (1 - r)^j + \theta \sum_{j=0}^{k} (1 - r)^j$$
is nonincreasing on $(0, 1]$ (equivalently, $\Phi_{k, \theta}$ is concave with $\Phi_{k, \theta}(0) = 0$).

**Lemma 2 (Tail-Integral Reduction).** *Let $X = h(R) \in [0, 1]$ with $\mathbb{E}[X] > 0$, $F(t) := \Pr(X > t)$, $\tau^\star \in (0, 1)$ solving (1), and $r_0 := F(\tau^\star) \in (0, 1]$. For every integer $k \ge 1$ and $\theta \in [0, 1]$,*
$$\int_0^1 \Phi_{k, \theta}(F(t))\,dt \ge \frac{\tau^\star}{v} \cdot \frac{\Phi_{k, \theta}(r_0)}{r_0} \cdot (g + v r_0). \tag{2}$$

*Proof.* By Tonelli's theorem, $\int_{\tau^\star}^1 F(t)\,dt = \mathbb{E}[(X - \tau^\star)_+] = g\tau^\star / v$. Split $\int_0^1 \Phi_{k, \theta}(F(t))\,dt$ at $\tau^\star$:
- On $(0, \tau^\star)$, $F$ is nonincreasing, so $F(t) \ge F(\tau^\star) = r_0$, and monotonicity of $\Phi_{k, \theta}$ gives $\int_0^{\tau^\star} \Phi_{k, \theta}(F(t))\,dt \ge \tau^\star \Phi_{k, \theta}(r_0)$.
- On $(\tau^\star, 1)$, $0 \le F(t) \le r_0$. Because $r \mapsto \Phi_{k, \theta}(r)/r$ is nonincreasing on $(0, 1]$ (and $\Phi_{k, \theta}(0) = 0$), we have $\Phi_{k, \theta}(F(t)) \ge \frac{\Phi_{k, \theta}(r_0)}{r_0} F(t)$, so
  $$\int_{\tau^\star}^1 \Phi_{k, \theta}(F(t))\,dt \ge \frac{\Phi_{k, \theta}(r_0)}{r_0} \int_{\tau^\star}^1 F(t)\,dt = \frac{\Phi_{k, \theta}(r_0)}{r_0} \cdot \frac{g\tau^\star}{v}.$$

Adding the two pieces gives (2). $\square$

**Lemma 3 (Three-Factor Exponential Inequality).** *For every integer $k \ge 1$, every $\theta \in [0, 1]$, and every $r \in (0, 1]$, with $\mu := k + \theta$,*
$$\frac{\Phi_{k, \theta}(r)}{r} \ge \frac{\mu}{1 + (\mu - 1) r}. \tag{3}$$

*Proof.* At $r = 1$, both sides equal $1$. For $r \in (0, 1)$, all three factors $1 - r$, $1 - \theta r$, and $1 + (k - 1 + \theta)r$ are strictly positive. Applying $1 + x \le e^x$ three times yields
$$(1 - r)^{k - 1}(1 - \theta r)\big(1 + (k - 1 + \theta)r\big) \le e^{-(k - 1)r} \cdot e^{-\theta r} \cdot e^{(k - 1 + \theta)r} = 1.$$
Multiplying by $(1 - r) > 0$ and dividing by $1 + (\mu - 1)r = 1 + (k - 1 + \theta)r > 0$ gives $(1 - r)^k(1 - \theta r) \le \frac{1 - r}{1 + (\mu - 1)r}$, so
$$\Phi_{k, \theta}(r) = 1 - (1 - r)^k(1 - \theta r) \ge 1 - \frac{1 - r}{1 + (\mu - 1)r} = \frac{\mu r}{1 + (\mu - 1)r}.$$
Dividing by $r > 0$ yields (3). $\square$

**Theorem 4 (Sharp Upper Bound).** *For every $g, v > 0$ and every feasible environment $(D, h)$:*
1. *Randomized Best-of-$M$ satisfies*
   $$\mathbb{E}_{D, h, \mathcal{A}^\star}\big[J(\mathcal{A}^\star(g, v))\big] \le \left(1 + \frac{v}{g + v}\right) J^\star(D, h; g, v) < 2\,J^\star(D, h; g, v).$$
2. *Deterministic Best-of-$\lceil v / g \rceil$ satisfies*
   $$\mathbb{E}_{D, h}\big[J(\mathrm{BoN}(\lceil v / g \rceil))\big] < 2\,J^\star(D, h; g, v).$$
*In particular, $C^\star(g, v) \le 1 + \frac{v}{g + v}$ for every $g, v > 0$, and $C^\star \le 2$.*

*Proof.* For any batch size $m \ge 1$ and i.i.d. draws $(R_1, V_1), \dots, (R_m, V_m)$, deterministic tie-breaking selects $j^\star = \min\{j : R_j = \max_i R_i\}$. Because $h$ is nondecreasing, $h(R_{j^\star}) = h(\max_{j \le m} R_j) = \max_{j \le m} h(R_j)$ pointwise (even with ties in $R_j$ or flat plateaus of $h$). By Tonelli's theorem (layer-cake formula),
$$p_m := \Pr(V_{j^\star} = 1) = \mathbb{E}\!\left[\max_{1 \le j \le m} h(R_j)\right] = \int_0^1 \big(1 - (1 - F(t))^m\big)\,dt.$$

**(1)** In round $r$ of $\mathcal{A}^\star(g, v)$, the unconditional pass probability is $p = (1 - \theta) p_k + \theta p_{k+1} = \int_0^1 \Phi_{k, \theta}(F(t))\,dt \ge \mathbb{E}[X] > 0$, and the expected round cost is $\mathbb{E}[C_r] = g\mu + v = g + 2v$. Because round $r$'s cost $C_r = g M_r + v$ is independent of the event $\{K \ge r\}$ that all previous rounds $1, \dots, r - 1$ failed, Tonelli's theorem gives
$$\mathbb{E}\big[J(\mathcal{A}^\star(g, v))\big] = \sum_{r=1}^\infty \mathbb{E}[C_r]\Pr(K \ge r) = \frac{g + 2v}{p}.$$
Applying Lemmas 2 and 3 with $\mu = 1 + v/g$ (so $\frac{\mu}{1 + (\mu - 1)r_0} = \frac{g + v}{g + v r_0}$) cancels $g + v r_0$ identically:
$$p \ge \frac{\tau^\star}{v} \cdot \frac{g + v}{g + v r_0} \cdot (g + v r_0) = \frac{\tau^\star(g + v)}{v}.$$
Therefore $\mathbb{E}[J(\mathcal{A}^\star(g, v))] = \frac{g + 2v}{p} \le \frac{g + 2v}{g + v}\cdot\frac{v}{\tau^\star} = \left(1 + \frac{v}{g + v}\right) J^\star(D, h; g, v)$.

**(2)** For $m := \lceil v / g \rceil \ge 1$, applying Lemmas 2 and 3 at $(k, \theta) = (m, 0)$ yields
$$p_m \ge \frac{\tau^\star}{v} \cdot \frac{m(g + v r_0)}{1 + (m - 1)r_0} = \frac{\tau^\star}{v} \cdot g m \cdot \frac{g + v r_0}{g + g(m - 1)r_0}.$$
Since $g(m - 1) < v \le g m$ and $r_0 > 0$, we have $\frac{g + v r_0}{g + g(m - 1)r_0} > 1$ and $1 + \frac{v}{g m} \le 2$, whence
$$\mathbb{E}\big[J(\mathrm{BoN}(m))\big] = \frac{g m + v}{p_m} < \left(1 + \frac{v}{g m}\right)\frac{v}{\tau^\star} \le 2\,J^\star(D, h; g, v). \qquad \square$$

---

## 4. Matching Lower Bound and Reciprocal Abel–Laplace Inequality

Fix $g, v > 0$, set $c := g / v > 0$, and fix an arbitrary randomized policy $\pi$ achieving a finite competitive ratio $C < \infty$:
$$\mathbb{E}_{D, h, \pi}[J(\pi)] \le C \cdot J^\star(D, h; g, v) \qquad \text{for every feasible } (D, h). \tag{4}$$
We prove $C \ge 1 + \frac{1}{1 + c} = 1 + \frac{v}{g + v}$.

### 4.1 Null-Environment Reduction

Let $E_0$ be the deterministic **null stream** with $(R_i, V_i) = (0, 0)$ for all $i \ge 1$. For each $\omega \in \Omega_\pi$, let $M_{\mathrm{null}}(\omega) \in \mathbb{Z}_{\ge 0} \cup \{\infty\}$ be the total number of valid `VER` actions executed by $\pi$ on $E_0$. For each $k \in \mathbb{Z}_{\ge 1}$, let $N_k(\omega)$ be the number of `GEN` actions executed strictly before the $k$-th `VER` action on $E_0$ when $M_{\mathrm{null}}(\omega) \ge k$. Because the pool starts empty and each verification consumes a distinct previously generated candidate, the verified indices $(i_1(\omega), i_2(\omega), \dots)$ are pairwise distinct and satisfy $k \le N_k(\omega) \le N_{k+1}(\omega)$ whenever $M_{\mathrm{null}}(\omega) \ge k + 1$.

### 4.2 Coupling to $E_B(p)$ (Constant Pass Probability)

For $p \in (0, 1)$, let $E_B(p) := (\delta_0, h \equiv p)$. By Proposition 1, $\tau^\star = vp/(g + v)$ and $J^\star(E_B(p); g, v) = (g + v)/p$. On $E_B(p)$, conditional on $\omega$, the sequence of verified indices on $E_0$ is deterministic and pairwise distinct, so the revealed bits $(V_{i_k(\omega)})$ are i.i.d. $\mathrm{Bernoulli}(p)$ independent of $\omega$, and the trajectory agrees with $E_0$ until the first revealed bit equals $1$:
- If $M_{\mathrm{null}}(\omega) < \infty$, then with probability $(1 - p)^{M_{\mathrm{null}}(\omega)} > 0$ all verifications return $0$ and the policy never succeeds, giving $\mathbb{E}_{E_B(p)}[J(\pi) \mid \omega] = \infty$.
- If $M_{\mathrm{null}}(\omega) = \infty$, the $k$-th verification is the first positive with probability $p(1 - p)^{k-1}$, incurring total cost $g N_k(\omega) + v k$.

Evaluating (4) at $p = 1/2$ forces $\mathbb{P}_\pi(M_{\mathrm{null}} = \infty) = 1$ and $\mathbb{E}[N_k] < \infty$ for every $k \ge 1$. Define
$$s_k := c\,\mathbb{E}[N_k] \in [c k, \infty) \qquad (k \ge 1),$$
which is a nondecreasing sequence of finite real numbers with $s_k \ge c > 0$. By Tonelli's theorem, for every $p \in (0, 1)$,
$$\frac{v}{p} + g p \sum_{k=1}^\infty (1 - p)^{k-1}\mathbb{E}[N_k] \le \mathbb{E}_{E_B(p), \pi}[J(\pi)] \le C \cdot \frac{g + v}{p}.$$
Multiplying both sides by $p / v$ and subtracting $1$ yields
$$p^2 \sum_{k=1}^\infty (1 - p)^{k-1} s_k \le C(1 + c) - 1 =: A \qquad (\forall p \in (0, 1)). \tag{5}$$
Evaluating (5) at $p = 1/2$ (keeping only $k = 1$) gives $A \ge s_1 / 4 \ge c / 4 > 0$.

### 4.3 Coupling to $E_C(q)$ (Rare Deterministic Positives)

For $q \in (0, 1)$, let $E_C(q) := \big((1 - q)\delta_0 + q\delta_1,\; \mathbf{1}_{r \ge 1}\big)$. By Proposition 1, $\tau^\star = v q / (g + v q)$ and $J^\star(E_C(q); g, v) = g / q + v$. Couple $\pi$ on $E_C(q)$ with $E_0$ via independent $\omega \sim \mathbb{P}_\pi$ and i.i.d. draws $(R_i, V_i)$ where $(R_i, V_i) = (1, 1)$ w.p. $q$ and $(0, 0)$ w.p. $1 - q$. Let $T := \min\{i \ge 1 : R_i = 1\} \sim \mathrm{Geom}(q)$, independent of $\omega$.

On the full-measure event $\{M_{\mathrm{null}}(\omega) = \infty, T < \infty\}$, since $N_k(\omega) \ge k \to \infty$, on $E_0$ the policy reaches its $T$-th `GEN` action at a finite step $t^\star$. Up to step $t^\star$, every generated candidate $i < T$ satisfies $(R_i, V_i) = (0, 0)$ identically in $E_0$ and $E_C(q)$, so both trajectories agree through step $t^\star$:
- all $\sum_{k=1}^\infty \mathbf{1}_{N_k(\omega) < T}$ verifications occurring before step $t^\star$ execute on $E_C(q)$ and return $0$;
- at least $T$ generations and at least one additional passing verification after step $t^\star$ are required to succeed.

Hence $J(\pi) \ge g T + v + v \sum_{k=1}^\infty \mathbf{1}_{N_k(\omega) < T}$ almost surely on $E_C(q)$. Taking expectations via Tonelli's theorem and using $\Pr(T > n) = (1 - q)^n$:
$$\frac{g}{q} + v + v \sum_{k=1}^\infty \mathbb{E}\big[(1 - q)^{N_k}\big] \le \mathbb{E}_{E_C(q), \pi}[J(\pi)] \le C\left(\frac{g}{q} + v\right).$$
To avoid general measure-theoretic Jensen imports, apply the elementary supporting tangent line $(1 - q)^x \ge (1 - q)^m\big(1 + (x - m)\ln(1 - q)\big)$ (immediate from $1 + u \le e^u$) with $m = \mathbb{E}[N_k]$ and integrate termwise, giving $\mathbb{E}[(1 - q)^{N_k}] \ge (1 - q)^{\mathbb{E}[N_k]} = (1 - q)^{s_k / c}$. Dividing by $v$ and subtracting $c / q + 1$ gives
$$\sum_{k=1}^\infty (1 - q)^{s_k / c} \le (C - 1)\,\frac{c + q}{q} =: B \cdot \frac{c + q}{q} \qquad (\forall q \in (0, 1)). \tag{6}$$
For any $\lambda > 0$, set $q := 1 - e^{-c\lambda} \in (0, 1)$, so $(1 - q)^{s_k / c} = e^{-\lambda s_k}$. Because $1 + c\lambda \le e^{c\lambda}$ implies $c\lambda \le q(1 + c\lambda)$ and hence $\lambda \frac{c + q}{q} \le 1 + (1 + c)\lambda$, multiplying (6) by $\lambda$ yields
$$\lambda \sum_{k=1}^\infty e^{-\lambda s_k} \le B\big(1 + (1 + c)\lambda\big) \qquad (\forall \lambda > 0), \tag{7}$$
with $B = C - 1 > 0$ (seen immediately at $\lambda = 1$ keeping $k = 1$).

### 4.4 The Reciprocal Abel–Laplace Lemma

**Lemma 5 (Reciprocal Abel–Laplace Inequality).** *Let $c, A, B > 0$, and let $0 < c \le s_1 \le s_2 \le \cdots$ be a nondecreasing sequence satisfying (5) for all $p \in (0, 1)$ and (7) for all $\lambda > 0$. Then $A B \ge 1$.*

*Proof.*
**Step 1 (Linear growth bounds).** Dropping $k \ge 2$ in (5) gives $p^2 s_1 \le A$ for all $p \in (0, 1)$, so $s_1 \le A \le e A \cdot 1$. For $n \ge 2$, taking $p = 1/n$ in (5) and using $s_k \ge s_n$ for $k \ge n$ gives
$$A \ge \frac{1}{n^2} \sum_{k=n}^\infty \left(1 - \frac{1}{n}\right)^{k-1} s_n = \frac{s_n}{n}\left(1 - \frac{1}{n}\right)^{n-1} \ge \frac{s_n}{e n},$$
since $(1 + \frac{1}{n-1})^{n-1} \le e$. Hence $s_n \le c_{\max} n$ for all $n \ge 1$, where $c_{\max} := e A > 0$. Conversely, setting $\lambda = 1 / s_n > 0$ in (7) and using $s_k \le s_n$ for $1 \le k \le n$ and $s_n \ge c$ gives
$$B\left(1 + \frac{1 + c}{c}\right) \ge B\left(1 + \frac{1 + c}{s_n}\right) \ge \frac{1}{s_n}\sum_{k=1}^n e^{-s_k / s_n} \ge \frac{n}{e s_n},$$
so $s_n \ge c_{\min} n$ for all $n \ge 1$, where $c_{\min} := \frac{c}{e B (1 + 2c)} > 0$.

**Step 2 (Galois correspondence and exact kernel convolutions).** Define $s(y) := s_{\lceil y \rceil}$ and $M(x) := \#\{k \ge 1 : s_k \le x\}$ for $x, y > 0$. Monotonicity of $(s_k)$ yields the exact Galois equivalence
$$s(y) \le x \iff \lceil y \rceil \le M(x) \iff y \le M(x) \qquad (\forall x, y > 0). \tag{8}$$
Set $w_0 := \max(0, \ln(2 c_{\max})) \ge 0$. For all $t, w \ge w_0$, we have $c_{\min} e^t \le s(e^t) \le 2 c_{\max} e^t$ and $\frac{1}{2 c_{\max}} e^w \le M(e^w) \le \frac{1}{c_{\min}} e^w$, so the log-coordinate deviations
$$X(t) := \ln s(e^t), \quad f(t) := X(t) - t, \qquad Y(w) := \ln M(e^w), \quad g(w) := Y(w) - w$$
are measurable and uniformly bounded by $K := \max(|\ln c_{\min}|, |\ln(2 c_{\max})|) \ge 0$ on $[w_0, \infty)$.

Introduce the probability density kernel $W(z) := e^{2z - e^z} > 0$ on $\mathbb{R}$, which satisfies $\int_{-\infty}^\infty W(z)\,dz = \int_0^\infty r e^{-r}\,dr = 1$ and $C_W := \int_{-\infty}^\infty |z| W(z)\,dz < \infty$.
- For any $u \in \mathbb{R}$, setting $\mu := e^{-u}$ and $p := 1 - e^{-\mu} \in (0, 1)$, substituting $y = e^t$, and using $\frac{\mu}{1 - e^{-\mu}} \le 1 + \mu$ (from $1 + \mu \le e^\mu$) yields
  $$A(u) := \int_{-\infty}^\infty W(t - u)\frac{s(e^t)}{e^t}\,dt = \mu^2 \int_0^\infty e^{-\mu y} s(y)\,dy = \frac{\mu}{p}\cdot p^2 \sum_{k=1}^\infty (1 - p)^{k-1} s_k \le (1 + e^{-u}) A. \tag{9}$$
- For any $v \in \mathbb{R}$, setting $\lambda := e^{-v}$ and substituting $x = e^w$ yields, by Tonelli's theorem on $M(x) = \sum_{k=1}^\infty \mathbf{1}_{x \ge s_k}$,
  $$B(v) := \int_{-\infty}^\infty W(w - v)\frac{M(e^w)}{e^w}\,dw = \lambda^2 \int_0^\infty e^{-\lambda x} M(x)\,dx = \lambda \sum_{k=1}^\infty e^{-\lambda s_k} \le \big(1 + (1 + c)e^{-v}\big) B. \tag{10}$$

**Step 3 (Pointwise logarithm bound).** Set $q(u) := \int_{w_0}^\infty W(t - u)\,dt$. Since $W(z) \le e^{2z}$, $0 \le 1 - q(u) \le \int_{-\infty}^{w_0 - u} e^{2z}\,dz = \frac{1}{2} e^{2(w_0 - u)}$. Applying $\ln y \le \ln\alpha + y/\alpha - 1$ pointwise to $y = e^{f(t)}$ with $\alpha = A$, multiplying by $W(t - u)$, integrating over $[w_0, \infty)$, and applying (9) gives
$$\int_{w_0}^\infty W(t - u) f(t)\,dt \le q(u)\ln A + \frac{A(u)}{A} - q(u) \le \ln A + \frac{|\ln A| + 1}{2} e^{2(w_0 - u)} + e^{-u}.$$
Identically, using (10) for $g(w)$ with $\alpha = B$,
$$\int_{w_0}^\infty W(w - v) g(w)\,dw \le \ln B + \frac{|\ln B| + 1}{2} e^{2(w_0 - v)} + (1 + c)e^{-v}.$$

**Step 4 (Fubini averaging and window error).** Fix any $T > w_0$. Integrating the $f$-bound over $u \in [w_0, T]$ (using $\int_{w_0}^T e^{2(w_0 - u)}\,du \le 1/2$ and $\int_{w_0}^T e^{-u}\,du \le e^{-w_0} \le 1$) and applying Fubini's theorem (justified since $|W(t - u) f(t)| \le K W(t - u)$ is integrable on $[w_0, T] \times [w_0, \infty)$) yields
$$\int_{w_0}^\infty f(t)\phi_T(t)\,dt \le (T - w_0)\ln A + \frac{|\ln A| + 1}{4} + 1, \qquad \phi_T(t) := \int_{w_0}^T W(t - u)\,du \in [0, 1].$$
By Tonelli's theorem, $\int_{w_0}^T (1 - \phi_T(t))\,dt \le C_W$ and $\int_T^\infty \phi_T(t)\,dt \le C_W$, so $\int_{w_0}^\infty |\phi_T(t) - \mathbf{1}_{[w_0, T]}(t)|\,dt \le 2 C_W$. Since $|f(t)| \le K$,
$$\int_{w_0}^T f(t)\,dt \le (T - w_0)\ln A + \frac{|\ln A| + 1}{4} + 1 + 2 K C_W, \tag{11}$$
and identically
$$\int_{w_0}^T g(w)\,dw \le (T - w_0)\ln B + \frac{|\ln B| + 1}{4} + (1 + c) + 2 K C_W. \tag{12}$$

**Step 5 (Square partition on $[w_0, T]^2$).** By (8), for all $(t, w) \in [w_0, T]^2$, $X(t) \le w \iff t \le Y(w)$, so $\mathbf{1}_{w < X(t)} + \mathbf{1}_{t \le Y(w)} = 1$. Integrating over $[w_0, T]^2$ by Tonelli's theorem and bounding the inner integrals via $\max(0, \min(X(t), T) - w_0) \le (X(t) - w_0) + \max(0, w_0 - X(t))$ with $X(t) \ge t - K$ gives
$$\int_{w_0}^T \max(0, w_0 - X(t))\,dt \le \int_{w_0}^{w_0 + K} (w_0 + K - t)\,dt = \frac{K^2}{2}$$
(and identically for $Y(w)$), yielding
$$(T - w_0)^2 \le \int_{w_0}^T (X(t) - w_0)\,dt + \int_{w_0}^T (Y(w) - w_0)\,dw + K^2.$$
Subtracting $(T - w_0)^2 = \int_{w_0}^T (t - w_0)\,dt + \int_{w_0}^T (w - w_0)\,dw$ yields $0 \le \int_{w_0}^T f(t)\,dt + \int_{w_0}^T g(w)\,dw + K^2$. Combining with (11)–(12) gives $-D_0 \le (T - w_0)\ln(AB)$ for every $T > w_0$, with $D_0 := K^2 + \frac{|\ln A| + |\ln B| + 2}{4} + (2 + c) + 4 K C_W$ independent of $T$. Dividing by $T - w_0$ and letting $T \to \infty$ gives $\ln(AB) \ge 0$, hence $AB \ge 1$. $\square$

### 4.5 Main Theorem

**Theorem 6 (Exact Price-Optimal and Universal Competitive Ratios).** *For every $g, v > 0$,*
$$C^\star(g, v) = 1 + \frac{v}{g + v} = \frac{g + 2v}{g + v}, \qquad C^\star = 2.$$

*Proof.* By Sections 4.1–4.4 and Lemma 5, any policy $\pi$ with finite competitive ratio $C$ at $(g, v)$ satisfies $A = C(1 + c) - 1 > 0$, $B = C - 1 > 0$, and $AB \ge 1$, i.e.,
$$(1 + c) C^2 - (2 + c) C \ge 0 \implies C \ge \frac{2 + c}{1 + c} = 1 + \frac{v}{g + v}.$$
Together with Theorem 4(1), this proves $C^\star(g, v) = 1 + \frac{v}{g + v}$. Taking the supremum over $g, v > 0$ (e.g., $g = \varepsilon \downarrow 0$ with $v = 1$) gives $C^\star \ge 2$, matching Theorem 4 and establishing $C^\star = 2$. $\blacksquare$

---

## 5. Written Extensions Beyond the Lean Certificate

Two immediate strengthenings complement the certified theorems in `Solution.lean` without being required for FRL-564:

1. **Alternative deterministic policy $\mathrm{BoN}(\lfloor v / g \rfloor + 1)$:** Taking $m = \lfloor v / g \rfloor + 1$ in the proof of Theorem 4(2) gives $g(m - 1) \le v < g m$, so $\frac{g + v r_0}{g + g(m - 1) r_0} \ge 1$ and $1 + \frac{v}{g m} < 2$, again yielding $\mathbb{E}[J(\mathrm{BoN}(\lfloor v/g \rfloor + 1))] < 2\,J^\star(D, h; g, v)$ strictly on every feasible instance.
2. **Smooth, atomless lower-bound witnesses:** Although $D_B = \delta_0$ and $D_C = (1 - q)\delta_0 + q\delta_1$ are already valid Borel probability laws, the exact lower bound $C^\star(g, v) \ge 1 + \frac{v}{g + v}$ persists even if $D$ is restricted to compactly supported, bounded-density laws and $h$ is restricted to $C^\infty(\mathbb{R})$ nondecreasing functions. Replace $\delta_0$ by $\mathrm{Unif}[0, 1]$, replace $\delta_1$ by $\mathrm{Unif}[2, 3]$, define the null environment $E_0$ with i.i.d. scores $R_i^{(0)} \sim \mathrm{Unif}[0, 1]$ and $V_i \equiv 0$, set $h_B \equiv p$, and choose a nondecreasing $h_C \in C^\infty(\mathbb{R})$ with $h_C \equiv 0$ on $(-\infty, 1]$ and $h_C \equiv 1$ on $[2, \infty)$. Coupling $E_C(q)$ via independent indicators $I_i \sim \mathrm{Bernoulli}(q)$ (setting $R_i = R_i^{(0)}$ if $I_i = 0$ and $R_i = R_i^{(1)} \sim \mathrm{Unif}[2, 3]$ if $I_i = 1$) keeps $T = \min\{i : I_i = 1\} \sim \mathrm{Geom}(q)$ independent of the null verification counts $(N_k)$, reproducing (5)–(7) verbatim.
