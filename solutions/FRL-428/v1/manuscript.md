# A True-Index Gaussian Bandit Policy Simultaneously Attaining Minimax, Sub-UCB, and Exact Asymptotic Optimality

*Resolution of FrontierRL open question **FRL-428** (Tor Lattimore, JMLR 19(20), July 2018, Section 2, p. 4). Human technical review is pending; no priority claim is made.*

---

## 1. Problem Formulation and Main Theorem

### 1.1 Setting and True-Index Policy Class

Consider a stochastic $K$-armed bandit with $K \ge 2$ arms and known horizon $T \ge K$. Pulling arm $i \in \{1, \dots, K\}$ yields an independent reward drawn from $\mathcal{N}(\mu_i, 1)$, where the mean vector $\mu = (\mu_1, \dots, \mu_K) \in \mathbb{R}^K$ is unknown. Define the suboptimality gaps $\Delta_i := \max_{1 \le j \le K} \mu_j - \mu_i \ge 0$ and the expected cumulative regret
$$R_T(\mu) := \mathbb{E}_\mu\!\left[\sum_{t=1}^T \Delta_{A_t}\right] = \sum_{i=1}^K \Delta_i\, \mathbb{E}_\mu[N_i(T)],$$
where $A_t \in \{1, \dots, K\}$ is the arm selected in round $t$ and $N_i(t) := \sum_{u=1}^t \mathbf{1}\{A_u = i\}$ is the number of pulls of arm $i$ through round $t$. Write
$$R_T^{\mathrm{wc}} := \sup\!\left\{R_T(\mu) : \mu \in \mathbb{R}^K,\; \max_{1 \le i \le K} \Delta_i \le 1\right\}$$
for the worst-case regret over all real mean vectors whose gaps are at most $1$.

A policy belongs to the **true-index class** if:
1. In rounds $t = 1, \dots, K$, it plays each arm once ($A_t = t$).
2. In each round $t \in \{K + 1, \dots, T\}$, it selects an arm maximizing a deterministic Borel-measurable score $I_i(t)$ with fixed deterministic tie-breaking (smallest arm label), where arm $i$'s score may depend only on arm $i$'s label, the public parameters $(K, T, t)$, and arm $i$'s own ordered observations $(X_{i, 1}, \dots, X_{i, N_i(t-1)})$ (including their count $N_i(t-1)$). Scores cannot depend on the realized observations or pull counts of any other arm.

### 1.2 Main Theorem

**Theorem 1 (Simultaneous Tri-Optimality Within the True-Index Class).**
*Set the universal parameters $\psi := e^2$ and $c := 4$, and define the exploration function $g : (0, \infty) \to (0, \infty)$ by*
$$\log_+(x) := \max(1, \log x), \qquad g(x) := \log_+(x) + 4 \log\big(1 + \log_+(x)\big).$$
*For each $K \ge 2$ and $T \ge K$, let $\pi_{K, T}$ be the policy that plays $A_t = t$ in rounds $t = 1, \dots, K$, and in each round $t \in \{K + 1, \dots, T\}$ selects*
$$A_t := \min \arg\max_{i \in \{1, \dots, K\}} I_i(t),$$
*where for arm $i$ with $s = N_i(t - 1) \ge 1$ prior observations $X_{i, 1}, \dots, X_{i, s}$ and empirical mean $\hat{\mu}_i(t - 1) := \frac{1}{s}\sum_{r=1}^s X_{i, r}$,*
$$I_i(t) := \hat{\mu}_i(t - 1) + \sqrt{\frac{2}{N_i(t - 1)}\, f_{K, T}\big(t, N_i(t - 1)\big)},$$
$$f_{K, T}(t, s) := g\!\left(\frac{\psi T}{\min(t, K s)}\right) = \max\!\left\{g\!\left(\frac{\psi T}{t}\right),\; g\!\left(\frac{\psi T}{K s}\right)\right\}.$$

*Then $\{\pi_{K, T}\}_{K \ge 2,\, T \ge K}$ lies strictly in the true-index class and simultaneously obeys all three regret guarantees with universal constants $C_1 := 3120$ and $C_2 := 1.1 \times 10^9$:*
1. **(Minimax optimality)** *For all $K \ge 2$, $T \ge K$, and $\mu \in \mathbb{R}^K$ with $\max_{1 \le i \le K} \Delta_i \le 1$,*
   $$R_T(\mu) \le C_1 \sqrt{KT}, \qquad \text{hence} \qquad R_T^{\mathrm{wc}} \le C_1 \sqrt{KT}.$$
2. **(Uniform finite-time Sub-UCB)** *For all $K \ge 2$, $T \ge K$, and $\mu \in \mathbb{R}^K$,*
   $$R_T(\mu) \le C_2 \sum_{i : \Delta_i > 0} \left(\Delta_i + \frac{\log T}{\Delta_i}\right).$$
3. **(Exact asymptotic optimality)** *For every fixed $K \ge 2$ and $\mu \in \mathbb{R}^K$ (including arbitrary ties among optimal arms),*
   $$\lim_{T \to \infty} \frac{R_T(\mu)}{\log T} = \sum_{i : \Delta_i > 0} \frac{2}{\Delta_i}.$$

---

## 2. True-Index Membership and Architectural Intuition

### 2.1 Verification of True-Index Membership

Fix $K \ge 2$ and $T \ge K$. After initialization plays each arm once in rounds $1, \dots, K$, every subsequent round $t \in \{K + 1, \dots, T\}$ has $s = N_i(t - 1) \ge 1$, so $\min(t, K s) \ge K \ge 2 > 0$, $\frac{\psi T}{\min(t, K s)} > 0$, and $f_{K, T}(t, s) \ge g(1) = 1 + 4\log 2 > 0$. The score $I_i(t)$ is a deterministic Borel-measurable function of $(K, T, t, s, (X_{i, 1}, \dots, X_{i, s}))$ alone (in fact, it does not even depend on the arm label $i$) and has zero dependence on any other arm's observations or pull counts. Ties in $\arg\max_i I_i(t)$ are broken deterministically in favor of the smallest arm label.

### 2.2 Resolving the Tension Between the Three Criteria

The exploration level $f_{K, T}(t, s) = \max\{g(\frac{\psi T}{t}), g(\frac{\psi T}{Ks})\}$ combines three structural elements that neutralize the obstructions faced by prior true-index rules:

- **Exact leading constant with summable peeling decay:** Because $g(x) = \log_+(x) + 4\log(1 + \log_+(x))$ satisfies $g(\psi T)/\log T \to 1$, the asymptotic exploration threshold retains the exact factor $2$, while the $+4\log(1 + \log_+ x)$ term supplies a summable $(1 + \log_+(\cdot))^{-3}$ tail factor after dyadic peeling.
- **Count branch $g(\psi T / (K s))$:** Protects an optimal arm uniformly across all rounds $t \le T$ via a clock-free lower bound $Y_{i^*}$, yielding clean proofs of both minimax optimality and exact asymptotic optimality, while preventing $\log T$ peeling inflation on small pull counts $s \le 29 B_q^*/K$ in the Sub-UCB analysis.
- **Clock branch $g(\psi T / t)$:** Defeats the sparse-hard obstruction where $K - 2$ bad arms stop being pulled early and $s = \Theta(T / K)$ while $t \ll T$ (where `MOSS` and `KL-UCB++` collapse the optimal arm's bonus to $O(1)$ and break Sub-UCB). At the same time, when $t = \Theta(T)$ the clock branch stays $O(1)$, preserving $O(\sqrt{KT})$ minimax regret via a deterministic last-pull integral bound.
- **Global-maximum stopping times, 1D group martingales, and 2-step domino reduction:** For uniform Sub-UCB across arbitrary gap profiles and arbitrary ties among optimal arms, we track $M(t) = \max_j I_j(t)$ via nested stopping times $\sigma_q$, bound the entire good-arm group $G_q$ with a *single 1-dimensional conditionally Gaussian martingale* (removing any dependence on $|G_q|$), and break middle-shell overflow cascades via a 2-step backward reduction to level $q - 2$.

---

## 3. Analytic, Probabilistic, and Martingale Preliminaries

### 3.1 Canonical Reward-Tape Probability Space and Shift Invariance

Fix $K \ge 2$, $T \ge K$, and $\mu \in \mathbb{R}^K$. Let $\Omega := (\{1, \dots, K\} \times \{1, \dots, T\}) \to \mathbb{R}$ carry the product probability measure $\mathbb{P}_\mu := \bigotimes_{i=1}^K \bigotimes_{s=1}^T \mathcal{N}(\mu_i, 1)$ with coordinate variables $X_{i, s} \sim \mathcal{N}(\mu_i, 1)$. For each arm $i$ and $s \in \{1, \dots, T\}$, define
$$\hat{\mu}_{i, s} := \frac{1}{s}\sum_{r=1}^s X_{i, r}, \qquad \bar{\eta}_{i, s} := \hat{\mu}_{i, s} - \mu_i.$$
Sequential interaction sets $N_i(0) := 0$, selects $A_t$ using only prior observations $(Y_1, \dots, Y_{t-1})$, updates $N_{A_t}(t) := N_{A_t}(t - 1) + 1$ (leaving $N_j(t) := N_j(t - 1)$ for $j \neq A_t$), and observes $Y_t := X_{A_t, N_{A_t}(t)}$. Write $\mathcal{F}_0 := \{\emptyset, \Omega\}$, $\mathcal{F}_t := \sigma(Y_1, \dots, Y_t)$, and $\xi_t := Y_t - \mu_{A_t}$.

The policy $\pi_{K, T}$ is **shift-invariant**: replacing every reward $X_{i, s}$ by $X_{i, s} - c_0$ shifts every empirical mean $\hat{\mu}_{i, s}$ and hence every score $I_i(t)$ by $-c_0$, leaving the tie-broken maximizer $A_t$, pull counts $N_i(t)$, and all gaps $\Delta_i$ unchanged, so $R_T(\mu - c_0 \mathbf{1}) = R_T(\mu)$. In Sections 4–6, we therefore shift $\mu$ by $-\max_j \mu_j$ without loss of generality so that
$$\max_{1 \le j \le K} \mu_j = 0, \qquad \mu_i = -\Delta_i \le 0 \quad \forall i \in \{1, \dots, K\},$$
and fix one optimal arm $i^* \in \{1, \dots, K\}$ with $\mu_{i^*} = 0$ (our arguments never invoke tie-breaking on $i^*$, using only $I_{A_t}(t) \ge I_{i^*}(t)$).

### 3.2 Elementary Analytic Inequalities

**Lemma 3.1 (Properties of $g$).** *With $\psi = e^2$, $\log_+(x) = \max(1, \log x)$, and $g(x) = \log_+(x) + 4\log(1 + \log_+(x))$ for $x > 0$:*
1. *$g$ is continuous and non-decreasing on $(0, \infty)$, with $g(x) \ge 1 + 4\log 2 > 3.77$ for all $x > 0$.*
2. *For all $x > 0$, $1 + g(x) \le 5(1 + \log_+(x))$ and $g(x) \le 5\log_+(x)$.*
3. *For all $T \ge 2$, $g(\psi T) \le C_g \log T$ where $C_g := 20$.*
4. *For all $v \ge 1$, $g(v) \le 4\sqrt{v}$.*
5. *For all $u \ge e^2$, $g(14.5 u) \le 2 g(u)$.*
6. *For all $x > 0$, $x \log_2^+(1/x^2) \le \frac{2}{e\log 2} < 2$, where $\log_2^+(y) := \max(0, \log_2 y)$.*
7. *The following explicit series bounds hold:*
   $$\sum_{r=0}^\infty \frac{g(2\psi \cdot 4^r)}{2^r} \le 41, \qquad \sum_{q=0}^\infty \frac{1}{(3 + q\log 2)^2} \le 0.6, \qquad \sum_{q=0}^\infty \frac{1}{(2 + q\log 2)^3} \le 0.31, \qquad \sum_{k=0}^\infty e^{-2^{k/2}} < 1.$$
8. *For all $\alpha > 0$,*
   $$\sum_{j=0}^\infty 2^{j+1} e^{-2^j \alpha / 4} \le \frac{16}{\alpha}, \qquad \sum_{s=1}^\infty e^{-s \alpha} \le \frac{1}{\alpha}.$$

*Proof.*
1. Immediate from continuity and monotonicity of $\log_+$.
2. Let $y := \log_+(x) \ge 1$. Since $\log(1 + y) \le y$, we obtain $g(x) = y + 4\log(1 + y) \le 5y$ and $1 + g(x) \le 1 + 5y \le 5(1 + y)$.
3. For $T \ge 2$, $\psi T = e^2 T > e$, so $\log_+(\psi T) = 2 + \log T \le (1 + \frac{2}{\log 2})\log T$, and (2) gives $g(\psi T) \le 5(1 + \frac{2}{\log 2})\log T < 19.43 \log T \le 20 \log T$.
4. For $v \in [1, e]$, $g(v) = 1 + 4\log 2 < 3.78 < 4 \le 4\sqrt{v}$. For $v > e$, $\log v \le \frac{2}{e}\sqrt{v}$ (since $u \mapsto \frac{2}{e}\sqrt{u} - \log u$ attains its minimum $0$ at $u = e^2$), so (2) gives $g(v) \le \frac{10}{e}\sqrt{v} < 3.68\sqrt{v} < 4\sqrt{v}$.
5. Let $y := \log u \ge 2$ and $\delta := \log(14.5) < 2.68$. Then $\log(1 + y + \delta) - \log(1 + y) = \log(1 + \frac{\delta}{1+y}) \le \frac{\delta}{3} < 0.90$, so $g(14.5 u) - g(u) \le 2.68 + 4(0.90) = 6.28 < 2 + 4\log 3 = g(e^2) \le g(u)$.
6. For $x \ge 1$, the left-hand side is $0$. For $x \in (0, 1)$, $\frac{2}{\log 2} x \log(1/x)$ achieves its global maximum at $x = 1/e$, equal to $\frac{2}{e\log 2} < 1.07 < 2$.
7. By (2), $g(2\psi \cdot 4^r) \le 5(2 + \log 2 + 2r\log 2)$. Using $\sum_{r=0}^\infty 2^{-r} = 2$ and $\sum_{r=0}^\infty r 2^{-r} = 2$, the first series is at most $5(4 + 6\log 2) < 40.8 < 41$. Integral comparison for decreasing integrands yields
   $$\sum_{q=0}^\infty \frac{1}{(3 + q\log 2)^2} \le \frac{1}{9} + \int_0^\infty \frac{dx}{(3 + x\log 2)^2} = \frac{1}{9} + \frac{1}{3\log 2} < 0.593 < 0.6,$$
   $$\sum_{q=0}^\infty \frac{1}{(2 + q\log 2)^3} \le \frac{1}{8} + \int_0^\infty \frac{dx}{(2 + x\log 2)^3} = \frac{1}{8} + \frac{1}{8\log 2} < 0.306 < 0.31.$$
   For the last sum, direct evaluation for $k \in \{0, 1, 2\}$ gives $e^{-1} + e^{-\sqrt{2}} + e^{-2} < 0.747$, while for $k \ge 3$, $2^{(k+1)/2} - 2^{k/2} = (\sqrt{2} - 1)2^{k/2} \ge 4 - 2\sqrt{2} > 1$, hence $2^{k/2} \ge 2\sqrt{2} + (k - 3) > 2.8 + (k - 3)$ and $\sum_{k=3}^\infty e^{-2^{k/2}} \le \frac{e^{-2.8}}{1 - e^{-1}} < 0.097$, summing to $< 0.85 < 1$.
8. For $j = 0$, $2 e^{-\alpha/4} \le 4\int_0^1 e^{-x\alpha/4}\,dx$; for $j \ge 1$, $2^{j+1} e^{-2^j \alpha/4} = 4(2^j - 2^{j-1}) e^{-2^j \alpha/4} \le 4\int_{2^{j-1}}^{2^j} e^{-x\alpha/4}\,dx$. Summing over $j \ge 0$ gives $\le 4\int_0^\infty e^{-x\alpha/4}\,dx = 16/\alpha$. Finally, $\sum_{s=1}^\infty e^{-s\alpha} = \frac{1}{e^\alpha - 1} \le \frac{1}{\alpha}$ since $e^\alpha \ge 1 + \alpha$. $\blacksquare$

### 3.3 Discrete Martingale Concentration and Peeling Lemmas

**Lemma 3.2 (Gaussian Bandit Martingale and Ville's Inequality).**
*Fix any deterministic subset $G \subseteq \{1, \dots, K\}$ and define for $t \in \{0, 1, \dots, T\}$*
$$M_t := \sum_{u=1}^t \mathbf{1}\{A_u \in G\}(-\xi_u), \qquad V_t := \sum_{u=1}^t \mathbf{1}\{A_u \in G\} = \sum_{g \in G} N_g(t).$$
*Then for every $\lambda \in \mathbb{R}$, $Z_t(\lambda) := \exp(\lambda M_t - \frac{\lambda^2}{2} V_t)$ ($t = 0, \dots, T$) is a nonnegative $\mathcal{F}_t$-martingale with $\mathbb{E}[Z_t(\lambda)] = 1$, and for every $a > 0$,*
$$\mathbb{P}\!\left(\max_{0 \le t \le T} \left(\lambda M_t - \frac{\lambda^2}{2} V_t\right) \ge a\right) \le e^{-a}.$$

*Proof.* For each $t \in \{1, \dots, T\}$, $A_t$ and $N_i(t - 1)$ are $\mathcal{F}_{t-1}$-measurable. Any event $E \in \mathcal{F}_{t-1}$ decomposes as the finite disjoint union $E = \bigsqcup_{i=1}^K \bigsqcup_{s=1}^t E_{i, s}$ with $E_{i, s} := E \cap \{A_t = i,\, N_i(t - 1) = s - 1\}$. By causal locality on the reward tape, $E_{i, s}$ depends only on $\{X_{j, r} : (j, r) \neq (i, s)\}$ and is independent of $X_{i, s} \sim \mathcal{N}(\mu_i, 1)$. Thus $\xi_t = X_{A_t, N_{A_t}(t)} - \mu_{A_t}$ is independent of $\mathcal{F}_{t-1}$ and distributed as $\mathcal{N}(0, 1)$, so $\mathbb{E}[\exp(\mathbf{1}\{A_t \in G\}(-\lambda \xi_t - \frac{\lambda^2}{2})) \mid \mathcal{F}_{t-1}] = 1$ a.s. Defining the bounded stopping time $\tau := \min(\{t \in \{0, \dots, T\} : Z_t(\lambda) \ge e^a\} \cup \{T\})$, finite-horizon discrete optional stopping gives $\mathbb{E}[Z_\tau(\lambda)] = 1$, and Markov's inequality yields $\mathbb{P}(\max_{0 \le t \le T} Z_t(\lambda) \ge e^a) \le e^{-a} \mathbb{E}[Z_\tau(\lambda)] = e^{-a}$. $\blacksquare$

**Lemma 3.3 (Single-Step Linear-Boundary Crossing Bound).**
*In the setting of Lemma 3.2, for any $b > 0$ and $v_0 > 0$,*
$$\mathbb{P}\!\left(\exists t \in \{0, 1, \dots, T\} : V_t \ge v_0 \text{ and } M_t \ge b V_t\right) \le \exp\!\left(-\frac{b^2 v_0}{2}\right).$$
*In particular, for i.i.d. $Z_1, \dots, Z_T \sim \mathcal{N}(0, 1)$ with partial sums $S_s := \sum_{r=1}^s Z_r$, and any $b > 0, u > 0$,*
$$\mathbb{P}\!\left(\exists s \in \{1, \dots, T\} : s \ge u \text{ and } S_s \ge b s\right) \le \exp\!\left(-\frac{b^2 u}{2}\right).$$

*Proof.* Take $\lambda := b$ in Lemma 3.2. Whenever $V_t \ge v_0$ and $M_t \ge b V_t$, we have $\lambda M_t - \frac{\lambda^2}{2} V_t \ge \frac{b^2}{2} V_t \ge \frac{b^2 v_0}{2}$. Applying Lemma 3.2 with $a = \frac{b^2 v_0}{2}$ yields the first bound; the second is the deterministic special case $V_s = s$. $\blacksquare$

**Lemma 3.4 (Sharpened Dyadic Peeling Lemma).**
*Let $Z_1, \dots, Z_T \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1)$ with partial sums $S_s := \sum_{r=1}^s Z_r$. For any real $a \ge 1$, $L \ge 1$, and $x \ge 0$,*
$$\mathbb{P}\!\left(\exists s \in [a, 2a] \cap \{1, \dots, T\} : S_s > s x + \sqrt{2 s L}\right) \le e(1 + L) e^{-L} \exp\!\left(-\frac{a x^2}{4} - x\sqrt{\frac{a L}{2}}\right).$$

*Proof.* Set $m := \lceil L \rceil \ge 1$ and $\beta := 2^{1/m} > 1$. Note that $m \le 1 + L$, $\frac{1}{\beta} = 2^{-1/m} \ge \frac{1}{2}$, and $\frac{1}{\beta} = e^{-(\log 2)/m} \ge 1 - \frac{\log 2}{m} \ge 1 - \frac{1}{L}$. Cover $[a, 2a]$ by the $m$ subintervals $[a_j, \beta a_j]$ where $a_j := a \beta^j$ ($j = 0, \dots, m - 1$). On any nonempty intersection $[a_j, \beta a_j] \cap \{1, \dots, T\}$, if $S_s > s x + \sqrt{2 s L}$ then $s \le \beta a_j$ and $S_s > a_j x + \sqrt{2 a_j L} =: y_j$. Setting $\lambda := \frac{y_j}{\beta a_j} > 0$ gives $\lambda S_s - \frac{\lambda^2}{2} s > \frac{y_j^2}{2\beta a_j}$, and
$$\frac{y_j^2}{2\beta a_j} = \frac{1}{\beta}\!\left(\frac{a_j x^2}{2} + x\sqrt{2 a_j L} + L\right) \ge \frac{a x^2}{4} + x\sqrt{\frac{a L}{2}} + L - 1.$$
Applying Lemma 3.2 on each subinterval and summing over $j = 0, \dots, m - 1$ gives at most $m e^{-(L - 1)} \exp(-\frac{a x^2}{4} - x\sqrt{\frac{aL}{2}}) \le e(1 + L) e^{-L} \exp(-\frac{a x^2}{4} - x\sqrt{\frac{aL}{2}})$. $\blacksquare$

**Lemma 3.5 (Exponential Moment of the Last-Exceedance Time).**
*For any arm $j$ with $\Delta_j > 0$, define the bounded random variable*
$$\tilde{E}_j := \max\!\left(\{0\} \cup \left\{s \in \{1, \dots, T\} : \hat{\mu}_{j, s} - \mu_j \ge \frac{1}{4}\Delta_j\right\}\right) \in \{0, 1, \dots, T\}.$$
*Then $\sum_{s=1}^T \mathbf{1}\{\hat{\mu}_{j, s} - \mu_j \ge \frac{1}{4}\Delta_j\} \le \tilde{E}_j$, and for every $\theta \in (0, \frac{\Delta_j^2}{64}]$,*
$$\mathbb{E}\!\left[e^{\theta \tilde{E}_j}\right] \le \exp\!\left(\frac{64\theta}{\Delta_j^2}\right).$$

*Proof.* The first bound is immediate. For every $u > 0$, Lemma 3.3 with $b = \frac{1}{4}\Delta_j$ gives $\mathbb{P}(\tilde{E}_j \ge u) \le \exp(-\frac{\Delta_j^2 u}{32})$. By Tonelli's theorem on the bounded nonnegative variable $\tilde{E}_j$,
$$\mathbb{E}\!\left[e^{\theta \tilde{E}_j}\right] = 1 + \int_0^\infty \theta e^{\theta u}\,\mathbb{P}(\tilde{E}_j > u)\,du \le 1 + \theta \int_0^\infty e^{-\frac{\Delta_j^2}{64} u}\,du = 1 + \frac{64\theta}{\Delta_j^2} \le \exp\!\left(\frac{64\theta}{\Delta_j^2}\right). \qquad \blacksquare$$

---

## 4. Proof of Guarantee 1: Minimax Optimality ($R_T^{\mathrm{wc}} \le 3120\sqrt{KT}$)

Fix $K \ge 2$, $T \ge K$, and $\mu \in \mathbb{R}^K$ shifted so that $\mu_{i^*} = 0 \ge \mu_i = -\Delta_i \ge -1$ for all $i \in \{1, \dots, K\}$. Set
$$\Delta_0 := \sqrt{\frac{K}{T}}, \qquad Y_{i^*} := \min_{1 \le s \le T} \left(\hat{\mu}_{i^*, s} + \sqrt{\frac{2}{s}\, g\!\left(\frac{\psi T}{K s}\right)}\right).$$
Because $f_{K, T}(t, s) \ge g(\frac{\psi T}{K s})$, we have $I_{i^*}(t) \ge Y_{i^*}$ deterministically for every $t \in \{K + 1, \dots, T\}$.

### Step 4.1: Regret Decomposition

Initialization rounds $t = 1, \dots, K$ incur regret $\sum_{i=1}^K \Delta_i \le K \le \sqrt{KT}$. In each round $t \in \{K + 1, \dots, T\}$, let $D := \max(\Delta_0, (-Y_{i^*})_+)$. Either $\Delta_{A_t} \le 2 D \le 2\Delta_0 + 2(-Y_{i^*})_+ \mathbf{1}\{-Y_{i^*} > \Delta_0\}$, or $\Delta_{A_t} > 2 D$, in which case $A_t = i$ satisfies $\Delta_i > 2\Delta_0$ and $I_i(t) \ge I_{i^*}(t) \ge Y_{i^*} \ge -D > -\frac{1}{2}\Delta_i$. Taking expectations yields
$$R_T(\mu) \le \sqrt{KT} + 2\sqrt{KT} + 2 T\, \mathbb{E}\!\left[(-Y_{i^*})_+ \mathbf{1}\{-Y_{i^*} > \Delta_0\}\right] + \sum_{i : \Delta_i > 2\Delta_0} \Delta_i\, \mathbb{E}\!\left[\sum_{t=K+1}^T \mathbf{1}\!\left\{A_t = i,\, I_i(t) > -\frac{1}{2}\Delta_i\right\}\right]. \tag{4.1}$$

### Step 4.2: Uniform Tail Bound for $-Y_{i^*}$

**Lemma 4.1 (Uniform Tail Bound for $-Y_{i^*}$).** *For every $\varepsilon > 0$,*
$$\mathbb{P}(-Y_{i^*} > \varepsilon) \le \frac{C_5 K}{T \varepsilon^2}, \qquad C_5 := \frac{80}{e} + 2 < 32.$$

*Proof.* Write $S_s := -\sum_{r=1}^s X_{i^*, r}$ (partial sums of i.i.d. $\mathcal{N}(0, 1)$). Split $s \in \{1, \dots, T\}$ at $s_0 := T/K \ge 1$:
- **Range 1 ($s \in [1, s_0]$):** Cover $[1, s_0]$ by $[2^j, 2^{j+1}]$ for $j = 0, \dots, \lfloor \log_2 s_0 \rfloor$. On $[2^j, 2^{j+1}]$, $K s \le K \cdot 2^{j+1} \le 2 T$, so $\frac{\psi T}{K \cdot 2^{j+1}} \ge \frac{e^2}{2} > e$. Putting $L_j := g(\frac{\psi T}{K \cdot 2^{j+1}}) \ge 1$, Lemma 3.4 and Lemma 3.1(2) give
  $$\mathbb{P}\!\left(\exists s \in [2^j, 2^{j+1}] \cap [1, T] : S_s > s\varepsilon + \sqrt{2 s L_j}\right) \le e(1 + L_j) e^{-L_j} e^{-2^j \varepsilon^2 / 4} \le \frac{5 e K}{\psi T} \cdot 2^{j+1} e^{-2^j \varepsilon^2 / 4}.$$
  Summing over $j \ge 0$ via Lemma 3.1(8) and substituting $\psi = e^2$ gives $\mathbb{P}(\text{Range 1}) \le \frac{80}{e}\frac{K}{T \varepsilon^2}$.
- **Range 2 ($s \in [s_0, T]$):** Dropping the positive bonus and applying Lemma 3.3 with $b = \varepsilon$ and $u = T/K$ gives $\mathbb{P}(\text{Range 2}) \le \exp(-\frac{T\varepsilon^2}{2K}) \le \frac{2K}{T\varepsilon^2}$ (since $e^{-z} \le 1/z$ for $z > 0$).

Adding both ranges completes the proof. $\blacksquare$

By the layer-cake identity and Lemma 4.1,
$$2 T\, \mathbb{E}\!\left[(-Y_{i^*})_+ \mathbf{1}\{-Y_{i^*} > \Delta_0\}\right] = 2 T\!\left(\Delta_0\, \mathbb{P}(-Y_{i^*} > \Delta_0) + \int_{\Delta_0}^\infty \mathbb{P}(-Y_{i^*} > \varepsilon)\,d\varepsilon\right) \le 4 C_5 \sqrt{KT} < 128\sqrt{KT}. \tag{4.2}$$

### Step 4.3: Bounding Suboptimal Pulls When $I_i(t) > -\frac{1}{2}\Delta_i$

Whenever $A_t = i$ and $I_i(t) > -\frac{1}{2}\Delta_i$, at least one of three conditions holds at round $t$:
- **(a)** $\bar{\eta}_{i, N_i(t-1)} > \frac{1}{4}\Delta_i$;
- **(b)** $N_i(t-1)\Delta_i^2 < 32\, g(\frac{\psi T}{K N_i(t-1)})$;
- **(c)** $N_i(t-1) < \frac{32}{\Delta_i^2} g(\frac{\psi T}{t})$.

We bound each contribution summed over $\{i : \Delta_i > 2\Delta_0\}$:

- **Contribution (a):** Because $N_i(t - 1)$ takes distinct values across rounds with $A_t = i$, Lemma 3.1(8) gives
  $$\sum_{i : \Delta_i > 2\Delta_0} \Delta_i \sum_{s=1}^T \mathbb{P}\!\left(\bar{\eta}_{i, s} > \frac{1}{4}\Delta_i\right) \le \sum_{i : \Delta_i > 2\Delta_0} \Delta_i \sum_{s=1}^\infty e^{-s\Delta_i^2/32} \le \sum_{i : \Delta_i > 2\Delta_0} \frac{32}{\Delta_i} \le \frac{32 K}{2\Delta_0} = 16\sqrt{KT}. \tag{4.3}$$

- **Contribution (b):** For any $i$ with $\Delta_i > 2\Delta_0$ and $s \ge 1$ satisfying (b), let $y := s\Delta_i^2 > 0$ and $v := \frac{\psi T \Delta_i^2}{K} > 4\psi > 1$. If $y \le 1$, then $s\Delta_i \le 1/\Delta_i < \frac{1}{2}\sqrt{T/K}$. If $y > 1$, then monotonicity of $g$ and Lemma 3.1(4) give $y < 32 g(v/y) \le 32 g(v) \le 128\sqrt{v}$, so $s\Delta_i < 128\sqrt{\psi T/K} = 128 e \sqrt{T/K}$. Thus each arm $i$ contributes at most $128 e\sqrt{T/K}/\Delta_i$ pulls, giving deterministically
  $$\sum_{i : \Delta_i > 2\Delta_0} \Delta_i \sum_{t=K+1}^T \mathbf{1}\!\left\{A_t = i,\; \text{(b) holds at } t\right\} \le 128 e\sqrt{KT} < 349\sqrt{KT}. \tag{4.4}$$

- **Contribution (c) (Deterministic Last-Pull Integral Bound):** Partition $\{i : \Delta_i > 2\Delta_0\}$ into dyadic shells $\mathcal{H}_r := \{i : 2^{r+1}\Delta_0 < \Delta_i \le 2^{r+2}\Delta_0\}$ ($r \ge 0$). Fix $r \ge 0$, let $n_i := \sum_{t=K+1}^T \mathbf{1}\{A_t = i,\; N_i(t-1) < \frac{32}{\Delta_i^2} g(\frac{\psi T}{t})\}$, and order the arms $i_1, \dots, i_\ell \in \mathcal{H}_r$ with $n_i \ge 1$ by their *last* counted rounds $K + 1 \le t_1 < t_2 < \dots < t_\ell \le T$.

  Setting $Q_0 := 0$ and $Q_j := \sum_{a=1}^j n_{i_a}$, before round $t_j$ each $i_a$ ($a < j$) has $N_{i_a}(t_j - 1) \ge 1 + n_{i_a} > n_{i_a}$ and $i_j$ has $N_{i_j}(t_j - 1) \ge n_{i_j}$, so $Q_j \le \sum_{a=1}^j N_{i_a}(t_j - 1) \le t_j - 1 < t_j \le T$. By monotonicity of $g$,
  $$n_{i_j} \le N_{i_j}(t_j - 1) < \frac{32 g(\psi T / t_j)}{\Delta_{i_j}^2} \le \frac{32 g(\psi T / Q_j)}{(2^{r+1}\Delta_0)^2}.$$
  Since $x \mapsto 1/g(\psi T / x)$ is non-decreasing on $(0, T]$ (extended by $0$ at $x = 0$), $\int_{Q_{j-1}}^{Q_j} \frac{dx}{g(\psi T / x)} \le \frac{n_{i_j}}{g(\psi T / Q_j)} < \frac{32}{(2^{r+1}\Delta_0)^2}$. Summing over $j = 1, \dots, \ell \le K$ gives $\int_0^{Q_\ell} \frac{dx}{g(\psi T / x)} < \frac{8 T}{4^r}$. Conversely, restricting the integral to $[Q_\ell/2, Q_\ell]$ yields $\int_0^{Q_\ell} \frac{dx}{g(\psi T / x)} \ge \frac{Q_\ell}{2 g(2\psi T / Q_\ell)}$, so $\frac{Q_\ell}{T} < \frac{16}{4^r} g(\frac{2\psi T}{Q_\ell})$. This forces $Q_\ell \le \frac{16 T}{4^r} g(2\psi \cdot 4^r)$ (otherwise $\frac{2\psi T}{Q_\ell} < \frac{2\psi \cdot 4^r}{16 g(2\psi \cdot 4^r)} < 2\psi \cdot 4^r$, contradicting $\frac{Q_\ell}{T} < \frac{16}{4^r} g(\frac{2\psi T}{Q_\ell})$). Multiplying by the shell upper gap $2^{r+2}\Delta_0$ and summing over $r \ge 0$ via Lemma 3.1(7):
  $$\sum_{i : \Delta_i > 2\Delta_0} \Delta_i \sum_{t=K+1}^T \mathbf{1}\!\left\{A_t = i,\; \text{(c) holds at } t\right\} \le 64\sqrt{KT} \sum_{r=0}^\infty \frac{g(2\psi \cdot 4^r)}{2^r} \le 2624\sqrt{KT}. \tag{4.5}$$

Combining (4.1)–(4.5) yields $R_T(\mu) \le (1 + 2 + 128 + 16 + 349 + 2624)\sqrt{KT} = 3120\sqrt{KT}$, hence $R_T^{\mathrm{wc}} \le 3120\sqrt{KT}$. $\blacksquare$

---

## 5. Proof of Guarantee 2: Uniform Finite-Time Sub-UCB ($R_T(\mu) \le 1.1 \times 10^9 W$)

Fix arbitrary $K \ge 2$, $T \ge K$, and $\mu \in \mathbb{R}^K$ shifted so $\mu_{i^*} = 0 \ge \mu_i = -\Delta_i$. If $\Delta_i = 0$ for all $i$, then $R_T(\mu) = 0$ and the bound is trivial. Otherwise define
$$W := \sum_{i : \Delta_i > 0} \left(\Delta_i + \frac{\log T}{\Delta_i}\right) > 0, \qquad C_g := 20, \qquad C_B := 512, \qquad M_0 := 29(1 + 9 C_B C_g) = 2{,}672{,}669, \qquad \Delta_0 := \frac{M_0 W}{T}.$$

### Step 5.1: Global Maximum Index and Nested Stopping Times

Define $M(t) := \max_{j \in \{1, \dots, K\}} I_j(t) = I_{A_t}(t)$ for $t \in \{K + 1, \dots, T\}$. For every integer $q \ge 0$, set
$$\sigma_q := \min\!\left(\left\{t \in \{K + 1, \dots, T\} : M(t) < -2^{q+1}\Delta_0\right\} \cup \{T + 1\}\right), \qquad \mathcal{S}_q := \{i : 2^{q+2}\Delta_0 < \Delta_i \le 2^{q+3}\Delta_0\}.$$
Clearly $\sigma_0 \le \sigma_1 \le \dots \le T + 1$. Initialization incurs at most $\sum_i \Delta_i \le W$, and post-initialization rounds with $\Delta_{A_t} \le 4\Delta_0$ incur at most $4\Delta_0 T = 4 M_0 W$. If $\{i : \Delta_i > 4\Delta_0\} = \emptyset$, then $R_T(\mu) \le (1 + 4 M_0) W$ and we are finished.

Assume now $\{i : \Delta_i > 4\Delta_0\} \neq \emptyset$, and set $r_0 := \min\{q \ge 0 : \mathcal{S}_q \neq \emptyset\}$ and $q_{\max} := \max\{q \ge 0 : \mathcal{S}_q \neq \emptyset\}$. For every $t \in \{K + 1, \dots, T\}$ and $i \in \mathcal{S}_q$, if $A_t = i$ then either $t < \sigma_q$ (so $I_i(t) = M(t) \ge -2^{q+1}\Delta_0 \ge -\frac{1}{2}\Delta_i$) or $t \ge \sigma_q$ (so $\sigma_q \le T$). Hence
$$R_T(\mu) \le (1 + 4 M_0) W + \sum_{i : \Delta_i > 4\Delta_0} \Delta_i\, \mathbb{E}\!\left[\sum_{t=K+1}^T \mathbf{1}\!\left\{A_t = i,\, I_i(t) \ge -\frac{1}{2}\Delta_i\right\}\right] + \sum_{q=r_0}^{q_{\max}} 2^{q+3}\Delta_0 T \cdot \mathbb{P}(\sigma_q \le T). \tag{5.1}$$
For the middle term, since $f_{K, T}(t, s) \le g(\psi T) \le 20\log T$ (Lemma 3.1(3)) and $1 \le \frac{\log T}{\log 2}$ for $T \ge 2$, splitting at $s \le \lfloor 32 g(\psi T)/\Delta_i^2 \rfloor$ and applying Lemma 3.1(8) gives
$$\sum_{i : \Delta_i > 4\Delta_0} \Delta_i\, \mathbb{E}\!\left[\sum_{t=K+1}^T \mathbf{1}\!\left\{A_t = i,\, I_i(t) \ge -\frac{1}{2}\Delta_i\right\}\right] \le \sum_{i : \Delta_i > 4\Delta_0} \frac{32 g(\psi T) + 32}{\Delta_i} \le \left(640 + \frac{32}{\log 2}\right) W < 687 W. \tag{5.2}$$

### Step 5.2: Deterministic Clock Budgets $B_q^*$

For each $q \in \{r_0, \dots, q_{\max}\}$, partition $\{1, \dots, K\}$ into three disjoint groups:
$$G_q := \{j : \Delta_j \le 2^q \Delta_0\}, \qquad M_q := \{j : 2^q \Delta_0 < \Delta_j \le 2^{q+2}\Delta_0\}, \qquad B_q := \{j : \Delta_j > 2^{q+2}\Delta_0\},$$
and define $A_q := |M_q \cup B_q|$, $D_q := \sum_{\Delta_j > 2^q\Delta_0} \frac{1}{\Delta_j^2} + \frac{1}{(2^q\Delta_0)^2}$, and $L(B) := g(\frac{\psi T}{2 B})$.

**Lemma 5.1 (Existence and Properties of $B_q^*$).** *For every $q \in \{r_0, \dots, q_{\max}\}$, there exists a unique $B_q^* > 0$ solving $B_q^* = A_q + C_B D_q L(B_q^*)$. Writing $\tilde{L}_q := g(\frac{\psi T}{29 B_q^*})$:*
1. *$A_q \le \min(\frac{W}{2^q\Delta_0},\, \frac{W}{2\sqrt{\log T}})$ and $D_q \le \frac{9 W}{2^q\Delta_0 \log T}$.*
2. *$1 \le B_q^* \le (1 + 9 C_B C_g)\frac{W}{2^q\Delta_0} = \frac{T}{29 \cdot 2^q}$.*
3. *$\frac{\psi T}{29 B_q^*} \ge e^2 \cdot 2^q$, $\tilde{L}_q \ge 2 + q\log 2$, $L(B_q^*) \ge 2 + q\log 2$, and $L(B_q^*) \le 2\tilde{L}_q$.*

*Proof.* Because $B \mapsto B - A_q - C_B D_q L(B)$ is continuous and strictly increasing from $-\infty$ to $+\infty$ on $(0, \infty)$, a unique root $B_q^* > 0$ exists.
1. For each $j$ with $\Delta_j > 2^q\Delta_0$, $1 \le \Delta_j/(2^q\Delta_0)$ and $1 \le (\Delta_j + \frac{\log T}{\Delta_j})/(2\sqrt{\log T})$ (AM–GM), giving the $A_q$ bound. Similarly, $\sum_{\Delta_j > 2^q\Delta_0} \Delta_j^{-2} \le \frac{W}{2^q\Delta_0\log T}$. Picking any $j_* \in \mathcal{S}_{r_0}$ gives $0 < \Delta_{j_*} \le 2^{q+3}\Delta_0$, so $W \ge \frac{\log T}{\Delta_{j_*}} \ge \frac{\log T}{8\cdot 2^q\Delta_0}$, whence $(2^q\Delta_0)^{-2} \le \frac{8 W}{2^q\Delta_0\log T}$ and $D_q \le \frac{9 W}{2^q\Delta_0\log T}$.
2. Picking any $j_{**} \in \mathcal{S}_{q_{\max}}$ gives $A_q \ge 1$, so $B_q^* \ge 1$ and $L(B_q^*) \le g(\psi T) \le C_g \log T$ (Lemma 3.1(3)). Substituting (1) into $B_q^* = A_q + C_B D_q L(B_q^*)$ gives $B_q^* \le (1 + 9 C_B C_g)\frac{W}{2^q\Delta_0} = \frac{T}{29 \cdot 2^q}$.
3. From (2), $\frac{\psi T}{29 B_q^*} \ge e^2 \cdot 2^q$, so $\tilde{L}_q \ge 2 + q\log 2$ and $L(B_q^*) = g(14.5 \cdot \frac{\psi T}{29 B_q^*}) \le 2\tilde{L}_q$ by Lemma 3.1(5). $\blacksquare$

### Step 5.3: Three Core Probability Bounds at Level $q$

Write $S_U(t - 1) := \sum_{j \in U} N_j(t - 1)$ for any $U \subseteq \{1, \dots, K\}$.

**Lemma 5.2 (High-Gap Pull-Count Overflow Bound).**
*Fix $q \in \{r_0, \dots, q_{\max}\}$, $U \subseteq M_q \cup B_q$, and a stopping time $\sigma \in \{K + 1, \dots, T + 1\}$ such that for every $u \in \{K + 1, \dots, \sigma - 1\}$, whenever $A_u = j \in U$ we have $I_j(u) \ge -\frac{1}{2}\Delta_j$. Then*
$$\mathbb{P}\!\left(S_U(\sigma - 1) > 7 B_q^*\right) \le \exp\!\left(-4 L(B_q^*)\right) \le \frac{1}{\psi^4 \cdot 16^q}.$$

*Proof.* Partition pulls of arms in $U$ during rounds $u \in \{1, \dots, \sigma - 1\}$ into four classes: (1) initialization pulls ($u \le K$): $|U| \le A_q \le B_q^*$; (2) post-initialization pulls with $u \le 2 B_q^*$: at most $2 B_q^*$; (3) post-initialization pulls with $N_j(u - 1) \le 2 B_q^*/K$: at most $|U| \cdot (2 B_q^*/K) \le 2 B_q^*$; (4) remaining pulls ($u > 2 B_q^*$ and $K N_j(u - 1) > 2 B_q^*$): here $f_{K, T}(u, N_j(u - 1)) \le L(B_q^*)$ and $I_j(u) \ge -\frac{1}{2}\Delta_j$, so each arm $j \in U$ contributes at most $\lfloor 32 L(B_q^*)/\Delta_j^2 \rfloor + \tilde{E}_j$, where $\sum_{j \in U} 32 L(B_q^*)/\Delta_j^2 \le 32 D_q L(B_q^*) \le B_q^*$ since $C_B = 512$. Thus $S_U(\sigma - 1) \le 6 B_q^* + \sum_{j \in U} \tilde{E}_j$ deterministically.

Setting $\theta_q := \frac{1}{64}(2^q\Delta_0)^2 < \frac{\Delta_j^2}{64}$ for all $j \in U$, independence across arms, Markov's inequality, and Lemma 3.5 give
$$\mathbb{P}\!\left(\sum_{j \in U} \tilde{E}_j > B_q^*\right) \le \exp\!\left(-\theta_q B_q^* + 64\theta_q \sum_{j \in U} \frac{1}{\Delta_j^2}\right) \le \exp\!\left(-\frac{1}{2}\theta_q B_q^*\right) \le \exp\!\left(-4 L(B_q^*)\right) \le \frac{1}{\psi^4 \cdot 16^q},$$
using $64\sum_{j \in U} \Delta_j^{-2} \le \frac{1}{2} B_q^*$ and $\frac{1}{2}\theta_q B_q^* \ge \frac{512}{128} L(B_q^*) = 4 L(B_q^*)$. $\blacksquare$

**Lemma 5.3 (1-Dimensional Martingale Bound for $S_{G_q}$).**
*For every $q \in \{r_0, \dots, q_{\max}\}$ and $v_0 > 0$,*
$$\mathbb{P}\!\left(\sigma_q \le T \text{ and } S_{G_q}(\sigma_q - 1) > v_0\right) \le \exp\!\left(-\frac{1}{2}(2^q\Delta_0)^2 v_0\right).$$
*In particular, (1) at $v_0 = 14 B_q^*$, this probability is at most $\psi^{-4} \cdot 16^{-q}$; (2) if $q \ge r_0 + 2$ and $v_0 = 7 B_{q-2}^*$, it is also at most $\psi^{-4} \cdot 16^{-q}$.*

*Proof.* On $\{\sigma_q \le T\}$, every $g \in G_q$ satisfies $\mu_g \ge -2^q\Delta_0$ and $I_g(\sigma_q) \le M(\sigma_q) < -2^{q+1}\Delta_0$. Since the bonus is strictly positive, $-(\hat{\mu}_{g, N_g(\sigma_q - 1)} - \mu_g) > 2^q\Delta_0$. Multiplying by $N_g(\sigma_q - 1)$ and summing over $g \in G_q$ gives $M_{\sigma_q - 1} := \sum_{u=1}^{\sigma_q - 1} \mathbf{1}\{A_u \in G_q\}(-\xi_u) > (2^q\Delta_0) S_{G_q}(\sigma_q - 1)$. Lemma 3.3 with $G = G_q$ and $b = 2^q\Delta_0$ gives the general inequality. Parts (1) and (2) follow immediately from $B_q^* \ge C_B L(B_q^*)/(2^q\Delta_0)^2$ and Lemma 5.1(2)–(3) (noting $\frac{\psi T}{2 B_{q-2}^*} \ge \frac{29}{8}\psi \cdot 2^q > \psi \cdot 2^q$). $\blacksquare$

**Lemma 5.4 (Clean-Clock Failure Bound at Level $q$).**
*For $q \in \{r_0, \dots, q_{\max}\}$, let $E_{q, 2} := \{\sigma_q \le T,\; S_{B_q}(\sigma_q - 1) \le 7 B_q^*,\; S_{M_q}(\sigma_q - 1) \le 7 B_q^*,\; S_{G_q}(\sigma_q - 1) \le 14 B_q^*\}$. Then*
$$2^{q+3}\Delta_0 T \cdot \mathbb{P}(E_{q, 2}) \le \left(\frac{160 M_0}{e(2 + q\log 2)^3} + \frac{580(900 C_B + 6)}{e(3 + q\log 2)^2}\right) W.$$

*Proof.* On $E_{q, 2}$, $\sigma_q \le 28 B_q^* + 1 \le 29 B_q^*$, so arm $i^* \in G_q$ (with $\mu_{i^*} = 0$) satisfies $N_{i^*}(\sigma_q - 1) \in [1, 29 B_q^*]$ and $I_{i^*}(\sigma_q) < -2^{q+1}\Delta_0 =: -x$, with $g(\psi T / \sigma_q) \ge \tilde{L}_q$. Writing $S_s := -\sum_{r=1}^s X_{i^*, r}$ and $s_* := 29 B_q^*/K$, split $s \in [1, 29 B_q^*]$ at $a_{\min} := \max(1, s_*)$:
- **Range 1 ($s \in [1, s_*]$):** Cover by $[2^j, 2^{j+1}]$ ($j = 0, \dots, \lfloor\log_2 s_*\rfloor$). Here $\frac{\psi T}{K \cdot 2^{j+1}} \ge \frac{\psi T}{58 B_q^*} \ge \frac{e^2}{2}\cdot 2^q > e \cdot 2^q$, so Lemma 3.4 and Lemma 3.1(2) give
  $$\mathbb{P}(\text{Range 1}) \le \sum_{j=0}^{\lfloor\log_2 s_*\rfloor} \frac{5 e K \cdot 2^{j+1}}{\psi T (2 + q\log 2)^3} \le \frac{580 e B_q^*}{\psi T (2 + q\log 2)^3},$$
  and multiplying by $2^{q+3}\Delta_0 T$ via Lemma 5.1(2) yields $\frac{160 M_0}{e(2 + q\log 2)^3} W$.
- **Range 2 ($s \in [a_{\min}, 29 B_q^*]$):** Cover by $[a_{\min} 2^j, a_{\min} 2^{j+1}]$ for $j = 0, \dots, J_2 := \lfloor\log_2(29 B_q^*/a_{\min})\rfloor \le \log_2 T$. With $y_q := \log(\frac{\psi T}{29 B_q^*}) \ge 2 + q\log 2$ and $u_0 := x\sqrt{a_{\min}\tilde{L}_q / 2}$, Lemma 3.4 and Lemma 3.1(7) give
  $$\mathbb{P}(\text{Range 2}) \le \frac{5 e \cdot 29 B_q^*}{\psi T (1 + y_q)^3} \sum_{j=0}^{J_2} e^{-2^{j/2} u_0} \le \frac{145 B_q^*}{e T (1 + y_q)^3}\,\Gamma_q, \qquad \Gamma_q := 2 + \log_2^+\!\left(\min\!\left(T,\; \frac{2}{a_{\min} x^2 \tilde{L}_q}\right)\right).$$
  Multiplying by $2^{q+3}\Delta_0 T = 4 x T$ and expanding $B_q^* = C_B D_q L(B_q^*) + A_q$:
  - For the $D_q$ term: $\Gamma_q \le 2 + \frac{\log T}{\log 2} < 5\log T$, $x D_q \le \frac{18 W}{\log T}$, and $L(B_q^*) \le 2\tilde{L}_q \le 10(1 + y_q)$, giving $\frac{x C_B D_q L(B_q^*) \Gamma_q}{(1 + y_q)^3} \le \frac{900 C_B W}{(3 + q\log 2)^2}$.
  - For the $A_q$ term: $\frac{2}{a_{\min} x^2 \tilde{L}_q} \le \frac{\psi T}{29 B_q^*} \cdot \frac{1}{x^2}$ gives $\Gamma_q \le 2(1 + y_q) + \log_2^+(1/x^2)$; combined with $x A_q \le 2 W$, $A_q < W$, and $x\log_2^+(1/x^2) < 2$ (Lemma 3.1(6)), this yields $\frac{x A_q \Gamma_q}{(1 + y_q)^3} \le \frac{6 W}{(3 + q\log 2)^2}$.

Summing both ranges completes the proof. $\blacksquare$

### Step 5.4: 2-Step Domino Reduction and Universal Constant Assembly

Set $E_{q, 1} := \{S_{B_q}(\sigma_q - 1) > 7 B_q^*\}$, $E_{q, 3} := \{\sigma_q \le T,\, S_{G_q}(\sigma_q - 1) > 14 B_q^*\}$, and $E_q^{\mathrm{base}} := E_{q, 1} \cup E_{q, 2} \cup E_{q, 3}$. Applying Lemmas 5.2 (with $U = B_q$, $\sigma = \sigma_q$), 5.3(1), 5.4, and 3.1(7) gives
$$\sum_{q=r_0}^{q_{\max}} 2^{q+3}\Delta_0 T \cdot \mathbb{P}(E_{q, 1} \cup E_{q, 3}) \le \frac{128 M_0}{7\psi^4} W =: S_{E13} W,$$
$$\sum_{q=r_0}^{q_{\max}} 2^{q+3}\Delta_0 T \cdot \mathbb{P}(E_q^{\mathrm{base}}) \le \left(S_{E13} + \frac{160 \cdot 0.31}{e} M_0 + \frac{580 \cdot 0.6}{e}(900 C_B + 6)\right) W =: S_{\mathrm{base}} W.$$

Now partition $q \in \{r_0, \dots, q_{\max}\}$ into three exhaustive regimes:
1. **Low levels $q \in \{0, 1, 2, 3\}$:** Using $\mathbb{P}(\sigma_q \le T) \le 1$, their combined contribution is at most $(8 + 16 + 32 + 64) M_0 W = 120 M_0 W$.
2. **Boundary levels $q \in \{r_0, r_0 + 1\}$ when $r_0 \ge 2$:** By minimality of $r_0$, no arm has gap in $(4\Delta_0, 2^{r_0+2}\Delta_0]$, so $M_{r_0} = \emptyset$ (whence $\{\sigma_{r_0} \le T\} \subseteq E_{r_0}^{\mathrm{base}}$) and $M_{r_0+1} \subseteq B_{r_0}$. On $\{\sigma_{r_0+1} \le T\} \setminus E_{r_0+1}^{\mathrm{base}}$, we have $S_{M_{r_0+1}}(\sigma_{r_0+1} - 1) > 7 B_{r_0+1}^*$, forcing either $S_{M_{r_0+1}}(\sigma_{r_0} - 1) > 7 B_{r_0+1}^*$ (probability $\le \psi^{-4}\cdot 16^{-(r_0+1)}$ by Lemma 5.2 with $U = M_{r_0+1}, \sigma = \sigma_{r_0}$) or $\sigma_{r_0} \le T$ (contained in $E_{r_0}^{\mathrm{base}}$).
3. **General levels $q \in \{\max(4, r_0 + 2), \dots, q_{\max}\}$:** Defining $E_{q, 4} := \{S_{M_q}(\sigma_{q-2} - 1) > 7 B_q^*\}$ and $E_{q, 5} := \{\sigma_q \le T,\, S_{M_{q-2}}(\sigma_{q-2} - 1) > 7 B_{q-2}^*\}$, we have the exact set inclusion
   $$\{\sigma_q \le T\} \subseteq E_q^{\mathrm{base}} \cup E_{q, 4} \cup E_{q, 5} \cup E_{q-2}^{\mathrm{base}}.$$
   Indeed, if $\sigma_q \le T$ and $\omega \notin E_q^{\mathrm{base}}$, then necessarily $S_{M_q}(\sigma_q - 1) > 7 B_q^*$; either $S_{M_q}(\sigma_{q-2} - 1) > 7 B_q^*$ ($\omega \in E_{q, 4}$) or $\sigma_{q-2} < \sigma_q \le T$, in which case splitting on whether $S_{M_{q-2}}(\sigma_{q-2} - 1) > 7 B_{q-2}^*$ puts $\omega$ in $E_{q, 5}$ or $E_{q-2}^{\mathrm{base}}$. Since $M_q \subseteq B_{q-2}$, Lemma 5.2 gives $\mathbb{P}(E_{q, 4}) \le \psi^{-4}\cdot 16^{-q}$; since $M_{q-2} \subseteq G_q$ and $\sigma_{q-2} \le \sigma_q$, Lemma 5.3(2) gives $\mathbb{P}(E_{q, 5}) \le \psi^{-4}\cdot 16^{-q}$; and re-indexing $p = q - 2$ gives $\sum_{q} 2^{q+3}\Delta_0 T \cdot \mathbb{P}(E_{q-2}^{\mathrm{base}}) \le 4 S_{\mathrm{base}} W$.

Collecting all terms into (5.1) and (5.2) gives
$$R_T(\mu) \le \left(1 + 4 M_0 + 687 + 120 M_0 + 7 S_{\mathrm{base}} + \frac{3}{2} S_{E13}\right) W < 1.086 \times 10^9\, W \le 1.1 \times 10^9\, W. \qquad \blacksquare$$

---

## 6. Proof of Guarantee 3: Exact Asymptotic Optimality

Fix $K \ge 2$ and $\mu \in \mathbb{R}^K$ shifted so $\mu_{i^*} = 0 \ge \mu_i = -\Delta_i$ (allowing arbitrary ties among optimal arms). If $\Delta_i = 0$ for all $i$, then $R_T(\mu) = 0$ and $\sum_{\Delta_i > 0} 2/\Delta_i = 0$, so the limit is immediate. Assume $\{i : \Delta_i > 0\} \neq \emptyset$, and set $\Delta_{\min} := \min\{\Delta_i : \Delta_i > 0\} > 0$ and $\Delta_{\max} := \max_i \Delta_i > 0$.

### Step 6.1: Asymptotic Upper Bound

Fix $\lambda \in (0, \frac{1}{8}]$ and set $\varepsilon := \lambda \Delta_{\min} > 0$. We first show $\lim_{T \to \infty} T \cdot \mathbb{P}(-Y_{i^*} > \varepsilon) = 0$.

Let $u := \frac{\psi T \varepsilon^2}{K}$ and take $T$ large enough that $u \ge \max(e^{10}, e^{\varepsilon^2 / 4})$. Set $s_1 := \frac{4\log u}{\varepsilon^2} \ge 1$ and $j_1 := \lfloor \log_2 s_1 \rfloor + 1 \ge 1$, so $1 \le 2^{j_1 - 1} \le s_1 < 2^{j_1} \le 2 s_1 < T/K$ and $\frac{u}{8\log u} \ge \sqrt{u} \ge e^5$. Split $s \in \{1, \dots, T\}$ into three ranges:
1. **Range 1a ($s \in [1, 2^{j_1}]$, dyadic blocks $j = 0, \dots, j_1 - 1$):** Here $\frac{\psi T}{K \cdot 2^{j+1}} \ge \frac{u}{8\log u} \ge \sqrt{u}$, so $1 + \log(\frac{\psi T}{K \cdot 2^{j+1}}) \ge 1 + \frac{1}{2}\log u$. Lemma 3.4 and Lemma 3.1(2),(8) give
   $$\mathbb{P}(\text{Range 1a}) \le \frac{80 e K}{\psi T \varepsilon^2 (1 + \frac{1}{2}\log u)^3}.$$
2. **Range 1b ($s \in [2^{j_1}, T/K]$, dyadic blocks $j = j_1 + k$, $k \ge 0$):** Here $2^j > 2^k s_1$ and $2^{j+1} \le 2^{k+2} s_1$, so $\frac{2^j \varepsilon^2}{4} \ge 2^k \log u \ge (1 + k)\log u$. Since $2/u \le 2 e^{-10} < 1/2$, Lemma 3.4 gives
   $$\mathbb{P}(\text{Range 1b}) \le \frac{20 e K s_1}{\psi T u} \sum_{k=0}^\infty \left(\frac{2}{u}\right)^k \le \frac{160 e K \log u}{\psi T \varepsilon^2 u}.$$
3. **Range 2 ($s \in [T/K, T]$):** Lemma 3.3 gives $\mathbb{P}(\text{Range 2}) \le \exp(-\frac{T\varepsilon^2}{2K}) = \exp(-\frac{u}{2\psi})$.

Multiplying by $T$ and letting $T \to \infty$ ($u \to \infty$), all three terms converge to $0$.

Decomposing $R_T(\mu)$ on $\{Y_{i^*} \ge -\varepsilon\}$ versus $\{-Y_{i^*} > \varepsilon\}$: on $\{Y_{i^*} \ge -\varepsilon\}$, every round $t \ge K + 1$ with $A_t = i$ ($\Delta_i > 0$) satisfies $I_i(t) \ge I_{i^*}(t) \ge -\lambda\Delta_i$, so $\bar{\eta}_{i, s} + \sqrt{\frac{2 g(\psi T)}{s}} \ge (1 - \lambda)\Delta_i$. Splitting at $s_i(T) := \lfloor \frac{2 g(\psi T)}{(1 - 2\lambda)^2 \Delta_i^2} \rfloor$ and applying Lemma 3.1(8) gives
$$R_T(\mu) \le T \Delta_{\max}\,\mathbb{P}(-Y_{i^*} > \varepsilon) + \sum_{i : \Delta_i > 0} \left(\Delta_i + \frac{2 g(\psi T)}{(1 - 2\lambda)^2 \Delta_i} + \frac{2}{\lambda^2 \Delta_i}\right).$$
Because $T\,\mathbb{P}(-Y_{i^*} > \varepsilon) \to 0$ and $g(\psi T)/\log T \to 1$, dividing by $\log T$ yields $\limsup_{T \to \infty} R_T(\mu)/\log T \le (1 - 2\lambda)^{-2}\sum_{\Delta_i > 0} 2/\Delta_i$. Sending $\lambda \downarrow 0$ gives
$$\limsup_{T \to \infty} \frac{R_T(\mu)}{\log T} \le \sum_{i : \Delta_i > 0} \frac{2}{\Delta_i}. \tag{6.1}$$

### Step 6.2: Self-Contained Asymptotic Lower Bound (Including Ties)

Fix any suboptimal arm $i$ ($\Delta_i > 0$) and any $\delta > 0$, and define the perturbed mean vector $\mu' \in \mathbb{R}^K$ by $\mu'_j := \mu_j$ ($j \neq i$) and $\mu'_i := \delta = \mu_i + \Delta_i + \delta$. Under $\mu'$, arm $i$ is uniquely optimal even if $\mu$ had tied optimal arms, and every arm $j \neq i$ has gap $\Delta'_j = \Delta_j + \delta \ge \delta > 0$.

For any trajectory functional depending only on observed rewards up to round $T$, the log-likelihood ratio between $\mathbb{P}_\mu$ and $\mathbb{P}_{\mu'}$ is
$$\log L_T := \sum_{t=1}^T \mathbf{1}\{A_t = i\}\!\left((\mu_i - \mu'_i)(Y_t - \mu_i) + \frac{1}{2}(\mu_i - \mu'_i)^2\right).$$
Because $\xi_t = Y_t - \mu_{A_t}$ is mean-zero and independent of $\mathcal{F}_{t-1}$, we obtain the exact bandit KL divergence identity
$$\mathbb{E}_\mu[\log L_T] = \frac{1}{2}(\Delta_i + \delta)^2\,\mathbb{E}_\mu[N_i(T)].$$
Set $Z := N_i(T)/T$, $p_T := \mathbb{E}_\mu[Z]$, and $q_T := \mathbb{E}_{\mu'}[Z]$. Since $K \ge 2$ and every arm is played once during initialization, $1 \le N_i(T) \le T - 1$ deterministically, so $p_T, q_T \in [\frac{1}{T}, 1 - \frac{1}{T}] \subset (0, 1)$. For any $v > 0$, the elementary inequality $\log(v L_T^{-1}) \le v L_T^{-1} - 1$ rearranges to $\log v + 1 - v L_T^{-1} \le \log L_T$. Applying this at $v = p_T / q_T$ (weighted by $Z \ge 0$) and at $v = (1 - p_T)/(1 - q_T)$ (weighted by $1 - Z \ge 0$), adding, and integrating under $\mathbb{P}_\mu$ (using the trajectory change-of-measure identities $\mathbb{E}_\mu[Z L_T^{-1}] = \mathbb{E}_{\mu'}[Z] = q_T$ and $\mathbb{E}_\mu[(1 - Z) L_T^{-1}] = 1 - q_T$) yields
$$\frac{1}{2}(\Delta_i + \delta)^2\,\mathbb{E}_\mu[N_i(T)] = \mathbb{E}_\mu[\log L_T] \ge p_T \log\frac{p_T}{q_T} + (1 - p_T)\log\frac{1 - p_T}{1 - q_T} \ge (1 - p_T)\log\frac{1}{1 - q_T} - \log 2.$$
Applying Guarantee 2 (Section 5) to $\mu$ and $\mu'$ yields $p_T \le \frac{C_2 W(\mu)}{\Delta_i T} \to 0$ and $1 - q_T \le \frac{C_2 W(\mu')}{\delta T} = O_{\mu', K}(\frac{\log T}{T})$. Dividing by $\log T$ and taking $\liminf_{T \to \infty}$ yields $\liminf_{T \to \infty} \mathbb{E}_\mu[N_i(T)]/\log T \ge \frac{2}{(\Delta_i + \delta)^2}$. Sending $\delta \downarrow 0$, multiplying by $\Delta_i$, and summing over all $i$ with $\Delta_i > 0$ gives
$$\liminf_{T \to \infty} \frac{R_T(\mu)}{\log T} \ge \sum_{i : \Delta_i > 0} \frac{2}{\Delta_i}. \tag{6.2}$$
Combining (6.1) and (6.2) completes the proof of Theorem 1. $\blacksquare$

---

## 7. Formal Verification Summary

The entire proof—from the canonical Gaussian reward-tape model and true-index class `ArmScore K T` through all analytic, martingale, minimax, Sub-UCB, and exact asymptotic optimality theorems—is formalized and machine-checked in standalone Lean 4.24.0 + Mathlib (`Solution.lean`, `9,521` lines, `587,807` bytes, SHA-256 `5c0a8a019fdd8867e505d4f3da66782d49f9008095a9a5cd0c55da58f5ea3980`) under `lean --trust=0 -M3600 -j2 -DwarningAsError=true`, with zero `sorry`, zero warnings, and exclusively the standard axioms `[propext, Classical.choice, Quot.sound]`. See [review/scope.md](review/scope.md) for the clause-by-clause audit and [review/literature.md](review/literature.md) for the prior-work comparison.
