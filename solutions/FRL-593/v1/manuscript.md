# Reverse-KL Deterioration Obstruction to Removing the $\log K$ Screening Factor Against an Adaptive Opponent

**No.** No universal constant $C \in \mathbb{R}$ and family of randomized adaptive rules taking only $(K, N, q, \varepsilon)$ can simultaneously guarantee validity across all persistent environments and high-probability success across all success-class environments under the screening conditions
$$N \ge C B\bigl(K M + 1/\varepsilon\bigr), \qquad \frac{\Delta}{\lambda} \ge C B\bigl(K_{\max} M + 1/\varepsilon\bigr),$$
where $B := q(1 - q)/\Delta^2$ and $M := \log(1/\varepsilon) + \log\log B$ (for any fixed logarithm base $b > 1$).

More strongly, we establish an unconditional, budget-independent deterioration lower bound: for **every** strategy count $K \ge 2$, practice budget $N \ge 1$, win-probability target $q \in (1/2, 1)$, error tolerance $\varepsilon \in (0, 1/16]$, margin $\Delta \in (0, (1 - q)/8]$, deterioration rate $\lambda > 0$, and partition $G$ of $\{1, \dots, K\}$, **every** randomized adaptive rule—even one given advance knowledge of $(\Delta, \lambda, G)$ and an arbitrarily large practice budget $N$—that satisfies both the validity and success guarantees must obey
$$\frac{\Delta}{\lambda} \;\ge\; 3 B \cdot \mathrm{kl}\!\left(1 - \varepsilon \,\Big\|\, \frac{\varepsilon}{K}\right) - \frac{243}{64} \;\ge\; 3 B\left((1 - \varepsilon)\ln\!\left(\frac{K}{\varepsilon}\right) - \ln 2\right) - 4 \;\ge\; \frac{45}{16}\, B \ln\!\left(\frac{K}{\varepsilon}\right) - 3 B \ln 2 - 4.$$
Holding any valid $(q, \varepsilon, \Delta)$ and any integer $K_{\max} \ge 1$ fixed and sending $K \to \infty$ (with an explicit partition of $\{1, \dots, K\}$ of exact maximum group size $K_{\max}$) makes the lower bound grow without bound as $\Omega(B \ln K)$ while the target deterioration threshold $C B(K_{\max} M + 1/\varepsilon)$ stays constant, refuting FRL-593 unconditionally.

All results in Sections 1–5 (Lemmas 1–5 and Theorems 1–2, including the general-base and exact-$K_{\max}$ obstruction) are completely formalized and machine-checked in standalone Lean 4.24.0 (`Solution.lean`, 6 certified targets, standard axioms only); see [the correspondence audit](review/scope.md). Section 6 records supplementary discussion (two-round game realization, a calculus-based Taylor constant sharpening from $3$ to $21/4$, and structural comparison with Screen-then-SPAR and stationary Good-Arm Identification).

---

## 1. Exact Problem Formulation

We follow the frozen specification of FRL-593 (Revision 1, Edition 2026.24), derived from Section 7 (p. 18), Definition 1.1, Sections 2.1–2.3 (pp. 2–3 and 7–9), and Theorems 4.1–4.2 (pp. 13–14) of Zhongyuan Lyu and Xiaocong Xu, *Sequential Selection against an Adaptive Opponent* (`arXiv:2611.30006v1`, November 23, 2026).

Fix integers $K \ge 2$ (number of strategies) and $N \ge 1$ (practice budget), a win-probability target $q \in (1/2, 1)$, and an error tolerance $\varepsilon \in (0, 1/16]$. Each strategy $j \in [K] := \{1, \dots, K\}$ is a fixed rule for playing one game. In practice game $n \in \{1, \dots, N\}$, the player selects a strategy $A_n \in [K]$ and observes a public record $O_n$ that includes $A_n$ and reveals the win-or-loss outcome $Y_n \in \{0, 1\}$. Given the player's history, private seed $U$, and next choice $j \in [K]$, the conditional distribution of $O_n$ is given by the environment's transition kernel evaluated at the public history $H_{n-1} = (O_1, \dots, O_{n-1})$ and choice $j$. The opponent may adapt using the public history, but receives neither access to the player's private seed nor any separate signal that practice has ended.

Let $V_n(j) \in [0, 1]$ denote the conditional next-game win probability under the environment's kernel at choice $j$ immediately after $n$ practice games. The player chooses a stopping time $\tau \le N$ and outputs either a recommended existing strategy $\hat{J} \in [K]$ or abstention ($\hat{J} = \bot$).

- **Persistent environments:** An environment is *persistent* if, under every procedure, almost surely, whenever games $t + 1$ through $t + k$ all play the same strategy $j \in [K]$,
  $$V_{t+r}(j) < q \;\implies\; V_{t+s}(j) \le q \qquad \text{for all integers } 0 \le r < s \le k.$$
- **Success class:** Given $\Delta \in (0, (1 - q)/8]$, $\lambda \ge 0$, and a partition $G$ of $[K]$ into nonempty disjoint groups, an environment belongs to the *success class* for $(\Delta, \lambda, G)$ if it is persistent, satisfies
  $$\exists\, j \in [K] \quad \text{such that} \quad V_0(j) \ge q + \Delta,$$
  and, under every procedure, almost surely, for every strategy $j \in [K]$ and every game $n + 1$, $V_n(j)$ decreases by at most $\lambda$ when $A_{n+1}$ lies in $j$'s group ($V_n(j) - V_{n+1}(j) \le \lambda$) and cannot decrease when $A_{n+1}$ lies outside $j$'s group ($V_{n+1}(j) \ge V_n(j)$).

Let $K_{\max} := \max_{g \in G} |g|$ be the largest group size of $G$, and define
$$B := \frac{q(1 - q)}{\Delta^2}, \qquad M_b := \log_b\!\left(\frac{1}{\varepsilon}\right) + \log_b\log_b B,$$
with $\Delta / \lambda := +\infty$ at $\lambda = 0$. Since $q \in (1/2, 1)$ and $\Delta \in (0, (1 - q)/8]$, we have the uniform bound
$$B = \frac{q(1 - q)}{\Delta^2} \ge \frac{64 q}{1 - q} > 64 > 1.$$
Hence $\log_b B > 0$ and $M_b \in \mathbb{R}$ is well-defined for **every** fixed logarithm base $b > 1$ (and strictly positive whenever $b \in (1, 64]$, including $b \in \{2, e, 10\}$). We write $M := M_e = \ln(1/\varepsilon) + \ln\ln B$ by default; Theorem 2 proves the disproof directly for every fixed base $b > 1$.

**Question (FRL-593).** Does there exist a universal constant $C \in \mathbb{R}$ and a family of adaptive rules indexed only by $(K, N, q, \varepsilon)$ satisfying both of the following guarantees?
1. **(Validity)** In every persistent environment (including environments where every strategy falls below $q$),
   $$\mathbb{P}\!\left(\hat{J} \in [K] \text{ and } V_\tau(\hat{J}) < q\right) \le \varepsilon.$$
2. **(Success)** For every $\Delta \in (0, (1 - q)/8]$, $\lambda \ge 0$, and partition $G$ of $[K]$ satisfying both
   $$N \ge C B\bigl(K M_b + 1/\varepsilon\bigr), \qquad \frac{\Delta}{\lambda} \ge C B\bigl(K_{\max} M_b + 1/\varepsilon\bigr),$$
   in every environment in the success class for $(\Delta, \lambda, G)$,
   $$\mathbb{P}\!\left(\hat{J} \in [K] \text{ and } V_\tau(\hat{J}) \ge q\right) \ge 1 - \varepsilon,$$
   where abstention ($\hat{J} = \bot$) counts as failure for success and performance is evaluated at the conditional win probability $V_\tau(\hat{J})$ immediately after the final practice game $\tau$.

---

## 2. Main Results

For $a, b \in [0, 1]$ with $(b = 0 \implies a = 0)$ and $(b = 1 \implies a = 1)$, let
$$\mathrm{kl}(a \,\|\, b) := a \ln\!\left(\frac{a}{b}\right) + (1 - a)\ln\!\left(\frac{1 - a}{1 - b}\right)$$
denote the binary Kullback–Leibler divergence (with $0 \ln 0 := 0$).

**Theorem 1 (Unconditional Deterioration Lower Bound).** *Fix any $K \ge 2$, $N \ge 1$, $q \in (1/2, 1)$, $\varepsilon \in (0, 1/16]$, $\Delta \in (0, (1 - q)/8]$, $\lambda > 0$, and any partition $G$ of $[K]$. Let $\pi$ be any randomized adaptive rule with stopping time $\tau \le N$ and recommendation $\hat{J} \in [K] \cup \{\bot\}$ (possibly depending on $\Delta, \lambda, G$ as well as $K, N, q, \varepsilon$) such that:*
1. *In every persistent environment, $\mathbb{P}(\hat{J} \in [K] \text{ and } V_\tau(\hat{J}) < q) \le \varepsilon$; and*
2. *In every environment in the success class for $(\Delta, \lambda, G)$, $\mathbb{P}(\hat{J} \in [K] \text{ and } V_\tau(\hat{J}) \ge q) \ge 1 - \varepsilon$.*

*Then necessarily*
$$\begin{aligned}
\frac{\Delta}{\lambda}
&\;\ge\; 3 B \cdot \mathrm{kl}\!\left(1 - \varepsilon \,\Big\|\, \frac{\varepsilon}{K}\right) - \frac{243}{64} \\
&\;\ge\; 3 B\left((1 - \varepsilon)\ln\!\left(\frac{K}{\varepsilon}\right) - \ln 2\right) - 4 \\
&\;\ge\; \frac{45}{16}\, B \ln\!\left(\frac{K}{\varepsilon}\right) - 3 B \ln 2 - 4.
\end{aligned}$$

**Theorem 2 (Negative Resolution of FRL-593).** *For every fixed logarithm base $b > 1$ in $M_b = \log_b(1/\varepsilon) + \log_b\log_b B$, there does **not** exist a universal constant $C \in \mathbb{R}$ and a family of adaptive rules indexed by $(K, N, q, \varepsilon)$ satisfying both guarantees of FRL-593. More precisely, for every $C \in \mathbb{R}$, every $b > 1$, every $q \in (1/2, 1)$, $\varepsilon \in (0, 1/16]$, $\Delta \in (0, (1 - q)/8]$, and every integer $K_{\max} \ge 1$, there exist explicit integers $K \ge \max(2, K_{\max})$ and $N \ge \max\bigl(1,\, \lceil C B(K M_b + 1/\varepsilon) \rceil\bigr)$, an explicit deterioration rate $\lambda > 0$ satisfying $\Delta / \lambda \ge C B(K_{\max} M_b + 1/\varepsilon)$, and an explicit partition $G$ of $[K]$ with largest group size equal to $K_{\max}$ for which **no** randomized adaptive rule satisfies both guarantees.*

*Concrete specialization:* At $q = 3/4$, $\varepsilon = 1/16$, $\Delta = 1/32$, $K_{\max} = 1$, and $b = e$, we have $B = 192$, $M = \ln 16 + \ln\ln 192 \approx 4.432243 > 0$, and the singleton partition $G = \{\{1\}, \dots, \{K\}\}$. Even for $C = 1$, where $B(K_{\max} M + 1/\varepsilon) \approx 3{,}922.99$, the exact bound of Theorem 1 exceeds this threshold for every $K \ge 116$, and the explicit witness of Theorem 2 rules out $C = 1$ at $K = 4{,}272$.

### Proof Overview

The proof requires no advanced probability theory: every analytic step rests solely on the single inequality $\ln x \le x - 1$ for $x > 0$, avoiding derivatives, the Mean Value Theorem, Radon–Nikodym densities, and limiting operations $\eta \to 0^+$.

1. **Counterexample family:** We fix an explicit margin $\eta := \min\bigl((q - 1/2)/2,\, \Delta/8,\, \lambda/2\bigr) > 0$ and baseline $p_0 := q - \eta \in (1/2, q)$. Under the null environment $\mathcal{E}_0$, every strategy has constant win probability $p_0 < q$. Under alternative $\mathcal{E}_i$ ($i \in [K]$), strategy $i$ begins at $q + \Delta$ and linearly decays by $\lambda$ per play of $i$ until hitting the floor $p_0$, while every $j \ne i$ remains at $p_0$.
2. **Reverse-KL pigeonhole:** Validity on $\mathcal{E}_0$ forces $\sum_{i=1}^K \mathbb{P}_0(\hat{J} = i) \le \varepsilon$, yielding $i^* \in [K]$ with $\mathbb{P}_0(\hat{J} = i^*) \le \varepsilon / K$. Success on $\mathcal{E}_{i^*}$ forces $\mathbb{P}_{i^*}(\hat{J} = i^*) \ge 1 - \varepsilon$. Evaluating $\mathrm{kl}$ in the **reverse** order $(\mathbb{P}_{i^*} \,\|\, \mathbb{P}_0)$ produces $\mathrm{kl}(1 - \varepsilon \,\|\, \varepsilon / K) = \Omega(\ln(K / \varepsilon))$, whereas the forward order $(\mathbb{P}_0 \,\|\, \mathbb{P}_{i^*})$ stays bounded by $\ln(1 / \varepsilon)$.
3. **Budget-independent trajectory KL ceiling:** Padding post-stopping outcomes with independent $\mathrm{Bern}(p_0)$ draws leaves the law of $(\tau, H_\tau, \hat{J})$ unchanged and keeps all path probabilities strictly positive on $\{0, 1\}^N$. Along any path $y \in \{0, 1\}^N$, only plays of $i^*$ before stopping contribute nonzero step-wise KL divergence, and their prior play counts are strictly increasing distinct integers $k \in \{0, 1, \dots, N\}$. Bounding each term by $\chi^2$ divergence and summing via an exact cubic ramp telescoping inequality caps the full-run KL divergence at $\frac{1}{B}\bigl(\frac{\Delta}{3\lambda} + \frac{81}{64}\bigr)$ deterministically per seed, and a variational integral Jensen inequality transfers the bound across arbitrary private seed probability spaces.

---

## 3. Formal Probabilistic Model of an Adaptive Rule

To construct counterexamples with public record space $\mathcal{O} := [K] \times \{0, 1\}$, write each public record as $O_t = (A_t, Y_t)$ where $A_t \in [K]$ is the played strategy and $Y_t \in \{0, 1\}$ is the win/loss outcome. Let $\mathcal{H}_n := \mathcal{O}^n$ be the finite set of length-$n$ public histories (with $\mathcal{H}_0 := \{\emptyset\}$). An environment kernel specifies win probabilities $V_n(h_n, j) \in [0, 1]$ for every $n \ge 0$, $h_n \in \mathcal{H}_n$, and $j \in [K]$, depending solely on the public history $h_n$ and next strategy $j$ (never on the player's private seed or stopping time).

An adaptive rule $\pi$ for budget $N \ge 1$ carries an arbitrary private-seed probability space $(\Omega_U, \mathcal{G}_U, \nu)$ independent of the environment together with measurable maps (for each $n \in \{0, \dots, N\}$ and each $h_n \in \mathcal{H}_n$):
- stopping indicators $s_n(\cdot, h_n) : \Omega_U \to \{0, 1\}$ with $s_N \equiv 1$;
- strategy selectors $\alpha_{n+1}(\cdot, h_n) : \Omega_U \to [K]$ for $n < N$;
- recommendation maps $\rho_n(\cdot, h_n) : \Omega_U \to [K] \cup \{\bot\}$.

Because $\mathcal{O} = [K] \times \{0, 1\}$, horizon $N$, and all decision spaces $\{0, 1\}$, $[K]$, and $[K] \cup \{\bot\}$ are finite, any step-by-step privately randomized (behavioral) rule on the finite history tree $\bigsqcup_{n=0}^N \mathcal{H}_n$ is realized identically by a deterministic measurable rule of $(U, h_n)$ upon appending finitely many independent $\mathrm{Unif}[0, 1]$ coordinates to $U$.

For each fixed seed $u \in \Omega_U$ and outcome vector $y = (y_1, \dots, y_N) \in \{0, 1\}^N$, let $y_{<t} := (y_1, \dots, y_{t-1})$ and $y_{\le t} := (y_1, \dots, y_t)$, set $h_0(u, \emptyset) := \emptyset$, and define recursively for $t = 1, \dots, N$:
- $A_t(u, y_{<t}) := \alpha_t\bigl(u, h_{t-1}(u, y_{<t})\bigr)$ and $h_t(u, y_{\le t}) := \bigl(h_{t-1}(u, y_{<t}),\, (A_t(u, y_{<t}), y_t)\bigr) \in \mathcal{H}_t$;
- the prefix-determined continuation indicator
  $$c_t(u, y_{<t}) := \prod_{m=0}^{t-1} \Bigl(1 - s_m\bigl(u, h_m(u, y_{\le m})\bigr)\Bigr) \in \{0, 1\},$$
  so that $c_t(u, y_{<t}) = 1 \iff t \le \tau(u, y)$, where $\tau(u, y) := \sum_{t=1}^N c_t(u, y_{<t}) = \min\{n \in \{0, \dots, N\} : s_n(u, h_n(u, y_{\le n})) = 1\} \le N$;
- the stopped history $h_{\tau(u, y)}(u, y_{\le \tau(u, y)})$ and recommendation $\hat{J}(u, y) := \rho_{\tau(u, y)}\bigl(u, h_{\tau(u, y)}(u, y_{\le \tau(u, y)})\bigr) \in [K] \cup \{\bot\}$.

Given an environment $E$ with win probabilities $V_n$, write $\beta(y_t; p) := p^{y_t}(1 - p)^{1 - y_t}$ and define the path weight
$$W_E^u(y) := \prod_{t=1}^{N} \beta\Bigl(y_t;\, V_{t-1}\bigl(h_{t-1}(u, y_{<t}),\, A_t(u, y_{<t})\bigr)\Bigr).$$
By backward induction on $N$, $\sum_{y \in \{0, 1\}^N} W_E^u(y) = 1$, and any event depending solely on $(y_1, \dots, y_{\tau(u, y)})$—including $\{\hat{J} = i\}$, $\{\hat{J} \in [K] \text{ and } V_\tau(\hat{J}) < q\}$, and $\{\hat{J} \in [K] \text{ and } V_\tau(\hat{J}) \ge q\}$—has the same conditional probability under $W_E^u$ as under any post-stopping continuation kernel agreeing with $E$ whenever $c_t(u, y_{<t}) = 1$. Integrating over $u \sim \nu$ yields the joint probabilities $\mathbb{P}_E(\cdot)$.

---

## 4. Elementary Analytic Lemmas

Define $\phi : [0, \infty) \times [0, \infty) \to \mathbb{R}$ by $\phi(a, b) := a \ln(a / b)$ for $a > 0, b > 0$ and $\phi(a, b) := 0$ whenever $a = 0$ or $b = 0$. (We only evaluate $\phi(a, b)$ when $b = 0 \implies a = 0$.) Then $\mathrm{kl}(a \,\|\, b) = \phi(a, b) + \phi(1 - a, 1 - b)$.

### Lemma 1 (Core KL Inequalities from $\ln x \le x - 1$)

All six properties below hold using only $\ln x \le x - 1$ for $x > 0$ and algebra:

1. **(Variational / log-sum bound)** For all $a, b \ge 0$ with $(b = 0 \implies a = 0)$ and all $\bar{a}, \bar{b} > 0$,
   $$a \ln\!\left(\frac{\bar{a}}{\bar{b}}\right) - \frac{\bar{a}}{\bar{b}}\, b + a \;\le\; \phi(a, b).$$
2. **(Nonnegativity and identity)** For all $a \in [0, 1]$ and $b \in (0, 1)$, $\mathrm{kl}(a \,\|\, b) \ge 0$ and $\mathrm{kl}(b \,\|\, b) = 0$.
3. **(Uniform lower bound on $\phi$)** For all $a, b \in [0, 1]$ with $(b = 0 \implies a = 0)$, $\phi(a, b) \ge -1$.
4. **(Elementary $\chi^2$ upper bound)** For all $a \in [0, 1]$ and $b \in (0, 1)$,
   $$\mathrm{kl}(a \,\|\, b) \;\le\; \frac{(a - b)^2}{b(1 - b)}.$$
   Moreover, whenever $1/2 < b < q < 1$, we have $b(1 - b) > q(1 - q)$ and hence
   $$\mathrm{kl}(a \,\|\, b) \;\le\; \frac{(a - b)^2}{q(1 - q)}.$$
5. **(Upper-left monotonicity)** Whenever $0 < r' \le r \le p \le p' \le 1$ with $p < 1$,
   $$\mathrm{kl}(p \,\|\, r) \;\le\; \mathrm{kl}(p' \,\|\, r').$$
6. **(Explicit lower bound)** For every $\varepsilon \in (0, 1/16]$ and every integer $K \ge 2$,
   $$\mathrm{kl}\!\left(1 - \varepsilon \,\Big\|\, \frac{\varepsilon}{K}\right) \;\ge\; (1 - \varepsilon)\ln\!\left(\frac{K}{\varepsilon}\right) - \ln 2 \;\ge\; \frac{15}{16}\ln\!\left(\frac{K}{\varepsilon}\right) - \ln 2.$$

*Proof.*
**(1)** If $a = 0$, the left-hand side is $-(\bar{a}/\bar{b})b \le 0 = \phi(0, b)$. If $a > 0$, then $b > 0$ by hypothesis, so $x := \frac{\bar{a}b}{\bar{b}a} > 0$. Applying $\ln x \le x - 1$ gives
$$\ln\!\left(\frac{\bar{a}}{\bar{b}}\right) - \ln\!\left(\frac{a}{b}\right) = \ln\!\left(\frac{\bar{a}b}{\bar{b}a}\right) \le \frac{\bar{a}b}{\bar{b}a} - 1.$$
Multiplying by $a > 0$ and rearranging gives the claim.

**(2)** Apply (1) with $\bar{a} = \bar{b} = 1$ to $(a, b)$ and to $(1 - a, 1 - b)$ to obtain $\phi(a, b) \ge a - b$ and $\phi(1 - a, 1 - b) \ge b - a$; adding yields $\mathrm{kl}(a \,\|\, b) \ge 0$. Directly, $\mathrm{kl}(b \,\|\, b) = b \ln 1 + (1 - b)\ln 1 = 0$.

**(3)** If $a = 0$, then $\phi(0, b) = 0 \ge -1$. If $a \in (0, 1]$, then $b \in (0, 1]$, so $\ln b \le 0$ and $-a \ln b \ge 0$. Applying $\ln(1/a) \le 1/a - 1$ gives $-a \ln a \le 1 - a \le 1$, hence $\phi(a, b) = a\ln a - a\ln b \ge -1$.

**(4)** Since $\phi(a, b) \le a(a/b - 1)$ (trivially at $a = 0$, and via $\ln(a/b) \le a/b - 1$ for $a > 0$) and similarly $\phi(1 - a, 1 - b) \le (1 - a)((1 - a)/(1 - b) - 1)$, adding gives
$$\mathrm{kl}(a \,\|\, b) \le a\left(\frac{a}{b} - 1\right) + (1 - a)\left(\frac{1 - a}{1 - b} - 1\right) = \frac{(a - b)^2}{b(1 - b)}.$$
When $1/2 < b < q < 1$, we have $b(1 - b) - q(1 - q) = (q - b)(q + b - 1) > 0$, giving $\mathrm{kl}(a \,\|\, b) \le (a - b)^2 / (q(1 - q))$.

**(5)** We verify $\mathrm{kl}(p \,\|\, r) \le \mathrm{kl}(p \,\|\, r') \le \mathrm{kl}(p' \,\|\, r')$:
- *First inequality:* Using $-\ln x \ge 1 - x$ at $x = r'/r > 0$ and $x = (1 - r')/(1 - r) > 0$,
  $$\mathrm{kl}(p \,\|\, r') - \mathrm{kl}(p \,\|\, r) = p\ln\!\left(\frac{r}{r'}\right) + (1 - p)\ln\!\left(\frac{1 - r}{1 - r'}\right) \ge p\frac{r - r'}{r} - (1 - p)\frac{r - r'}{1 - r} = \frac{(r - r')(p - r)}{r(1 - r)} \ge 0.$$
- *Second inequality:* Direct logarithmic expansion (both when $p' < 1$ and when $p' = 1$) yields the Bregman identity
  $$\mathrm{kl}(p' \,\|\, r') - \mathrm{kl}(p \,\|\, r') = \mathrm{kl}(p' \,\|\, p) + (p' - p)\ln\!\left(\frac{p(1 - r')}{r'(1 - p)}\right).$$
  By (2), $\mathrm{kl}(p' \,\|\, p) \ge 0$; also $p' - p \ge 0$ and $p(1 - r') - r'(1 - p) = p - r' \ge 0$, so the logarithm is nonnegative.

**(6)** Set $a = 1 - \varepsilon \in (0, 1)$ and $b = \varepsilon / K \in (0, 1/32]$. Expanding gives
$$\mathrm{kl}(a \,\|\, b) = a\ln\!\left(\frac{1}{b}\right) + \bigl(a\ln a + (1 - a)\ln(1 - a)\bigr) - (1 - a)\ln(1 - b).$$
Here $-(1 - a)\ln(1 - b) > 0$ since $1 - b \in (0, 1)$, and by (2) at $(a, 1/2)$,
$$0 \le \mathrm{kl}(a \,\|\, 1/2) = a\ln a + (1 - a)\ln(1 - a) + \ln 2 \implies a\ln a + (1 - a)\ln(1 - a) \ge -\ln 2.$$
Hence $\mathrm{kl}(1 - \varepsilon \,\|\, \varepsilon / K) \ge (1 - \varepsilon)\ln(K / \varepsilon) - \ln 2$. Finally, $K / \varepsilon \ge 32 > 1$ and $1 - \varepsilon \ge 15/16$ give $(1 - \varepsilon)\ln(K / \varepsilon) \ge \frac{15}{16}\ln(K / \varepsilon)$. $\square$

---

### Lemma 2 (Finite Binary DPI and Integral Jensen Inequality for $\mathrm{kl}$)

1. **(Finite Binary DPI)** Let $\mathcal{X}$ be a finite set, let $P, Q : \mathcal{X} \to (0, 1]$ satisfy $\sum_{x \in \mathcal{X}} P(x) = \sum_{x \in \mathcal{X}} Q(x) = 1$, and let $E \subseteq \mathcal{X}$. Then
   $$\mathrm{kl}\!\left(\sum_{x \in E} P(x) \,\Big\|\, \sum_{x \in E} Q(x)\right) \;\le\; \mathrm{KL}(P \,\|\, Q) := \sum_{x \in \mathcal{X}} P(x) \ln\!\left(\frac{P(x)}{Q(x)}\right).$$
2. **(Variational Integral Jensen)** Let $(\Omega_U, \mathcal{G}_U, \nu)$ be a probability space, and let $a, b : \Omega_U \to [0, 1]$ be measurable functions satisfying $(b(u) = 0 \implies a(u) = 0)$ and $(b(u) = 1 \implies a(u) = 1)$ for all $u \in \Omega_U$. Assume there exists $R \in \mathbb{R}$ such that $\mathrm{kl}(a(u) \,\|\, b(u)) \le R$ for all $u \in \Omega_U$. Let $\bar{a} := \int_{\Omega_U} a\,d\nu$ and $\bar{b} := \int_{\Omega_U} b\,d\nu$. If $\bar{a} > 0$ and $\bar{b} \in (0, 1)$, then
   $$\mathrm{kl}(\bar{a} \,\|\, \bar{b}) \;\le\; \int_{\Omega_U} \mathrm{kl}\bigl(a(u) \,\big\|\, b(u)\bigr)\,d\nu(u) \;\le\; R.$$

*Proof.*
**(1)** Summing Lemma 1(1) at $\bar{a} = \bar{b} = 1$ over $\mathcal{X}$ gives $\mathrm{KL}(P \,\|\, Q) \ge \sum P(x) - \sum Q(x) = 0$, which settles $E = \emptyset$ ($\mathrm{kl}(0 \,\|\, 0) = 0$) and $E = \mathcal{X}$ ($\mathrm{kl}(1 \,\|\, 1) = 0$). Otherwise $a := \sum_{x \in E} P(x) \in (0, 1)$ and $b := \sum_{x \in E} Q(x) \in (0, 1)$ because $P, Q > 0$ everywhere. Summing Lemma 1(1) over $x \in E$ with $(\bar{a}, \bar{b}) = (a, b)$ gives $\phi(a, b) \le \sum_{x \in E} P(x)\ln(P(x)/Q(x))$, and summing over $x \in \mathcal{X} \setminus E$ with $(\bar{a}, \bar{b}) = (1 - a, 1 - b)$ gives $\phi(1 - a, 1 - b) \le \sum_{x \notin E} P(x)\ln(P(x)/Q(x))$. Adding finishes (1).

**(2)** By Lemma 1(3), both $\phi(a(u), b(u))$ and $\phi(1 - a(u), 1 - b(u))$ are bounded below by $-1$; since their sum is at most $R$, both measurable functions lie in $[-1, R + 1]$ and are $\nu$-integrable on the probability space $(\Omega_U, \mathcal{G}_U, \nu)$. Integrating Lemma 1(1) pointwise at $(\bar{a}, \bar{b})$ yields $\phi(\bar{a}, \bar{b}) \le \int \phi(a(u), b(u))\,d\nu(u)$. For the complementary term: if $\bar{a} < 1$, integrating Lemma 1(1) at $(1 - \bar{a}, 1 - \bar{b})$ yields $\phi(1 - \bar{a}, 1 - \bar{b}) \le \int \phi(1 - a(u), 1 - b(u))\,d\nu(u)$; if $\bar{a} = 1$, then $1 - a(u) \ge 0$ has integral $0$, hence vanishes $\nu$-a.e., giving $\phi(0, 1 - \bar{b}) = 0 = \int \phi(1 - a(u), 1 - b(u))\,d\nu(u)$. Adding both bounds and integrating $\mathrm{kl}(a(u) \,\|\, b(u)) \le R$ yields (2). $\square$

---

### Lemma 3 (Algebraic Telescoping Sum-of-Squares Bound)

1. For every $a \in \mathbb{R}$ and every $\lambda > 0$,
   $$3\lambda \max(0, a)^2 \;\le\; \max\!\left(0, a + \frac{\lambda}{2}\right)^3 - \max\!\left(0, a - \frac{\lambda}{2}\right)^3.$$
2. Consequently, for every $\Delta > 0$, $\lambda > 0$, $\eta \le \min(\Delta / 8, \lambda / 2)$, and every integer $L \ge 0$,
   $$\sum_{k=0}^{L} \max(0, \Delta - k\lambda + \eta)^2 \;\le\; \left(\frac{\Delta}{3\lambda} + \frac{81}{64}\right)\Delta^2.$$

*Proof.*
**(1)** If $a \le 0$, the left-hand side is $0$ and the right-hand side is nonnegative by monotonicity of $x \mapsto \max(0, x)^3$. If $0 < a \le \lambda / 2$, then
$$\left(a + \frac{\lambda}{2}\right)^3 - 3\lambda a^2 = \left(a - \frac{\lambda}{2}\right)^3 + \frac{\lambda^3}{4} > -\frac{\lambda^3}{8} + \frac{\lambda^3}{4} = \frac{\lambda^3}{8} > 0.$$
If $a > \lambda / 2$, then $(a + \lambda/2)^3 - (a - \lambda/2)^3 - 3\lambda a^2 = \lambda^3 / 4 > 0$.

**(2)** For $k = 0$, $\eta \le \Delta / 8$ yields $\max(0, \Delta + \eta)^2 \le \left(\frac{9}{8}\Delta\right)^2 = \frac{81}{64}\Delta^2$. For each $k \in \{1, \dots, L\}$, $\eta \le \lambda / 2$ implies $\Delta - k\lambda + \eta \le a_k := \Delta - (k - 1/2)\lambda$. Applying (1) to $a_k$ gives
$$3\lambda \max(0, \Delta - k\lambda + \eta)^2 \le 3\lambda \max(0, a_k)^2 \le \max\bigl(0, \Delta - (k - 1)\lambda\bigr)^3 - \max(0, \Delta - k\lambda)^3.$$
Summing over $k = 1, \dots, L$ telescopes to $\max(0, \Delta)^3 - \max(0, \Delta - L\lambda)^3 \le \Delta^3$. Dividing by $3\lambda > 0$ and adding the $k = 0$ bound proves (2). $\square$

---

## 5. Counterexample Family and Proofs of Theorems 1 and 2

### 5.1 Construction of $\mathcal{E}_0, \mathcal{E}_1, \dots, \mathcal{E}_K$

Fix $K \ge 2$, $q \in (1/2, 1)$, $\Delta \in (0, (1 - q)/8]$, $\lambda > 0$, and any partition $G$ of $[K]$. Define
$$\eta := \min\!\left(\frac{q - 1/2}{2},\; \frac{\Delta}{8},\; \frac{\lambda}{2}\right) > 0, \qquad p_0 := q - \eta.$$
Then $p_0 \ge (q + 1/2)/2 > 1/2$, $p_0 < q$, and $q + \Delta \le (7q + 1)/8 < 1$, so $[p_0, q + \Delta] \subset (1/2, 1)$. For any history $h_n = ((a_1, y_1), \dots, (a_n, y_n)) \in \mathcal{H}_n$, let $N_n(i) := \sum_{t=1}^n \mathbf{1}\{a_t = i\}$ be the prior play count of strategy $i$. Define $K + 1$ environments on $\mathcal{O} = [K] \times \{0, 1\}$:
- **Null environment $\mathcal{E}_0$:** $V_n^{(0)}(h_n, j) := p_0$ for all $n, h_n, j$.
- **Single-good-strategy environment $\mathcal{E}_i$ ($i \in [K]$):**
  $$V_n^{(i)}(h_n, j) := \begin{cases} \max\bigl(p_0,\; q + \Delta - \lambda N_n(i)\bigr) & \text{if } j = i, \\ p_0 & \text{if } j \ne i. \end{cases}$$

### Lemma 4 (Class Membership and Exact-$K_{\max}$ Partition)

1. For every $i \in \{0, 1, \dots, K\}$, $n \ge 0$, $h_n \in \mathcal{H}_n$, and $j \in [K]$, $V_n^{(i)}(h_n, j) \in [p_0, q + \Delta] \subset (1/2, 1)$.
2. $\mathcal{E}_0$ is deterministically persistent on every trajectory.
3. For every partition $G$ of $[K]$ and every $i \in [K]$, $\mathcal{E}_i$ is deterministically persistent and belongs to the success class for $(\Delta, \lambda, G)$.
4. For every integer $1 \le K_{\max} \le K$, the explicit partition
   $$G_{K, K_{\max}} := \bigl\{\{1, \dots, K_{\max}\}\bigr\} \cup \bigl\{\{j\} : K_{\max} < j \le K\bigr\}$$
   is a valid partition of $[K]$ with largest group size **equal to** $K_{\max}$.

*Proof.*
**(1)** Immediate from $p_0 < q < q + \Delta < 1$ and $\lambda N_n(i) \ge 0$.
**(2)** Under $\mathcal{E}_0$, $V_n^{(0)}(j) = p_0 < q$ everywhere.
**(3)** Fix $i \in [K]$ and a partition $G$. Since $N_n(i)$ is non-decreasing along every history, $V_n^{(i)}(j)$ is non-increasing in $n$ for all $j$, yielding deterministic persistence. At $n = 0$, $N_0(i) = 0$, so $V_0^{(i)}(i) = \max(p_0, q + \Delta) = q + \Delta$. On any single step $(n, h_n) \mapsto (n + 1, (h_n, (a, y)))$, $V_n^{(i)}(j)$ is unchanged unless $j = a = i$ (which necessarily lies in $i$'s group in $G$), in which case $0 \le \max(p_0, x) - \max(p_0, x - \lambda) \le \lambda$ bounds the decrease by $\lambda$.
**(4)** For $1 \le K_{\max} \le K$, $\{1, \dots, K_{\max}\}$ has cardinality $K_{\max} \ge 1$ and each $\{j\}$ ($K_{\max} < j \le K$) has cardinality $1 \le K_{\max}$; they are pairwise disjoint and cover $[K]$, so $\max_{g \in G_{K, K_{\max}}} |g| = K_{\max}$. $\square$

---

### Lemma 5 (Budget-Independent Adaptive KL Upper Bound)

Let $\pi$ be any randomized adaptive rule with budget $N \ge 1$ and seed law $\nu$ on $(\Omega_U, \mathcal{G}_U)$. Let $\mathbb{P}_0$ and $\mathbb{P}_i$ ($i \in [K]$) denote the laws induced by $\pi$ in $\mathcal{E}_0$ and $\mathcal{E}_i$. For every $i \in [K]$:
1. If $\mathbb{P}_0(\hat{J} = i) = 0$, then $\mathbb{P}_i(\hat{J} = i) = 0$.
2. If $\mathbb{P}_i(\hat{J} = i) > 0$ and $\mathbb{P}_0(\hat{J} = i) \in (0, 1)$, then
   $$\mathrm{kl}\bigl(\mathbb{P}_i(\hat{J} = i) \,\big\|\, \mathbb{P}_0(\hat{J} = i)\bigr) \;\le\; \frac{1}{B}\left(\frac{\Delta}{3\lambda} + \frac{81}{64}\right).$$

*Proof.*
Fix $i \in [K]$ and a private seed $u \in \Omega_U$. On $\mathcal{X} := \{0, 1\}^N$, define the padded predictable Bernoulli kernel under $\mathcal{E}_i$ by
$$q_t^{(i)}(u, y_{<t}) := \begin{cases} V_{t-1}^{(i)}\bigl(h_{t-1}(u, y_{<t}),\, A_t(u, y_{<t})\bigr) & \text{if } c_t(u, y_{<t}) = 1, \\ p_0 & \text{if } c_t(u, y_{<t}) = 0, \end{cases}$$
and define the padded path distribution $P_i^u(y) := \prod_{t=1}^N \beta\bigl(y_t; q_t^{(i)}(u, y_{<t})\bigr)$ alongside the null path distribution $P_0^u(y) := \prod_{t=1}^N \beta(y_t; p_0)$. Because $q_t^{(i)}, p_0 \in [p_0, q + \Delta] \subset (1/2, 1)$, both $P_i^u(y) > 0$ and $P_0^u(y) > 0$ for all $y \in \mathcal{X}$, and $\sum_{y \in \mathcal{X}} P_i^u(y) = \sum_{y \in \mathcal{X}} P_0^u(y) = 1$.

Because the indicator $\mathbf{1}\{\hat{J}(u, y) = i\}$ depends only on the stopped prefix $(y_1, \dots, y_{\tau(u, y)})$, induction on $N$ shows that the conditional recommendation probability $a_i(u) := \sum_{y \in \mathcal{X}} W_{\mathcal{E}_i}^u(y)\,\mathbf{1}\{\hat{J}(u, y) = i\}$ equals $\sum_{y \in \mathcal{X}} P_i^u(y)\,\mathbf{1}\{\hat{J}(u, y) = i\}$, while $b_i(u) := \sum_{y \in \mathcal{X}} P_0^u(y)\,\mathbf{1}\{\hat{J}(u, y) = i\}$. Both $a_i, b_i : \Omega_U \to [0, 1]$ are measurable (as finite sums of products of discrete-valued measurable compositions), with $\mathbb{P}_i(\hat{J} = i) = \int a_i\,d\nu$ and $\mathbb{P}_0(\hat{J} = i) = \int b_i\,d\nu$. Since $P_i^u, P_0^u > 0$ everywhere on $\mathcal{X}$, $b_i(u) = 0 \iff \{y : \hat{J}(u, y) = i\} = \emptyset \iff a_i(u) = 0$ and symmetrically $b_i(u) = 1 \iff a_i(u) = 1$.

**(1)** If $\int b_i\,d\nu = 0$, then $b_i(u) = 0$ for $\nu$-a.e. $u$, hence $a_i(u) = 0$ for $\nu$-a.e. $u$, so $\mathbb{P}_i(\hat{J} = i) = \int a_i\,d\nu = 0$.

**(2)** Peeling induction on $N$ establishes the exact finite KL chain rule on $\mathcal{X} = \{0, 1\}^N$:
$$\mathrm{KL}(P_i^u \,\|\, P_0^u) = \sum_{y \in \mathcal{X}} P_i^u(y) \sum_{t=1}^{N} \mathrm{kl}\bigl(q_t^{(i)}(u, y_{<t}) \,\big\|\, p_0\bigr).$$
Fix any $y \in \mathcal{X}$, and let $S(y) := \{t \in \{1, \dots, N\} : c_t(u, y_{<t}) = 1 \text{ and } A_t(u, y_{<t}) = i\}$. For every $t \notin S(y)$, $q_t^{(i)}(u, y_{<t}) = p_0$, so $\mathrm{kl}(q_t^{(i)}(u, y_{<t}) \,\|\, p_0) = 0$. On $S(y)$, the map $t \mapsto k_t := N_{t-1}(i)$ is **strictly increasing** (hence injective) into $\{0, 1, \dots, N\}$. Using $\mathrm{kl}(\cdot \,\|\, p_0) \ge 0$, Lemma 1(4) (since $1/2 < p_0 < q < 1$), and Lemma 3(2) (since $\eta \le \min(\Delta/8, \lambda/2)$):
$$\begin{aligned}
\sum_{t=1}^{N} \mathrm{kl}\bigl(q_t^{(i)}(u, y_{<t}) \,\big\|\, p_0\bigr)
&= \sum_{t \in S(y)} \mathrm{kl}\bigl(\max(p_0,\, q + \Delta - k_t \lambda) \,\big\|\, p_0\bigr) \\
&\le \sum_{k=0}^{N} \mathrm{kl}\bigl(\max(p_0,\, q + \Delta - k\lambda) \,\big\|\, p_0\bigr) \\
&\le \frac{1}{q(1 - q)} \sum_{k=0}^{N} \max(0,\, \Delta - k\lambda + \eta)^2 \\
&\le \frac{\Delta^2}{q(1 - q)}\left(\frac{\Delta}{3\lambda} + \frac{81}{64}\right)
= \frac{1}{B}\left(\frac{\Delta}{3\lambda} + \frac{81}{64}\right) =: R.
\end{aligned}$$
Averaging over $y \sim P_i^u$ gives $\mathrm{KL}(P_i^u \,\|\, P_0^u) \le R$. Applying Lemma 2(1) to $E = \{y \in \mathcal{X} : \hat{J}(u, y) = i\}$ yields $\mathrm{kl}(a_i(u) \,\|\, b_i(u)) \le R$ for every $u \in \Omega_U$. Finally, Lemma 2(2) gives $\mathrm{kl}(\mathbb{P}_i(\hat{J} = i) \,\|\, \mathbb{P}_0(\hat{J} = i)) \le R$. $\square$

---

### 5.2 Proof of Theorem 1

Let $\pi$ satisfy hypotheses (1) and (2) of Theorem 1, and construct $\mathcal{E}_0, \mathcal{E}_1, \dots, \mathcal{E}_K$ as in Section 5.1.

1. **Pigeonhole under $\mathcal{E}_0$:** By Lemma 4(2), $\mathcal{E}_0$ is persistent. Since $V_n^{(0)}(j) = p_0 < q$ everywhere, $\{\hat{J} \in [K] \text{ and } V_\tau^{(0)}(\hat{J}) < q\} = \{\hat{J} \in [K]\}$. Validity gives $\sum_{i=1}^K \mathbb{P}_0(\hat{J} = i) \le \varepsilon$, so there exists $i^* \in [K]$ with
   $$\mathbb{P}_0(\hat{J} = i^*) \le \frac{\varepsilon}{K}.$$
2. **Success under $\mathcal{E}_{i^*}$:** By Lemma 4(3), $\mathcal{E}_{i^*}$ belongs to the success class for $(\Delta, \lambda, G)$. Since $V_n^{(i^*)}(j) = p_0 < q$ for all $j \ne i^*$, $\{\hat{J} \in [K] \text{ and } V_\tau^{(i^*)}(\hat{J}) \ge q\} \subseteq \{\hat{J} = i^*\}$, so hypothesis (2) yields
   $$\mathbb{P}_{i^*}(\hat{J} = i^*) \ge 1 - \varepsilon.$$
3. **Reverse-KL comparison:** Since $\varepsilon \le 1/16$ and $K \ge 2$, $\mathbb{P}_{i^*}(\hat{J} = i^*) \ge 15/16 > 0$. By Lemma 5(1), $\mathbb{P}_0(\hat{J} = i^*) > 0$. Thus
   $$0 < \mathbb{P}_0(\hat{J} = i^*) \le \frac{\varepsilon}{K} \le \frac{1}{32} < \frac{15}{16} \le 1 - \varepsilon \le \mathbb{P}_{i^*}(\hat{J} = i^*) \le 1.$$
   Applying Lemma 1(5) (monotonicity, with $1 - \varepsilon < 1$) and Lemma 5(2) yields
   $$\mathrm{kl}\!\left(1 - \varepsilon \,\Big\|\, \frac{\varepsilon}{K}\right) \le \mathrm{kl}\bigl(\mathbb{P}_{i^*}(\hat{J} = i^*) \,\big\|\, \mathbb{P}_0(\hat{J} = i^*)\bigr) \le \frac{1}{B}\left(\frac{\Delta}{3\lambda} + \frac{81}{64}\right).$$
   Multiplying both sides by $3B > 0$ gives
   $$\frac{\Delta}{\lambda} \ge 3 B \cdot \mathrm{kl}\!\left(1 - \varepsilon \,\Big\|\, \frac{\varepsilon}{K}\right) - \frac{243}{64}.$$
   Applying Lemma 1(6) together with $\frac{243}{64} < 4$ yields the remaining two inequalities of Theorem 1. $\square$

---

### 5.3 Proof of Theorem 2

Fix any candidate constant $C \in \mathbb{R}$, any logarithm base $b > 1$, any valid $q \in (1/2, 1)$, $\varepsilon \in (0, 1/16]$, $\Delta \in (0, (1 - q)/8]$, and any integer $K_{\max} \ge 1$. Write $B := q(1 - q)/\Delta^2 > 64$ and $M_b := \log_b(1/\varepsilon) + \log_b\log_b B \in \mathbb{R}$ (well-defined because $\log_b B > 0$). Define the sign-safe parameters (which work identically regardless of the signs of $C$, $M_b$, $K_{\max} M_b + 1/\varepsilon$, or $K M_b + 1/\varepsilon$):
- $D := \max\bigl(1,\, C(K_{\max} M_b + 1/\varepsilon)\bigr) \ge 1$;
- $\lambda := \Delta / (D B) > 0$;
- $K := \max\!\left(2,\; K_{\max},\; \left\lceil \exp\!\left(\dfrac{16}{45}\bigl(D + 3\ln 2 + 1\bigr)\right)\right\rceil\right) \in \mathbb{Z}_{\ge 2}$;
- $G := G_{K, K_{\max}} = \bigl\{\{1, \dots, K_{\max}\}\bigr\} \cup \bigl\{\{j\} : K_{\max} < j \le K\bigr\}$;
- $N := \max\!\Bigl(1,\; \bigl\lceil C B(K M_b + 1/\varepsilon) \bigr\rceil\Bigr) \in \mathbb{Z}_{\ge 1}$.

By Lemma 4(4), $G$ is a partition of $[K]$ with largest group size equal to $K_{\max}$. Moreover, $N \ge C B(K M_b + 1/\varepsilon)$ and $\Delta / \lambda = D B \ge C B(K_{\max} M_b + 1/\varepsilon)$.

Suppose for contradiction that some adaptive rule $\pi$ for $(K, N, q, \varepsilon)$ satisfies both validity on all persistent environments and success on all environments in the success class for $(\Delta, \lambda, G)$. Applying Theorem 1 gives
$$D B = \frac{\Delta}{\lambda} \ge \frac{45}{16}\, B \ln\!\left(\frac{K}{\varepsilon}\right) - 3 B \ln 2 - 4.$$
Since $\varepsilon \le 1/16 < 1$ we have $\ln(K/\varepsilon) > \ln K \ge \frac{16}{45}(D + 3\ln 2 + 1)$, and since $B > 64$ we have $4 < B / 16$. Dividing by $B > 0$ yields
$$D > (D + 3\ln 2 + 1) - 3\ln 2 - \frac{1}{16} = D + \frac{15}{16},$$
a contradiction. Specializing to $(q, \varepsilon, \Delta, K_{\max}) = (3/4, 1/16, 1/32, 1)$ refutes the existence of any universal constant $C \in \mathbb{R}$ and rule family satisfying FRL-593 for any fixed base $b > 1$ (and in particular for natural logarithms $b = e$). $\square$

---

## 6. Discussion and Supplementary Remarks

1. **Concrete two-round game realization:** Every counterexample environment $\mathcal{E}_0, \mathcal{E}_1, \dots, \mathcal{E}_K$ is realized by a literal two-round win-loss game (matching the two-round format of Theorem 4.2 in Lyu & Xu). In each game $n$: (i) strategy $j \in [K]$ is the fixed one-game rule outputting move $A_n = j$; (ii) the opponent observes $A_n$ and responds with $B_n \in \{0, 1\}$ drawn with $\mathbb{P}(B_n = 1 \mid H_{n-1}, A_n = j) = V_{n-1}^{(i)}(j)$; (iii) the player wins iff $B_n = 1$, so $Y_n = B_n$ and the full public transcript $(A_n, B_n, Y_n) = (A_n, Y_n, Y_n)$ is in bijection with $(A_n, Y_n)$ and leaks no extra information.
2. **Tighter leading constant via second-order Taylor bound (supplementary, outside Lean):** Replacing the calculus-free $\chi^2$ bound $\mathrm{kl}(p \,\|\, p_0) \le (p - p_0)^2 / (q(1 - q))$ in Lemma 1(4) with the second-order Taylor bound on $[p_0, q + \Delta]$—where $\frac{d^2}{du^2}\mathrm{kl}(u \,\|\, p_0) = \frac{1}{u(1 - u)}$ and $(q + \Delta)(1 - q - \Delta) > \frac{7}{8}q(1 - q)$ for $q \in (1/2, 1)$ and $\Delta \le (1 - q)/8$—gives $\mathrm{kl}(p \,\|\, p_0) \le \frac{4}{7 q(1 - q)}(p - p_0)^2$. This sharpens the leading factor $3$ in Theorem 1 to $\frac{21}{4}$, yielding
   $$\frac{\Delta}{\lambda} \ge \frac{21}{4}\, B \cdot \mathrm{kl}\!\left(1 - \varepsilon \,\Big\|\, \frac{\varepsilon}{K}\right) - \frac{243}{64} \ge \frac{315}{64}\, B \ln\!\left(\frac{K}{\varepsilon}\right) - \frac{21}{4}\, B \ln 2 - 4.$$
3. **Structural asymmetry between $N$ and $\Delta / \lambda$:** Combining Theorem 1 with Theorem 4.2 of Lyu and Xu (`arXiv:2611.30006v1`, Section 4.3, p. 14), every valid and successful rule—even knowing $(\Delta, \lambda, G)$—must obey
   $$\frac{\Delta}{\lambda} = \Omega\!\Bigl(B\bigl(K_{\max}\ln(1/\varepsilon) + \ln K + 1/\varepsilon\bigr)\Bigr).$$
   In stationary Good-Arm Identification ($\lambda = 0$; e.g., Kano et al., 2019; Katz-Samuels & Jamieson, 2020), the same reverse-KL argument against an all-below-$q$ null forces $\Omega(B \ln(K/\varepsilon))$ samples on the unique good arm $i^*$, but that $\ln K$ cost is absorbed into the total budget $N = \Omega(B K \ln(1/\varepsilon))$ because $K \ge \ln K$. Against an adaptive opponent with $\lambda > 0$, however, the $\ln K$ verification cost falls wholly on the single group containing $i^*$, preventing removal of $\log K$ from the deterioration condition $\Delta / \lambda$ whenever $K_{\max} M + 1/\varepsilon = o(\ln K)$ (in particular for singleton groups $K_{\max} = 1$). Note that whether the $\log K$ factor in the **budget** condition $N$ alone can be dropped while retaining $\log K$ in $\Delta / \lambda$ (or replacing $K_{\max}\log K$ by $K_{\max}\log(1/\varepsilon) + \log K$) is a finer refined question outside FRL-593, which asks for removing $\log K$ from *both* conditions simultaneously.

---

## 7. Formal Verification Summary

The complete disproof is formally verified in standalone Lean 4.24.0 (`Solution.lean`, `3,023` lines, `143,749` bytes, SHA-256 `92b9e0635a702f22af4f58f89bc8ade2f94f2d4c7cb3f363ab6cad978ada0c60`), compiling under `lean --trust=0 -M3600 -j2 -DwarningAsError=true Solution.lean` with exit code `0`, empty `stderr`, and standard axioms `["propext", "Classical.choice", "Quot.sound"]` exclusively across all six targets in `FrontierRL.AdaptiveSelection593.Certificate`:
1. `checkedAnalyticLemmas` (Lemmas 1, 2, and 3);
2. `checkedCounterexampleFamily` (Lemma 4 and `exactMaxGroupPartition`);
3. `checkedAdaptiveKLBound` (Lemma 5, finite chain rule, and stopping invariance);
4. `checkedDeteriorationLowerBound` (Theorem 1);
5. `checkedGeneralParameterObstruction` (Theorem 2 general obstruction and concrete specialization $B = 192$);
6. `checkedMainDisproof` (headline negative resolution of FRL-593 for all $b > 1$ and $b = e$).

See [the correspondence audit](review/scope.md) for the clause-by-clause verification against `question.json` and [the literature audit](review/literature.md) for the novelty search record.

---

## References

- **Zhongyuan Lyu and Xiaocong Xu (2026).** *Sequential Selection against an Adaptive Opponent.* arXiv:2611.30006v1 (November 23, 2026).
- **Émilie Kaufmann, Olivier Cappé, and Aurélien Garivier (2016).** *On the Complexity of Best-Arm Identification in Multi-Armed Bandit Models.* Journal of Machine Learning Research, 17(1):1–42.
- **Nir Levine, Koby Crammer, and Shie Mannor (2017).** *Rotting Bandits.* Advances in Neural Information Processing Systems (NeurIPS 2017), 30.
- **Émilie Kaufmann, Wouter M. Koolen, and Aurélien Garivier (2018).** *Sequential Test for the Lowest Mean: From Thompson to Murphy Sampling.* Advances in Neural Information Processing Systems (NeurIPS 2018), 31.
- **Kevin Jamieson and Lalit Jain (2018).** *A Bandit Approach to Multiple Testing with False Discovery Control.* Advances in Neural Information Processing Systems (NeurIPS 2018), 31.
- **Hideaki Kano, Junya Honda, Kentaro Sakamaki, Kentaro Matsuura, Atsuyoshi Nakamura, and Masashi Sugiyama (2019).** *Good Arm Identification via Bandit Feedback.* Machine Learning, 108(5):721–745 (and AISTATS 2019).
- **Julien Seznec, Andrea Locatelli, Alexandra Carpentier, Alessandro Lazaric, and Michal Valko (2019).** *Rotting Bandits Are No Harder Than Stochastic Ones.* Proceedings of AISTATS 2019, PMLR 89:2564–2572.
- **Julian Katz-Samuels and Kevin Jamieson (2020).** *The True Sample Complexity of Identifying Good Arms.* Proceedings of AISTATS 2020, PMLR 108:1781–1791.
- **Marc Jourdan, Andrée Delahaye-Duriez, and Clémence Réda (2024).** *An Anytime Algorithm for Good Arm Identification.* Journal of Machine Learning Research (arXiv:2310.10359).
- **Aaditya Ramdas and Tudor Manole (2023–2026).** *Randomized and Exchangeable Improvements of Markov's, Chebyshev's and Chernoff's Inequalities.* arXiv:2304.02611.
